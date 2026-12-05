module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan,
   "Constrained Error Pattern Generation for GRAND", arXiv:2205.11773 (v1),
   https://arxiv.org/abs/2205.11773v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.FieldTheory.Finiteness
public import Papers.arxiv_2205_11773.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Search Space Size Reduction Analysis for Constrained GRAND

This module formalizes Section 4 and the concrete code-parameter instantiations in Section 5 of
Mohammad Rowshan and Jinhong Yuan, *Constrained Error Pattern Generation for GRAND*
(`arXiv:2205.11773v1`), under standard Lean axioms.

## Main declarations

* `card_unconstrained_searchSpace` and `sum_range_choose_eq_two_pow`: the unconstrained binary
  error-pattern search space of block length `n` has cardinality
  `∑ l ∈ range (n + 1), C(n, l) = 2 ^ n`.
* `sum_choose_mod2_eq_two_pow_pred`, `card_subsets_card_mod2_eq_binomial`, and
  `card_subsets_card_mod2_eq_two_pow_pred`: parity-restricted binomial sums equal `2 ^ (k - 1)` for
  `k > 0`, counting even- or odd-cardinality subsets of a nonempty finite set.
* `card_singleConstraint_searchSpace_eq_binomial`, `card_singleConstraint_searchSpace_eq_two_pow`,
  and `card_overallParity_searchSpace_eq_two_pow`: single-constraint search space cardinality
  `(∑ l ≡ b (mod 2), C(|H|, l)) * 2 ^ (n - |H|) = 2 ^ (n - 1)` for any nonempty support `H`.
* `constrainedSearchSpace`, `card_constrainedSearchSpace_eq_prod_binomial`, and
  `card_constrainedSearchSpace_eq_two_pow`: Lemma 1 (`\label{lma:seach_space_size}`, Eq. (17)),
  showing that `p` pairwise disjoint nonempty support constraints reduce the search space size
  from `2 ^ n` to `2 ^ (n - p)`.
* `localizeChain`, `card_nestedChain_searchSpace_eq_two_pow`, and
  `card_linearIndependent_rows_searchSpace_eq_two_pow`: extension to strictly nested parity-check
  chains via XOR localization (`h_r + h_{r+1}`) and to arbitrary sets of `p` linearly independent
  rows over `ZMod 2`.
* `ebch128_106_two_constraints_card` and `pac64_44_three_constraints_card`: exact search-space
  reductions for `eBCH(128, 106)` (`2 ^ 128 → 2 ^ 127 → 2 ^ 126`) and `PAC(64, 44)`
  (`2 ^ 64 → 2 ^ 63 → 2 ^ 62 → 2 ^ 61`).

## Source correspondence

* Section 4, opening paragraph: `card_unconstrained_searchSpace`, `sum_range_choose_eq_two_pow`,
  `card_unconstrained_searchSpace_eq_sum_choose`.
* Section 4, Eqs. (15)--(16): `sum_choose_mod2_eq_two_pow_pred`,
  `card_singleConstraint_searchSpace_eq_binomial`, `card_singleConstraint_searchSpace_eq_two_pow`,
  `card_overallParity_searchSpace_eq_two_pow`.
* Section 4, Lemma 1 and Eq. (17): `constrainedSearchSpace`,
  `card_constrainedSearchSpace_eq_prod_binomial`, `card_constrainedSearchSpace_eq_two_pow`,
  `card_nestedChain_searchSpace_eq_two_pow`, `card_linearIndependent_rows_searchSpace_eq_two_pow`.
* Section 5, line 787: `ebch128_106_two_constraints_card`, `pac64_44_three_constraints_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_11773

open Function Matrix

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-! ### Unconstrained binary search space -/

section Unconstrained

/-- The unconstrained binary search space `Fin n → ZMod 2` has cardinality `2 ^ n`. -/
theorem card_unconstrained_searchSpace (n : ℕ) :
    (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  simp [ZMod.card]

/-- Sum of binomial coefficients across all Hamming weights `0 ≤ l ≤ n` equals `2 ^ n`. -/
theorem sum_range_choose_eq_two_pow (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), Nat.choose n l = 2 ^ n :=
  Nat.sum_range_choose n

/-- The cardinality of the unconstrained search space decomposes by Hamming weight as
`∑ l ∈ range (n + 1), Nat.choose n l`. -/
theorem card_unconstrained_searchSpace_eq_sum_choose (n : ℕ) :
    (Finset.univ : Finset (Fin n → ZMod 2)).card =
      ∑ l ∈ Finset.range (n + 1), Nat.choose n l := by
  rw [card_unconstrained_searchSpace, sum_range_choose_eq_two_pow]

end Unconstrained

/-! ### Parity-restricted binomial sums and single-constraint search space -/

section ParityBinomial

private def parityChooseSum (k : ℕ) (b : ZMod 2) : ℕ :=
  ∑ l ∈ (Finset.range (k + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = b), Nat.choose k l

private theorem parityChooseSum_eq_sum_ite (k : ℕ) (b : ZMod 2) :
    parityChooseSum k b =
      ∑ l ∈ Finset.range (k + 1), if (Nat.cast l : ZMod 2) = b then Nat.choose k l else 0 := by
  rw [parityChooseSum, Finset.sum_filter]

private theorem zmod2_succ_eq_iff (r : ℕ) (b : ZMod 2) :
    (Nat.cast (r + 1) : ZMod 2) = b ↔ (Nat.cast r : ZMod 2) = b + 1 := by
  rw [Nat.cast_add, Nat.cast_one]
  rcases zmod2_cases (Nat.cast r : ZMod 2) with hr | hr <;>
    rcases zmod2_cases b with hb | hb <;>
    rw [hr, hb] <;> decide

private theorem parityChooseSum_succ (m : ℕ) (b : ZMod 2) :
    parityChooseSum (m + 1) b = parityChooseSum m (b + 1) + parityChooseSum m b := by
  rw [parityChooseSum_eq_sum_ite, parityChooseSum_eq_sum_ite, parityChooseSum_eq_sum_ite]
  rw [Finset.sum_range_succ'
    (fun l ↦ if (Nat.cast l : ZMod 2) = b then Nat.choose (m + 1) l else 0) (m + 1)]
  have hsplit :
      (∑ r ∈ Finset.range (m + 1),
        if (Nat.cast (r + 1) : ZMod 2) = b then Nat.choose (m + 1) (r + 1) else 0) =
      (∑ r ∈ Finset.range (m + 1),
        if (Nat.cast r : ZMod 2) = b + 1 then Nat.choose m r else 0) +
      (∑ r ∈ Finset.range (m + 1),
        if (Nat.cast r : ZMod 2) = b + 1 then Nat.choose m (r + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [zmod2_succ_eq_iff, Nat.choose_succ_succ]
    split_ifs <;> ring
  have hshift :
      (∑ r ∈ Finset.range (m + 1),
        if (Nat.cast r : ZMod 2) = b + 1 then Nat.choose m (r + 1) else 0) +
      (if (Nat.cast 0 : ZMod 2) = b then Nat.choose (m + 1) 0 else 0) =
      ∑ r ∈ Finset.range (m + 1), if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0 := by
    have h1 :
        (∑ r ∈ Finset.range (m + 1),
          if (Nat.cast r : ZMod 2) = b + 1 then Nat.choose m (r + 1) else 0) =
        ∑ r ∈ Finset.range (m + 1),
          if (Nat.cast (r + 1) : ZMod 2) = b then Nat.choose m (r + 1) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [zmod2_succ_eq_iff]
    have hfull :
        ∑ r ∈ Finset.range (m + 2),
          (if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0) =
        (∑ r ∈ Finset.range (m + 1),
          if (Nat.cast (r + 1) : ZMod 2) = b then Nat.choose m (r + 1) else 0) +
        (if (Nat.cast 0 : ZMod 2) = b then Nat.choose m 0 else 0) :=
      Finset.sum_range_succ'
        (fun r ↦ if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0) (m + 1)
    have hlast :
        ∑ r ∈ Finset.range (m + 2),
          (if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0) =
        ∑ r ∈ Finset.range (m + 1),
          (if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0) := by
      rw [Finset.sum_range_succ
        (fun r ↦ if (Nat.cast r : ZMod 2) = b then Nat.choose m r else 0) (m + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    have h0 : Nat.choose (m + 1) 0 = Nat.choose m 0 := by simp
    rw [h1, h0, ← hfull, hlast]
  linarith

/-- For any positive integer `k` and parity `b : ZMod 2`, the sum of binomial coefficients
`Nat.choose k l` over indices `l ∈ {0, ..., k}` with `l ≡ b (mod 2)` equals `2 ^ (k - 1)`. -/
theorem sum_choose_mod2_eq_two_pow_pred {k : ℕ} (hk : 0 < k) (b : ZMod 2) :
    ∑ l ∈ (Finset.range (k + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = b), Nat.choose k l =
      2 ^ (k - 1) := by
  change parityChooseSum k b = 2 ^ (k - 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction m generalizing b with
  | zero =>
    fin_cases b <;> rfl
  | succ m ih =>
    rw [parityChooseSum_succ, ih (b + 1), ih b]
    change 2 ^ m + 2 ^ m = 2 ^ (m + 1)
    rw [← two_mul, ← pow_succ']

/-- The number of subsets of a finite set `S` whose cardinality has parity `b : ZMod 2` equals
the parity-restricted sum of binomial coefficients `Nat.choose S.card l`. -/
theorem card_subsets_card_mod2_eq_binomial {α : Type*} (S : Finset α) (b : ZMod 2) :
    (S.powerset.filter (fun A ↦ (Nat.cast A.card : ZMod 2) = b)).card =
      ∑ l ∈ (Finset.range (S.card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = b),
        Nat.choose S.card l := by
  have hmaps :
      ∀ A ∈ S.powerset.filter (fun A ↦ (Nat.cast A.card : ZMod 2) = b),
        A.card ∈ Finset.range (S.card + 1) := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hA.1))
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlb : (Nat.cast l : ZMod 2) = b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlb h), ← Finset.card_powersetCard l S]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hAS, _⟩, rfl⟩
      exact ⟨hAS, rfl⟩
    · rintro ⟨hAS, rfl⟩
      exact ⟨⟨hAS, hlb⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlb), Finset.card_eq_zero]
    ext A
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨_, hAb⟩ rfl
    exact hlb hAb

/-- For any nonempty finite set `S` and parity `b : ZMod 2`, exactly `2 ^ (S.card - 1)` subsets
of `S` have cardinality congruent to `b` modulo `2`. -/
theorem card_subsets_card_mod2_eq_two_pow_pred {α : Type*}
    {S : Finset α} (hS : 0 < S.card) (b : ZMod 2) :
    (S.powerset.filter (fun A ↦ (Nat.cast A.card : ZMod 2) = b)).card = 2 ^ (S.card - 1) := by
  rw [card_subsets_card_mod2_eq_binomial, sum_choose_mod2_eq_two_pow_pred hS b]

end ParityBinomial

/-! ### Constrained search space and Lemma 1 -/

section ConstrainedSpace

private def errSupportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun := errSupport
  invFun E i := if i ∈ E then 1 else 0
  left_inv e := by
    ext i
    simp only [mem_errSupport]
    split_ifs with h
    · exact (mem_errSupport_iff_eq_one.mp (mem_errSupport.mpr h)).symm
    · push Not at h
      exact h.symm
  right_inv E := by
    ext i
    simp

private def subsetSearchSpace {n p : ℕ} (U : Finset (Fin n))
    (H : Fin p → Finset (Fin n)) (s : Fin p → ZMod 2) : Finset (Finset (Fin n)) :=
  U.powerset.filter (fun E ↦ ∀ r : Fin p, (Nat.cast (H r ∩ E).card : ZMod 2) = s r)

private theorem card_subsetSearchSpace {n p : ℕ} (U : Finset (Fin n))
    {H : Fin p → Finset (Fin n)} (hsub : ∀ r : Fin p, H r ⊆ U)
    (hdisj : Pairwise (Disjoint on H)) (s : Fin p → ZMod 2) :
    (subsetSearchSpace U H s).card =
      (∏ r : Fin p,
        ∑ l ∈ (Finset.range ((H r).card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = s r),
          Nat.choose (H r).card l) * 2 ^ (U.card - ∑ r : Fin p, (H r).card) := by
  induction p generalizing U with
  | zero =>
    have huniv : subsetSearchSpace U H s = U.powerset := by
      ext E
      simp [subsetSearchSpace]
    rw [huniv, Finset.card_powerset]
    simp
  | succ p ih =>
    let H' : Fin p → Finset (Fin n) := fun r ↦ H r.castSucc
    let s' : Fin p → ZMod 2 := fun r ↦ s r.castSucc
    let Hlast : Finset (Fin n) := H (Fin.last p)
    let slast : ZMod 2 := s (Fin.last p)
    let U' : Finset (Fin n) := U \ Hlast
    have hdisj_last : ∀ r : Fin p, Disjoint (H' r) Hlast := by
      intro r
      exact hdisj (Fin.castSucc_ne_last r)
    have hsub' : ∀ r : Fin p, H' r ⊆ U' := by
      intro r i hi
      exact Finset.mem_sdiff.mpr ⟨hsub r.castSucc hi, Finset.disjoint_left.mp (hdisj_last r) hi⟩
    have hdisj' : Pairwise (Disjoint on H') := by
      intro r₁ r₂ hr
      exact hdisj (Fin.castSucc_injective p |>.ne hr)
    have hunion_sdiff : ∀ E : Finset (Fin n), (Hlast ∩ E) ∪ (E \ Hlast) = E := by
      intro E
      ext i
      by_cases hi : i ∈ Hlast <;> simp [hi]
    let lhs := subsetSearchSpace U H s
    let rhs :=
      (Hlast.powerset.filter (fun A ↦ (Nat.cast A.card : ZMod 2) = slast)) ×ˢ
        subsetSearchSpace U' H' s'
    have hcard_eq : lhs.card = rhs.card := by
      refine Finset.card_bij (fun E _ ↦ (Hlast ∩ E, E \ Hlast)) ?_ ?_ ?_
      · intro E hE
        simp only [lhs, rhs, subsetSearchSpace, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_product] at hE ⊢
        rcases hE with ⟨hEU, hpar⟩
        refine ⟨⟨Finset.inter_subset_left, hpar (Fin.last p)⟩,
          Finset.sdiff_subset_sdiff hEU (Finset.Subset.refl Hlast), fun r ↦ ?_⟩
        have hinter : H' r ∩ (E \ Hlast) = H' r ∩ E := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hiH, hiE, _⟩
            exact ⟨hiH, hiE⟩
          · rintro ⟨hiH, hiE⟩
            exact ⟨hiH, hiE, Finset.disjoint_left.mp (hdisj_last r) hiH⟩
        rw [hinter]
        exact hpar r.castSucc
      · intro E₁ _ E₂ _ heq
        have h1 : Hlast ∩ E₁ = Hlast ∩ E₂ := congrArg Prod.fst heq
        have h2 : E₁ \ Hlast = E₂ \ Hlast := congrArg Prod.snd heq
        rw [← hunion_sdiff E₁, h1, h2, hunion_sdiff E₂]
      · rintro ⟨A, E'⟩ hAE
        simp only [lhs, rhs, subsetSearchSpace, Finset.mem_product, Finset.mem_filter,
          Finset.mem_powerset] at hAE ⊢
        rcases hAE with ⟨⟨hAH, hAcard⟩, ⟨hE'U, hE'par⟩⟩
        have hinterA : Hlast ∩ (A ∪ E') = A := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hiH, hiA | hiE'⟩
            · exact hiA
            · exact absurd hiH (Finset.mem_sdiff.mp (hE'U hiE')).2
          · intro hiA
            exact ⟨hAH hiA, Or.inl hiA⟩
        have hsdiffE' : (A ∪ E') \ Hlast = E' := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hiA | hiE', hiNotH⟩
            · exact absurd (hAH hiA) hiNotH
            · exact hiE'
          · intro hiE'
            exact ⟨Or.inr hiE', (Finset.mem_sdiff.mp (hE'U hiE')).2⟩
        refine ⟨A ∪ E', ⟨Finset.union_subset (hAH.trans (hsub (Fin.last p)))
          (hE'U.trans Finset.sdiff_subset), fun r ↦ ?_⟩, Prod.ext hinterA hsdiffE'⟩
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · change (Nat.cast (Hlast ∩ (A ∪ E')).card : ZMod 2) = slast
          rw [hinterA]
          exact hAcard
        · have hinterR : H' r₀ ∩ (A ∪ E') = H' r₀ ∩ E' := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hiH, hiA | hiE'⟩
              · exact absurd (hAH hiA) (Finset.disjoint_left.mp (hdisj_last r₀) hiH)
              · exact ⟨hiH, hiE'⟩
            · rintro ⟨hiH, hiE'⟩
              exact ⟨hiH, Or.inr hiE'⟩
          change (Nat.cast (H' r₀ ∩ (A ∪ E')).card : ZMod 2) = s' r₀
          rw [hinterR]
          exact hE'par r₀
    change lhs.card = _
    rw [hcard_eq]
    dsimp only [rhs]
    rw [Finset.card_product, card_subsets_card_mod2_eq_binomial, ih U' hsub' hdisj' s',
      Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hU'card : U'.card = U.card - Hlast.card :=
      Finset.card_sdiff_of_subset (hsub (Fin.last p))
    rw [hU'card, Nat.sub_sub, Nat.add_comm Hlast.card]
    dsimp only [H', s', Hlast, slast]
    rw [Nat.add_comm (H (Fin.last p)).card]
    ring

/-- The constrained search space of binary error patterns `e : Fin n → ZMod 2` satisfying
`|H r ∩ errSupport e| ≡ s r (mod 2)` for every constraint `r : Fin p`. -/
def constrainedSearchSpace {n p : ℕ} (H : Fin p → Finset (Fin n))
    (s : Fin p → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun e ↦ ∀ r : Fin p, (Nat.cast (H r ∩ errSupport e).card : ZMod 2) = s r)

/-- Definitional unfolding of `constrainedSearchSpace`. -/
theorem constrainedSearchSpace_def {n p : ℕ} (H : Fin p → Finset (Fin n))
    (s : Fin p → ZMod 2) :
    constrainedSearchSpace H s =
      Finset.univ.filter
        (fun e ↦ ∀ r : Fin p, (Nat.cast (H r ∩ errSupport e).card : ZMod 2) = s r) :=
  rfl

/-- Membership in `constrainedSearchSpace H s`. -/
@[simp]
theorem mem_constrainedSearchSpace {n p : ℕ} {H : Fin p → Finset (Fin n)}
    {s : Fin p → ZMod 2} {e : Fin n → ZMod 2} :
    e ∈ constrainedSearchSpace H s ↔
      ∀ r : Fin p, (Nat.cast (H r ∩ errSupport e).card : ZMod 2) = s r := by
  simp [constrainedSearchSpace_def]

/-- Exact product-of-binomials formula (Section 4, Eq. (17) derivation) for the cardinality of
the constrained search space defined by pairwise disjoint support sets `H : Fin p → Finset (Fin n)`
and target syndrome parities `s : Fin p → ZMod 2`. -/
theorem card_constrainedSearchSpace_eq_prod_binomial {n p : ℕ}
    {H : Fin p → Finset (Fin n)} (hdisj : Pairwise (Disjoint on H))
    (s : Fin p → ZMod 2) :
    (constrainedSearchSpace H s).card =
      (∏ r : Fin p,
        ∑ l ∈ (Finset.range ((H r).card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = s r),
          Nat.choose (H r).card l) * 2 ^ (n - ∑ r : Fin p, (H r).card) := by
  have hbij : (constrainedSearchSpace H s).card = (subsetSearchSpace Finset.univ H s).card := by
    refine Finset.card_bij (fun e _ ↦ errSupport e) ?_ ?_ ?_
    · intro e he
      rw [mem_constrainedSearchSpace] at he
      rw [subsetSearchSpace, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, he⟩
    · intro e₁ _ e₂ _ heq
      exact (errSupportEquiv n).injective heq
    · intro E hE
      rw [subsetSearchSpace, Finset.mem_filter, Finset.mem_powerset] at hE
      refine ⟨(errSupportEquiv n).symm E, ?_, (errSupportEquiv n).apply_symm_apply E⟩
      rw [mem_constrainedSearchSpace]
      change ∀ r : Fin p,
        (Nat.cast (H r ∩ (errSupportEquiv n) ((errSupportEquiv n).symm E)).card : ZMod 2) = s r
      rw [(errSupportEquiv n).apply_symm_apply E]
      exact hE.2
  rw [hbij, card_subsetSearchSpace Finset.univ (fun _ ↦ Finset.subset_univ _) hdisj s,
    Finset.card_univ, Fintype.card_fin]

/-- Single-constraint search space cardinality (Section 4, Eq. (16)): for any support set
`H : Finset (Fin n)` and parity `b : ZMod 2`, the constrained search space has size
`(∑ l ≡ b (mod 2), Nat.choose H.card l) * 2 ^ (n - H.card)`. -/
theorem card_singleConstraint_searchSpace_eq_binomial {n : ℕ}
    (H : Finset (Fin n)) (b : ZMod 2) :
    (Finset.univ.filter (fun e : Fin n → ZMod 2 ↦
        (Nat.cast (H ∩ errSupport e).card : ZMod 2) = b)).card =
      (∑ l ∈ (Finset.range (H.card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = b),
        Nat.choose H.card l) * 2 ^ (n - H.card) := by
  have hdisj : Pairwise (Disjoint on (fun _ : Fin 1 ↦ H)) := by
    intro r₁ r₂ hr
    exact absurd (Subsingleton.elim r₁ r₂) hr
  have h := card_constrainedSearchSpace_eq_prod_binomial hdisj (fun _ : Fin 1 ↦ b)
  simpa [constrainedSearchSpace_def] using h

/-- Single-constraint search space halving (Section 4, Eq. (16)): for any nonempty support set
`H : Finset (Fin n)` (`0 < H.card`) and parity `b : ZMod 2`, the constrained search space has
cardinality `2 ^ (n - 1)`. -/
theorem card_singleConstraint_searchSpace_eq_two_pow {n : ℕ}
    {H : Finset (Fin n)} (hH : 0 < H.card) (b : ZMod 2) :
    (Finset.univ.filter (fun e : Fin n → ZMod 2 ↦
        (Nat.cast (H ∩ errSupport e).card : ZMod 2) = b)).card = 2 ^ (n - 1) := by
  rw [card_singleConstraint_searchSpace_eq_binomial, sum_choose_mod2_eq_two_pow_pred hH b,
    ← pow_add]
  congr 1
  have hle : H.card ≤ n := by
    simpa using Finset.card_le_univ H
  omega

/-- Overall parity-check constraint search space halving (Section 4, Eq. (15)): when `0 < n`,
restricting to error patterns of fixed Hamming weight parity `b : ZMod 2` yields a search space
of cardinality `2 ^ (n - 1)`. -/
theorem card_overallParity_searchSpace_eq_two_pow {n : ℕ} (hn : 0 < n) (b : ZMod 2) :
    (Finset.univ.filter (fun e : Fin n → ZMod 2 ↦
        (Nat.cast (errSupport e).card : ZMod 2) = b)).card = 2 ^ (n - 1) := by
  have hH : 0 < (Finset.univ : Finset (Fin n)).card := by simpa using hn
  simpa using card_singleConstraint_searchSpace_eq_two_pow hH b

/-- **Lemma 1** (`\label{lma:seach_space_size}`, Eq. (17)): for `p` pairwise disjoint nonempty
support sets `H : Fin p → Finset (Fin n)` and any target parities `s : Fin p → ZMod 2`, we have
`p ≤ n` and the constrained search space has cardinality `2 ^ (n - p)`. -/
theorem card_constrainedSearchSpace_eq_two_pow {n p : ℕ}
    {H : Fin p → Finset (Fin n)} (hdisj : Pairwise (Disjoint on H))
    (hpos : ∀ r : Fin p, 0 < (H r).card) (s : Fin p → ZMod 2) :
    p ≤ n ∧ (constrainedSearchSpace H s).card = 2 ^ (n - p) := by
  have hsum_le : ∑ r : Fin p, (H r).card ≤ n := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hr ↦ hdisj hr)]
    simpa using Finset.card_le_univ (Finset.univ.biUnion H)
  have hp_le : p ≤ ∑ r : Fin p, (H r).card := by
    calc
      p = ∑ _r : Fin p, 1 := by simp
      _ ≤ ∑ r : Fin p, (H r).card := Finset.sum_le_sum fun r _ ↦ hpos r
  refine ⟨hp_le.trans hsum_le, ?_⟩
  rw [card_constrainedSearchSpace_eq_prod_binomial hdisj s]
  have hprod :
      (∏ r : Fin p,
        ∑ l ∈ (Finset.range ((H r).card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = s r),
          Nat.choose (H r).card l) = 2 ^ ∑ r : Fin p, ((H r).card - 1) := by
    calc
      (∏ r : Fin p,
          ∑ l ∈ (Finset.range ((H r).card + 1)).filter (fun l ↦ (Nat.cast l : ZMod 2) = s r),
            Nat.choose (H r).card l)
          = ∏ r : Fin p, 2 ^ ((H r).card - 1) :=
            Finset.prod_congr rfl fun r _ ↦ sum_choose_mod2_eq_two_pow_pred (hpos r) (s r)
      _ = 2 ^ ∑ r : Fin p, ((H r).card - 1) :=
            Finset.prod_pow_eq_pow_sum Finset.univ (fun r ↦ (H r).card - 1) 2
  rw [hprod, ← pow_add]
  congr 1
  have hsum_pred : (∑ r : Fin p, ((H r).card - 1)) + p = ∑ r : Fin p, (H r).card := by
    calc
      (∑ r : Fin p, ((H r).card - 1)) + p
          = ∑ r : Fin p, (((H r).card - 1) + 1) := by
            rw [Finset.sum_add_distrib]
            simp
      _ = ∑ r : Fin p, (H r).card :=
            Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hpos r)
  omega

end ConstrainedSpace

/-! ### Nested parity-check chains and general linearly independent rows -/

section NestedAndLinearIndependent

/-- Dot product over `ZMod 2` equals the parity of the intersection of supports. -/
theorem dotProduct_eq_card_inter_errSupport {n : ℕ} (u e : Fin n → ZMod 2) :
    u ⬝ᵥ e = (Nat.cast (errSupport u ∩ errSupport e).card : ZMod 2) := by
  rw [dotProduct]
  have hterm (i : Fin n) :
      u i * e i = if i ∈ errSupport u ∩ errSupport e then (1 : ZMod 2) else 0 := by
    simp only [Finset.mem_inter, mem_errSupport_iff_eq_one]
    rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (e i) with he | he <;>
      simp [hu, he]
  calc
    ∑ i : Fin n, u i * e i
        = ∑ i : Fin n, if i ∈ errSupport u ∩ errSupport e then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ _i ∈ errSupport u ∩ errSupport e, (1 : ZMod 2) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (Nat.cast (errSupport u ∩ errSupport e).card : ZMod 2) := by simp

private theorem dotProduct_add_eq_zero_iff_card_inter {n : ℕ} (u v e : Fin n → ZMod 2) :
    u ⬝ᵥ (v + e) = 0 ↔ (Nat.cast (errSupport u ∩ errSupport e).card : ZMod 2) = u ⬝ᵥ v := by
  rw [dotProduct_add, dotProduct_eq_card_inter_errSupport u e]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (u ⬝ᵥ v) with ha | ha <;>
    rcases zmod2_cases (Nat.cast (errSupport u ∩ errSupport e).card : ZMod 2) with hb | hb <;>
    simp [ha, hb, h11]

private theorem errSupport_add_of_subset {n : ℕ} {u w : Fin n → ZMod 2}
    (hsub : errSupport w ⊆ errSupport u) :
    errSupport (u + w) = errSupport u \ errSupport w := by
  ext i
  simp only [mem_errSupport_iff_eq_one, Pi.add_apply, Finset.mem_sdiff]
  constructor
  · intro huw
    rcases zmod2_cases (w i) with hw0 | hw1
    · rw [hw0, add_zero] at huw
      exact ⟨huw, by simp [hw0]⟩
    · have hu1 : u i = 1 :=
        mem_errSupport_iff_eq_one.mp (hsub (mem_errSupport_iff_eq_one.mpr hw1))
      rw [hu1, hw1] at huw
      exact absurd huw (by decide)
  · rintro ⟨hu1, hw⟩
    rcases zmod2_cases (w i) with hw0 | hw1
    · rw [hu1, hw0]
      decide
    · exact absurd hw1 hw

/-- Localization of a chain of binary rows `h : Fin p → (Fin n → ZMod 2)` by XORing consecutive
rows (`h r + h (r + 1)` for `r.val + 1 < p`, and `h r` at the last index). -/
def localizeChain {n p : ℕ} (h : Fin p → (Fin n → ZMod 2)) (r : Fin p) : Fin n → ZMod 2 :=
  if hr : r.val + 1 < p then h r + h ⟨r.val + 1, hr⟩ else h r

/-- Definitional unfolding of `localizeChain`. -/
theorem localizeChain_def {n p : ℕ} (h : Fin p → (Fin n → ZMod 2)) (r : Fin p) :
    localizeChain h r =
      if hr : r.val + 1 < p then h r + h ⟨r.val + 1, hr⟩ else h r :=
  rfl

private theorem errSupport_nested_mono {n p : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hnested : ∀ r : Fin p, ∀ (hr : r.val + 1 < p),
      errSupport (h ⟨r.val + 1, hr⟩) ⊂ errSupport (h r)) :
    ∀ (d k : ℕ) (hk : k + d < p),
      errSupport (h ⟨k + d, hk⟩) ⊆
        errSupport (h ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k d) hk⟩) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    exact Finset.Subset.refl _
  | succ d ih =>
    intro k hk
    have hkd : k + d < p := by omega
    calc
      errSupport (h ⟨k + (d + 1), hk⟩)
          = errSupport (h ⟨(k + d) + 1, by omega⟩) := by congr 2
      _ ⊆ errSupport (h ⟨k + d, hkd⟩) := (hnested ⟨k + d, hkd⟩ (by omega)).subset
      _ ⊆ errSupport (h ⟨k, by omega⟩) := ih k hkd

private theorem errSupport_localizeChain_subset {n p : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hnested : ∀ r : Fin p, ∀ (hr : r.val + 1 < p),
      errSupport (h ⟨r.val + 1, hr⟩) ⊂ errSupport (h r))
    (r : Fin p) :
    errSupport (localizeChain h r) ⊆ errSupport (h r) := by
  rw [localizeChain_def]
  split_ifs with hr
  · rw [errSupport_add_of_subset (hnested r hr).subset]
    exact Finset.sdiff_subset
  · exact Finset.Subset.refl _

private theorem localizeChain_dotProduct_iff {n p : ℕ}
    (h : Fin p → (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    (∀ r : Fin p, h r ⬝ᵥ x = 0) ↔ (∀ r : Fin p, localizeChain h r ⬝ᵥ x = 0) := by
  constructor
  · intro hh r
    rw [localizeChain_def]
    split_ifs with hr
    · rw [add_dotProduct, hh r, hh ⟨r.val + 1, hr⟩, add_zero]
    · exact hh r
  · intro hloc
    have hdown : ∀ (d k : ℕ) (hk : k + d = p - 1) (hkp : k < p), h ⟨k, hkp⟩ ⬝ᵥ x = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk hkp
        have hnot : ¬ (k + 1 < p) := by omega
        have heq := hloc ⟨k, hkp⟩
        simp only [localizeChain_def, hnot, ↓reduceDIte] at heq
        exact heq
      | succ d ih =>
        intro k hk hkp
        have hk1 : k + 1 < p := by omega
        have heq := hloc ⟨k, hkp⟩
        simp only [localizeChain_def, hk1, ↓reduceDIte, add_dotProduct] at heq
        have hnext : h ⟨k + 1, hk1⟩ ⬝ᵥ x = 0 := ih (k + 1) (by omega) hk1
        rw [hnext, add_zero] at heq
        exact heq
    intro r
    exact hdown (p - 1 - r.val) r.val (by omega) r.isLt

/-- Corollary of Lemma 1 for a strictly nested chain of `p` binary parity-check rows
`supp(h_{p-1}) ⊂ ⋯ ⊂ supp(h_0)` with `supp(h_{p-1}) ≠ ∅`: XOR-localizing consecutive rows
yields `p` pairwise disjoint nonempty support constraints, so `p ≤ n` and the constrained search
space has cardinality `2 ^ (n - p)`. -/
theorem card_nestedChain_searchSpace_eq_two_pow {n p : ℕ}
    {h : Fin p → (Fin n → ZMod 2)}
    (hnested : ∀ r : Fin p, ∀ (hr : r.val + 1 < p),
      errSupport (h ⟨r.val + 1, hr⟩) ⊂ errSupport (h r))
    (hlast : ∀ (hp : 0 < p), 0 < (errSupport (h ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)).card)
    (v : Fin n → ZMod 2) :
    p ≤ n ∧
      (Finset.univ.filter (fun e : Fin n → ZMod 2 ↦
        ∀ r : Fin p, h r ⬝ᵥ (v + e) = 0)).card = 2 ^ (n - p) := by
  let H : Fin p → Finset (Fin n) := fun r ↦ errSupport (localizeChain h r)
  have hdisj : Pairwise (Disjoint on H) := by
    suffices hlt : ∀ r₁ r₂ : Fin p, r₁ < r₂ → Disjoint (H r₁) (H r₂) by
      intro r₁ r₂ hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact hlt r₁ r₂ h12
      · exact (hlt r₂ r₁ h21).symm
    intro r₁ r₂ h12
    have hr₁ : r₁.val + 1 < p := Nat.lt_of_le_of_lt h12 r₂.isLt
    have hH₁ : H r₁ = errSupport (h r₁) \ errSupport (h ⟨r₁.val + 1, hr₁⟩) := by
      simp only [H, localizeChain_def, hr₁, ↓reduceDIte]
      exact errSupport_add_of_subset (hnested r₁ hr₁).subset
    have hH₂ : H r₂ ⊆ errSupport (h ⟨r₁.val + 1, hr₁⟩) := by
      refine (errSupport_nested_mono hnested (r₂.val - (r₁.val + 1)) (r₁.val + 1)
        (by omega)).trans' ?_
      have hidx : (⟨(r₁.val + 1) + (r₂.val - (r₁.val + 1)), by omega⟩ : Fin p) = r₂ := by
        ext
        simp
        omega
      rw [hidx]
      exact errSupport_localizeChain_subset hnested r₂
    rw [hH₁, Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_sdiff.mp hi₁).2 (hH₂ hi₂)
  have hpos : ∀ r : Fin p, 0 < (H r).card := by
    intro r
    simp only [H, localizeChain_def]
    split_ifs with hr
    · rw [errSupport_add_of_subset (hnested r hr).subset, Finset.card_pos, Finset.sdiff_nonempty]
      exact (hnested r hr).not_subset
    · have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
      have hr_eq : r = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
        ext
        simp
        omega
      rw [hr_eq]
      exact hlast hp
  obtain ⟨hp_le, hcard⟩ :=
    card_constrainedSearchSpace_eq_two_pow hdisj hpos (fun r ↦ localizeChain h r ⬝ᵥ v)
  refine ⟨hp_le, ?_⟩
  have hfilter :
      Finset.univ.filter (fun e : Fin n → ZMod 2 ↦ ∀ r : Fin p, h r ⬝ᵥ (v + e) = 0) =
        constrainedSearchSpace H (fun r ↦ localizeChain h r ⬝ᵥ v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_constrainedSearchSpace, H]
    rw [localizeChain_dotProduct_iff h (v + e)]
    refine forall_congr' fun r ↦ ?_
    exact dotProduct_add_eq_zero_iff_card_inter (localizeChain h r) v e
  rw [hfilter, hcard]

/-- General rank-nullity extension: for ANY `p` linearly independent parity-check rows
`h : Fin p → (Fin n → ZMod 2)` over `ZMod 2` (even without support disjointness), the set of
error patterns `e : Fin n → ZMod 2` satisfying `∀ r, h r ⬝ᵥ (v + e) = 0` has cardinality
`2 ^ (n - p)`. -/
theorem card_linearIndependent_rows_searchSpace_eq_two_pow {n p : ℕ}
    {h : Fin p → (Fin n → ZMod 2)} (hli : LinearIndependent (ZMod 2) h)
    (v : Fin n → ZMod 2) :
    (Finset.univ.filter (fun e : Fin n → ZMod 2 ↦
      ∀ r : Fin p, h r ⬝ᵥ (v + e) = 0)).card = 2 ^ (n - p) := by
  let M : Matrix (Fin p) (Fin n) (ZMod 2) := Matrix.of h
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2) := Matrix.mulVecLin M
  have hrow_eq : M.row = h := by
    ext r j
    rfl
  have hrank_T : Module.finrank (ZMod 2) (LinearMap.range T) = p := by
    calc
      Module.finrank (ZMod 2) (LinearMap.range T)
          = M.rank := rfl
      _ = Mᵀ.rank := (Matrix.rank_transpose M).symm
      _ = Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Mᵀ)) := rfl
      _ = Module.finrank (ZMod 2) (LinearMap.range (Matrix.vecMulLinear M)) := by
          rw [Matrix.mulVecLin_transpose]
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.row)) := by
          rw [range_vecMulLinear]
      _ = p := by
          rw [hrow_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hrank_T, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨e₀, he₀⟩ := hsurj (T v)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let S := Finset.univ.filter (fun e : Fin n → ZMod 2 ↦ ∀ r : Fin p, h r ⬝ᵥ (v + e) = 0)
  have hmemS : ∀ e : Fin n → ZMod 2, e ∈ S ↔ e + e₀ ∈ LinearMap.ker T := by
    intro e
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, map_add, he₀]
    constructor
    · intro he
      have hTv : T (v + e) = 0 := by
        ext r
        simpa [T, M, Matrix.mulVec, dotProduct] using he r
      rw [map_add] at hTv
      ext r
      have hr := congrFun hTv r
      simp only [Pi.add_apply, Pi.zero_apply] at hr ⊢
      rcases zmod2_cases (T v r) with h1 | h1 <;> rcases zmod2_cases (T e r) with h2 | h2 <;>
        simp [h1, h2, h11] at hr ⊢
    · intro hker r
      have hr := congrFun hker r
      simp only [Pi.add_apply, Pi.zero_apply] at hr
      have hsum : T v r + T e r = 0 := by
        rcases zmod2_cases (T v r) with h1 | h1 <;> rcases zmod2_cases (T e r) with h2 | h2 <;>
          simp [h1, h2, h11] at hr ⊢
      have hTv := congrFun (map_add T v e) r
      simp only [Pi.add_apply] at hTv
      rw [← hTv] at hsum
      simpa [T, M, Matrix.mulVec, dotProduct] using hsum
  have hadd_cancel : ∀ x : Fin n → ZMod 2, x + e₀ + e₀ = x := by
    intro x
    ext i
    simp only [Pi.add_apply]
    rcases zmod2_cases (e₀ i) with hi | hi <;> rcases zmod2_cases (x i) with hxi | hxi <;>
      simp [hi, hxi, h11]
  have hcardS : S.card = Nat.card (LinearMap.ker T) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun e ↦ ⟨e.1 + e₀, (hmemS e.1).mp e.2⟩
        invFun := fun k ↦ ⟨k.1 + e₀, (hmemS (k.1 + e₀)).mpr (by
          rw [hadd_cancel]
          exact k.2)⟩
        left_inv := fun e ↦ Subtype.ext (hadd_cancel e.1)
        right_inv := fun k ↦ Subtype.ext (hadd_cancel k.1) }
  have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker T) = n - p := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrank_T, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  rw [hcardS, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_rank]

end NestedAndLinearIndependent

/-! ### Concrete code instantiations from Section 5 -/

section ConcreteCodes

/-- Search-space reduction for the extended BCH code `eBCH(128, 106)` (Section 5, line 787):
starting from `H₁ = Finset.univ` (`|H₁| = 128`) and a nested support `H₂ ⊆ H₁` with `|H₂| = 64`,
splitting `H₁` into `H₁ \ H₂` and `H₂` yields two disjoint sets of sizes `64` and `64`, reducing
the search space from `2 ^ 128` to `2 ^ 127` under one constraint and to `2 ^ 126` under both
constraints. -/
theorem ebch128_106_two_constraints_card (H₂ : Finset (Fin 128)) (hH₂ : H₂.card = 64)
    (s : Fin 2 → ZMod 2) :
    let H₁ : Finset (Fin 128) := Finset.univ
    let Hsplit : Fin 2 → Finset (Fin 128) := ![H₁ \ H₂, H₂]
    H₁.card = 128 ∧
      Pairwise (Disjoint on Hsplit) ∧
      (H₁ \ H₂).card = 64 ∧ H₂.card = 64 ∧
      (constrainedSearchSpace (fun _ : Fin 1 ↦ H₁) (fun _ ↦ s 0)).card = 2 ^ 127 ∧
      (constrainedSearchSpace Hsplit s).card = 2 ^ 126 ∧
      (Finset.univ.filter (fun e : Fin 128 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₂ ∩ errSupport e).card : ZMod 2) = s 1)).card = 2 ^ 126 := by
  intro H₁ Hsplit
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hH₁ : H₁.card = 128 := by simp [H₁]
  have hsdiff : (H₁ \ H₂).card = 64 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H₂), hH₁, hH₂]
  have hdisj : Pairwise (Disjoint on Hsplit) := by
    intro r₁ r₂ hr
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · exact Finset.sdiff_disjoint
    · exact Finset.sdiff_disjoint.symm
    · exact absurd rfl hr
  have hpos : ∀ r : Fin 2, 0 < (Hsplit r).card := by
    intro r
    match r with
    | ⟨0, _⟩ => simp [Hsplit, hsdiff]
    | ⟨1, _⟩ => simp [Hsplit, hH₂]
  have h1 : (constrainedSearchSpace (fun _ : Fin 1 ↦ H₁) (fun _ ↦ s 0)).card = 2 ^ 127 := by
    have h := card_singleConstraint_searchSpace_eq_two_pow (by omega : 0 < H₁.card) (s 0)
    simpa [constrainedSearchSpace_def] using h
  have h2 : (constrainedSearchSpace Hsplit s).card = 2 ^ 126 :=
    (card_constrainedSearchSpace_eq_two_pow hdisj hpos s).2
  have hnested_eq :
      (Finset.univ.filter (fun e : Fin 128 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₂ ∩ errSupport e).card : ZMod 2) = s 1)) =
      constrainedSearchSpace Hsplit ![s 0 + s 1, s 1] := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_constrainedSearchSpace,
      Fin.forall_fin_two, Hsplit, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpart : (H₁ ∩ errSupport e).card =
        ((H₁ \ H₂) ∩ errSupport e).card + (H₂ ∩ errSupport e).card := by
      have hunion : ((H₁ \ H₂) ∩ errSupport e) ∪ (H₂ ∩ errSupport e) = H₁ ∩ errSupport e := by
        rw [← Finset.union_inter_distrib_right,
          Finset.sdiff_union_of_subset (Finset.subset_univ H₂)]
      have hdisj_e : Disjoint ((H₁ \ H₂) ∩ errSupport e) (H₂ ∩ errSupport e) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
      rw [← hunion, Finset.card_union_of_disjoint hdisj_e]
    rw [hpart, Nat.cast_add]
    rcases zmod2_cases (Nat.cast ((H₁ \ H₂) ∩ errSupport e).card : ZMod 2) with ha | ha <;>
      rcases zmod2_cases (Nat.cast (H₂ ∩ errSupport e).card : ZMod 2) with hb | hb <;>
      rcases zmod2_cases (s 0) with hc₀ | hc₀ <;>
      rcases zmod2_cases (s 1) with hc₁ | hc₁ <;>
      simp [ha, hb, hc₀, hc₁, h11]
  have h2_nested :
      (Finset.univ.filter (fun e : Fin 128 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₂ ∩ errSupport e).card : ZMod 2) = s 1)).card = 2 ^ 126 := by
    rw [hnested_eq]
    exact (card_constrainedSearchSpace_eq_two_pow hdisj hpos ![s 0 + s 1, s 1]).2
  exact ⟨hH₁, hdisj, hsdiff, hH₂, h1, h2, h2_nested⟩

/-- Search-space reduction for the polarization-adjusted convolutional code `PAC(64, 44)`
(Section 5, line 787): starting from `H₁ = Finset.univ` (`|H₁| = 64`) and nested supports
`H₅ ⊆ H₄ ⊆ H₁` with `|H₄| = 32` and `|H₅| = 16`, localization yields three pairwise disjoint
sets `H₁ \ H₄`, `H₄ \ H₅`, and `H₅` of sizes `32`, `16`, and `16`, reducing the search space
from `2 ^ 64` to `2 ^ 63`, `2 ^ 62`, and `2 ^ 61` under `1`, `2`, and `3` constraints. -/
theorem pac64_44_three_constraints_card (H₄ H₅ : Finset (Fin 64))
    (hH₅₄ : H₅ ⊆ H₄) (hH₄ : H₄.card = 32) (hH₅ : H₅.card = 16)
    (s : Fin 3 → ZMod 2) :
    let H₁ : Finset (Fin 64) := Finset.univ
    let Hsplit : Fin 3 → Finset (Fin 64) := ![H₁ \ H₄, H₄ \ H₅, H₅]
    H₁.card = 64 ∧
      Pairwise (Disjoint on Hsplit) ∧
      (H₁ \ H₄).card = 32 ∧ (H₄ \ H₅).card = 16 ∧ H₅.card = 16 ∧
      (constrainedSearchSpace (fun _ : Fin 1 ↦ H₁) (fun _ ↦ s 0)).card = 2 ^ 63 ∧
      (constrainedSearchSpace ![H₁ \ H₄, H₄] ![s 0 + s 1, s 1]).card = 2 ^ 62 ∧
      (constrainedSearchSpace Hsplit ![s 0 + s 1, s 1 + s 2, s 2]).card = 2 ^ 61 ∧
      (Finset.univ.filter (fun e : Fin 64 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₄ ∩ errSupport e).card : ZMod 2) = s 1 ∧
          (Nat.cast (H₅ ∩ errSupport e).card : ZMod 2) = s 2)).card = 2 ^ 61 := by
  intro H₁ Hsplit
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hH₁ : H₁.card = 64 := by simp [H₁]
  have hsdiff1 : (H₁ \ H₄).card = 32 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H₄), hH₁, hH₄]
  have hsdiff2 : (H₄ \ H₅).card = 16 := by
    rw [Finset.card_sdiff_of_subset hH₅₄, hH₄, hH₅]
  have hdisj2 : Pairwise (Disjoint on (![H₁ \ H₄, H₄] : Fin 2 → Finset (Fin 64))) := by
    intro r₁ r₂ hr
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · exact Finset.sdiff_disjoint
    · exact Finset.sdiff_disjoint.symm
    · exact absurd rfl hr
  have hpos2 : ∀ r : Fin 2, 0 < ((![H₁ \ H₄, H₄] : Fin 2 → Finset (Fin 64)) r).card := by
    intro r
    match r with
    | ⟨0, _⟩ => simp [hsdiff1]
    | ⟨1, _⟩ => simp [hH₄]
  have hdisj3 : Pairwise (Disjoint on Hsplit) := by
    intro r₁ r₂ hr
    have hd01 : Disjoint (H₁ \ H₄) (H₄ \ H₅) :=
      Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
    have hd02 : Disjoint (H₁ \ H₄) H₅ :=
      Disjoint.mono_right hH₅₄ Finset.sdiff_disjoint
    have hd12 : Disjoint (H₄ \ H₅) H₅ := Finset.sdiff_disjoint
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · exact hd01
    · exact hd02
    · exact hd01.symm
    · exact absurd rfl hr
    · exact hd12
    · exact hd02.symm
    · exact hd12.symm
    · exact absurd rfl hr
  have hpos3 : ∀ r : Fin 3, 0 < (Hsplit r).card := by
    intro r
    match r with
    | ⟨0, _⟩ => simp [Hsplit, hsdiff1]
    | ⟨1, _⟩ => simp [Hsplit, hsdiff2]
    | ⟨2, _⟩ => simp [Hsplit, hH₅]
  have h1 : (constrainedSearchSpace (fun _ : Fin 1 ↦ H₁) (fun _ ↦ s 0)).card = 2 ^ 63 := by
    have h := card_singleConstraint_searchSpace_eq_two_pow (by omega : 0 < H₁.card) (s 0)
    simpa [constrainedSearchSpace_def] using h
  have h2 : (constrainedSearchSpace ![H₁ \ H₄, H₄] ![s 0 + s 1, s 1]).card = 2 ^ 62 :=
    (card_constrainedSearchSpace_eq_two_pow hdisj2 hpos2 ![s 0 + s 1, s 1]).2
  have h3 : (constrainedSearchSpace Hsplit ![s 0 + s 1, s 1 + s 2, s 2]).card = 2 ^ 61 :=
    (card_constrainedSearchSpace_eq_two_pow hdisj3 hpos3 ![s 0 + s 1, s 1 + s 2, s 2]).2
  have hnested_eq :
      (Finset.univ.filter (fun e : Fin 64 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₄ ∩ errSupport e).card : ZMod 2) = s 1 ∧
          (Nat.cast (H₅ ∩ errSupport e).card : ZMod 2) = s 2)) =
      constrainedSearchSpace Hsplit ![s 0 + s 1, s 1 + s 2, s 2] := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_constrainedSearchSpace,
      Fin.forall_fin_succ, Fin.isValue, Hsplit, Matrix.cons_val_zero,
      IsEmpty.forall_iff, and_true]
    have hpart1 : (H₁ ∩ errSupport e).card =
        ((H₁ \ H₄) ∩ errSupport e).card + (H₄ ∩ errSupport e).card := by
      have hunion : ((H₁ \ H₄) ∩ errSupport e) ∪ (H₄ ∩ errSupport e) = H₁ ∩ errSupport e := by
        rw [← Finset.union_inter_distrib_right,
          Finset.sdiff_union_of_subset (Finset.subset_univ H₄)]
      have hdisj_e : Disjoint ((H₁ \ H₄) ∩ errSupport e) (H₄ ∩ errSupport e) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
      rw [← hunion, Finset.card_union_of_disjoint hdisj_e]
    have hpart2 : (H₄ ∩ errSupport e).card =
        ((H₄ \ H₅) ∩ errSupport e).card + (H₅ ∩ errSupport e).card := by
      have hunion : ((H₄ \ H₅) ∩ errSupport e) ∪ (H₅ ∩ errSupport e) = H₄ ∩ errSupport e := by
        rw [← Finset.union_inter_distrib_right, Finset.sdiff_union_of_subset hH₅₄]
      have hdisj_e : Disjoint ((H₄ \ H₅) ∩ errSupport e) (H₅ ∩ errSupport e) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
      rw [← hunion, Finset.card_union_of_disjoint hdisj_e]
    rw [hpart1, hpart2, Nat.cast_add, Nat.cast_add]
    rcases zmod2_cases (Nat.cast ((H₁ \ H₄) ∩ errSupport e).card : ZMod 2) with ha | ha <;>
      rcases zmod2_cases (Nat.cast ((H₄ \ H₅) ∩ errSupport e).card : ZMod 2) with hb | hb <;>
      rcases zmod2_cases (Nat.cast (H₅ ∩ errSupport e).card : ZMod 2) with hc | hc <;>
      rcases zmod2_cases (s 0) with hc₀ | hc₀ <;>
      rcases zmod2_cases (s 1) with hc₁ | hc₁ <;>
      rcases zmod2_cases (s 2) with hc₂ | hc₂ <;>
      simp [ha, hb, hc, hc₀, hc₁, hc₂, h11]
  have h3_nested :
      (Finset.univ.filter (fun e : Fin 64 → ZMod 2 ↦
        (Nat.cast (H₁ ∩ errSupport e).card : ZMod 2) = s 0 ∧
          (Nat.cast (H₄ ∩ errSupport e).card : ZMod 2) = s 1 ∧
          (Nat.cast (H₅ ∩ errSupport e).card : ZMod 2) = s 2)).card = 2 ^ 61 := by
    rw [hnested_eq]
    exact h3
  exact ⟨hH₁, hdisj3, hsdiff1, hsdiff2, hH₅, h1, h2, h3, h3_nested⟩

end ConcreteCodes

end Papers.arxiv_2205_11773
