module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.TensorConditionalLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Variance Formula for Exchangeable Random Tensors

This file formalizes the variance identity for contractions of symmetric, vanishing-diagonal
tensors against centered random tensors whose pairwise correlations depend only on index-image
intersection cardinalities: the strictly increasing chain family `\mathcal{X}_{s,r}`, the
combinatorial parameters `\gamma_{s,r} = (-1)^{r-s} \binom{r}{s}`, the subset-intersection
inversion formula relating `\kappa_s` and `\lambda_s`, the seminorm identity, and the
exact variance expansion.

## Main declarations

- `Papers.«arxiv-2205.00708».chainSet`: finite set `\mathcal{X}_{s,r}` of strictly
  increasing `ℕ`-valued lists starting at `s` and ending at `r`.
- `Papers.«arxiv-2205.00708».mem_chainSet_iff`,
  `Papers.«arxiv-2205.00708».card_chainSet`,
  `Papers.«arxiv-2205.00708».chainSet_eq_biUnion`,
  `Papers.«arxiv-2205.00708».pairwiseDisjoint_chainSet_image`.
- `Papers.«arxiv-2205.00708».chainProd`: adjacent-pair product along a list.
- `Papers.«arxiv-2205.00708».gammaCoeff`,
  `Papers.«arxiv-2205.00708».gammaCoeff_self`,
  `Papers.«arxiv-2205.00708».gammaCoeff_rec`,
  `Papers.«arxiv-2205.00708».gammaCoeff_eq`.
- `Papers.«arxiv-2205.00708».kappaCoeff`,
  `Papers.«arxiv-2205.00708».lambdaCoeff`,
  `Papers.«arxiv-2205.00708».kappaCoeff_self`,
  `Papers.«arxiv-2205.00708».kappaCoeff_rec`,
  `Papers.«arxiv-2205.00708».kappaCoeff_eq_sum_gammaCoeff`.
- `Papers.«arxiv-2205.00708».tensorFinsetVal`,
  `Papers.«arxiv-2205.00708».seminormSq_eq_mul_lambdaCoeff`,
  `Papers.«arxiv-2205.00708».bilinear_sum_eq_sum_sigma_seminorm`,
  `Papers.«arxiv-2205.00708».variance_tensorInner_eq_of_corr`.
- `Papers.«arxiv-2205.00708».exists_variance_tensorInner_witness`: nontrivial concrete
  witness on `d = 1, n = 2`.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{p1.2}`, `\label{e1.8}`, `\label{sec8}`, `\label{subsec8.1}`, `\label{e8.1}`,
  `\label{e8.2}`, `\label{e8.3}`, `\label{e8.4}`, `\label{e8.5}`, `\label{subsec8.2}`,
  `\label{e8.9}`, `\label{e8.10}`, `\label{e8.11}`, `\label{e8.12}`, `\label{e8.13}`,
  `\label{e8.14}`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Strictly Increasing Chains `\mathcal{X}_{s,r}` and Adjacent Products -/

section Chains

/-- The finite set of strictly increasing chains of natural numbers starting at `s` and ending
at `r`, represented as lists of natural numbers. -/
def chainSet (s r : ℕ) : Finset (List ℕ) :=
  if s = r then {[s]}
  else if s < r then (Finset.Ioo s r).powerset.image (fun S ↦ s :: (S.sort (· ≤ ·) ++ [r]))
  else ∅

/-- Explicit unfolding of `Papers.«arxiv-2205.00708».chainSet`. -/
theorem chainSet_def (s r : ℕ) :
    chainSet s r =
      if s = r then {[s]}
      else if s < r then (Finset.Ioo s r).powerset.image (fun S ↦ s :: (S.sort (· ≤ ·) ++ [r]))
      else ∅ := rfl

@[simp, grind =] lemma chainSet_self (s : ℕ) : chainSet s s = {[s]} := by simp [chainSet]

@[simp, grind =] lemma chainSet_of_gt {s r : ℕ} (h : r < s) : chainSet s r = ∅ := by
  have hne : s ≠ r := by omega
  have hnl : ¬ s < r := by omega
  simp [chainSet, hne, hnl]

/-- Description of `chainSet s r` for `s < r` as the image of subsets of `Finset.Ioo s r`. -/
theorem chainSet_of_lt {s r : ℕ} (h : s < r) :
    chainSet s r = (Finset.Ioo s r).powerset.image (fun S ↦ s :: (S.sort (· ≤ ·) ++ [r])) := by
  simp [chainSet, Nat.ne_of_lt h, h]

private lemma head_lt_last_of_isChain {a b r : ℕ} {t' : List ℕ}
    (hc : (a :: b :: t').IsChain (· < ·)) (hl : (a :: b :: t').getLast? = some r) : a < r := by
  have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
  have hpair := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hc)).1
  have h1 : (a :: b :: t').getLast? = (b :: t').getLast? := by simp [List.getLast?_cons_cons]
  rw [h1, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  exact hl ▸ hpair _ (List.getLast_mem hne)

private lemma exists_interior_of_isChain_head_last {s r : ℕ} {u : List ℕ}
    (hsr : s < r) (hc : u.IsChain (· < ·)) (hh : u.head? = some s) (hl : u.getLast? = some r) :
    ∃ l : List ℕ, u = s :: (l ++ [r]) ∧ l.IsChain (· < ·) ∧ ∀ x ∈ l, s < x ∧ x < r := by
  cases u with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases t with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; omega
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hlast_eq : (b :: t').getLast hne = r := by
        have h1 : (a :: b :: t').getLast? = (b :: t').getLast? := by simp [List.getLast?_cons_cons]
        rwa [h1, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
      have hbt : b :: t' = (b :: t').dropLast ++ [r] := by
        have hdrop := List.dropLast_append_getLast hne
        rw [hlast_eq] at hdrop; exact hdrop.symm
      have hu : a :: b :: t' = a :: ((b :: t').dropLast ++ [r]) := congrArg (a :: ·) hbt
      rw [hu, List.isChain_iff_pairwise, List.pairwise_cons, List.pairwise_append] at hc
      exact ⟨(b :: t').dropLast, hu, List.isChain_iff_pairwise.mpr hc.2.1, fun x hx ↦
        ⟨hc.1 x (List.mem_append_left [r] hx), hc.2.2.2 x hx r (List.mem_singleton_self r)⟩⟩

/-- Membership characterization for `chainSet s r`: a list belongs to `chainSet s r` if and only
if it is strictly increasing (`List.IsChain (· < ·)`), starts at `s`, and ends at `r`. -/
@[simp, grind =]
theorem mem_chainSet_iff {s r : ℕ} {u : List ℕ} :
    u ∈ chainSet s r ↔ u.IsChain (· < ·) ∧ u.head? = some s ∧ u.getLast? = some r := by
  by_cases heq : s = r
  · subst heq; simp only [chainSet_self, Finset.mem_singleton]
    refine ⟨by rintro rfl; simp, fun ⟨hc, hh, hl⟩ ↦ ?_⟩
    cases u with
    | nil => simp at hh
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases t with
      | nil => rfl
      | cons b t' => exact absurd (head_lt_last_of_isChain hc hl) (lt_irrefl a)
  · by_cases hlt : s < r
    · rw [chainSet_of_lt hlt, Finset.mem_image]
      constructor
      · rintro ⟨S, hS, rfl⟩
        rw [Finset.mem_powerset] at hS
        have hmem : ∀ x ∈ S.sort (· ≤ ·), s < x ∧ x < r := fun x hx ↦
          Finset.mem_Ioo.mp (hS ((Finset.mem_sort (· ≤ ·)).mp hx))
        refine ⟨List.isChain_iff_pairwise.mpr ?_, rfl,
          by rw [← List.cons_append, List.getLast?_concat]⟩
        rw [List.pairwise_cons, List.pairwise_append]
        refine ⟨fun x hx ↦ ?_, (Finset.sortedLT_sort S).pairwise, List.pairwise_singleton _ _,
          fun a ha b hb ↦ (List.mem_singleton.mp hb) ▸ (hmem a ha).2⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact (hmem x hx).1
        · exact (List.mem_singleton.mp hx) ▸ hlt
      · rintro ⟨hc, hh, hl⟩
        obtain ⟨l, rfl, hl_chain, hl_mem⟩ := exists_interior_of_isChain_head_last hlt hc hh hl
        refine ⟨l.toFinset, Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_Ioo.mpr (hl_mem x (List.mem_toFinset.mp hx)), ?_⟩
        rw [(List.toFinset_sort (r := (· ≤ ·)) hl_chain.sortedLT.nodup).mpr
          ((List.isChain_iff_pairwise.mp hl_chain).imp le_of_lt)]
    · rw [chainSet_of_gt (by omega)]
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hc hh hl
      cases u with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; omega
        | cons b t' => have := head_lt_last_of_isChain hc hl; omega

/-- Cardinality of `chainSet s r` when `s < r`: there are `2 ^ (r - s - 1)` strictly increasing
chains from `s` to `r`. -/
theorem card_chainSet {s r : ℕ} (h : s < r) : (chainSet s r).card = 2 ^ (r - s - 1) := by
  rw [chainSet_of_lt h, Finset.card_image_of_injective]
  · rw [Finset.card_powerset, Nat.card_Ioo]
  · intro S₁ S₂ hEq
    simp only [List.cons.injEq, true_and, List.append_cancel_right_eq] at hEq
    simpa [Finset.sort_toFinset] using congrArg List.toFinset hEq

/-- Recursive disjoint-union decomposition of `chainSet s r` for `s < r`: prepending `s` to each
chain in `chainSet x r` as `x` ranges over `Finset.Ioc s r` partitions `chainSet s r`. -/
theorem chainSet_eq_biUnion {s r : ℕ} (h : s < r) :
    chainSet s r = (Finset.Ioc s r).biUnion (fun x ↦ (chainSet x r).image (s :: ·)) := by
  ext u; rw [mem_chainSet_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hc, hh, hl⟩
    cases u with
    | nil => simp at hh
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases t with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; omega
      | cons x t' =>
        rw [List.isChain_cons_cons] at hc
        have hlast : (x :: t').getLast? = some r := by simpa [List.getLast?_cons_cons] using hl
        have hxr : x ≤ r := by
          cases t' with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; omega
          | cons y t'' => exact le_of_lt (head_lt_last_of_isChain hc.2 hlast)
        exact ⟨x, Finset.mem_Ioc.mpr ⟨hc.1, hxr⟩,
          Finset.mem_image.mpr ⟨x :: t', mem_chainSet_iff.mpr ⟨hc.2, rfl, hlast⟩, rfl⟩⟩
  · rintro ⟨x, hx, hu⟩
    rw [Finset.mem_Ioc] at hx; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    rw [mem_chainSet_iff] at hv
    cases v with
    | nil => simp at hv
    | cons y t =>
      simp only [List.head?_cons, Option.some.injEq] at hv
      rcases hv with ⟨hvc, rfl, hvl⟩
      exact ⟨List.isChain_cons_cons.mpr ⟨hx.1, hvc⟩, rfl,
        by simpa [List.getLast?_cons_cons] using hvl⟩

/-- Pairwise disjointness of the blocks `(chainSet x r).image (s :: ·)` in the recursive
decomposition of `chainSet s r`. -/
theorem pairwiseDisjoint_chainSet_image (s r : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Ioc s r) : Set ℕ)
      (fun x ↦ (chainSet x r).image (s :: ·)) := by
  intro x _ y _ hxy
  change Disjoint ((chainSet x r).image (s :: ·)) ((chainSet y r).image (s :: ·))
  rw [Finset.disjoint_left]
  intro u hux huy
  rcases Finset.mem_image.mp hux with ⟨vx, hvx, rfl⟩
  rcases Finset.mem_image.mp huy with ⟨vy, hvy, hEq⟩
  rcases List.cons.inj hEq with ⟨_, rfl⟩
  rw [mem_chainSet_iff] at hvx hvy
  exact hxy (Option.some.inj (hvx.2.1.symm.trans hvy.2.1))

/-- Product of `f uᵢ uᵢ₊₁` over consecutive elements of a list `u : List ℕ`, equal to `1` on
lists of length at most `1`. -/
def chainProd (f : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: rest => f a b * chainProd f (b :: rest)

/-- Explicit recursive unfolding of `Papers.«arxiv-2205.00708».chainProd`. -/
theorem chainProd_def (f : ℕ → ℕ → ℝ) (u : List ℕ) :
    chainProd f u = match u with
      | [] => 1
      | [_] => 1
      | a :: b :: rest => f a b * chainProd f (b :: rest) := by
  cases u with | nil => rfl | cons _ t => cases t <;> rfl

@[simp, grind =] lemma chainProd_nil (f : ℕ → ℕ → ℝ) : chainProd f [] = 1 := rfl
@[simp, grind =] lemma chainProd_singleton (f : ℕ → ℕ → ℝ) (a : ℕ) : chainProd f [a] = 1 := rfl
@[simp, grind =] lemma chainProd_cons_cons (f : ℕ → ℕ → ℝ) (a b : ℕ) (rest : List ℕ) :
    chainProd f (a :: b :: rest) = f a b * chainProd f (b :: rest) := rfl

end Chains

/-! ## The Parameters `\gamma_{s,r}` -/

section GammaCoeff

/-- The alternating binomial chain sum `\gamma_{s,r}` defined over strictly increasing chains
`u ∈ chainSet s r`. -/
def gammaCoeff (s r : ℕ) : ℝ :=
  ∑ u ∈ chainSet s r, (-1 : ℝ) ^ (u.length + 1) * chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u

/-- Explicit unfolding of `Papers.«arxiv-2205.00708».gammaCoeff`. -/
theorem gammaCoeff_def (s r : ℕ) :
    gammaCoeff s r =
      ∑ u ∈ chainSet s r,
        (-1 : ℝ) ^ (u.length + 1) * chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u := rfl

/-- Base identity `\gamma_{s,s} = 1`. -/
@[simp, grind =] theorem gammaCoeff_self (s : ℕ) : gammaCoeff s s = 1 := by simp [gammaCoeff]

/-- Vanishing of `\gamma_{s,r}` when `r < s`. -/
@[simp, grind =] theorem gammaCoeff_of_gt {s r : ℕ} (h : r < s) : gammaCoeff s r = 0 := by
  simp [gammaCoeff, h]

/-- Recursive relation for `\gamma_{s,r}` when `s < r`:
`\gamma_{s,r} = - ∑_{x ∈ (s, r]} \binom{x}{s} \gamma_{x,r}`. -/
theorem gammaCoeff_rec {s r : ℕ} (h : s < r) :
    gammaCoeff s r = - ∑ x ∈ Finset.Ioc s r, (Nat.choose x s : ℝ) * gammaCoeff x r := by
  rw [gammaCoeff_def, chainSet_eq_biUnion h,
    Finset.sum_biUnion (pairwiseDisjoint_chainSet_image s r), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ hEq ↦ (List.cons.inj hEq).2), gammaCoeff_def,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mem_chainSet_iff] at hv
  cases v with
  | nil => simp at hv
  | cons y t =>
    simp only [List.head?_cons, Option.some.injEq] at hv
    rcases hv with ⟨_, rfl, _⟩
    simp only [List.length_cons, chainProd_cons_cons, pow_succ]; ring

private lemma alternating_sum_choose_Ioc (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.Ioc 0 m, (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) = -((-1 : ℝ) ^ m) := by
  have hfull : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) = 0 := by
    have hz : ((∑ j ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) : ℤ) : ℝ) = 0 := by
      exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hm)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] using hz
  have hflip : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) = 0 := by
    rw [← Finset.sum_flip]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hfull
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.sub_sub_self hjm, Nat.choose_symm hjm]
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ioc 0 m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hflip
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hflip
  linarith

/-- Closed-form evaluation `\gamma_{s,r} = (-1)^{r-s} \binom{r}{s}` for `s ≤ r`. -/
theorem gammaCoeff_eq {s r : ℕ} (h : s ≤ r) :
    gammaCoeff s r = (-1 : ℝ) ^ (r - s) * (Nat.choose r s : ℝ) := by
  suffices ∀ d s, d = r - s → s ≤ r →
      gammaCoeff s r = (-1 : ℝ) ^ (r - s) * (Nat.choose r s : ℝ) from this (r - s) s rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s hd hsr
    by_cases hEq : s = r
    · subst hEq; simp
    · rw [gammaCoeff_rec (lt_of_le_of_ne hsr hEq)]
      have hterm :
          ∑ x ∈ Finset.Ioc s r, (Nat.choose x s : ℝ) * gammaCoeff x r =
            (Nat.choose r s : ℝ) *
              ∑ x ∈ Finset.Ioc s r, (-1 : ℝ) ^ (r - x) * (Nat.choose (r - s) (x - s) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_Ioc] at hx
        rw [ih (r - x) (by omega) x rfl hx.2]
        have hcm : (Nat.choose x s : ℝ) * (Nat.choose r x : ℝ) =
            (Nat.choose r s : ℝ) * (Nat.choose (r - s) (x - s) : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.choose_mul (le_of_lt hx.1))
        calc (Nat.choose x s : ℝ) * ((-1 : ℝ) ^ (r - x) * (Nat.choose r x : ℝ))
            = (-1 : ℝ) ^ (r - x) * ((Nat.choose x s : ℝ) * (Nat.choose r x : ℝ)) := by ring
          _ = (Nat.choose r s : ℝ) * ((-1 : ℝ) ^ (r - x) * (Nat.choose (r - s) (x - s) : ℝ)) := by
              rw [hcm]; ring
      rw [hterm]
      have hreindex :
          ∑ x ∈ Finset.Ioc s r, (-1 : ℝ) ^ (r - x) * (Nat.choose (r - s) (x - s) : ℝ) =
            ∑ j ∈ Finset.Ioc 0 (r - s), (-1 : ℝ) ^ (r - s - j) * (Nat.choose (r - s) j : ℝ) := by
        refine Finset.sum_nbij (fun x ↦ x - s) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq' ↦ ?_)
          (fun j hj ↦ ?_) (fun x hx ↦ ?_)
        · rw [Finset.mem_Ioc] at hx ⊢; omega
        · rw [Finset.mem_coe, Finset.mem_Ioc] at hx₁ hx₂; dsimp only at hEq'; omega
        · rw [Finset.mem_coe, Finset.mem_Ioc] at hj
          exact ⟨s + j, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
            Nat.add_sub_cancel_left s j⟩
        · rw [Finset.mem_Ioc] at hx; rw [show r - x = r - s - (x - s) by omega]
      rw [hreindex, alternating_sum_choose_Ioc (r - s) (by omega)]; ring

end GammaCoeff

/-! ## Subset-Intersection Coefficients `\kappa_s`, `\lambda_s` and Inversion -/

section SubsetCoefficients

variable {n : ℕ}

/-- The subset-intersection quadratic form `\kappa_s` for `a : Finset (Fin n) → ℝ`, summing
`a F * a G` over pairs `F, G` of `d`-element subsets of `Fin n` with `(F ∩ G).card = s`. -/
def kappaCoeff (a : Finset (Fin n) → ℝ) (d s : ℕ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      if (F ∩ G).card = s then a F * a G else 0

/-- Explicit unfolding of `Papers.«arxiv-2205.00708».kappaCoeff`. -/
theorem kappaCoeff_def (a : Finset (Fin n) → ℝ) (d s : ℕ) :
    kappaCoeff a d s =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          if (F ∩ G).card = s then a F * a G else 0 := rfl

/-- The subset-marginal sum of squares `\lambda_s` for `a : Finset (Fin n) → ℝ`, summing over
all `s`-element subsets `H` of `Fin n` the square of `∑ K ∈ (Hᶜ).powersetCard (d - s), a (H ∪ K)`.
-/
def lambdaCoeff (a : Finset (Fin n) → ℝ) (d s : ℕ) : ℝ :=
  ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
    (∑ K ∈ Hᶜ.powersetCard (d - s), a (H ∪ K)) ^ 2

/-- Explicit unfolding of `Papers.«arxiv-2205.00708».lambdaCoeff`. -/
theorem lambdaCoeff_def (a : Finset (Fin n) → ℝ) (d s : ℕ) :
    lambdaCoeff a d s =
      ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (∑ K ∈ Hᶜ.powersetCard (d - s), a (H ∪ K)) ^ 2 := rfl

/-- Base identity `\kappa_d = \lambda_d`. -/
theorem kappaCoeff_self (a : Finset (Fin n) → ℝ) (d : ℕ) :
    kappaCoeff a d d = lambdaCoeff a d d := by
  rw [kappaCoeff_def, lambdaCoeff_def]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.mem_powersetCard] at hF
  have hL : (∑ K ∈ Fᶜ.powersetCard (d - d), a (F ∪ K)) ^ 2 = a F * a F := by simp [sq]
  rw [hL]
  have hcond : ∀ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      (F ∩ G).card = d ↔ G = F := fun G hG ↦ by
    rw [Finset.mem_powersetCard] at hG
    refine ⟨fun hcard ↦ ?_, fun hEq ↦ by subst hEq; simp [hF.2]⟩
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
  have hsum :
      (∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if (F ∩ G).card = d then a F * a G else 0) =
      ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if G = F then a F * a G else 0 :=
    Finset.sum_congr rfl fun G hG ↦ by simp [hcond G hG]
  rw [hsum, Finset.sum_ite_eq']; simp [Finset.mem_powersetCard, hF.2]

private lemma disjoint_of_subset_compl {H K : Finset (Fin n)} (hK : K ⊆ Hᶜ) : Disjoint H K :=
  Finset.disjoint_left.mpr fun _ hxH hxK ↦ (Finset.mem_compl.mp (hK hxK)) hxH

private lemma sum_compl_powersetCard_eq_sum_superset {H : Finset (Fin n)} {d s : ℕ}
    (hH : H.card = s) (hsd : s ≤ d) (f : Finset (Fin n) → ℝ) :
    ∑ K ∈ Hᶜ.powersetCard (d - s), f (H ∪ K) =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, if H ⊆ F then f F else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun K ↦ H ∪ K) (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ hEq ↦ ?_)
    (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_powersetCard] at hK
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint (disjoint_of_subset_compl hK.1), hH, hK.2]; omega
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hK₁ hK₂; dsimp only at hEq
    calc K₁ = (H ∪ K₁) \ H := (Finset.union_sdiff_cancel_left (disjoint_of_subset_compl hK₁.1)).symm
      _ = (H ∪ K₂) \ H := by rw [hEq]
      _ = K₂ := Finset.union_sdiff_cancel_left (disjoint_of_subset_compl hK₂.1)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hF
    refine ⟨F \ H, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩),
      Finset.union_sdiff_of_subset hF.2⟩
    · intro x hx; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · rw [Finset.card_sdiff_of_subset hF.2, hF.1.2, hH]

private lemma sum_H_sum_K_L_eq_choose_mul_kappa (a : Finset (Fin n) → ℝ) {d s r : ℕ}
    (hsr : s ≤ r) (hrd : r ≤ d) :
    ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∑ K ∈ Hᶜ.powersetCard (d - s),
        ∑ L ∈ Hᶜ.powersetCard (d - s),
          (if (K ∩ L).card = r - s then a (H ∪ K) * a (H ∪ L) else 0) =
      (Nat.choose r s : ℝ) * kappaCoeff a d r := by
  rw [kappaCoeff_def, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  let P := (Finset.univ : Finset (Fin n)).powersetCard d
  have hinner : ∀ H ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ L ∈ Hᶜ.powersetCard (d - s),
        (if (K ∩ L).card = r - s then a (H ∪ K) * a (H ∪ L) else 0) =
      ∑ F ∈ P, ∑ G ∈ P, if H ⊆ F ∩ G ∧ (F ∩ G).card = r then a F * a G else 0 := by
    intro H hH; rw [Finset.mem_powersetCard] at hH
    have hstep1 :
        ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ L ∈ Hᶜ.powersetCard (d - s),
          (if (K ∩ L).card = r - s then a (H ∪ K) * a (H ∪ L) else 0) =
        ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ L ∈ Hᶜ.powersetCard (d - s),
          (if ((H ∪ K) ∩ (H ∪ L)).card = r then a (H ∪ K) * a (H ∪ L) else 0) := by
      refine Finset.sum_congr rfl fun K hK ↦ Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.mem_powersetCard] at hK
      have hdisj : Disjoint H (K ∩ L) :=
        (disjoint_of_subset_compl hK.1).mono_right Finset.inter_subset_left
      rw [← Finset.union_inter_distrib_left, Finset.card_union_of_disjoint hdisj, hH.2]
      simp [show s + (K ∩ L).card = r ↔ (K ∩ L).card = r - s by omega]
    rw [hstep1]
    have hstep2 :
        ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ L ∈ Hᶜ.powersetCard (d - s),
          (if ((H ∪ K) ∩ (H ∪ L)).card = r then a (H ∪ K) * a (H ∪ L) else 0) =
        ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ G ∈ P,
          if H ⊆ G then (if ((H ∪ K) ∩ G).card = r then a (H ∪ K) * a G else 0) else 0 :=
      Finset.sum_congr rfl fun K _ ↦
        sum_compl_powersetCard_eq_sum_superset hH.2 (hsr.trans hrd)
          (fun G ↦ if ((H ∪ K) ∩ G).card = r then a (H ∪ K) * a G else 0)
    rw [hstep2, sum_compl_powersetCard_eq_sum_superset hH.2 (hsr.trans hrd)
      (fun F ↦ ∑ G ∈ P, if H ⊆ G then (if (F ∩ G).card = r then a F * a G else 0) else 0)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    by_cases hHF : H ⊆ F
    · simp only [hHF, ↓reduceIte]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hHG : H ⊆ G <;> simp [Finset.subset_inter_iff, hHF, hHG]
    · simp only [hHF, ↓reduceIte]
      symm; exact Finset.sum_eq_zero fun G _ ↦ by simp [Finset.subset_inter_iff, hHF]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hcard : (F ∩ G).card = r
  · simp only [hcard, and_true, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun H ↦ H ⊆ F ∩ G) =
        (F ∩ G).powersetCard s := by
      ext H; simp [Finset.mem_filter, Finset.mem_powersetCard, and_comm]
    rw [hfilt, Finset.card_powersetCard, hcard]
  · simp only [hcard, and_false, ↓reduceIte, mul_zero]; exact Finset.sum_const_zero

/-- Recursive relation between `\kappa_s` and `\lambda_s` for `s ≤ d`:
`\kappa_s = \lambda_s - ∑_{r ∈ (s, d]} \binom{r}{s} \kappa_r`. -/
theorem kappaCoeff_rec (a : Finset (Fin n) → ℝ) {d s : ℕ} (hsd : s ≤ d) :
    kappaCoeff a d s =
      lambdaCoeff a d s - ∑ r ∈ Finset.Ioc s d, (Nat.choose r s : ℝ) * kappaCoeff a d r := by
  have hlam : lambdaCoeff a d s =
      ∑ r ∈ Finset.Icc s d, (Nat.choose r s : ℝ) * kappaCoeff a d r := by
    have hpart :
        lambdaCoeff a d s =
          ∑ r ∈ Finset.Icc s d, ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ K ∈ Hᶜ.powersetCard (d - s), ∑ L ∈ Hᶜ.powersetCard (d - s),
              if (K ∩ L).card = r - s then a (H ∪ K) * a (H ∪ L) else 0 := by
      rw [lambdaCoeff_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.mem_powersetCard] at hK
      have hcard_le : (K ∩ L).card ≤ d - s :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hK.2)
      have hunique :
          ∑ r ∈ Finset.Icc s d, (if (K ∩ L).card = r - s then a (H ∪ K) * a (H ∪ L) else 0) =
            ∑ r ∈ Finset.Icc s d, (if r = s + (K ∩ L).card then a (H ∪ K) * a (H ∪ L) else 0) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_Icc] at hr
          simp [show (K ∩ L).card = r - s ↔ r = s + (K ∩ L).card by omega]
      rw [hunique, Finset.sum_ite_eq']
      have hmem : s + (K ∩ L).card ∈ Finset.Icc s d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hmem]
    rw [hpart]
    exact Finset.sum_congr rfl fun r hr ↦
      sum_H_sum_K_L_eq_choose_mul_kappa a (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  have hsplit : Finset.Icc s d = insert s (Finset.Ioc s d) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hlam
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at hlam
  linarith

/-- Inversion formula relating `\kappa_s` and `\lambda_r` for `s ≤ d`:
`\kappa_s = ∑_{r ∈ [s, d]} \gamma_{s,r} \lambda_r`. -/
theorem kappaCoeff_eq_sum_gammaCoeff (a : Finset (Fin n) → ℝ) {d s : ℕ} (hsd : s ≤ d) :
    kappaCoeff a d s = ∑ r ∈ Finset.Icc s d, gammaCoeff s r * lambdaCoeff a d r := by
  suffices ∀ k s, k = d - s → s ≤ d →
      kappaCoeff a d s = ∑ r ∈ Finset.Icc s d, gammaCoeff s r * lambdaCoeff a d r from
    this (d - s) s rfl hsd
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hk hsd
    by_cases hEq : s = d
    · subst hEq; simp [kappaCoeff_self]
    · rw [kappaCoeff_rec a hsd]
      have hsum :
          ∑ x ∈ Finset.Ioc s d, (Nat.choose x s : ℝ) * kappaCoeff a d x =
            ∑ r ∈ Finset.Ioc s d,
              (∑ x ∈ Finset.Ioc s r, (Nat.choose x s : ℝ) * gammaCoeff x r) *
                lambdaCoeff a d r := by
        have hstep :
            ∑ x ∈ Finset.Ioc s d, (Nat.choose x s : ℝ) * kappaCoeff a d x =
              ∑ x ∈ Finset.Ioc s d, ∑ r ∈ Finset.Ioc s d,
                if x ≤ r then (Nat.choose x s : ℝ) * gammaCoeff x r * lambdaCoeff a d r else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_Ioc] at hx
          rw [ih (d - x) (by omega) x rfl hx.2, Finset.mul_sum, ← Finset.sum_filter]
          have hfilt : (Finset.Ioc s d).filter (fun r ↦ x ≤ r) = Finset.Icc x d := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
          rw [hfilt]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ioc] at hr; rw [← Finset.sum_filter, Finset.sum_mul]
        have hfilt : (Finset.Ioc s d).filter (fun x ↦ x ≤ r) = Finset.Ioc s r := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
        rw [hfilt]
      rw [hsum]
      have hsplit : Finset.Icc s d = insert s (Finset.Ioc s d) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert (by simp), gammaCoeff_self, one_mul, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [gammaCoeff_rec (Finset.mem_Ioc.mp hr).1]; ring

end SubsetCoefficients

/-! ## Symmetric Vanishing-Diagonal Tensor Seminorms and Variance Formula -/

section VarianceFormula

variable {n d : ℕ}

/-- The subset-indexed function `a_F = θ_{(i_1, ..., i_d)}` extracted from a `d`-ary tensor `θ`
on `Fin n` by evaluating at the strictly increasing enumeration of `F` when `F.card = d`, and `0`
otherwise. -/
noncomputable def tensorFinsetVal (θ : (Fin d → Fin n) → ℝ) (F : Finset (Fin n)) : ℝ :=
  if h : F.card = d then θ (fun k ↦ F.orderEmbOfFin h k) else 0

/-- Explicit unfolding of `Papers.«arxiv-2205.00708».tensorFinsetVal`. -/
theorem tensorFinsetVal_def (θ : (Fin d → Fin n) → ℝ) (F : Finset (Fin n)) :
    tensorFinsetVal θ F =
      if h : F.card = d then θ (fun k ↦ F.orderEmbOfFin h k) else 0 := rfl

private noncomputable def equivOfInjImage {k : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f)
    {F : Finset (Fin n)} (himg : Finset.univ.image f = F) : Fin k ≃ F :=
  Equiv.ofBijective
    (fun j ↦ ⟨f j, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
    ⟨fun _ _ hab ↦ hf (Subtype.ext_iff.mp hab), fun ⟨y, hy⟩ ↦ by
      rw [← himg] at hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩

private lemma image_orderEmbOfFin (F : Finset (Fin n)) {k : ℕ} (hF : F.card = k) :
    Finset.univ.image (fun j : Fin k ↦ F.orderEmbOfFin hF j) = F := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem F hF j, fun hx ↦ ?_⟩
  let j := (F.orderIsoOfFin hF).symm ⟨x, hx⟩
  refine ⟨j, ?_⟩; change ((F.orderIsoOfFin hF) j : Fin n) = x; simp [j]

/-- For a symmetric tensor `θ` and an injective multi-index `i`, `tensorFinsetVal θ` evaluated on
the image of `i` recovers `θ i`. -/
theorem tensorFinsetVal_image {θ : (Fin d → Fin n) → ℝ} (hθs : IsSymmetricTensor θ)
    {i : Fin d → Fin n} (hi : Function.Injective i) :
    tensorFinsetVal θ (Finset.univ.image i) = θ i := by
  have hcard : (Finset.univ.image i).card = d := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  simp only [tensorFinsetVal, hcard, ↓reduceDIte]
  let e1 : Fin d ≃ (Finset.univ.image i) := ((Finset.univ.image i).orderIsoOfFin hcard).toEquiv
  let e2 : Fin d ≃ (Finset.univ.image i) := equivOfInjImage hi rfl
  have hcomp : i ∘ (e1.trans e2.symm) = fun k ↦ (Finset.univ.image i).orderEmbOfFin hcard k :=
    funext fun k ↦ congrArg Subtype.val (e2.apply_symm_apply (e1 k))
  rw [← hcomp]; exact hθs i (e1.trans e2.symm)

private lemma card_filter_image_eq (F : Finset (Fin n)) (hF : F.card = d) :
    (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ Finset.univ.image i = F)).card = d.factorial := by
  let e0 : Fin d → Fin n := fun k ↦ F.orderEmbOfFin hF k
  have he0_inj : Function.Injective e0 := (F.orderEmbOfFin hF).injective
  have he0_img : Finset.univ.image e0 = F := image_orderEmbOfFin F hF
  have hbij : (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ Finset.univ.image i = F)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ e0 ∘ τ) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ hEq ↦ ?_)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, he0_inj.comp τ.injective, ?_⟩
      ext x; rw [← he0_img]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨τ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨τ.symm k, by simpa using hk⟩⟩
    · ext k; exact congrArg Fin.val (he0_inj (congrFun hEq k))
    · rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi_inj, hi_img⟩
      let f1 := equivOfInjImage he0_inj he0_img
      let f2 := equivOfInjImage hi_inj hi_img
      exact ⟨f2.trans f1.symm, Finset.mem_univ _,
        funext fun k ↦ congrArg Subtype.val (f1.apply_symm_apply (f2 k))⟩
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_filter_extends_image_eq {s : ℕ} (hsd : s ≤ d)
    {p : Fin s → Fin n} (hp : Function.Injective p)
    {K : Finset (Fin n)} (hK : K ∈ (Finset.univ.image p)ᶜ.powersetCard (d - s)) :
    (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧
        (∀ k : Fin s, i (Fin.castLE hsd k) = p k) ∧
        Finset.univ.image i = Finset.univ.image p ∪ K)).card = (d - s).factorial := by
  rw [Finset.mem_powersetCard] at hK
  let H := Finset.univ.image p
  have hdisj : Disjoint H K := disjoint_of_subset_compl hK.1
  let eK : Fin (d - s) → Fin n := fun k ↦ K.orderEmbOfFin hK.2 k
  have heK_inj : Function.Injective eK := (K.orderEmbOfFin hK.2).injective
  have heK_mem : ∀ k : Fin (d - s), eK k ∈ K := fun k ↦ Finset.orderEmbOfFin_mem K hK.2 k
  have heK_img : Finset.univ.image eK = K := image_orderEmbOfFin K hK.2
  let mkIndex (τ : Equiv.Perm (Fin (d - s))) : Fin d → Fin n := fun j ↦
    if hj : j.1 < s then p ⟨j.1, hj⟩ else eK (τ ⟨j.1 - s, by omega⟩)
  have hmk_ext (τ : Equiv.Perm (Fin (d - s))) (k : Fin s) :
      mkIndex τ (Fin.castLE hsd k) = p k := by simp [mkIndex, k.2]
  have hmk_tail (τ : Equiv.Perm (Fin (d - s))) (m : Fin (d - s)) :
      mkIndex τ ⟨s + m.1, by omega⟩ = eK (τ m) := by
    have hnl : ¬ s + m.1 < s := by omega
    simp only [mkIndex, hnl, ↓reduceDIte]
    rw [show (⟨s + m.1 - s, by omega⟩ : Fin (d - s)) = m from
      Fin.ext (Nat.add_sub_cancel_left s m.1)]
  have hmk_inj (τ : Equiv.Perm (Fin (d - s))) : Function.Injective (mkIndex τ) := by
    intro a b hab; simp only [mkIndex] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) (hp hab))
    · exact absurd (hab ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
        (Finset.disjoint_right.mp hdisj (heK_mem _))
    · exact absurd (hab.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
        (Finset.disjoint_right.mp hdisj (heK_mem _))
    · have hval : a.1 - s = b.1 - s := congrArg Fin.val (τ.injective (heK_inj hab))
      exact Fin.ext (by omega)
  have hmk_img (τ : Equiv.Perm (Fin (d - s))) : Finset.univ.image (mkIndex τ) = H ∪ K := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨j, rfl⟩
      simp only [mkIndex]; split_ifs
      · left; exact Finset.mem_image_of_mem p (Finset.mem_univ _)
      · right; exact heK_mem _
    · rintro (hxH | hxK)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxH; exact ⟨Fin.castLE hsd k, hmk_ext τ k⟩
      · rw [← heK_img] at hxK; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxK
        exact ⟨⟨s + (τ.symm k).1, by omega⟩, by rw [hmk_tail, τ.apply_symm_apply]⟩
  have hbij :
      (Finset.univ.filter (fun i : Fin d → Fin n ↦ Function.Injective i ∧
        (∀ k : Fin s, i (Fin.castLE hsd k) = p k) ∧ Finset.univ.image i = H ∪ K)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin (d - s)))).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ mkIndex τ) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ hEq ↦ ?_)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hmk_inj τ, hmk_ext τ, hmk_img τ⟩
    · ext m; have h1 := congrFun hEq ⟨s + m.1, by omega⟩
      rw [hmk_tail, hmk_tail] at h1; exact congrArg Fin.val (heK_inj h1)
    · rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi_inj, hi_ext, hi_img⟩
      let tail (m : Fin (d - s)) : Fin n := i ⟨s + m.1, by omega⟩
      have htail_inj : Function.Injective tail := fun a b hab ↦
        Fin.ext (by have hval : s + a.1 = s + b.1 := congrArg Fin.val (hi_inj hab); omega)
      have htail_img : Finset.univ.image tail = K := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨m, rfl⟩
          have hmemU : tail m ∈ H ∪ K :=
            hi_img ▸ Finset.mem_image_of_mem i (Finset.mem_univ (⟨s + m.1, by omega⟩ : Fin d))
          rcases Finset.mem_union.mp hmemU with hH | hK'
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hH
            have hfin : Fin.castLE hsd k = ⟨s + m.1, by omega⟩ := hi_inj ((hi_ext k).trans hk)
            have hval : k.1 = s + m.1 := congrArg Fin.val hfin
            omega
          · exact hK'
        · intro hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hi_img ▸ Finset.mem_union_right H hy)
          by_cases hj : j.1 < s
          · exact absurd ((hi_ext ⟨j.1, hj⟩) ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
              (Finset.disjoint_right.mp hdisj hy)
          · exact ⟨⟨j.1 - s, by omega⟩,
              congrArg i (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj)))⟩
      let f1 := equivOfInjImage heK_inj heK_img
      let f2 := equivOfInjImage htail_inj htail_img
      refine ⟨f2.trans f1.symm, Finset.mem_univ _, funext fun j ↦ ?_⟩
      simp only [mkIndex]
      split_ifs with hj
      · exact (hi_ext ⟨j.1, hj⟩).symm
      · have hsub := congrArg Subtype.val (f1.apply_symm_apply (f2 ⟨j.1 - s, by omega⟩))
        change (f1 ((f2.trans f1.symm) ⟨j.1 - s, by omega⟩) : Fin n) = i j
        refine hsub.trans ?_
        change i ⟨s + (j.1 - s), by omega⟩ = i j
        exact congrArg i (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj)))
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Identity relating the `s`-th tensor seminorm squared to `\lambda_s`:
for symmetric vanishing-diagonal `θ : (Fin d → Fin n) → ℝ` and `s ≤ d`,
`∑ p : Fin s → Fin n, (∑ i with i|_s = p, θ i)^2 = s! * ((d - s)!)^2 * \lambda_s`. -/
theorem seminormSq_eq_mul_lambdaCoeff {θ : (Fin d → Fin n) → ℝ}
    (hθs : IsSymmetricTensor θ) (hθd : IsVanishingDiagTensor θ) {s : ℕ} (hsd : s ≤ d) :
    (∑ p : Fin s → Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
        ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2) =
      (s.factorial : ℝ) * ((d - s).factorial : ℝ) ^ 2 *
        lambdaCoeff (tensorFinsetVal θ) d s := by
  have hinner (p : Fin s → Fin n) (hp : Function.Injective p) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i =
        ((d - s).factorial : ℝ) *
          ∑ K ∈ (Finset.univ.image p)ᶜ.powersetCard (d - s),
            tensorFinsetVal θ (Finset.univ.image p ∪ K) := by
    let H := Finset.univ.image p
    have hH_card : H.card = s := by
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
            ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
            Function.Injective i ∧ ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i := by
      symm
      refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
        exact hθd i fun hinj ↦ hni ⟨hinj, hi⟩
    rw [hzero]
    have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ ∀ k : Fin s, i (Fin.castLE hsd k) = p k),
        Finset.univ.image i \ H ∈ Hᶜ.powersetCard (d - s) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hHsub : H ⊆ Finset.univ.image i := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hi.2 k) ▸ Finset.mem_image_of_mem i (Finset.mem_univ _)
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
      rw [Finset.card_sdiff_of_subset hHsub, Finset.card_image_of_injective _ hi.1,
        Finset.card_univ, Fintype.card_fin, hH_card]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hfilt_eq :
        (Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ ∀ k : Fin s, i (Fin.castLE hsd k) = p k)).filter
            (fun i ↦ Finset.univ.image i \ H = K) =
        Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ (∀ k : Fin s, i (Fin.castLE hsd k) = p k) ∧
            Finset.univ.image i = H ∪ K) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hi_inj, hi_ext⟩, hi_sdiff⟩ ↦ ⟨hi_inj, hi_ext, ?_⟩,
        fun ⟨hi_inj, hi_ext, hi_img⟩ ↦ ⟨⟨hi_inj, hi_ext⟩, ?_⟩⟩
      · have hHsub : H ⊆ Finset.univ.image i := fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact (hi_ext k) ▸ Finset.mem_image_of_mem i (Finset.mem_univ _)
        rw [← hi_sdiff, Finset.union_sdiff_of_subset hHsub]
      · rw [hi_img, Finset.union_sdiff_cancel_left
          (disjoint_of_subset_compl (Finset.mem_powersetCard.mp hK).1)]
    rw [hfilt_eq]
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ (∀ k : Fin s, i (Fin.castLE hsd k) = p k) ∧
            Finset.univ.image i = H ∪ K),
        θ i = tensorFinsetVal θ (H ∪ K) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← hi.2.2, tensorFinsetVal_image hθs hi.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_extends_image_eq hsd hp hK]
  have hdrop :
      ∑ p : Fin s → Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin s → Fin n ↦ Function.Injective p),
        (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnp
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
        ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine hθd i fun hinj ↦ hnp fun a b hab ↦ ?_
        have h2 : Fin.castLE hsd a = Fin.castLE hsd b := hinj (by rw [hi a, hi b, hab])
        exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h2)
    rw [h0, zero_pow two_ne_zero]
  rw [hdrop]
  have hmaps_p : ∀ p ∈ Finset.univ.filter (fun p : Fin s → Fin n ↦ Function.Injective p),
      Finset.univ.image p ∈ (Finset.univ : Finset (Fin n)).powersetCard s := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_p, lambdaCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [Finset.mem_powersetCard] at hH
  have hfilt_p : (Finset.univ.filter (fun p : Fin s → Fin n ↦ Function.Injective p)).filter
      (fun p ↦ Finset.univ.image p = H) = Finset.univ.filter (fun p : Fin s → Fin n ↦
        Function.Injective p ∧ Finset.univ.image p = H) := by ext p; simp
  rw [hfilt_p]
  have hconst_p : ∀ p ∈ Finset.univ.filter (fun p : Fin s → Fin n ↦
        Function.Injective p ∧ Finset.univ.image p = H),
      (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
        ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2 =
        ((d - s).factorial : ℝ) ^ 2 *
          (∑ K ∈ Hᶜ.powersetCard (d - s), tensorFinsetVal θ (H ∪ K)) ^ 2 := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hinner p hp.1, hp.2, mul_pow]
  rw [Finset.sum_congr rfl hconst_p, Finset.sum_const, nsmul_eq_mul, card_filter_image_eq H hH.2]
  ring

private lemma finset_bilinear_eq_sum_kappa (a : Finset (Fin n) → ℝ)
    (δ : (s : ℕ) → s ≤ d → ℝ) :
    (∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        a F * a G * (if hcard : (F ∩ G).card ≤ d then δ (F ∩ G).card hcard else 0)) =
      ∑ t ∈ Finset.range (d + 1), if htd : t ≤ d then δ t htd * kappaCoeff a d t else 0 := by
  have hfg :
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          a F * a G * (if hcard : (F ∩ G).card ≤ d then δ (F ∩ G).card hcard else 0) =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∑ t ∈ Finset.range (d + 1),
          if htd : t ≤ d then (if (F ∩ G).card = t then δ t htd * (a F * a G) else 0) else 0 := by
    refine Finset.sum_congr rfl fun F hF ↦ Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.mem_powersetCard] at hF
    have hcard : (F ∩ G).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hF.2)
    rw [Finset.sum_eq_single (F ∩ G).card]
    · simp only [hcard, ↓reduceDIte, ↓reduceIte, mul_comm]
    · intro t _ hne; split_ifs <;> simp_all
    · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard)) hnm
  rw [hfg]
  calc ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∑ t ∈ Finset.range (d + 1),
          (if htd : t ≤ d then if (F ∩ G).card = t then δ t htd * (a F * a G) else 0 else 0)
      = ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∑ t ∈ Finset.range (d + 1),
          ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            (if htd : t ≤ d then if (F ∩ G).card = t then δ t htd * (a F * a G) else 0 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t ∈ Finset.range (d + 1), ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            (if htd : t ≤ d then if (F ∩ G).card = t then δ t htd * (a F * a G) else 0 else 0) :=
        Finset.sum_comm
    _ = ∑ t ∈ Finset.range (d + 1),
          if htd : t ≤ d then δ t htd * kappaCoeff a d t else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases htd : t ≤ d
        · simp only [htd, ↓reduceDIte, kappaCoeff_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        · simp [htd]

private lemma bilinear_sum_eq_fact_sq_sum_kappa {θ : (Fin d → Fin n) → ℝ}
    (hθs : IsSymmetricTensor θ) (hθd : IsVanishingDiagTensor θ)
    (δ : (s : ℕ) → s ≤ d → ℝ) :
    (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n,
      θ i * θ j *
        δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (Finset.card_image_le.trans (by simp)))) =
      ((d.factorial : ℝ) ^ 2) *
        ∑ t ∈ Finset.range (d + 1),
          if htd : t ≤ d then δ t htd * kappaCoeff (tensorFinsetVal θ) d t else 0 := by
  let a := tensorFinsetVal θ
  let I := Finset.univ.filter (fun i : Fin d → Fin n ↦ Function.Injective i)
  let term : (Fin d → Fin n) → (Fin d → Fin n) → ℝ := fun i j ↦
    θ i * θ j * δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
      ((Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp)))
  have hrestrict : (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n, term i j) =
      ∑ i ∈ I, ∑ j ∈ I,
        a (Finset.univ.image i) * a (Finset.univ.image j) *
          δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
            ((Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.card_image_le.trans (by simp))) := by
    have h1 : (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n, term i j) =
        ∑ i ∈ I, ∑ j : Fin d → Fin n, term i j := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni ↦ ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hni; simp [term, hθd i hni]
    rw [h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h2 : (∑ j : Fin d → Fin n, term i j) = ∑ j ∈ I, term i j := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnj ↦ ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hnj; simp [term, hθd j hnj]
    rw [h2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only [term]; congr 1
    rw [show a (Finset.univ.image i) = θ i from tensorFinsetVal_image hθs hi,
      show a (Finset.univ.image j) = θ j from tensorFinsetVal_image hθs hj]
  change (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n, term i j) = _
  rw [hrestrict, ← finset_bilinear_eq_sum_kappa a δ]
  have hmaps_I : ∀ i ∈ I,
      Finset.univ.image i ∈ (Finset.univ : Finset (Fin n)).powersetCard d := fun i hi ↦ by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_I]
  have houter :
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ i ∈ I.filter (fun i ↦ Finset.univ.image i = F), ∑ j ∈ I,
          a (Finset.univ.image i) * a (Finset.univ.image j) *
            δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
              ((Finset.card_le_card Finset.inter_subset_left).trans
                (Finset.card_image_le.trans (by simp))) =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, (d.factorial : ℝ) *
        ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d, (d.factorial : ℝ) *
          (a F * a G * (if hcard : (F ∩ G).card ≤ d then δ (F ∩ G).card hcard else 0)) := by
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [Finset.mem_powersetCard] at hF
    have hconst_i : ∀ i ∈ I.filter (fun i ↦ Finset.univ.image i = F),
        (∑ j ∈ I, a (Finset.univ.image i) * a (Finset.univ.image j) *
          δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
            ((Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.card_image_le.trans (by simp)))) =
          ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard d, (d.factorial : ℝ) *
            (a F * a G * (if hcard : (F ∩ G).card ≤ d then δ (F ∩ G).card hcard else 0)) := by
      intro i hi; rw [Finset.mem_filter] at hi
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_I]
      refine Finset.sum_congr rfl fun G hG ↦ ?_
      rw [Finset.mem_powersetCard] at hG
      have hcard : (F ∩ G).card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hF.2)
      have hconst_j : ∀ j ∈ I.filter (fun j ↦ Finset.univ.image j = G),
          a (Finset.univ.image i) * a (Finset.univ.image j) *
            δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
              ((Finset.card_le_card Finset.inter_subset_left).trans
                (Finset.card_image_le.trans (by simp))) =
            a F * a G * (if hcard' : (F ∩ G).card ≤ d then δ (F ∩ G).card hcard' else 0) :=
        fun j hj ↦ by rw [Finset.mem_filter] at hj; simp only [hi.2, hj.2, hcard, ↓reduceDIte]
      rw [Finset.sum_congr rfl hconst_j, Finset.sum_const, nsmul_eq_mul]
      have hfilt_j : I.filter (fun j ↦ Finset.univ.image j = G) =
          Finset.univ.filter (fun j : Fin d → Fin n ↦
            Function.Injective j ∧ Finset.univ.image j = G) := by ext j; simp [I]
      rw [hfilt_j, card_filter_image_eq G hG.2]
    rw [Finset.sum_congr rfl hconst_i, Finset.sum_const, nsmul_eq_mul]
    have hfilt_i : I.filter (fun i ↦ Finset.univ.image i = F) =
        Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ Finset.univ.image i = F) := by ext i; simp [I]
    rw [hfilt_i, card_filter_image_eq F hF.2]
  rw [houter, sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_; rw [mul_assoc, ← Finset.mul_sum]

/-- Purely algebraic bilinear-form identity for symmetric vanishing-diagonal tensors:
for any symmetric vanishing-diagonal tensor `θ : (Fin d → Fin n) → ℝ` and sequence
`δ : (s : ℕ) → s ≤ d → ℝ`, the correlation-weighted double sum over multi-indices expands
into the alternating-difference seminorm formula. -/
theorem bilinear_sum_eq_sum_sigma_seminorm {θ : (Fin d → Fin n) → ℝ}
    (hθs : IsSymmetricTensor θ) (hθd : IsVanishingDiagTensor θ)
    (δ : (s : ℕ) → s ≤ d → ℝ) :
    (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n,
      θ i * θ j *
        δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (Finset.card_image_le.trans (by simp)))) =
      ∑ s ∈ Finset.range (d + 1),
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            (∑ t ∈ Finset.range (s + 1),
              if hts : t ≤ s then
                (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
              else 0) *
            (∑ p : Fin s → Fin n,
              (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
                ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2)
        else 0 := by
  let a := tensorFinsetVal θ
  rw [bilinear_sum_eq_fact_sq_sum_kappa hθs hθd δ]
  have hstep2 :
      (∑ t ∈ Finset.range (d + 1), if htd : t ≤ d then δ t htd * kappaCoeff a d t else 0) =
      ∑ s ∈ Finset.range (d + 1),
        if hsd : s ≤ d then
          lambdaCoeff a d s *
            ∑ t ∈ Finset.range (s + 1),
              if hts : t ≤ s then
                (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
              else 0
        else 0 := by
    have hsub :
        (∑ t ∈ Finset.range (d + 1), if htd : t ≤ d then δ t htd * kappaCoeff a d t else 0) =
        ∑ t ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1),
          if htd : t ≤ d then
            if t ≤ s then δ t htd * (gammaCoeff t s * lambdaCoeff a d s) else 0
          else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htd : t ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      simp only [htd, ↓reduceDIte]
      rw [kappaCoeff_eq_sum_gammaCoeff a htd, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (fun s ↦ t ≤ s) = Finset.Icc t d := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]
    rw [hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    simp only [hsd, ↓reduceDIte, Finset.mul_sum]
    have hfilt : (Finset.range (d + 1)).filter (fun t ↦ t ≤ s) = Finset.range (s + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hleft :
        (∑ t ∈ Finset.range (d + 1),
          if htd : t ≤ d then
            if t ≤ s then δ t htd * (gammaCoeff t s * lambdaCoeff a d s) else 0
          else 0) =
        ∑ t ∈ (Finset.range (d + 1)).filter (fun t ↦ t ≤ s),
          if htd : t ≤ d then δ t htd * (gammaCoeff t s * lambdaCoeff a d s) else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases htd : t ≤ d <;> simp only [htd, ↓reduceDIte, ite_self]
    rw [hleft, hfilt]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hts : t ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    simp only [hts, hts.trans hsd, ↓reduceDIte]; rw [gammaCoeff_eq hts]; ring
  rw [hstep2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  simp only [hsd, ↓reduceDIte]
  rw [seminormSq_eq_mul_lambdaCoeff hθs hθd hsd]
  have hreal : (Nat.choose d s : ℝ) * (s.factorial : ℝ) * ((d - s).factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsd
  rw [← hreal]; ring

/-- **Variance formula for random tensor contractions**:
for a probability measure `P` on `Ω`, a square-integrable centered random tensor
`X : (Fin d → Fin n) → Ω → ℝ` whose off-diagonal pairwise correlations depend only on the
intersection cardinality of the index images via `δ`, and a symmetric vanishing-diagonal real
tensor `θ : (Fin d → Fin n) → ℝ`, the variance of `∑ i, θ i * X i ω` equals the
alternating-difference seminorm expansion. -/
theorem variance_tensorInner_eq_of_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hLp : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (δ : (s : ℕ) → s ≤ d → ℝ)
    (hcorr : ∀ i j : Fin d → Fin n, Function.Injective i → Function.Injective j →
      ∫ ω, X i ω * X j ω ∂P =
        δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (Finset.card_image_le.trans (by simp))))
    {θ : (Fin d → Fin n) → ℝ}
    (hθs : IsSymmetricTensor θ) (hθd : IsVanishingDiagTensor θ) :
    variance (fun ω ↦ ∑ i : Fin d → Fin n, θ i * X i ω) P =
      ∑ s ∈ Finset.range (d + 1),
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            (∑ t ∈ Finset.range (s + 1),
              if hts : t ≤ s then
                (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
              else 0) *
            (∑ p : Fin s → Fin n,
              (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
                ∀ k : Fin s, i (Fin.castLE hsd k) = p k), θ i) ^ 2)
        else 0 := by
  have hterm_lp : ∀ i : Fin d → Fin n, MemLp (fun ω ↦ θ i * X i ω) 2 P :=
    fun i ↦ (hLp i).const_mul (θ i)
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin d → Fin n, θ i * X i ω) 2 P := by
    have h1 := memLp_finsetSum' (Finset.univ : Finset (Fin d → Fin n)) (fun i _ ↦ hterm_lp i)
    convert h1 using 1; ext ω; simp
  rw [← covariance_self hsum_lp.aemeasurable, covariance_fun_sum_fun_sum hterm_lp hterm_lp]
  have hcov_eq :
      (∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n,
        cov[fun ω ↦ θ i * X i ω, fun ω ↦ θ j * X j ω; P]) =
      ∑ i : Fin d → Fin n, ∑ j : Fin d → Fin n,
        θ i * θ j *
          δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
            ((Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.card_image_le.trans (by simp))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eq_sub (hLp i) (hLp j), hmean i, hmean j, mul_zero, sub_zero]
    by_cases hi : Function.Injective i
    · by_cases hj : Function.Injective j
      · have hmul : P[X i * X j] = ∫ ω, X i ω * X j ω ∂P := rfl
        rw [hmul, hcorr i j hi hj]; ring
      · simp [hθd j hj]
    · simp [hθd i hi]
  rw [hcov_eq]
  exact bilinear_sum_eq_sum_sigma_seminorm hθs hθd δ

end VarianceFormula

/-! ## Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial witness (`d = 1, n = 2`, two-point uniform space `Bool`) satisfying all
hypotheses of `variance_tensorInner_eq_of_corr`, with positive variance `4`. -/
theorem exists_variance_tensorInner_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin 1 → Fin 2) → Ω → ℝ) (δ : (s : ℕ) → s ≤ 1 → ℝ) (θ : (Fin 1 → Fin 2) → ℝ),
      Nontrivial Ω ∧
      (∀ i, MemLp (X i) 2 P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i j : Fin 1 → Fin 2, Function.Injective i → Function.Injective j →
        ∫ ω, X i ω * X j ω ∂P =
          δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
            ((Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.card_image_le.trans (by simp)))) ∧
      IsSymmetricTensor θ ∧
      IsVanishingDiagTensor θ ∧
      variance (fun ω ↦ ∑ i : Fin 1 → Fin 2, θ i * X i ω) P = 4 := by
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    rw [← two_mul]; simp [ENNReal.mul_inv_cancel]⟩
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 1 → Fin 2) → Bool → ℝ := fun i b ↦ if i 0 = 0 then sign b else -sign b
  let δ : (s : ℕ) → s ≤ 1 → ℝ := fun s _ ↦ if s = 0 then -1 else 1
  let θ : (Fin 1 → Fin 2) → ℝ := fun i ↦ if i 0 = 0 then 1 else -1
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b ↦ by
        cases b <;> by_cases h0 : i 0 = 0 <;> simp [X, sign, h0])
  have hint (f : Bool → ℝ) : ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    have hi1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    have hi2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp
  have hmean : ∀ i, ∫ b, X i b ∂P = 0 := fun i ↦ by
    rw [hint]; by_cases h0 : i 0 = 0 <;> simp [X, sign, h0]
  have hcorr : ∀ i j : Fin 1 → Fin 2, Function.Injective i → Function.Injective j →
      ∫ b, X i b * X j b ∂P =
        δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (Finset.card_image_le.trans (by simp))) := by
    intro i j _ _; rw [hint]
    have himg (k : Fin 1 → Fin 2) : Finset.univ.image k = {k 0} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ by rw [Fin.eq_zero a] at ha; exact ha.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    have hcard_eq : (Finset.univ.image i ∩ Finset.univ.image j).card =
        (({i 0} : Finset (Fin 2)) ∩ {j 0}).card := by rw [himg i, himg j]
    simp only [δ, hcard_eq]
    by_cases h1 : i 0 = 0 <;> by_cases h2 : j 0 = 0
    · simp [X, sign, h1, h2]; norm_num
    · have hj1 : j 0 = 1 := by omega
      simp [X, sign, h1, hj1]; norm_num
    · have hi1 : i 0 = 1 := by omega
      simp [X, sign, h2, hi1]; norm_num
    · have hi1 : i 0 = 1 := by omega
      have hj1 : j 0 = 1 := by omega
      simp [X, sign, hi1, hj1]; norm_num
  have hθs : IsSymmetricTensor θ := fun i τ ↦ by
    simp [θ, Function.comp_apply, Fin.eq_zero (τ 0)]
  have hθd : IsVanishingDiagTensor θ := fun _ hi ↦
    absurd (fun a b _ ↦ Subsingleton.elim a b) hi
  have hvar : variance (fun b ↦ ∑ i : Fin 1 → Fin 2, θ i * X i b) P = 4 := by
    rw [variance_tensorInner_eq_of_corr hLp hmean δ hcorr hθs hθd]
    have hsum0 :
        (∑ p : Fin 0 → Fin 2,
          (∑ i ∈ Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦
            ∀ k : Fin 0, i (Fin.castLE (Nat.zero_le 1) k) = p k), θ i) ^ 2) = 0 := by
      have hp0 : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim p Fin.elim0
      rw [hp0, Finset.sum_singleton]
      have hfilt : Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦
            ∀ k : Fin 0, i (Fin.castLE (Nat.zero_le 1) k) = Fin.elim0 k) = Finset.univ := by
        ext i; simp
      rw [hfilt]
      have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : i 0 = 0
        · left; funext k; rw [Fin.eq_zero k]; exact h0
        · right; funext k; rw [Fin.eq_zero k]; omega
      rw [huniv, Finset.sum_pair (by intro h; have := congrFun h 0; simp at this)]; simp [θ]
    have hsum1 :
        (∑ p : Fin 1 → Fin 2,
          (∑ i ∈ Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦
            ∀ k : Fin 1, i (Fin.castLE (le_refl 1) k) = p k), θ i) ^ 2) = 2 := by
      have hterm (p : Fin 1 → Fin 2) :
          (∑ i ∈ Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦
            ∀ k : Fin 1, i (Fin.castLE (le_refl 1) k) = p k), θ i) ^ 2 = 1 := by
        have hfilt : Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦
              ∀ k : Fin 1, i (Fin.castLE (le_refl 1) k) = p k) = {p} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            funext_iff]; rfl
        rw [hfilt, Finset.sum_singleton]; by_cases h0 : p 0 = 0 <;> simp [θ, h0]
      simp_rw [hterm]; simp
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0le1 : (0 : ℕ) ≤ 1 := Nat.zero_le 1
    have h1le1 : (1 : ℕ) ≤ 1 := le_refl 1
    simp only [h0le1, h1le1, ↓reduceDIte, hsum0, hsum1, δ]; norm_num
  exact ⟨Bool, inferInstance, P, hP, X, δ, θ, inferInstance, hLp, hmean, hcorr, hθs, hθd, hvar⟩

end Witness

end Papers.arxiv_2205_00708
