module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sphere-Packing Upper Bound and Exact Burst-Ball Sizes

This module formalizes Section 4 of Lu–Zhang (`arXiv:2201.10259`) under standard Lean axioms:
disjoint exact burst-ball partitions of `(t, s)`-burst balls (Lemma 1), exact counting formulas
for `B'_{k, l}(x)` (Lemmas 2–4), the center-independent size `(n - t + 2) * 2 ^ (s - 1)` of
`B_{t, s}(x)` (Theorem 2), Example 2, and the sphere-packing code-size and redundancy bounds
(Theorem 3).

## Main declarations

* `burstBall_eq_biUnion_exactBurstBall_of_ge`, `pairwiseDisjoint_exactBurstBall_of_ge`,
  `burstBall_eq_biUnion_exactBurstBall_of_le`, `pairwiseDisjoint_exactBurstBall_of_le`:
  Lemma 1 (, `main.tex:272-274`).
* `card_exactBurstBall_one_right`: Lemma 2 (, `main.tex:313-318`), valid for all
  `1 ≤ k ≤ n` without requiring `(k - 1) ∣ n` via `InformationTheory.Coding.arrayRow`.
* `card_exactBurstBall_ge_two`: Lemma 3 (, `main.tex:340-343`).
* `card_exactBurstBall_zero_left`: Lemma 4 (, `main.tex:350-353`).
* `card_burstBall`: Theorem 2 (, `main.tex:371-373`), generalized to all
  `1 ≤ t ≤ n` and `1 ≤ s` without assuming `(t - s) ∣ n`.
* `example_two_exactBurstBalls`, `example_two_witness`: Example 2 (`main.tex:411-427`).
* `card_le_of_isBurstCorrecting_nat`, `card_le_of_isBurstCorrecting`,
  `redundancy_ge_of_isBurstCorrecting` (plus `_swap*`, `_max`, `_one_one`): Theorem 3
  (, `main.tex:431-450`).

## Formalization Notes

None for this module. Lemma 2 (`main.tex:322-335`) and Theorem 2 (`main.tex:379`) write the
array $A_m(\boldsymbol{x})$ assuming $m \mid n$; our proof uses general residue rows
`arrayRow x m r` of unequal lengths for all `n ≥ 1`. Lemma 1 (`main.tex:299`) invokes $y_1^1$ when
$i_1 \neq i_2$, assuming $\ell_1 \ge 1$; comparing at the first or last inserted symbol of the
longer insertion handles $\ell_1 = 0$ uniformly.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Partition of `(t, s)`-burst balls into exact `(k, l)`-burst balls -/

private lemma cast_word_injective {n m : ℕ} {α : Type*} (h : m = n) :
    Function.Injective (fun (z : Fin n → α) (j : Fin m) ↦ z (Fin.cast h j)) := by
  intro z₁ z₂ heq; ext r; exact congrFun heq (Fin.cast h.symm r)

private lemma disjoint_exactBurstBall_image {n N k₁ l₁ k₂ l₂ : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin n → α)
    (hk₂ : 0 < k₂) (hl₁₂ : l₁ < l₂) (h₁ : N = n - k₁ + l₁) (h₂ : N = n - k₂ + l₂) :
    Disjoint ((exactBurstBall x k₁ l₁).image (fun z j ↦ z (Fin.cast h₁ j)))
      ((exactBurstBall x k₂ l₂).image (fun z j ↦ z (Fin.cast h₂ j))) := by
  rw [Finset.disjoint_left]; rintro w hw₁ hw₂; rw [Finset.mem_image] at hw₁ hw₂
  rcases hw₁ with ⟨_, hz₁, rfl⟩; rcases hw₂ with ⟨_, hz₂, heq⟩
  rw [mem_exactBurstBall_iff] at hz₁ hz₂
  rcases hz₁ with ⟨i₁, hi₁, y₁, _, rfl⟩; rcases hz₂ with ⟨i₂, hi₂, y₂, hy₂, rfl⟩
  obtain ⟨hfirst, hlast⟩ := hy₂ hk₂ (by omega : 0 < l₂)
  rcases le_or_gt i₁ i₂ with hi₁₂ | hi₂₁
  · let j : Fin N := ⟨i₂ + l₂ - 1, by omega⟩; have hj := congrFun heq j
    rw [burstEdit_apply_mid x i₂ y₂ hi₂ (by dsimp [j]; omega) (by dsimp [j]; omega),
      burstEdit_apply_ge x i₁ y₁ hi₁ (by dsimp [j]; omega)] at hj
    exact hlast (by convert hj.symm using 2 <;> exact Fin.ext (by dsimp [j]; omega))
  · let j : Fin N := ⟨i₂, by omega⟩; have hj := congrFun heq j
    rw [burstEdit_apply_mid x i₂ y₂ hi₂ (by dsimp [j]; omega) (by dsimp [j]; omega),
      burstEdit_apply_lt x i₁ y₁ hi₁ (by dsimp [j]; omega)] at hj
    exact hfirst (by convert hj.symm using 2 <;> exact Fin.ext (by simp [j]))

private lemma burstEdit_pad_eq {n k l p q : ℕ} {α : Type*} (x : Fin n → α)
    (i : ℕ) (hp : p ≤ i) (hi : i + k + q ≤ n) (y : Fin l → α)
    (hlen : n - (k + p + q) + (l + p + q) = n - k + l) :
    let y' : Fin (l + p + q) → α := fun r ↦
      if h₁ : r.1 < p then x ⟨i - p + r.1, by omega⟩
      else if h₂ : r.1 < p + l then y ⟨r.1 - p, by omega⟩
      else x ⟨i + k + (r.1 - (p + l)), by omega⟩
    burstEdit (t := k + p + q) x (i - p) y' =
      fun j ↦ burstEdit (t := k) x i y (Fin.cast hlen j) := by
  intro y'; ext j; rcases lt_or_ge j.1 (i - p) with hj₁ | hj₁
  · rw [burstEdit_apply_lt x (i - p) y' (by omega) hj₁,
      burstEdit_apply_lt x i y (by omega) (by simp; omega)]; rfl
  · rcases lt_or_ge j.1 i with hj₂ | hj₂
    · rw [burstEdit_apply_mid x (i - p) y' (by omega) hj₁ (by omega),
        burstEdit_apply_lt x i y (by omega) (by simp; omega)]
      dsimp only [y']; simp only [show j.1 - (i - p) < p by omega, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp; omega))
    · rcases lt_or_ge j.1 (i + l) with hj₃ | hj₃
      · rw [burstEdit_apply_mid x (i - p) y' (by omega) hj₁ (by omega),
          burstEdit_apply_mid x i y (by omega) (by simp; omega) (by simp; omega)]
        dsimp only [y']; simp only [show ¬ (j.1 - (i - p) < p) by omega,
          show j.1 - (i - p) < p + l by omega, ↓reduceDIte]
        exact congrArg y (Fin.ext (by simp; omega))
      · rcases lt_or_ge j.1 (i + l + q) with hj₄ | hj₄
        · rw [burstEdit_apply_mid x (i - p) y' (by omega) hj₁ (by omega),
            burstEdit_apply_ge x i y (by omega) (by simp; omega)]
          dsimp only [y']; simp only [show ¬ (j.1 - (i - p) < p) by omega,
            show ¬ (j.1 - (i - p) < p + l) by omega, ↓reduceDIte]
          exact congrArg x (Fin.ext (by simp; omega))
        · rw [burstEdit_apply_ge x (i - p) y' (by omega) (by omega),
            burstEdit_apply_ge x i y (by omega) (by simp; omega)]
          exact congrArg x (Fin.ext (by simp; omega))

private lemma burstEdit_congr_eq {n t₁ t₂ s₁ s₂ : ℕ} {α : Type*} (x : Fin n → α)
    (i₁ i₂ : ℕ) (ht : t₁ = t₂) (hs : s₁ = s₂) (hi : i₁ = i₂)
    (y₁ : Fin s₁ → α) (y₂ : Fin s₂ → α) (hy : ∀ r : Fin s₁, y₁ r = y₂ (Fin.cast hs r))
    (j : Fin (n - t₁ + s₁)) :
    burstEdit (t := t₁) x i₁ y₁ j =
      burstEdit (t := t₂) x i₂ y₂ (Fin.cast (by subst ht hs; rfl) j) := by
  subst ht hs hi; have hy' : y₁ = y₂ := funext hy; subst hy'; rfl

private lemma mem_exactBurstBall_cast {n k₁ k₂ l₁ l₂ : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {x : Fin n → α} (hk : k₁ = k₂) (hl : l₁ = l₂)
    {z : Fin (n - k₁ + l₁) → α} (hz : z ∈ exactBurstBall x k₁ l₁) :
    (z ∘ Fin.cast (by subst hk hl; rfl)) ∈ exactBurstBall x k₂ l₂ := by
  subst hk hl; exact hz

private lemma exactBurstBall_image_subset_burstBall {n t s k l : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin n → α) (hk : k ≤ t) (hl : l ≤ s)
    (htk : t - k = s - l) (htn : t ≤ n) {z : Fin (n - k + l) → α}
    (hz : z ∈ exactBurstBall x k l) :
    (fun j : Fin (n - t + s) ↦ z (Fin.cast (by omega : n - t + s = n - k + l) j)) ∈
      burstBall x t s := by
  rw [mem_exactBurstBall_iff] at hz; rcases hz with ⟨i, hi, y, _, rfl⟩
  rw [mem_burstBall_iff]; let p : ℕ := min i (t - k); let q : ℕ := (t - k) - p
  let y₀ : Fin (l + p + q) → α := fun r ↦
    if h₁ : r.1 < p then x ⟨i - p + r.1, by omega⟩
    else if h₂ : r.1 < p + l then y ⟨r.1 - p, by omega⟩ else x ⟨i + k + (r.1 - (p + l)), by omega⟩
  refine ⟨i - p, by omega, y₀ ∘ Fin.cast (by omega : s = l + p + q), funext fun j ↦ ?_⟩
  let j' := Fin.cast (by omega : n - t + s = n - (k + p + q) + (l + p + q)) j
  have h1 := congrFun (burstEdit_pad_eq x i (by omega) (by omega) y (by omega)) j'
  have h2 := burstEdit_congr_eq x (i - p) (i - p) (by omega : k + p + q = t)
    (by omega : l + p + q = s) rfl y₀ (y₀ ∘ Fin.cast (by omega : s = l + p + q)) (fun _ ↦ rfl) j'
  exact h2.symm.trans h1

private lemma burstBall_subset_exactBurstBall_unified {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (htn : t ≤ n) (x : Fin n → α)
    {w : Fin (n - t + s) → α} (hw : w ∈ burstBall x t s) :
    let m := min t s; let d₁ := t - m; let d₂ := s - m
    ∃ (a : ℕ) (ha : a ≤ m), ∃ z ∈ exactBurstBall x (d₁ + a) (d₂ + a),
      (fun j : Fin (n - t + s) ↦
        z (Fin.cast (by omega : n - t + s = n - (d₁ + a) + (d₂ + a)) j)) = w := by
  intro m d₁ d₂; rw [mem_burstBall_iff] at hw; rcases hw with ⟨i, hi, y, rfl⟩
  let S₁ : Finset (Fin m) :=
    Finset.univ.filter fun r ↦ y ⟨r.1, by omega⟩ ≠ x ⟨i + r.1, by omega⟩
  let S₂ : Finset (Fin m) :=
    Finset.univ.filter fun r ↦ y ⟨d₂ + r.1, by omega⟩ ≠ x ⟨i + d₁ + r.1, by omega⟩
  have hmem_pad : ∀ (p q a : ℕ) (hpa : p + a + q = m)
      (hpre : ∀ r : Fin m, r.1 < p → y ⟨r.1, by omega⟩ = x ⟨i + r.1, by omega⟩)
      (hsuf : ∀ r : Fin m, p + a ≤ r.1 → y ⟨d₂ + r.1, by omega⟩ = x ⟨i + d₁ + r.1, by omega⟩)
      (hex : ∀ (hk : 0 < d₁ + a) (hl : 0 < d₂ + a), x ⟨i + p, by omega⟩ ≠ y ⟨p, by omega⟩ ∧
        x ⟨i + p + (d₁ + a) - 1, by omega⟩ ≠ y ⟨p + (d₂ + a) - 1, by omega⟩),
      ∃ z ∈ exactBurstBall x (d₁ + a) (d₂ + a), (fun j : Fin (n - t + s) ↦
        z (Fin.cast (by omega : n - t + s = n - (d₁ + a) + (d₂ + a)) j)) = burstEdit x i y := by
    intro p q a hpa hpre hsuf hex
    let y₀ : Fin (d₂ + a) → α := fun r ↦ y ⟨p + r.1, by omega⟩
    let y' : Fin (d₂ + a + p + q) → α := fun r ↦
      if h₁ : r.1 < p then x ⟨i + p - p + r.1, by omega⟩
      else if h₂ : r.1 < p + (d₂ + a) then y₀ ⟨r.1 - p, by omega⟩
      else x ⟨i + p + (d₁ + a) + (r.1 - (p + (d₂ + a))), by omega⟩
    have hz : burstEdit (t := d₁ + a) x (i + p) y₀ ∈ exactBurstBall x (d₁ + a) (d₂ + a) := by
      refine (mem_exactBurstBall_iff _ _ _ _).mpr ⟨i + p, by omega, y₀, fun hk hl ↦
        ⟨(hex hk hl).1, by convert (hex hk hl).2 using 2; exact Fin.ext (by dsimp [y₀]; omega)⟩,
        rfl⟩
    refine ⟨burstEdit (t := d₁ + a) x (i + p) y₀, hz, funext fun j ↦ ?_⟩
    have hpad := congrFun (burstEdit_pad_eq x (i + p) (by omega) (by omega) y₀ (by omega))
      (Fin.cast (by omega : n - t + s = n - (d₁ + a + p + q) + (d₂ + a + p + q)) j)
    have hcongr := burstEdit_congr_eq x i (i + p - p) (by omega : t = d₁ + a + p + q)
      (by omega : s = d₂ + a + p + q) (by omega : i = i + p - p) y y' (fun r ↦ ?_) j
    · exact hpad.symm.trans hcongr.symm
    · dsimp only [y']; by_cases h₁ : r.1 < p
      · simp only [Fin.val_cast, h₁, ↓reduceDIte]
        exact (hpre ⟨r.1, by omega⟩ h₁).trans (congrArg x (Fin.ext (by dsimp; omega)))
      · by_cases h₂ : r.1 < p + (d₂ + a)
        · simp only [Fin.val_cast, h₁, h₂, ↓reduceDIte]
          exact congrArg y (Fin.ext (by dsimp [y₀]; omega))
        · simp only [Fin.val_cast, h₁, h₂, ↓reduceDIte]
          have hs := hsuf ⟨r.1 - d₂, by omega⟩ (by dsimp; omega)
          rw [show y ⟨d₂ + (r.1 - d₂), by omega⟩ = y r from
            congrArg y (Fin.ext (by dsimp; omega))] at hs
          exact hs.trans (congrArg x (Fin.ext (by dsimp; omega)))
  by_cases hS₁ : S₁.Nonempty
  · by_cases hS₂ : S₂.Nonempty
    · let p := S₁.min' hS₁; let q := S₂.max' hS₂
      have hp_ne : x ⟨i + p.1, by omega⟩ ≠ y ⟨p.1, by omega⟩ :=
        ((Finset.mem_filter.mp (Finset.min'_mem S₁ hS₁)).2).symm
      have hq_ne : x ⟨i + d₁ + q.1, by omega⟩ ≠ y ⟨d₂ + q.1, by omega⟩ :=
        ((Finset.mem_filter.mp (Finset.max'_mem S₂ hS₂)).2).symm
      have hpre : ∀ r : Fin m, r.1 < p.1 → y ⟨r.1, by omega⟩ = x ⟨i + r.1, by omega⟩ :=
        fun r hr ↦ by_contra fun hne ↦ absurd (Fin.le_def.mp (Finset.min'_le S₁ r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (by omega)
      have hsuf : ∀ r : Fin m, q.1 < r.1 →
          y ⟨d₂ + r.1, by omega⟩ = x ⟨i + d₁ + r.1, by omega⟩ := fun r hr ↦ by_contra fun hne ↦
        absurd (Fin.le_def.mp (Finset.le_max' S₂ r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (by omega)
      rcases lt_or_ge q.1 p.1 with hqp | hpq
      · obtain ⟨z, hz, heq⟩ := hmem_pad p.1 (m - p.1) 0 (by omega) hpre
          (fun r hr ↦ hsuf r (by omega)) (fun hk hl ↦ absurd hk (by omega))
        exact ⟨0, Nat.zero_le m, z, hz, heq⟩
      · let a := q.1 - p.1 + 1
        obtain ⟨z, hz, heq⟩ := hmem_pad p.1 (m - 1 - q.1) a (by dsimp [a]; omega) hpre
          (fun r hr ↦ hsuf r (by dsimp [a] at hr; omega)) (fun _ _ ↦ ⟨hp_ne, by
            convert hq_ne using 2 <;> exact Fin.ext (by dsimp [a]; omega)⟩)
        exact ⟨a, by dsimp [a]; omega, z, hz, heq⟩
    · have hsuf : ∀ r : Fin m, y ⟨d₂ + r.1, by omega⟩ = x ⟨i + d₁ + r.1, by omega⟩ := fun r ↦
        by_contra fun hne ↦ hS₂ ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      obtain ⟨z, hz, heq⟩ := hmem_pad 0 m 0 (by omega)
        (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)) (fun r _ ↦ hsuf r)
        (fun hk hl ↦ absurd hk (by omega))
      exact ⟨0, Nat.zero_le m, z, hz, heq⟩
  · have hpre : ∀ r : Fin m, y ⟨r.1, by omega⟩ = x ⟨i + r.1, by omega⟩ := fun r ↦
      by_contra fun hne ↦ hS₁ ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    obtain ⟨z, hz, heq⟩ := hmem_pad m 0 0 (by omega) (fun r _ ↦ hpre r)
      (fun r hr ↦ absurd r.isLt (by omega)) (fun hk hl ↦ absurd hk (by omega))
    exact ⟨0, Nat.zero_le m, z, hz, heq⟩

/-- When `s ≤ t ≤ n`, `burstBall x t s` decomposes as the union of
`exactBurstBall x (t - s + l) l` for `0 ≤ l ≤ s`. -/
theorem burstBall_eq_biUnion_exactBurstBall_of_ge {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hst : s ≤ t) (htn : t ≤ n) (x : Fin n → α) :
    burstBall x t s = (Finset.range (s + 1)).biUnion fun l ↦
      if hl : l ≤ s then
        (exactBurstBall x (t - s + l) l).image
          (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - (t - s + l) + l) j))
      else ∅ := by
  ext w; rw [Finset.mem_biUnion]; constructor
  · intro hw; obtain ⟨l, hl, z, hz, rfl⟩ := burstBall_subset_exactBurstBall_unified htn x hw
    have hl' : l ≤ s := by simpa [min_eq_right hst] using hl
    refine ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hl'), ?_⟩
    simp only [hl', ↓reduceDIte, Finset.mem_image]
    exact ⟨z ∘ Fin.cast (by simp [min_eq_right hst]),
      mem_exactBurstBall_cast (by simp [min_eq_right hst]) (by simp [min_eq_right hst]) hz, rfl⟩
  · rintro ⟨l, hl, hw⟩; have hl' : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp only [hl', ↓reduceDIte, Finset.mem_image] at hw; rcases hw with ⟨z, hz, rfl⟩
    exact exactBurstBall_image_subset_burstBall x (by omega) hl' (by omega) htn hz

/-- When `s ≤ t ≤ n`, the exact burst-ball pieces `(t - s + l, l)` (`0 ≤ l ≤ s`) are pairwise
disjoint. -/
theorem pairwiseDisjoint_exactBurstBall_of_ge {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hst : s ≤ t) (htn : t ≤ n) (x : Fin n → α) :
    (Finset.range (s + 1) : Set ℕ).PairwiseDisjoint fun l ↦
      if hl : l ≤ s then
        (exactBurstBall x (t - s + l) l).image
          (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - (t - s + l) + l) j))
      else ∅ := by
  intro l₁ hl₁ l₂ hl₂ hne
  have hl₁' : l₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
  have hl₂' : l₂ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
  change Disjoint (if hl : l₁ ≤ s then _ else ∅) (if hl : l₂ ≤ s then _ else ∅)
  simp only [hl₁', hl₂', ↓reduceDIte]
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ disjoint_exactBurstBall_image x (by omega) h _ _)
    (fun h ↦ (disjoint_exactBurstBall_image x (by omega) h _ _).symm)

/-- When `t ≤ s` and `t ≤ n`, `burstBall x t s` decomposes as the union of
`exactBurstBall x k (s - t + k)` for `0 ≤ k ≤ t`. -/
theorem burstBall_eq_biUnion_exactBurstBall_of_le {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hts : t ≤ s) (htn : t ≤ n) (x : Fin n → α) :
    burstBall x t s = (Finset.range (t + 1)).biUnion fun k ↦
      if hk : k ≤ t then
        (exactBurstBall x k (s - t + k)).image
          (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - k + (s - t + k)) j))
      else ∅ := by
  ext w; rw [Finset.mem_biUnion]; constructor
  · intro hw; obtain ⟨k, hk, z, hz, rfl⟩ := burstBall_subset_exactBurstBall_unified htn x hw
    have hk' : k ≤ t := by simpa [min_eq_left hts] using hk
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk'), ?_⟩
    simp only [hk', ↓reduceDIte, Finset.mem_image]
    exact ⟨z ∘ Fin.cast (by simp [min_eq_left hts]),
      mem_exactBurstBall_cast (by simp [min_eq_left hts]) (by simp [min_eq_left hts]) hz, rfl⟩
  · rintro ⟨k, hk, hw⟩; have hk' : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte, Finset.mem_image] at hw; rcases hw with ⟨z, hz, rfl⟩
    exact exactBurstBall_image_subset_burstBall x hk' (by omega) (by omega) htn hz

/-- When `t ≤ s` and `t ≤ n`, the exact burst-ball pieces `(k, s - t + k)` (`0 ≤ k ≤ t`) are
pairwise disjoint. -/
theorem pairwiseDisjoint_exactBurstBall_of_le {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hts : t ≤ s) (htn : t ≤ n) (x : Fin n → α) :
    (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint fun k ↦
      if hk : k ≤ t then
        (exactBurstBall x k (s - t + k)).image
          (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - k + (s - t + k)) j))
      else ∅ := by
  intro k₁ hk₁ k₂ hk₂ hne
  have hk₁' : k₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have hk₂' : k₂ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  change Disjoint (if hk : k₁ ≤ t then _ else ∅) (if hk : k₂ ≤ t then _ else ∅)
  simp only [hk₁', hk₂', ↓reduceDIte]
  exact (lt_or_gt_of_ne hne).elim
    (fun h ↦ disjoint_exactBurstBall_image x (by omega) (by omega) _ _)
    (fun h ↦ (disjoint_exactBurstBall_image x (by omega) (by omega) _ _).symm)

/-! ### Cardinality formulas for exact `(k, l)`-burst balls -/

private lemma zmod2_ne_iff_eq_add_one (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by decide +revert

private lemma burstEdit_exact_inj_fst {n k l : ℕ} {α : Type*} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x : Fin n → α) {i₁ i₂ : ℕ} (hi₁ : i₁ + k ≤ n) (hi₂ : i₂ + k ≤ n)
    {y₁ y₂ : Fin l → α} (hy₁ : x ⟨i₁, by omega⟩ ≠ y₁ ⟨0, hl⟩)
    (hy₂ : x ⟨i₂, by omega⟩ ≠ y₂ ⟨0, hl⟩)
    (heq : burstEdit (t := k) x i₁ y₁ = burstEdit (t := k) x i₂ y₂) : i₁ = i₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h := congrFun heq ⟨i₁, by omega⟩
    rw [burstEdit_apply_mid x i₁ y₁ hi₁ (by simp) (by simp; omega),
      burstEdit_apply_lt x i₂ y₂ hi₂ (by simp; omega)] at h
    exact hy₁ (by simpa using h.symm)
  · have h := congrFun heq ⟨i₂, by omega⟩
    rw [burstEdit_apply_lt x i₁ y₁ hi₁ (by simp; omega),
      burstEdit_apply_mid x i₂ y₂ hi₂ (by simp) (by simp; omega)] at h
    exact hy₂ (by simpa using h)

/-- Cardinality of the exact `(k, 1)`-burst ball in terms of `arrayRow` run counts (valid for
all `1 ≤ k ≤ n`, without requiring `(k - 1) ∣ n`). -/
theorem card_exactBurstBall_one_right {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ZMod 2) :
    (exactBurstBall x k 1).card = n - ∑ r : Fin (k - 1), (arrayRow x (k - 1) r).runCount := by
  let S : Finset (Fin (n - k + 1)) :=
    Finset.univ.filter fun i ↦ x ⟨i.1, by omega⟩ = x ⟨i.1 + k - 1, by omega⟩
  have hcard : (exactBurstBall x k 1).card = S.card := by
    symm; refine Finset.card_bij
      (fun i _ ↦ burstEdit x i.1 fun _ ↦ x ⟨i.1, by have := i.isLt; omega⟩ + 1) ?_ ?_ ?_
    · intro i hi
      have hxi : x ⟨i.1, by have := i.isLt; omega⟩ = x ⟨i.1 + k - 1, by have := i.isLt; omega⟩ :=
        (Finset.mem_filter.mp hi).2
      rw [mem_exactBurstBall_iff]
      refine ⟨i.1, by have := i.isLt; omega, _, fun _ _ ↦ ⟨(zmod2_ne_iff_eq_add_one _ _).mpr rfl,
        by rw [← hxi]; exact (zmod2_ne_iff_eq_add_one _ _).mpr rfl⟩, rfl⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (burstEdit_exact_inj_fst hk le_rfl x
        (by have := i₁.isLt; omega) (by have := i₂.isLt; omega)
        ((zmod2_ne_iff_eq_add_one _ _).mpr rfl) ((zmod2_ne_iff_eq_add_one _ _).mpr rfl) heq)
    · intro z hz; rw [mem_exactBurstBall_iff] at hz; rcases hz with ⟨i, hi, y, hy, rfl⟩
      obtain ⟨hy0, hyl⟩ := hy hk Nat.zero_lt_one
      have hy0' : y 0 = x ⟨i, by omega⟩ + 1 := (zmod2_ne_iff_eq_add_one _ _).mp hy0
      have hyl' : y 0 = x ⟨i + k - 1, by omega⟩ + 1 := (zmod2_ne_iff_eq_add_one _ _).mp hyl
      refine ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        add_right_cancel (hy0'.symm.trans hyl')⟩, ?_⟩
      congr 1; ext r; rw [Subsingleton.elim r 0, hy0']
  rw [hcard]; rcases eq_or_lt_of_le hk with rfl | hk2
  · have hSuniv : S = Finset.univ := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel]
    rw [hSuniv, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_zero, Nat.sub_zero]; omega
  · let m := k - 1
    let F : Finset (Fin (n - m)) :=
      Finset.univ.filter fun j ↦ x ⟨j.1, by omega⟩ = x ⟨j.1 + m, by omega⟩
    have hSF : S.card = F.card := Finset.card_bij (fun i _ ↦ ⟨i.1, by have := i.isLt; omega⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by convert (Finset.mem_filter.mp hi).2 using 2; exact Fin.ext (by dsimp [m]; omega)⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n - m) → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by convert (Finset.mem_filter.mp hj).2 using 2; exact Fin.ext (by dsimp [m]; omega)⟩,
        Fin.ext rfl⟩)
    have hF_fib :
        F.card = ∑ r : Fin m, ((arrayRow x m r).length - (arrayRow x m r).runCount) := by
      rw [Finset.card_eq_sum_card_fiberwise (s := F) (t := (Finset.univ : Finset (Fin m)))
        (f := fun j : Fin (n - m) ↦ (⟨j.1 % m, Nat.mod_lt j.1 (by omega)⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← arrayRow_runCount_eq x m r]; congr 1; ext j; simp [F, Fin.ext_iff, and_comm]
    have hadd : F.card + ∑ r : Fin m, (arrayRow x m r).runCount = n := by
      rw [hF_fib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun r _ ↦
        Nat.sub_add_cancel (List.runCount_le_length _), sum_arrayRow_length x m (by omega)]
    rw [hSF]; exact Nat.eq_sub_of_add_eq hadd

/-- Cardinality of the exact `(k, l)`-burst ball for `1 ≤ k ≤ n` and `2 ≤ l`. -/
theorem card_exactBurstBall_ge_two {n k l : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l)
    (x : Fin n → ZMod 2) :
    (exactBurstBall x k l).card = (n - k + 1) * 2 ^ (l - 2) := by
  let ins : Fin (n - k + 1) × (Fin (l - 2) → ZMod 2) → Fin l → ZMod 2 := fun p r ↦
    if h0 : r.1 = 0 then x ⟨p.1.1, by have := p.1.isLt; omega⟩ + 1
    else if hl1 : r.1 = l - 1 then x ⟨p.1.1 + k - 1, by have := p.1.isLt; omega⟩ + 1
    else p.2 ⟨r.1 - 1, by omega⟩
  have hfst : ∀ p, x ⟨p.1.1, by have := p.1.isLt; omega⟩ ≠ ins p ⟨0, by omega⟩ := fun p ↦ by
    simp [ins, (zmod2_ne_iff_eq_add_one _ _).mpr rfl]
  have hbij : (exactBurstBall x k l).card =
      (Finset.univ : Finset (Fin (n - k + 1) × (Fin (l - 2) → ZMod 2))).card := by
    symm; refine Finset.card_bij (fun p _ ↦ burstEdit x p.1.1 (ins p)) ?_ ?_ ?_
    · intro p _; rw [mem_exactBurstBall_iff]
      refine ⟨p.1.1, by have := p.1.isLt; omega, ins p, fun _ _ ↦ ⟨hfst p, ?_⟩, rfl⟩
      simp [ins, show l - 1 ≠ 0 by omega, (zmod2_ne_iff_eq_add_one _ _).mpr rfl]
    · intro p₁ _ p₂ _ heq
      have hp₁₂ : p₁.1.1 = p₂.1.1 := burstEdit_exact_inj_fst hk (by omega : 1 ≤ l) x
        (by have := p₁.1.isLt; omega) (by have := p₂.1.isLt; omega) (hfst p₁) (hfst p₂) heq
      ext1
      · exact Fin.ext hp₁₂
      · ext r
        have hj := congrFun heq ⟨p₁.1.1 + 1 + r.1, by have := p₁.1.isLt; have := r.isLt; omega⟩
        rw [burstEdit_apply_mid x p₁.1.1 _ (by have := p₁.1.isLt; omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega),
          burstEdit_apply_mid x p₂.1.1 _ (by have := p₂.1.isLt; omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega)] at hj
        dsimp only [ins] at hj
        simp only [show p₁.1.1 + 1 + r.1 - p₁.1.1 ≠ 0 by omega,
          show p₁.1.1 + 1 + r.1 - p₁.1.1 ≠ l - 1 by have := r.isLt; omega,
          show p₁.1.1 + 1 + r.1 - p₂.1.1 ≠ 0 by omega,
          show p₁.1.1 + 1 + r.1 - p₂.1.1 ≠ l - 1 by have := r.isLt; omega, ↓reduceDIte] at hj
        rw [show (⟨p₁.1.1 + 1 + r.1 - p₁.1.1 - 1, by omega⟩ : Fin (l - 2)) = r from
            Fin.ext (by dsimp; omega),
          show (⟨p₁.1.1 + 1 + r.1 - p₂.1.1 - 1, by omega⟩ : Fin (l - 2)) = r from
            Fin.ext (by dsimp; omega)] at hj
        exact hj
    · intro z hz; rw [mem_exactBurstBall_iff] at hz; rcases hz with ⟨i, hi, y, hy, rfl⟩
      obtain ⟨hy0, hyl⟩ := hy hk (by omega)
      refine ⟨(⟨i, by omega⟩, fun r ↦ y ⟨r.1 + 1, by omega⟩), Finset.mem_univ _, ?_⟩
      congr 1; ext r; dsimp only [ins]; rcases eq_or_ne r.1 0 with hr0 | hr0
      · simp only [hr0, ↓reduceDIte]
        rw [show r = ⟨0, by omega⟩ from Fin.ext hr0, (zmod2_ne_iff_eq_add_one _ _).mp hy0]
      · rcases eq_or_ne r.1 (l - 1) with hrl | hrl
        · simp only [hr0, ↓reduceDIte]; simp only [hrl, ↓reduceDIte]
          rw [show r = ⟨l - 1, by omega⟩ from Fin.ext hrl, (zmod2_ne_iff_eq_add_one _ _).mp hyl]
        · simp only [hr0, hrl, ↓reduceDIte]; exact congrArg y (Fin.ext (by dsimp; omega))
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- Cardinality of the exact `(0, l)`-burst ball for `1 ≤ l`. -/
theorem card_exactBurstBall_zero_left {n l : ℕ} (hl : 1 ≤ l) (x : Fin n → ZMod 2) :
    (exactBurstBall x 0 l).card = n * 2 ^ (l - 1) + 2 ^ l := by
  let ins : Fin n → (Fin (l - 1) → ZMod 2) → Fin l → ZMod 2 := fun i u r ↦
    if h0 : r.1 = 0 then x i + 1 else u ⟨r.1 - 1, by omega⟩
  let f : Fin n × (Fin (l - 1) → ZMod 2) ⊕ (Fin l → ZMod 2) → Fin (n - 0 + l) → ZMod 2
    | Sum.inl p => burstEdit (t := 0) x p.1.1 (ins p.1 p.2)
    | Sum.inr v => burstEdit (t := 0) x n v
  have hne_idx : ∀ {i₁ : Fin n} {i₂ : ℕ} (hi₂ : i₂ ≤ n) (hlt : i₁.1 < i₂)
      (u₁ : Fin (l - 1) → ZMod 2) (y₂ : Fin l → ZMod 2),
      burstEdit (t := 0) x i₁.1 (ins i₁ u₁) ≠ burstEdit (t := 0) x i₂ y₂ := by
    intro i₁ i₂ hi₂ hlt u₁ y₂ heq; have h := congrFun heq ⟨i₁.1, by omega⟩
    rw [burstEdit_apply_mid x i₁.1 _ (by omega) (by dsimp; omega) (by dsimp; omega),
      burstEdit_apply_lt x i₂ _ (by omega) (by dsimp; omega)] at h
    simp only [ins, Nat.sub_self, ↓reduceDIte] at h
    exact ((zmod2_ne_iff_eq_add_one _ _).mpr rfl) h.symm
  have hbij : (exactBurstBall x 0 l).card =
      (Finset.univ : Finset (Fin n × (Fin (l - 1) → ZMod 2) ⊕ (Fin l → ZMod 2))).card := by
    symm; refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
    · rintro (p | v) _
      · exact (mem_exactBurstBall_iff _ _ _ _).mpr
          ⟨p.1.1, by omega, _, fun hk ↦ absurd hk (Nat.not_lt_zero 0), rfl⟩
      · exact (mem_exactBurstBall_iff _ _ _ _).mpr
          ⟨n, le_rfl, v, fun hk ↦ absurd hk (Nat.not_lt_zero 0), rfl⟩
    · rintro (⟨i₁, u₁⟩ | v₁) _ (⟨i₂, u₂⟩ | v₂) _ heq
      · have hi₁₂ : i₁ = i₂ := Fin.ext <| by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
          (fun hlt ↦ hne_idx (by omega) hlt u₁ _ heq)
          (fun hlt ↦ hne_idx (by omega) hlt u₂ _ heq.symm)
        subst hi₁₂; congr 1; ext1; · rfl
        ext r; have hj := congrFun heq ⟨i₁.1 + 1 + r.1, by have := i₁.isLt; have := r.isLt; omega⟩
        dsimp only [f] at hj
        rw [burstEdit_apply_mid x i₁.1 _ (by omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega),
          burstEdit_apply_mid x i₁.1 _ (by omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega)] at hj
        dsimp only [ins] at hj
        simp only [show i₁.1 + 1 + r.1 - i₁.1 ≠ 0 by omega, ↓reduceDIte] at hj
        rw [show (⟨i₁.1 + 1 + r.1 - i₁.1 - 1, by omega⟩ : Fin (l - 1)) = r from
          Fin.ext (by dsimp; omega)] at hj
        exact hj
      · exact absurd heq (hne_idx le_rfl i₁.isLt u₁ v₂)
      · exact absurd heq.symm (hne_idx le_rfl i₂.isLt u₂ v₁)
      · congr 1; ext r; have hj := congrFun heq ⟨n + r.1, by have := r.isLt; omega⟩
        dsimp only [f] at hj
        rw [burstEdit_apply_mid x n v₁ (by omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega),
          burstEdit_apply_mid x n v₂ (by omega) (by dsimp; omega)
            (by dsimp; have := r.isLt; omega)] at hj
        rw [show (⟨n + r.1 - n, by omega⟩ : Fin l) = r from Fin.ext (by dsimp; omega)] at hj
        exact hj
    · intro w hw; rw [mem_exactBurstBall_iff] at hw; rcases hw with ⟨i', hi', y', _, rfl⟩
      set w := burstEdit (t := 0) x i' y'
      let S : Finset (Fin n) := Finset.univ.filter fun j ↦ w ⟨j.1, by omega⟩ ≠ x j
      by_cases hS : S.Nonempty
      · let i := S.min' hS
        have hi_ne : w ⟨i.1, by omega⟩ ≠ x i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hpre : ∀ j : Fin n, j.1 < i.1 → w ⟨j.1, by omega⟩ = x j := fun j hj ↦ by_contra
          fun hne ↦ absurd (Fin.le_def.mp (Finset.min'_le S j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (by omega)
        have hi'_le : i' ≤ i.1 := by_contra fun hlt ↦
          hi_ne ((burstEdit_apply_lt (t := 0) x i' y' hi' (j := ⟨i.1, by omega⟩)
            (by dsimp; omega)).trans (congrArg x (Fin.ext rfl)))
        refine ⟨Sum.inl (i, fun r ↦ w ⟨i.1 + 1 + r.1, by omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]; ext j; rcases lt_or_ge j.1 i.1 with hj₁ | hj₁
        · rw [burstEdit_apply_lt x i.1 _ (by omega) hj₁]; exact (hpre ⟨j.1, by omega⟩ hj₁).symm
        · rcases eq_or_lt_of_le hj₁ with hj₂ | hj₂
          · rw [burstEdit_apply_mid x i.1 _ (by omega) hj₁ (by omega)]
            simp only [ins, ← hj₂, Nat.sub_self, ↓reduceDIte]
            rw [← (zmod2_ne_iff_eq_add_one (x i) _).mp hi_ne.symm]
            exact congrArg w (Fin.ext (by dsimp; exact hj₂))
          · rcases lt_or_ge j.1 (i.1 + l) with hj₃ | hj₃
            · rw [burstEdit_apply_mid x i.1 _ (by omega) hj₁ hj₃]
              simp only [ins, show j.1 - i.1 ≠ 0 by omega, ↓reduceDIte]
              exact congrArg w (Fin.ext (by dsimp; omega))
            · rw [burstEdit_apply_ge x i.1 _ (by omega) hj₃]
              dsimp only [w]; rw [burstEdit_apply_ge x i' y' hi' (by dsimp; omega)]
      · have hpre : ∀ j : Fin n, w ⟨j.1, by omega⟩ = x j := fun j ↦
          by_contra fun hne ↦ hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        refine ⟨Sum.inr fun r ↦ w ⟨n + r.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]; ext j; rcases lt_or_ge j.1 n with hj | hj
        · rw [burstEdit_apply_lt x n _ (by omega) hj]; exact (hpre ⟨j.1, hj⟩).symm
        · rw [burstEdit_apply_mid x n _ (by omega) hj (by have := j.isLt; omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
  rw [hbij, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-! ### Constant size of the `(t, s)`-burst ball and Example 2 -/

private lemma sum_ge_identity (A m : ℕ) :
    A + m + 3 + ∑ r ∈ Finset.range (m + 1), (A + (m + 1 - r)) * 2 ^ r =
      (A + 2) * 2 ^ (m + 1) := by
  induction m generalizing A with
  | zero => simp; ring
  | succ m ih =>
    have hsub : ∀ r ∈ Finset.range (m + 1),
        (A + (m + 1 + 1 - (r + 1))) * 2 ^ (r + 1) = 2 * ((A + (m + 1 - r)) * 2 ^ r) :=
      fun r _ ↦ by rw [show m + 1 + 1 - (r + 1) = m + 1 - r by omega, pow_succ']; ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hih := ih A; simp only [Nat.sub_zero, pow_zero, mul_one]
    calc A + (m + 1) + 3 + (2 * ∑ r ∈ Finset.range (m + 1), (A + (m + 1 - r)) * 2 ^ r +
          (A + (m + 1 + 1)))
      _ = 2 * (A + m + 3 + ∑ r ∈ Finset.range (m + 1), (A + (m + 1 - r)) * 2 ^ r) := by ring
      _ = (A + 2) * 2 ^ (m + 1 + 1) := by rw [hih, pow_succ']; ring

private lemma sum_lt_identity (n t : ℕ) (htn : t ≤ n) :
    n + 2 + ∑ r ∈ Finset.range t, (n - r) * 2 ^ r = (n - t + 2) * 2 ^ t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have hn1 : 1 ≤ n := by omega
    have hsub : ∀ r ∈ Finset.range t, (n - (r + 1)) * 2 ^ (r + 1) = 2 * ((n - 1 - r) * 2 ^ r) :=
      fun r _ ↦ by rw [show n - (r + 1) = n - 1 - r by omega, pow_succ']; ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hih := ih (n - 1) (by omega)
    have hn_eq : n + 2 + (n - 0) * 2 ^ 0 = 2 * (n - 1 + 2) := by simp; omega
    calc n + 2 + (2 * ∑ r ∈ Finset.range t, (n - 1 - r) * 2 ^ r + (n - 0) * 2 ^ 0)
      _ = 2 * ((n - 1 + 2) + ∑ r ∈ Finset.range t, (n - 1 - r) * 2 ^ r) := by
          rw [Nat.mul_add, ← hn_eq]; ring
      _ = (n - (t + 1) + 2) * 2 ^ (t + 1) := by
          rw [hih, show n - 1 - t = n - (t + 1) by omega, pow_succ']; ring

private lemma card_exactBurstBall_congr_left {n k₁ k₂ l : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : k₁ = k₂) (x : Fin n → α) :
    (exactBurstBall x k₁ l).card = (exactBurstBall x k₂ l).card := by subst hk; rfl

/-- **Constant burst-ball cardinality**: for every binary word `x : Fin n → ZMod 2` and all
`1 ≤ t ≤ n`, `1 ≤ s`, `(burstBall x t s).card = (n - t + 2) * 2 ^ (s - 1)`, independent of `x`
and without requiring `(t - s) ∣ n`. -/
theorem card_burstBall {n t s : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hs : 1 ≤ s)
    (x : Fin n → ZMod 2) :
    (burstBall x t s).card = (n - t + 2) * 2 ^ (s - 1) := by
  rcases le_or_gt s t with hst | hts
  · rw [burstBall_eq_biUnion_exactBurstBall_of_ge hst htn x,
      Finset.card_biUnion (pairwiseDisjoint_exactBurstBall_of_ge hst htn x)]
    have hterm : ∀ l ∈ Finset.range (s + 1),
        (if hl : l ≤ s then
          (exactBurstBall x (t - s + l) l).image
            (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - (t - s + l) + l) j))
        else ∅).card = (exactBurstBall x (t - s + l) l).card := fun l hl ↦ by
      have hl' : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      simp only [hl', ↓reduceDIte, Finset.card_image_of_injective _ (cast_word_injective _)]
    rw [Finset.sum_congr rfl hterm]
    have hbase : (exactBurstBall x (t - s) 0).card +
        (exactBurstBall x (t - s + 1) 1).card = n - t + s + 1 := by
      rcases eq_or_lt_of_le hst with rfl | hslt
      · rw [card_exactBurstBall_congr_left (Nat.sub_self _) x, exactBurstBall_zero_zero,
          Finset.card_singleton, card_exactBurstBall_congr_left (by omega : s - s + 1 = 1) x,
          card_exactBurstBall_one_right le_rfl (by omega : 1 ≤ n) x,
          Fin.sum_univ_zero, Nat.sub_zero]; omega
      · let k := t - s
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by omega
        rw [exactBurstBall_zero_right_eq_burstDeletionBall x k, card_burstDeletionBall hk1 hkn x,
          card_exactBurstBall_one_right (by omega) (by omega) x,
          show k + 1 - 1 = k from Nat.add_sub_cancel k 1]
        have hpos : ∀ r : Fin k, 1 ≤ (arrayRow x k r).runCount := fun r ↦
          Nat.succ_le_of_lt (List.runCount_pos_iff.mpr
            ((List.length_pos_iff_ne_nil).mp (arrayRow_length_pos x hkn r)))
        have hsum_add : (∑ r : Fin k, ((arrayRow x k r).runCount - 1)) + k =
            ∑ r : Fin k, (arrayRow x k r).runCount := by
          calc (∑ r : Fin k, ((arrayRow x k r).runCount - 1)) + k
            _ = ∑ r : Fin k, (((arrayRow x k r).runCount - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one]
            _ = ∑ r : Fin k, (arrayRow x k r).runCount :=
                Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hpos r)
        have hsum_le : ∑ r : Fin k, (arrayRow x k r).runCount ≤ n :=
          (Finset.sum_le_sum fun r _ ↦ List.runCount_le_length _).trans_eq
            (sum_arrayRow_length x k hk1)
        omega
    rcases eq_or_lt_of_le hs with rfl | hs2
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      change (exactBurstBall x (t - 1) 0).card + (exactBurstBall x (t - 1 + 1) 1).card = _
      rw [hbase]; simp
    · obtain ⟨m, hm⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; subst hm
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hge2 : ∀ r ∈ Finset.range (m + 1),
          (exactBurstBall x (t - (m + 2) + (r + 1 + 1)) (r + 1 + 1)).card =
            (n - t + (m + 1 - r)) * 2 ^ r := fun r hr ↦ by
        have hr' : r < m + 1 := Finset.mem_range.mp hr
        rw [card_exactBurstBall_ge_two (by omega) (by omega) (by omega) x,
          show n - (t - (m + 2) + (r + 1 + 1)) + 1 = n - t + (m + 1 - r) by omega,
          show r + 1 + 1 - 2 = r by omega]
      rw [Finset.sum_congr rfl hge2]
      have hcalc : (∑ r ∈ Finset.range (m + 1), (n - t + (m + 1 - r)) * 2 ^ r) +
          (exactBurstBall x (t - (m + 2) + 1) 1).card +
          (exactBurstBall x (t - (m + 2) + 0) 0).card =
            (n - t + m + 3) + ∑ r ∈ Finset.range (m + 1), (n - t + (m + 1 - r)) * 2 ^ r := by
        change _ + (exactBurstBall x (t - (m + 2) + 1) 1).card +
          (exactBurstBall x (t - (m + 2)) 0).card = _; omega
      rw [hcalc, show n - t + m + 3 = (n - t) + m + 3 by omega, sum_ge_identity (n - t) m,
        show m + 2 - 1 = m + 1 by omega]
  · rw [burstBall_eq_biUnion_exactBurstBall_of_le hts.le htn x,
      Finset.card_biUnion (pairwiseDisjoint_exactBurstBall_of_le hts.le htn x)]
    have hterm : ∀ k ∈ Finset.range (t + 1),
        (if hk : k ≤ t then
          (exactBurstBall x k (s - t + k)).image
            (fun z j ↦ z (Fin.cast (by omega : n - t + s = n - k + (s - t + k)) j))
        else ∅).card = (exactBurstBall x k (s - t + k)).card := fun k hk ↦ by
      have hk' : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hk', ↓reduceDIte, Finset.card_image_of_injective _ (cast_word_injective _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
    have h0 : (exactBurstBall x 0 (s - t + 0)).card = (n + 2) * 2 ^ (s - t - 1) := by
      change (exactBurstBall x 0 (s - t)).card = _
      rw [card_exactBurstBall_zero_left (by omega) x,
        show (2 : ℕ) ^ (s - t) = 2 ^ (s - t - 1) * 2 from by rw [← pow_succ]; congr 1; omega]
      ring
    have hpos : ∀ r ∈ Finset.range t, (exactBurstBall x (r + 1) (s - t + (r + 1))).card =
        ((n - r) * 2 ^ r) * 2 ^ (s - t - 1) := fun r hr ↦ by
      have hr' : r < t := Finset.mem_range.mp hr
      rw [card_exactBurstBall_ge_two (by omega) (by omega) (by omega) x,
        show n - (r + 1) + 1 = n - r by omega,
        show s - t + (r + 1) - 2 = r + (s - t - 1) by omega, pow_add]; ring
    rw [h0, Finset.sum_congr rfl hpos, ← Finset.sum_mul, add_comm, ← Nat.add_mul,
      sum_lt_identity n t htn, mul_assoc, ← pow_add, show t + (s - t - 1) = s - 1 by omega]

/-- Explicit elements of `B'_{3, 0}(x)` and `B'_{4, 1}(x)` for `x = 101011100100`. -/
theorem example_two_exactBurstBalls :
    let x : Fin 12 → ZMod 2 := ![1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0]
    exactBurstBall x 3 0 =
        {![0, 1, 1, 1, 0, 0, 1, 0, 0], ![1, 1, 1, 1, 0, 0, 1, 0, 0],
         ![1, 0, 1, 1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 1, 0, 0],
         ![1, 0, 1, 0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 1, 1, 0, 0]} ∧
      exactBurstBall x 4 1 =
        {![1, 0, 0, 1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 1, 0, 0, 0],
         ![1, 0, 1, 0, 1, 1, 1, 1, 0], ![1, 0, 1, 0, 1, 1, 1, 0, 1]} := by
  intro x; constructor
  · ext z; rw [mem_exactBurstBall_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨i, hi, y, _, rfl⟩; rw [Subsingleton.elim y Fin.elim0]
      have hi9 : i ≤ 9 := by omega
      interval_cases i <;> simp only [burstEdit_def] <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [refine ⟨0, by omega, ?_⟩; refine ⟨1, by omega, ?_⟩; refine ⟨2, by omega, ?_⟩;
         refine ⟨4, by omega, ?_⟩; refine ⟨5, by omega, ?_⟩; refine ⟨6, by omega, ?_⟩] <;>
        exact ⟨Fin.elim0, fun _ h ↦ by omega,
          by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
  · ext z; rw [mem_exactBurstBall_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨i, hi, y, hy, rfl⟩; have hi8 : i ≤ 8 := by omega
      obtain ⟨hy0, hyl⟩ := hy (by omega) Nat.zero_lt_one
      have hy_cases : y = ![0] ∨ y = ![1] := by
        have h : y 0 = 0 ∨ y 0 = 1 := by
          generalize y 0 = b; fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases h with h | h <;> [left; right] <;> (ext j; fin_cases j; exact h)
      rcases hy_cases with rfl | rfl <;> interval_cases i
      all_goals (try (exfalso; revert hy0 hyl; decide +revert))
      all_goals (simp only [burstEdit_def]; decide)
    · rintro (rfl | rfl | rfl | rfl) <;>
        [refine ⟨2, by omega, ![0], ?_⟩; refine ⟨6, by omega, ![0], ?_⟩;
         refine ⟨7, by omega, ![1], ?_⟩; refine ⟨8, by omega, ![1], ?_⟩] <;>
        exact ⟨fun _ _ ↦ by decide +revert,
          by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩

/-- Concrete cardinalities for `n = 12`, `x = 101011100100`, `t = 4`, `s = 1`:
`|B'_{3,0}(x)| = 6`, `|B'_{4,1}(x)| = 4`, and `|B_{4,1}(x)| = 10`. -/
theorem example_two_witness :
    let x : Fin 12 → ZMod 2 := ![1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0]
    (exactBurstBall x 3 0).card = 6 ∧
      (exactBurstBall x 4 1).card = 4 ∧ (burstBall x 4 1).card = 10 := by
  intro x; obtain ⟨h30, h41⟩ := example_two_exactBurstBalls
  exact ⟨by rw [h30]; decide, by rw [h41]; decide,
    by rw [card_burstBall (by omega) (by omega) (by omega)]; decide⟩

/-! ### Sphere-packing upper bound and redundancy lower bound -/

/-- Sphere-packing upper bound (integer form): `|C| * (n - t + 2) ≤ 2 ^ (n - t + 1)`. -/
theorem card_le_of_isBurstCorrecting_nat {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (htn : t ≤ n) (hs : 1 ≤ s)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    C.card * (n - t + 2) ≤ 2 ^ (n - t + 1) := by
  have hdisj : (C : Set (Fin n → ZMod 2)).PairwiseDisjoint fun c ↦ burstBall c t s :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ by rw [isBurstCorrecting_def] at hC; exact hC c₁ hc₁ c₂ hc₂ hne
  have hsub : (C.biUnion fun c ↦ burstBall c t s).card ≤
      (Finset.univ : Finset (Fin (n - t + s) → ZMod 2)).card := Finset.card_le_univ _
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun c _ ↦ card_burstBall ht htn hs c,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, show n - t + s = (n - t + 1) + (s - 1) by omega, pow_add, ← mul_assoc] at hsub
  exact Nat.le_of_mul_le_mul_right hsub (pow_pos (by omega : 0 < 2) _)

/-- Sphere-packing upper bound on code size: `|C| ≤ 2 ^ (n - t + 1) / (n - t + 2)`. -/
theorem card_le_of_isBurstCorrecting {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (htn : t ≤ n) (hs : 1 ≤ s)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    (C.card : ℝ) ≤ (2 : ℝ) ^ (n - t + 1) / ((n - t + 2 : ℕ) : ℝ) := by
  have hnat : ((C.card * (n - t + 2) : ℕ) : ℝ) ≤ ((2 ^ (n - t + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_le_of_isBurstCorrecting_nat ht htn hs hC
  push_cast at hnat; rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n - t + 2 : ℕ) : ℝ))]
  simpa [Nat.cast_add, Nat.cast_sub htn] using hnat

/-- Redundancy lower bound: `log₂ (n - t + 2) + (t - 1) ≤ redundancy C` for nonempty `C`. -/
theorem redundancy_ge_of_isBurstCorrecting {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (htn : t ≤ n) (hs : 1 ≤ s) (hCne : C.Nonempty)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    Real.logb 2 ((n - t + 2 : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) ≤ redundancy C := by
  rw [le_redundancy_iff_card_le hCne.card_pos]
  have hexp : (n : ℝ) - (Real.logb 2 ((n - t + 2 : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ)) =
      ((n - t + 1 : ℕ) : ℝ) - Real.logb 2 ((n - t + 2 : ℕ) : ℝ) := by
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; norm_num
    have hnt : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub htn]; norm_num
    linarith
  rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  exact card_le_of_isBurstCorrecting ht htn hs hC

/-- Swapped sphere-packing upper bound (integer form) for `max t s ≤ n` and `1 ≤ t, s`. -/
theorem card_le_of_isBurstCorrecting_swap_nat {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hmax : max t s ≤ n)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    C.card * (n - s + 2) ≤ 2 ^ (n - s + 1) :=
  card_le_of_isBurstCorrecting_nat hs (le_trans (le_max_right _ _) hmax) ht
    ((isBurstCorrecting_comm hmax (C : Set (Fin n → ZMod 2))).mp hC)

/-- Swapped sphere-packing upper bound on code size for `max t s ≤ n` and `1 ≤ t, s`. -/
theorem card_le_of_isBurstCorrecting_swap {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hmax : max t s ≤ n)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    (C.card : ℝ) ≤ (2 : ℝ) ^ (n - s + 1) / ((n - s + 2 : ℕ) : ℝ) :=
  card_le_of_isBurstCorrecting hs (le_trans (le_max_right _ _) hmax) ht
    ((isBurstCorrecting_comm hmax (C : Set (Fin n → ZMod 2))).mp hC)

/-- Swapped redundancy lower bound for nonempty `C` with `max t s ≤ n` and `1 ≤ t, s`. -/
theorem redundancy_ge_of_isBurstCorrecting_swap {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hmax : max t s ≤ n) (hCne : C.Nonempty)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    Real.logb 2 ((n - s + 2 : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) ≤ redundancy C :=
  redundancy_ge_of_isBurstCorrecting hs (le_trans (le_max_right _ _) hmax) ht hCne
    ((isBurstCorrecting_comm hmax (C : Set (Fin n → ZMod 2))).mp hC)

/-- Best-parameter redundancy lower bound `log₂ (n - max t s + 2) + (max t s - 1) ≤ redundancy C`
for nonempty `C` with `max t s ≤ n` and `1 ≤ t, s`. -/
theorem redundancy_ge_of_isBurstCorrecting_max {n t s : ℕ} {C : Finset (Fin n → ZMod 2)}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hmax : max t s ≤ n) (hCne : C.Nonempty)
    (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) t s) :
    Real.logb 2 ((n - max t s + 2 : ℕ) : ℝ) + ((max t s - 1 : ℕ) : ℝ) ≤ redundancy C := by
  rcases le_total s t with hst | hts
  · rw [max_eq_left hst]
    exact redundancy_ge_of_isBurstCorrecting ht (le_trans (le_max_left _ _) hmax) hs hCne hC
  · rw [max_eq_right hts]
    exact redundancy_ge_of_isBurstCorrecting_swap ht hs hmax hCne hC

/-- Specialization at `t = s = 1` (`1 ≤ n`): Hamming bound `|C| * (n + 1) ≤ 2 ^ n`. -/
theorem card_le_of_isBurstCorrecting_one_one {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hn : 1 ≤ n) (hC : IsBurstCorrecting (C : Set (Fin n → ZMod 2)) 1 1) :
    C.card * (n + 1) ≤ 2 ^ n := by
  have h := card_le_of_isBurstCorrecting_nat le_rfl hn le_rfl hC
  simpa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using h

end Papers.arxiv_2201_10259
