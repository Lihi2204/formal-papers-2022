module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.DelsarteLP

/-!
# Unique Optima of the Delsarte Linear Program: The Upper Half Case

This module formalizes the upper-half uniqueness theorem ($2\lceil d/2\rceil > n - d$) for the
binary Delsarte linear program (`\label{theorem: unique optimum upper half}`), constructs explicit
primal and dual optimal certificates `upperHalfPrimalOpt` and `upperHalfDualOpt`, connects the
ceiling condition $2\lceil d/2\rceil > n - d$ to parity bounds on $n$ and $2d$, and proves
uniqueness of the primal optimum together with its closed-form objective value.

## Main declarations

- `Papers.«arxiv-2204.06090».upperHalfPrimalOpt`,
  `Papers.«arxiv-2204.06090».upperHalfPrimalOpt_def`,
  `Papers.«arxiv-2204.06090».upperHalfPrimalOpt_apply`,
  `Papers.«arxiv-2204.06090».upperHalfPrimalOpt_zero`,
  `Papers.«arxiv-2204.06090».primalObj_upperHalfPrimalOpt`,
  `Papers.«arxiv-2204.06090».upperHalfPrimalOpt_support_eq`.
- `Papers.«arxiv-2204.06090».upperHalfDualOpt`,
  `Papers.«arxiv-2204.06090».upperHalfDualOpt_def`,
  `Papers.«arxiv-2204.06090».upperHalfDualOpt_apply`,
  `Papers.«arxiv-2204.06090».upperHalfDualOpt_zero`,
  `Papers.«arxiv-2204.06090».dualObj_upperHalfDualOpt`,
  `Papers.«arxiv-2204.06090».sum_upperHalfDualOpt_mul_krawtchouk_lt_zero`.
- `Papers.«arxiv-2204.06090».two_mul_ceil_div_two_gt_sub_iff`,
  `Papers.«arxiv-2204.06090».upper_half_cond_iff`,
  `Papers.«arxiv-2204.06090».unique_optimum_upper_half`,
  `Papers.«arxiv-2204.06090».optimalValue_upper_half`.

## Source correspondence

Formalizes Section 3.1 (`\label{theorem: unique optimum upper half}`) of Rupert Li,
*Unique Optima of the Delsarte Linear Program*, `arXiv:2204.06090`
(`unique_optimum_LP.tex`, lines 271–359):

- `\label{theorem: unique optimum upper half}`:
  `Papers.«arxiv-2204.06090».two_mul_ceil_div_two_gt_sub_iff`,
  `Papers.«arxiv-2204.06090».upper_half_cond_iff`,
  `Papers.«arxiv-2204.06090».upperHalfPrimalOpt`,
  `Papers.«arxiv-2204.06090».upperHalfDualOpt`,
  `Papers.«arxiv-2204.06090».unique_optimum_upper_half`,
  `Papers.«arxiv-2204.06090».optimalValue_upper_half`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Candidate Primal and Dual Optima and Upper-Half Arithmetic -/

section Definitions

/-- Explicit upper-half primal candidate quasicode `A*` for `(n, d)`. -/
noncomputable def upperHalfPrimalOpt (n d : ℕ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) = 0 then 1
  else if Even d then
    if (i : ℕ) = d then (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) else 0
  else
    if (i : ℕ) = d then ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1)
    else if (i : ℕ) = d + 1 then ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1)
    else 0

/-- Definitional expansion of `upperHalfPrimalOpt`. -/
lemma upperHalfPrimalOpt_def (n d : ℕ) :
    upperHalfPrimalOpt n d = fun i : Fin (n + 1) ↦
      if (i : ℕ) = 0 then 1
      else if Even d then
        if (i : ℕ) = d then (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) else 0
      else
        if (i : ℕ) = d then ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1)
        else if (i : ℕ) = d + 1 then ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1)
        else 0 := by rfl

/-- Pointwise evaluation of `upperHalfPrimalOpt`. -/
@[grind =]
lemma upperHalfPrimalOpt_apply (n d : ℕ) (i : Fin (n + 1)) :
    upperHalfPrimalOpt n d i =
      if (i : ℕ) = 0 then 1
      else if Even d then
        if (i : ℕ) = d then (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) else 0
      else
        if (i : ℕ) = d then ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1)
        else if (i : ℕ) = d + 1 then ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1)
        else 0 := by rfl

@[simp]
theorem upperHalfPrimalOpt_zero (n d : ℕ) : upperHalfPrimalOpt n d 0 = 1 := by
  simp [upperHalfPrimalOpt_apply]

/-- Explicit upper-half dual candidate vector `c*` defined by additive indicator sums so that
boundary index overlaps (`n = 2` for even `d`, `n = 1` for odd `d`) accumulate correctly. -/
noncomputable def upperHalfDualOpt (n d : ℕ) (j : Fin (n + 1)) : ℝ :=
  if Even d then
    (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
      (if (j : ℕ) = 1 then
        (2 * (d : ℝ) - (n : ℝ) + 1) / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
      else 0) +
      (if (j : ℕ) = n - 1 then
        1 / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
      else 0)
  else
    (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
      (if (j : ℕ) = 1 then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) +
      (if (j : ℕ) = n then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0)

/-- Definitional expansion of `upperHalfDualOpt`. -/
lemma upperHalfDualOpt_def (n d : ℕ) :
    upperHalfDualOpt n d = fun j : Fin (n + 1) ↦
      if Even d then
        (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (j : ℕ) = 1 then
            (2 * (d : ℝ) - (n : ℝ) + 1) / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
          else 0) +
          (if (j : ℕ) = n - 1 then
            1 / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
          else 0)
      else
        (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (j : ℕ) = 1 then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) +
          (if (j : ℕ) = n then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) := by rfl

/-- Pointwise evaluation of `upperHalfDualOpt`. -/
@[grind =]
lemma upperHalfDualOpt_apply (n d : ℕ) (j : Fin (n + 1)) :
    upperHalfDualOpt n d j =
      if Even d then
        (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (j : ℕ) = 1 then
            (2 * (d : ℝ) - (n : ℝ) + 1) / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
          else 0) +
          (if (j : ℕ) = n - 1 then
            1 / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))
          else 0)
      else
        (if (j : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (j : ℕ) = 1 then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) +
          (if (j : ℕ) = n then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) := by rfl

@[simp]
theorem upperHalfDualOpt_zero {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    upperHalfDualOpt n d 0 = 1 := by
  rw [upperHalfDualOpt_apply]
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hnm : (0 : ℕ) ≠ n - 1 := by omega
    simp [hnm]
  · have hn1 : (0 : ℕ) ≠ n := by omega
    simp [hev, hn1]

/-- Equivalence between the integer/real ceiling inequality `n - d < 2 * ⌈d / 2⌉` and the natural
number inequality `n - d < 2 * ((d + 1) / 2)`, whenever `d ≤ n`. -/
theorem two_mul_ceil_div_two_gt_sub_iff {n d : ℕ} (hdn : d ≤ n) :
    (n : ℤ) - (d : ℤ) < 2 * Int.ceil ((d : ℝ) / 2) ↔ n - d < 2 * ((d + 1) / 2) := by
  have hceil : Int.ceil ((d : ℝ) / 2) = (((d + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      push_cast
      constructor <;> linarith
    · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv]
      push_cast
      constructor <;> linarith
  rw [hceil]
  omega

/-- Equivalence between the ceiling upper-half condition `n - d < 2 * ((d + 1) / 2)` and the parity
characterization `n < 2 * d` (for even `d`) or `n ≤ 2 * d` (for odd `d`), whenever `d ≤ n`. -/
theorem upper_half_cond_iff {n d : ℕ} (hdn : d ≤ n) :
    n - d < 2 * ((d + 1) / 2) ↔ if Even d then n < 2 * d else n ≤ 2 * d := by
  rw [Nat.sub_lt_iff_lt_add hdn]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · simp [even_two_mul k]; omega
  · have hnot : ¬ Even (2 * k + 1) := by simp
    simp [hnot]; omega

end Definitions

/-! ### Finite Summation Helpers and Objective Computations -/

section ObjectivesAndSums

private lemma sum_fin_ite_eq {n k : ℕ} (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) = k then g (j : ℕ) else 0) = g k := by
  let kf : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [Finset.sum_eq_single kf]
  · simp [kf]
  · intro j _ hne
    simp [show (j : ℕ) ≠ k from fun h ↦ hne (Fin.ext h)]
  · intro hmem
    exact absurd (Finset.mem_univ kf) hmem

private lemma sum_fin_indicator_three {n : ℕ} (f : ℕ → ℝ) (c₀ c₁ c₂ : ℝ) (k₀ k₁ k₂ : ℕ)
    (hk₀ : k₀ ≤ n) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) :
    ∑ j : Fin (n + 1),
      ((if (j : ℕ) = k₀ then c₀ else 0) + (if (j : ℕ) = k₁ then c₁ else 0) +
        (if (j : ℕ) = k₂ then c₂ else 0)) * f (j : ℕ) =
      c₀ * f k₀ + c₁ * f k₁ + c₂ * f k₂ := by
  have hterm (j : Fin (n + 1)) :
      ((if (j : ℕ) = k₀ then c₀ else 0) + (if (j : ℕ) = k₁ then c₁ else 0) +
        (if (j : ℕ) = k₂ then c₂ else 0)) * f (j : ℕ) =
        (if (j : ℕ) = k₀ then c₀ * f (j : ℕ) else 0) +
          (if (j : ℕ) = k₁ then c₁ * f (j : ℕ) else 0) +
          (if (j : ℕ) = k₂ then c₂ * f (j : ℕ) else 0) := by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fin_ite_eq hk₀ (fun m ↦ c₀ * f m), sum_fin_ite_eq hk₁ (fun m ↦ c₁ * f m),
    sum_fin_ite_eq hk₂ (fun m ↦ c₂ * f m)]

private lemma sum_fin_indicator_two {n : ℕ} (f : ℕ → ℝ) (c₀ c₁ : ℝ) (k₀ k₁ : ℕ)
    (hk₀ : k₀ ≤ n) (hk₁ : k₁ ≤ n) :
    ∑ j : Fin (n + 1),
      ((if (j : ℕ) = k₀ then c₀ else 0) + (if (j : ℕ) = k₁ then c₁ else 0)) * f (j : ℕ) =
      c₀ * f k₀ + c₁ * f k₁ := by
  have h := sum_fin_indicator_three f c₀ c₁ 0 k₀ k₁ 0 hk₀ hk₁ (Nat.zero_le n)
  simpa using h

private lemma sum_upperHalfPrimalOpt_mul {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 1), upperHalfPrimalOpt n d i * f (i : ℕ) =
      if Even d then
        f 0 + ((n : ℝ) / (2 * (d : ℝ) - (n : ℝ))) * f d
      else
        f 0 + (((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1)) * f d +
          if d < n then (((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1)) * f (d + 1)
          else 0 := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd1
  by_cases hev : Even d
  · have hterm (i : Fin (n + 1)) : upperHalfPrimalOpt n d i * f (i : ℕ) =
        ((if (i : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (i : ℕ) = d then (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) else 0)) * f (i : ℕ) := by
      rw [upperHalfPrimalOpt_apply]
      by_cases hi0 : (i : ℕ) = 0
      · simp [hi0, hd0.symm]
      · by_cases hid : (i : ℕ) = d
        · simp [hid, hd0, hev]
        · simp [hi0, hev, hid]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      sum_fin_indicator_two f 1 _ 0 d (Nat.zero_le n) hdn, one_mul]
    simp [hev]
  · by_cases hdlt : d < n
    · have hterm (i : Fin (n + 1)) : upperHalfPrimalOpt n d i * f (i : ℕ) =
          ((if (i : ℕ) = 0 then (1 : ℝ) else 0) +
            (if (i : ℕ) = d then ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1) else 0) +
            (if (i : ℕ) = d + 1 then ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1) else 0)) *
            f (i : ℕ) := by
        rw [upperHalfPrimalOpt_apply]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0, hd0.symm]
        · by_cases hid : (i : ℕ) = d
          · simp [hid, hd0, hev]
          · by_cases hid1 : (i : ℕ) = d + 1
            · simp [hid1, hev]
            · simp [hi0, hev, hid, hid1]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        sum_fin_indicator_three f 1 _ _ 0 d (d + 1) (Nat.zero_le n) hdn hdlt, one_mul]
      simp [hev, hdlt]
    · have hterm (i : Fin (n + 1)) : upperHalfPrimalOpt n d i * f (i : ℕ) =
          ((if (i : ℕ) = 0 then (1 : ℝ) else 0) +
            (if (i : ℕ) = d then ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1) else 0)) *
            f (i : ℕ) := by
        have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        rw [upperHalfPrimalOpt_apply]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0, hd0.symm]
        · by_cases hid : (i : ℕ) = d
          · simp [hid, hd0, hev]
          · simp [hi0, hev, hid, (show (i : ℕ) ≠ d + 1 by omega)]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        sum_fin_indicator_two f 1 _ 0 d (Nat.zero_le n) hdn, one_mul]
      simp [hev, hdlt]

/-- Primal objective value of `upperHalfPrimalOpt n d` in the upper-half regime. -/
theorem primalObj_upperHalfPrimalOpt {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    primalObj (upperHalfPrimalOpt n d) =
      if Even d then (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))
      else (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  have hsum := sum_upperHalfPrimalOpt_mul hd1 hdn (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at hsum
  rw [primalObj_def, hsum]
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    rw [eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
    ring
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden : 2 * (d : ℝ) - (n : ℝ) + 1 ≠ 0 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hdlt : d < n
    · simp only [hdlt, ↓reduceIte]
      rw [eq_div_iff hden, add_mul, add_mul, one_mul, div_mul_cancel₀ _ hden,
        div_mul_cancel₀ _ hden]
      ring
    · have hdn_eq : d = n := Nat.le_antisymm hdn (not_lt.mp hdlt)
      have hdR : (d : ℝ) = (n : ℝ) := by exact_mod_cast hdn_eq
      rw [ite_eq_right hdlt, add_zero, eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden,
        hdR]
      ring

/-- Positive-weight support of `upperHalfPrimalOpt n d`: `{d}` when `d` is even or `d = n`, and
`{d, d + 1}` when `d` is odd with `d < n`. -/
theorem upperHalfPrimalOpt_support_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    quasicodeSupport (upperHalfPrimalOpt n d) =
      if Even d ∨ d = n then {d} else {d, d + 1} := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  have hne0 : d ≠ 0 := Nat.ne_of_gt hd1
  ext i
  rw [mem_quasicodeSupport]
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond
    have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hd1 hdn
    simp only [hev, true_or, ↓reduceIte, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hi0, hile, hpos⟩
      rw [upperHalfPrimalOpt_apply] at hpos
      have hi0' : i ≠ 0 := Nat.ne_of_gt hi0
      simp only [hi0', ↓reduceIte, hev] at hpos
      by_contra hid
      simp [hid] at hpos
    · intro rfl
      refine ⟨hd1, hdn, ?_⟩
      rw [upperHalfPrimalOpt_apply]
      simp only [hne0, ↓reduceIte, hev]
      exact div_pos hn_pos hden
  · simp only [hev, ↓reduceIte] at hcond
    have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hd_eq : d = n
    · subst hd_eq
      simp only [or_true, ↓reduceIte, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi0, hile, hpos⟩
        rw [upperHalfPrimalOpt_apply] at hpos
        have hi0' : i ≠ 0 := Nat.ne_of_gt hi0
        have hid1 : i ≠ d + 1 := by omega
        by_contra hid
        rw [ite_eq_right hi0', ite_eq_right hev, ite_eq_right hid, ite_eq_right hid1] at hpos
        exact lt_irrefl 0 hpos
      · rintro rfl
        refine ⟨hd1, le_rfl, ?_⟩
        rw [upperHalfPrimalOpt_apply]
        rw [ite_eq_right hne0, ite_eq_right hev, ite_eq_left rfl]
        exact div_pos (by positivity) hden
    · have hdlt : d < n := lt_of_le_of_ne hdn hd_eq
      simp only [hev, hd_eq, or_self, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi0, hile, hpos⟩
        rw [upperHalfPrimalOpt_apply] at hpos
        have hi0' : i ≠ 0 := Nat.ne_of_gt hi0
        simp only [hi0', ↓reduceIte, hev] at hpos
        by_cases hid : i = d
        · exact Or.inl hid
        · by_cases hid1 : i = d + 1
          · exact Or.inr hid1
          · simp [hid, hid1] at hpos
      · rintro (rfl | rfl)
        · refine ⟨hd1, hdn, ?_⟩
          rw [upperHalfPrimalOpt_apply]
          simp only [hne0, ↓reduceIte, hev]
          exact div_pos (by positivity) hden
        · refine ⟨Nat.succ_pos d, hdlt, ?_⟩
          rw [upperHalfPrimalOpt_apply]
          have hd1ne0 : d + 1 ≠ 0 := Nat.succ_ne_zero d
          have hne : d + 1 ≠ d := by omega
          simp only [hd1ne0, ↓reduceIte, hev, hne]
          have hnd : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
            have h : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdlt
            linarith
          exact div_pos hnd hden

private lemma sum_upperHalfDualOpt_mul {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (f : ℕ → ℝ) :
    ∑ j : Fin (n + 1), upperHalfDualOpt n d j * f (j : ℕ) =
      if Even d then
        f 0 +
          ((2 * (d : ℝ) - (n : ℝ) + 1) /
            ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))) * f 1 +
          (1 / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2))) * f (n - 1)
      else
        f 0 + (1 / (2 * (d : ℝ) - (n : ℝ) + 1)) * f 1 +
          (1 / (2 * (d : ℝ) - (n : ℝ) + 1)) * f n := by
  have hn1 : 1 ≤ n := hd1.trans hdn
  by_cases hev : Even d
  · simp_rw [upperHalfDualOpt_apply]
    simp only [hev, ↓reduceIte]
    rw [sum_fin_indicator_three f 1 _ _ 0 1 (n - 1) (Nat.zero_le n) hn1 (Nat.sub_le n 1),
      one_mul]
  · simp_rw [upperHalfDualOpt_apply]
    simp only [hev, ↓reduceIte]
    rw [sum_fin_indicator_three f 1 _ _ 0 1 n (Nat.zero_le n) hn1 le_rfl, one_mul]

/-- Dual objective value of `upperHalfDualOpt n d` in the upper-half regime. -/
theorem dualObj_upperHalfDualOpt {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    dualObj n (upperHalfDualOpt n d) =
      if Even d then (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))
      else (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  have hn1 : 1 ≤ n := hd1.trans hdn
  rw [dualObj_def, sum_upperHalfDualOpt_mul hd1 hdn (fun j ↦ (n.choose j : ℝ))]
  have hch_pred : (n.choose (n - 1) : ℝ) = (n : ℝ) := by
    rw [← Nat.choose_symm (Nat.sub_le n 1), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, hch_pred]
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden1 : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    have hden2 : 2 * (d : ℝ) - (n : ℝ) + 2 ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    field_simp [hden1, hden2]
    ring
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden : 2 * (d : ℝ) - (n : ℝ) + 1 ≠ 0 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    field_simp [hden]
    ring

end ObjectivesAndSums

/-! ### Primal and Dual Feasibility, Complementary Slackness, and Uniqueness -/

section Optimality

private lemma odd_primal_krawtchouk_int_nonneg {n d j : ℕ} (hdn : d < n)
    (h2d : n ≤ 2 * d) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (0 : ℤ) ≤ (2 * (d : ℤ) - (n : ℤ) + 1) * (n.choose j : ℤ) +
      ((d : ℤ) + 1) * TauCeti.krawtchouk 2 n j d +
      ((n : ℤ) - (d : ℤ)) * TauCeti.krawtchouk 2 n j (d + 1) := by
  have hpos_mul : (0 : ℤ) < (n.choose (d + 1) : ℤ) * ((n : ℤ) + 1) := by
    have hc : 0 < n.choose (d + 1) := Nat.choose_pos hdn
    positivity
  have hbinom1 : ((d : ℤ) + 1) * (n.choose (d + 1) : ℤ) =
      ((n : ℤ) - (d : ℤ)) * (n.choose d : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq n d)
    push_cast [Nat.cast_sub hdn.le] at h
    linarith
  have hbinom2 : ((n : ℤ) + 1) * (n.choose (d + 1) : ℤ) =
      ((n : ℤ) - (d : ℤ)) * ((n + 1).choose (d + 1) : ℤ) := by
    have hpas : ((n + 1).choose (d + 1) : ℤ) = (n.choose d : ℤ) + (n.choose (d + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ n d
    rw [hpas]
    linear_combination hbinom1
  have hrec1 := Krawtchouk.tauCeti_two_reciprocity (n := n) hjn hdn.le
  have hrec2 := Krawtchouk.tauCeti_two_reciprocity (n := n) hjn (hdn : d + 1 ≤ n)
  have hsucc := Krawtchouk.tauCeti_two_succ_n (n := n) (j := d) (i := j) hjn
  have hdk := Krawtchouk.abs_mul_tauCeti_two_le (n := n + 1) (j := d + 1) (i := j)
    (by omega) (by omega) hj1 (by omega)
  have hneg_dk : ((n + 1 : ℕ) : ℤ) - 2 * ((d + 1 : ℕ) : ℤ) ≤ 0 := by omega
  rw [show |((n + 1 : ℕ) : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)| =
      2 * ((d : ℤ) + 1) - ((n : ℤ) + 1) by rw [abs_of_nonpos hneg_dk]; push_cast; ring] at hdk
  have hlow : (0 : ℤ) ≤
      ((n + 1).choose (d + 1) : ℤ) * (2 * ((d : ℤ) + 1) - ((n : ℤ) + 1)) +
        ((n : ℤ) + 1) * TauCeti.krawtchouk 2 (n + 1) (d + 1) j := by
    have hle := mul_le_mul_of_nonneg_left
      (neg_le_abs (TauCeti.krawtchouk 2 (n + 1) (d + 1) j)) (by omega : (0 : ℤ) ≤ (n + 1 : ℕ))
    push_cast at hdk hle
    linarith
  have hnd_nonneg : (0 : ℤ) ≤ ((n : ℤ) - (d : ℤ)) * (n.choose j : ℤ) :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hid :
      (n.choose (d + 1) : ℤ) * ((n : ℤ) + 1) *
        ((2 * (d : ℤ) - (n : ℤ) + 1) * (n.choose j : ℤ) +
          ((d : ℤ) + 1) * TauCeti.krawtchouk 2 n j d +
          ((n : ℤ) - (d : ℤ)) * TauCeti.krawtchouk 2 n j (d + 1)) =
        ((n : ℤ) - (d : ℤ)) * (n.choose j : ℤ) *
          (((n + 1).choose (d + 1) : ℤ) * (2 * ((d : ℤ) + 1) - ((n : ℤ) + 1)) +
            ((n : ℤ) + 1) * TauCeti.krawtchouk 2 (n + 1) (d + 1) j) := by
    calc
      (n.choose (d + 1) : ℤ) * ((n : ℤ) + 1) *
          ((2 * (d : ℤ) - (n : ℤ) + 1) * (n.choose j : ℤ) +
            ((d : ℤ) + 1) * TauCeti.krawtchouk 2 n j d +
            ((n : ℤ) - (d : ℤ)) * TauCeti.krawtchouk 2 n j (d + 1))
        = ((n : ℤ) + 1) * (n.choose (d + 1) : ℤ) * (2 * (d : ℤ) - (n : ℤ) + 1) *
            (n.choose j : ℤ) +
          ((n : ℤ) + 1) * (((d : ℤ) + 1) * (n.choose (d + 1) : ℤ)) *
            TauCeti.krawtchouk 2 n j d +
          ((n : ℤ) + 1) * ((n : ℤ) - (d : ℤ)) *
            ((n.choose (d + 1) : ℤ) * TauCeti.krawtchouk 2 n j (d + 1)) := by ring
      _ = ((n : ℤ) - (d : ℤ)) * (n.choose j : ℤ) *
            (((n + 1).choose (d + 1) : ℤ) * (2 * ((d : ℤ) + 1) - ((n : ℤ) + 1))) +
          ((n : ℤ) + 1) * ((n : ℤ) - (d : ℤ)) *
            ((n.choose d : ℤ) * TauCeti.krawtchouk 2 n j d +
              (n.choose (d + 1) : ℤ) * TauCeti.krawtchouk 2 n j (d + 1)) := by
            rw [hbinom2, hbinom1]; ring
      _ = ((n : ℤ) - (d : ℤ)) * (n.choose j : ℤ) *
            (((n + 1).choose (d + 1) : ℤ) * (2 * ((d : ℤ) + 1) - ((n : ℤ) + 1)) +
              ((n : ℤ) + 1) * TauCeti.krawtchouk 2 (n + 1) (d + 1) j) := by
            rw [hrec1, hrec2, ← mul_add, add_comm (TauCeti.krawtchouk 2 n d j), ← hsucc]; ring
  exact nonneg_of_mul_nonneg_right (hid ▸ mul_nonneg hnd_nonneg hlow) hpos_mul

private lemma upperHalfPrimalOpt_isQuasicode {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    IsQuasicode n d (upperHalfPrimalOpt n d) := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  rw [isQuasicode_iff]
  refine ⟨upperHalfPrimalOpt_zero n d, ?_, ?_, ?_⟩
  · intro i
    rw [upperHalfPrimalOpt_apply]
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0]
    · by_cases hev : Even d
      · simp only [hev, ↓reduceIte] at hcond
        have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
          have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
          linarith
        simp only [hi0, ↓reduceIte, hev]
        split_ifs <;> positivity
      · simp only [hev, ↓reduceIte] at hcond
        have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
          have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
          linarith
        have hnd : (0 : ℝ) ≤ (n : ℝ) - (d : ℝ) := by
          have h : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
          linarith
        simp only [hi0, ↓reduceIte, hev]
        split_ifs
        · exact div_nonneg (by positivity) hden.le
        · exact div_nonneg hnd hden.le
        · exact le_rfl
  · intro i hi1 hid
    rw [upperHalfPrimalOpt_apply]
    have hi0 : (i : ℕ) ≠ 0 := Nat.ne_of_gt hi1
    have hne_d : (i : ℕ) ≠ d := by omega
    have hne_d1 : (i : ℕ) ≠ d + 1 := by omega
    simp [hi0, hne_d, hne_d1]
  · intro j hj1
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    rw [sum_upperHalfPrimalOpt_mul hd1 hdn (fun i ↦ (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ)),
      Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast]
    by_cases hev : Even d
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
        have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      by_cases hjn_eq : (j : ℕ) = n
      · rw [hjn_eq, Nat.choose_self, Nat.cast_one, Krawtchouk.tauCeti_two_self_top hdn,
          hev.neg_one_pow, Int.cast_one, mul_one]
        positivity
      · have hdk := Krawtchouk.tauCeti_two_ge_eval_one_of_two_mul_gt (K := ℝ) hdn hcond hj1
          (by omega : (j : ℕ) ≤ n - 1)
        have hrec := congrArg (Int.cast (R := ℝ))
          (Krawtchouk.tauCeti_two_reciprocity (n := n) hjn hdn)
        push_cast at hrec
        have hcd_pos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hd1 hdn
        have hmul : (n.choose d : ℝ) * ((n.choose (j : ℕ) : ℝ) * ((n : ℝ) - 2 * (d : ℝ))) ≤
            (n.choose d : ℝ) * ((n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn_pos).mp hdk)
            (Nat.cast_nonneg (n.choose (j : ℕ)))
          have h2 : (n.choose (j : ℕ) : ℝ) * ((n.choose d : ℝ) * ((n : ℝ) - 2 * (d : ℝ))) ≤
              (n.choose (j : ℕ) : ℝ) * ((n : ℝ) * (TauCeti.krawtchouk 2 n d (j : ℕ) : ℝ)) :=
            by linarith
          calc
            (n.choose d : ℝ) * ((n.choose (j : ℕ) : ℝ) * ((n : ℝ) - 2 * (d : ℝ)))
              = (n.choose (j : ℕ) : ℝ) * ((n.choose d : ℝ) * ((n : ℝ) - 2 * (d : ℝ))) := by ring
            _ ≤ (n.choose (j : ℕ) : ℝ) * ((n : ℝ) * (TauCeti.krawtchouk 2 n d (j : ℕ) : ℝ)) := h2
            _ = (n : ℝ) * ((n.choose (j : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n d (j : ℕ) : ℝ)) :=
                by ring
            _ = (n.choose d : ℝ) * ((n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ)) := by
                rw [← hrec]; ring
        have hmain : (n.choose (j : ℕ) : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) ≤
            (n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ) :=
          le_of_mul_le_mul_left hmul hcd_pos
        rw [← mul_div_cancel_right₀ (n.choose (j : ℕ) : ℝ) hden.ne', div_mul_eq_mul_div, ← add_div]
        exact div_nonneg (by linarith) hden.le
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
        have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      by_cases hdlt : d < n
      · simp only [hdlt, ↓reduceIte]
        have hR : (0 : ℝ) ≤
            ((2 * (d : ℝ) - (n : ℝ) + 1) * (n.choose (j : ℕ) : ℝ) +
              ((d : ℝ) + 1) * (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ) +
              ((n : ℝ) - (d : ℝ)) * (TauCeti.krawtchouk 2 n (j : ℕ) (d + 1) : ℝ)) := by
          exact_mod_cast odd_primal_krawtchouk_int_nonneg hdlt hcond hj1 hjn
        have hsum :
            (n.choose (j : ℕ) : ℝ) +
              ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1) *
                (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ) +
              ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1) *
                (TauCeti.krawtchouk 2 n (j : ℕ) (d + 1) : ℝ) =
              ((2 * (d : ℝ) - (n : ℝ) + 1) * (n.choose (j : ℕ) : ℝ) +
                ((d : ℝ) + 1) * (TauCeti.krawtchouk 2 n (j : ℕ) d : ℝ) +
                ((n : ℝ) - (d : ℝ)) * (TauCeti.krawtchouk 2 n (j : ℕ) (d + 1) : ℝ)) /
                (2 * (d : ℝ) - (n : ℝ) + 1) := by
          rw [eq_div_iff hden.ne', add_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden.ne',
            div_mul_eq_mul_div, div_mul_cancel₀ _ hden.ne']
          ring
        exact hsum ▸ div_nonneg hR hden.le
      · have hdn_eq : d = n := Nat.le_antisymm hdn (not_lt.mp hdlt)
        simp only [hdlt, ↓reduceIte, add_zero]
        rw [hdn_eq, Krawtchouk.tauCeti_two_eval_self, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast]
        have hcoeff : (((n : ℝ) + 1) / (2 * (n : ℝ) - (n : ℝ) + 1)) = 1 := by
          rw [div_eq_one_iff_eq (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)]
          ring
        rw [hcoeff, one_mul]
        have hch0 : (0 : ℝ) ≤ (n.choose (j : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases Nat.even_or_odd (j : ℕ) with hje | hjo
        · rw [hje.neg_one_pow, one_mul]
          exact add_nonneg hch0 hch0
        · rw [hjo.neg_one_pow, neg_one_mul, add_neg_cancel]

private lemma sum_upperHalfDualOpt_mul_krawtchouk {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), upperHalfDualOpt n d j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
      if Even d then
        if Even (i : ℕ) then (2 * (d : ℝ) - 2 * (i : ℝ)) / (2 * (d : ℝ) - (n : ℝ))
        else (2 * (d : ℝ) + 2 - 2 * (i : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 2)
      else
        if Even (i : ℕ) then (2 * (d : ℝ) + 2 - 2 * (i : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1)
        else (2 * (d : ℝ) - 2 * (i : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  have hn1 : 1 ≤ n := hd1.trans hdn
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  rw [sum_upperHalfDualOpt_mul hd1 hdn (fun j ↦ (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ)),
    Krawtchouk.tauCeti_two_zero, Krawtchouk.tauCeti_two_one hin,
    Krawtchouk.tauCeti_two_pred_left hn1 hin, Krawtchouk.tauCeti_two_self_top hin]
  push_cast
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden1 : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    have hden2 : 2 * (d : ℝ) - (n : ℝ) + 2 ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hiev : Even (i : ℕ)
    · simp only [hiev, ↓reduceIte, hiev.neg_one_pow]
      field_simp [hden1, hden2]; ring
    · have hiodd : Odd (i : ℕ) := Nat.not_even_iff_odd.mp hiev
      simp only [hiev, ↓reduceIte, hiodd.neg_one_pow]
      field_simp [hden1, hden2]; ring
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden : 2 * (d : ℝ) - (n : ℝ) + 1 ≠ 0 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hiev : Even (i : ℕ)
    · simp only [hiev, ↓reduceIte, hiev.neg_one_pow]
      field_simp [hden]; ring
    · have hiodd : Odd (i : ℕ) := Nat.not_even_iff_odd.mp hiev
      simp only [hiev, ↓reduceIte, hiodd.neg_one_pow]
      field_simp [hden]; ring

/-- Strict negativity of the dual constraints of `upperHalfDualOpt n d` for `i ≥ d + 2`, used in
complementary slackness to force `A_i = 0` for `i ≥ d + 2`. -/
theorem sum_upperHalfDualOpt_mul_krawtchouk_lt_zero {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) {i : Fin (n + 1)} (hi : d + 2 ≤ (i : ℕ)) :
    ∑ j : Fin (n + 1),
      upperHalfDualOpt n d j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) < 0 := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  rw [sum_upperHalfDualOpt_mul_krawtchouk hd1 hdn hup i]
  have hid2 : (d : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hi
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 2 := by linarith
    split_ifs
    · exact div_neg_of_neg_of_pos (by linarith) hden1
    · exact div_neg_of_neg_of_pos (by linarith) hden2
  · simp only [hev, ↓reduceIte] at hcond ⊢
    have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    split_ifs <;> exact div_neg_of_neg_of_pos (by linarith) hden

private lemma upperHalfDualOpt_isDelsarteDualFeasible {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    IsDelsarteDualFeasible n d (upperHalfDualOpt n d) := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  rw [isDelsarteDualFeasible_iff]
  refine ⟨upperHalfDualOpt_zero hd1 hdn, ?_, ?_⟩
  · intro j
    rw [upperHalfDualOpt_apply]
    by_cases hev : Even d
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
        have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 2 := by linarith
      have hnum : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by linarith
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
        have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity
  · intro i hid
    rw [sum_upperHalfDualOpt_mul_krawtchouk hd1 hdn hup i]
    by_cases hev : Even d
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
        have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 2 := by linarith
      by_cases hiev : Even (i : ℕ)
      · have hle : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hid
        simp only [hiev, ↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden1.le
      · have hid1 : d + 1 ≤ (i : ℕ) := by
          rcases hev with ⟨a, rfl⟩
          rcases Nat.not_even_iff_odd.mp hiev with ⟨b, hb⟩
          omega
        have hle : (d : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hid1
        simp only [hiev, ↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden2.le
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
        have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      have hdodd : Odd d := Nat.not_even_iff_odd.mp hev
      by_cases hiev : Even (i : ℕ)
      · have hid1 : d + 1 ≤ (i : ℕ) := by
          rcases hdodd with ⟨a, rfl⟩
          rcases hiev with ⟨b, hb⟩
          omega
        have hle : (d : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hid1
        simp only [hiev, ↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      · have hle : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hid
        simp only [hiev, ↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

private lemma sum_quasicode_support_le_succ {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hvan : ∀ i : Fin (n + 1), d + 2 ≤ (i : ℕ) → A i = 0) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 1), A i * f (i : ℕ) =
      f 0 + A ⟨d, Nat.lt_succ_of_le hdn⟩ * f d +
        if hlt : d < n then A ⟨d + 1, Nat.lt_succ_of_le hlt⟩ * f (d + 1) else 0 := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd1
  by_cases hdlt : d < n
  · have hterm (i : Fin (n + 1)) : A i * f (i : ℕ) =
        ((if (i : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (i : ℕ) = d then A ⟨d, Nat.lt_succ_of_le hdn⟩ else 0) +
          (if (i : ℕ) = d + 1 then A ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ else 0)) * f (i : ℕ) := by
      by_cases hi0 : (i : ℕ) = 0
      · rw [show i = 0 from Fin.ext hi0, hA.zero_eq]
        simp [hd0.symm]
      · by_cases hid : (i : ℕ) = d
        · rw [show i = ⟨d, Nat.lt_succ_of_le hdn⟩ from Fin.ext hid]
          change A ⟨d, _⟩ * f d =
            ((if d = 0 then (1 : ℝ) else 0) + (if d = d then A ⟨d, _⟩ else 0) +
              (if d = d + 1 then A ⟨d + 1, _⟩ else 0)) * f d
          rw [ite_eq_right hd0, ite_eq_left rfl, ite_eq_right (by omega)]
          ring
        · by_cases hid1 : (i : ℕ) = d + 1
          · rw [show i = ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ from Fin.ext hid1]
            change A ⟨d + 1, _⟩ * f (d + 1) =
              ((if d + 1 = 0 then (1 : ℝ) else 0) + (if d + 1 = d then A ⟨d, _⟩ else 0) +
                (if d + 1 = d + 1 then A ⟨d + 1, _⟩ else 0)) * f (d + 1)
            rw [ite_eq_right (Nat.succ_ne_zero d), ite_eq_right (by omega), ite_eq_left rfl]
            ring
          · have hzero : A i = 0 := by
              by_cases hlt : (i : ℕ) < d
              · exact hA.eq_zero_of_lt (Nat.pos_of_ne_zero hi0) hlt
              · exact hvan i (by omega)
            simp [hi0, hid, hid1, hzero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      sum_fin_indicator_three f 1 _ _ 0 d (d + 1) (Nat.zero_le n) hdn hdlt, one_mul]
    simp [hdlt]
  · have hterm (i : Fin (n + 1)) : A i * f (i : ℕ) =
        ((if (i : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (i : ℕ) = d then A ⟨d, Nat.lt_succ_of_le hdn⟩ else 0)) * f (i : ℕ) := by
      have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
      by_cases hi0 : (i : ℕ) = 0
      · rw [show i = 0 from Fin.ext hi0, hA.zero_eq]
        simp [hd0.symm]
      · by_cases hid : (i : ℕ) = d
        · rw [show i = ⟨d, Nat.lt_succ_of_le hdn⟩ from Fin.ext hid]
          change A ⟨d, _⟩ * f d =
            ((if d = 0 then (1 : ℝ) else 0) + (if d = d then A ⟨d, _⟩ else 0)) * f d
          rw [ite_eq_right hd0, ite_eq_left rfl]
          ring
        · have hzero : A i = 0 := hA.eq_zero_of_lt (Nat.pos_of_ne_zero hi0) (by omega)
          simp [hi0, hid, hzero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      sum_fin_indicator_two f 1 _ 0 d (Nat.zero_le n) hdn, one_mul]
    simp [hdlt]

private lemma eq_upperHalfPrimalOpt_of_eq {n d : ℕ} (hdn : d ≤ n)
    {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hvan : ∀ i : Fin (n + 1), d + 2 ≤ (i : ℕ) → A i = 0)
    (hAd : A ⟨d, Nat.lt_succ_of_le hdn⟩ = upperHalfPrimalOpt n d ⟨d, Nat.lt_succ_of_le hdn⟩)
    (hAd1 : ∀ hlt : d < n,
      A ⟨d + 1, Nat.lt_succ_of_le hlt⟩ = upperHalfPrimalOpt n d ⟨d + 1, Nat.lt_succ_of_le hlt⟩) :
    A = upperHalfPrimalOpt n d := by
  ext i
  by_cases hi0 : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext hi0, hA.zero_eq, upperHalfPrimalOpt_zero]
  · by_cases hid : (i : ℕ) = d
    · rw [show i = ⟨d, Nat.lt_succ_of_le hdn⟩ from Fin.ext hid, hAd]
    · by_cases hid1 : (i : ℕ) = d + 1
      · have hlt : d < n := by have := i.isLt; omega
        rw [show i = ⟨d + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext hid1, hAd1 hlt]
      · have hzero : A i = 0 := by
          by_cases hlt : (i : ℕ) < d
          · exact hA.eq_zero_of_lt (Nat.pos_of_ne_zero hi0) hlt
          · exact hvan i (by omega)
        rw [hzero, upperHalfPrimalOpt_apply]
        simp [hi0, hid, hid1]

private lemma upperHalf_primal_unique {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) {A : Fin (n + 1) → ℝ}
    (hA_opt : IsPrimalOptimal n d A) :
    A = upperHalfPrimalOpt n d := by
  have hcond := (upper_half_cond_iff hdn).mp hup
  have hP := upperHalfPrimalOpt_isQuasicode hd1 hdn hup
  have hD := upperHalfDualOpt_isDelsarteDualFeasible hd1 hdn hup
  have hPopt := isPrimalOptimal_of_dual hP hD
    ((primalObj_upperHalfPrimalOpt hd1 hdn hup).trans (dualObj_upperHalfDualOpt hd1 hdn hup).symm)
  have heq_opt : primalObj A = dualObj n (upperHalfDualOpt n d) := by
    rw [hA_opt.primalObj_eq_optimalValue, ← hPopt.primalObj_eq_optimalValue,
      primalObj_upperHalfPrimalOpt hd1 hdn hup, dualObj_upperHalfDualOpt hd1 hdn hup]
  obtain ⟨hcsA, hcsc⟩ := (complementary_slackness_iff hA_opt.isQuasicode hD).mp heq_opt
  have hvan : ∀ i : Fin (n + 1), d + 2 ≤ (i : ℕ) → A i = 0 := fun i hi ↦ by
    rcases (hA_opt.isQuasicode.nonneg i).eq_or_lt with h0 | hpos
    · exact h0.symm
    · have hsum0 := hcsA i (by omega) hpos
      have hlt0 := sum_upperHalfDualOpt_mul_krawtchouk_lt_zero hd1 hdn hup hi
      linarith
  have hn1 : 1 ≤ n := hd1.trans hdn
  let j1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn1⟩
  have hsum_j1 : ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n 1 (i : ℕ) : ℝ) = 0 := by
    refine hcsc j1 le_rfl ?_
    rw [upperHalfDualOpt_apply]
    by_cases hev : Even d
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
        have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      have hnum : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by linarith
      have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 2 := by linarith
      have hpos1 : (0 : ℝ) < (2 * (d : ℝ) - (n : ℝ) + 1) /
          ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2)) := by positivity
      have hnonneg2 : (0 : ℝ) ≤ if (1 : ℕ) = n - 1 then
          1 / ((2 * (d : ℝ) - (n : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 2)) else 0 := by
        split_ifs <;> positivity
      have hj1v : (j1 : ℕ) = 1 := rfl
      simp only [hj1v, Nat.one_ne_zero, ↓reduceIte, zero_add]
      linarith
    · simp only [hev, ↓reduceIte] at hcond ⊢
      have hden : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
        have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
        linarith
      have hpos1 : (0 : ℝ) < 1 / (2 * (d : ℝ) - (n : ℝ) + 1) := by positivity
      have hnonneg2 : (0 : ℝ) ≤ if (1 : ℕ) = n then 1 / (2 * (d : ℝ) - (n : ℝ) + 1) else 0 := by
        split_ifs <;> positivity
      have hj1v : (j1 : ℕ) = 1 := rfl
      simp only [hj1v, Nat.one_ne_zero, ↓reduceIte, zero_add]
      linarith
  rw [sum_quasicode_support_le_succ hd1 hdn hA_opt.isQuasicode hvan
    (fun k ↦ (TauCeti.krawtchouk 2 n 1 k : ℝ)), Krawtchouk.tauCeti_two_one (Nat.zero_le n),
    Krawtchouk.tauCeti_two_one hdn] at hsum_j1
  push_cast at hsum_j1
  by_cases hev : Even d
  · simp only [hev, ↓reduceIte] at hcond
    have hden : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hdlt : d < n
    · have hn3 : 3 ≤ n := by rcases hev with ⟨k, rfl⟩; omega
      let jn1 : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩
      have hcn1 : 0 < upperHalfDualOpt n d jn1 := by
        rw [upperHalfDualOpt_apply, ite_eq_left hev]
        have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
          have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
          linarith
        have hnum : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by linarith
        have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 2 := by linarith
        have h0 : (jn1 : ℕ) ≠ 0 := by simp [jn1]; omega
        have h1 : (jn1 : ℕ) ≠ 1 := by simp [jn1]; omega
        have h2 : (jn1 : ℕ) = n - 1 := rfl
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        positivity
      have hsum_jn1 := hcsc jn1 (by simp [jn1]; omega) hcn1
      rw [sum_quasicode_support_le_succ hd1 hdn hA_opt.isQuasicode hvan
        (fun k ↦ (TauCeti.krawtchouk 2 n (n - 1) k : ℝ))] at hsum_jn1
      simp only [hdlt, ↓reduceDIte, Krawtchouk.tauCeti_two_pred_left hn1 (Nat.zero_le n),
        Krawtchouk.tauCeti_two_pred_left hn1 hdn,
        Krawtchouk.tauCeti_two_pred_left hn1 hdlt] at hsum_jn1
      push_cast at hsum_jn1
      simp only [Nat.succ_eq_add_one, hev.neg_one_pow, (hev.add_one).neg_one_pow] at hsum_jn1
      simp only [hdlt, ↓reduceDIte, Krawtchouk.tauCeti_two_one hdlt] at hsum_j1
      push_cast at hsum_j1
      have hAd1 : A ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ = 0 := by
        have hdiff : ((n : ℝ) - 2 * ((d : ℝ) + 1)) * A ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ = 0 := by
          linarith
        have hnz : (n : ℝ) - 2 * ((d : ℝ) + 1) ≠ 0 := by
          have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcond
          linarith
        exact (mul_eq_zero.mp hdiff).resolve_left hnz
      have hAd : A ⟨d, Nat.lt_succ_of_le hdn⟩ = (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) := by
        rw [hAd1, zero_mul, add_zero] at hsum_j1
        exact eq_div_of_mul_eq hden (by linarith)
      refine eq_upperHalfPrimalOpt_of_eq hdn hA_opt.isQuasicode hvan ?_ fun hlt ↦ ?_
      · rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.ne_of_gt hd1), ite_eq_left hev,
          ite_eq_left rfl, hAd]
      · rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.succ_ne_zero d), ite_eq_left hev,
          ite_eq_right (show d + 1 ≠ d by omega), hAd1]
    · have hdn_eq : d = n := Nat.le_antisymm hdn (not_lt.mp hdlt)
      simp only [hdlt, ↓reduceDIte, add_zero] at hsum_j1
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
      have hdR : (d : ℝ) = (n : ℝ) := by exact_mod_cast hdn_eq
      have hAn : A ⟨d, Nat.lt_succ_of_le hdn⟩ = 1 := by
        have hprod : (n : ℝ) * (1 - A ⟨d, Nat.lt_succ_of_le hdn⟩) = 0 := by
          rw [hdR] at hsum_j1
          linarith
        linarith [(mul_eq_zero.mp hprod).resolve_left hnz]
      refine eq_upperHalfPrimalOpt_of_eq hdn hA_opt.isQuasicode hvan ?_ fun hlt ↦ absurd hlt hdlt
      rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.ne_of_gt hd1), ite_eq_left hev,
        ite_eq_left rfl, hAn, eq_div_iff hden, hdR]
      ring
  · simp only [hev, ↓reduceIte] at hcond
    have hdodd : Odd d := Nat.not_even_iff_odd.mp hev
    have hden : 2 * (d : ℝ) - (n : ℝ) + 1 ≠ 0 := by
      have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
      linarith
    by_cases hdlt : d < n
    · have hn2 : 2 ≤ n := by omega
      let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hcn : 0 < upperHalfDualOpt n d jn := by
        rw [upperHalfDualOpt_apply, ite_eq_right hev]
        have hdenpos : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by
          have h : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcond
          linarith
        have h0 : (jn : ℕ) ≠ 0 := by simp [jn]; omega
        have h1 : (jn : ℕ) ≠ 1 := by simp [jn]; omega
        have h2 : (jn : ℕ) = n := rfl
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        positivity
      have hsum_jn := hcsc jn hn1 hcn
      rw [sum_quasicode_support_le_succ hd1 hdn hA_opt.isQuasicode hvan
        (fun k ↦ (TauCeti.krawtchouk 2 n n k : ℝ))] at hsum_jn
      simp only [hdlt, ↓reduceDIte, Krawtchouk.tauCeti_two_self_top (Nat.zero_le n),
        Krawtchouk.tauCeti_two_self_top hdn, Krawtchouk.tauCeti_two_self_top hdlt] at hsum_jn
      push_cast at hsum_jn
      simp only [Nat.succ_eq_add_one, hdodd.neg_one_pow, (hdodd.add_one).neg_one_pow] at hsum_jn
      simp only [hdlt, ↓reduceDIte, Krawtchouk.tauCeti_two_one hdlt] at hsum_j1
      push_cast at hsum_j1
      have hAd_rel : A ⟨d, Nat.lt_succ_of_le hdn⟩ = A ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ + 1 := by
        linarith
      have hAd1 : A ⟨d + 1, Nat.lt_succ_of_le hdlt⟩ =
          ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
        rw [hAd_rel] at hsum_j1
        exact eq_div_of_mul_eq hden (by linarith)
      have hAd : A ⟨d, Nat.lt_succ_of_le hdn⟩ =
          ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
        rw [hAd_rel, hAd1, eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
        ring
      refine eq_upperHalfPrimalOpt_of_eq hdn hA_opt.isQuasicode hvan ?_ fun _ ↦ ?_
      · rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.ne_of_gt hd1), ite_eq_right hev,
          ite_eq_left rfl, hAd]
      · rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.succ_ne_zero d), ite_eq_right hev,
          ite_eq_right (show d + 1 ≠ d by omega), ite_eq_left rfl, hAd1]
    · have hdn_eq : d = n := Nat.le_antisymm hdn (not_lt.mp hdlt)
      simp only [hdlt, ↓reduceDIte, add_zero] at hsum_j1
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
      have hdR : (d : ℝ) = (n : ℝ) := by exact_mod_cast hdn_eq
      have hAn : A ⟨d, Nat.lt_succ_of_le hdn⟩ = 1 := by
        have hprod : (n : ℝ) * (1 - A ⟨d, Nat.lt_succ_of_le hdn⟩) = 0 := by
          rw [hdR] at hsum_j1
          linarith
        linarith [(mul_eq_zero.mp hprod).resolve_left hnz]
      refine eq_upperHalfPrimalOpt_of_eq hdn hA_opt.isQuasicode hvan ?_ fun hlt ↦ absurd hlt hdlt
      rw [upperHalfPrimalOpt_apply, ite_eq_right (Nat.ne_of_gt hd1), ite_eq_right hev,
        ite_eq_left rfl, hAn, eq_div_iff hden, hdR]
      ring

/-- **Upper-half uniqueness theorem** for the Delsarte linear program: whenever `1 ≤ d ≤ n`
and `n - d < 2 * ((d + 1) / 2)`, `upperHalfPrimalOpt n d` is the unique primal optimal quasicode
and `upperHalfDualOpt n d` is dual optimal. -/
theorem unique_optimum_upper_half {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    IsPrimalOptimal n d (upperHalfPrimalOpt n d) ∧
      IsDualOptimal n d (upperHalfDualOpt n d) ∧
      (∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n d A → A = upperHalfPrimalOpt n d) ∧
      HasUniquePrimalOptimum n d := by
  have hP := upperHalfPrimalOpt_isQuasicode hd1 hdn hup
  have hD := upperHalfDualOpt_isDelsarteDualFeasible hd1 hdn hup
  have heq : primalObj (upperHalfPrimalOpt n d) = dualObj n (upperHalfDualOpt n d) :=
    (primalObj_upperHalfPrimalOpt hd1 hdn hup).trans
      (dualObj_upperHalfDualOpt hd1 hdn hup).symm
  have hPopt := isPrimalOptimal_of_dual hP hD heq
  have hDopt := isDualOptimal_of_primal hP hD heq
  have huniq : ∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n d A → A = upperHalfPrimalOpt n d :=
    fun _ hA ↦ upperHalf_primal_unique hd1 hdn hup hA
  refine ⟨hPopt, hDopt, huniq, ?_⟩
  rw [hasUniquePrimalOptimum_def]
  exact ⟨upperHalfPrimalOpt n d, hPopt, fun A hA ↦ huniq A hA⟩

/-- Exact closed-form optimal objective value of the `(n, d)` Delsarte linear program in the
upper-half regime `n - d < 2 * ((d + 1) / 2)`. -/
theorem optimalValue_upper_half {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) :
    optimalValue n d =
      if Even d then (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))
      else (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
  have hopt := (unique_optimum_upper_half hd1 hdn hup).1
  rw [← hopt.primalObj_eq_optimalValue, primalObj_upperHalfPrimalOpt hd1 hdn hup]

end Optimality

end Papers.arxiv_2204_06090
