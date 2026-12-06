/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Logic.Relation

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The Glaisher Bijection and Base-$k$ Dissection

Formalization of Section 2 (The Glaisher bijection, lines 139–200) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`
(`main.tex`).

We develop the unique factorization `j = i * k ^ u` with `¬ k ∣ i` (`factorBasePow`), finite
base-`k` digit reconstruction and uniqueness, the invariant `glaisherBasisSum`, the explicit
bijection `glaisherBijection` between `restricted n (¬ k ∣ ·)` and `countRestricted n k` for every
`0 < k` with closed-form frequency formulas, and termination, step-count bounds,
`glaisherBasisSum` invariance, and confluence for both `PhiStep` and `PhiInvStep`.

## Main declarations

* `Papers.arxiv_2207_12366.factorBasePow`,
  `Papers.arxiv_2207_12366.factorBasePow_fst_mul_pow`,
  `Papers.arxiv_2207_12366.factorBasePow_fst_pos`,
  `Papers.arxiv_2207_12366.not_dvd_factorBasePow_fst`,
  `Papers.arxiv_2207_12366.factorBasePow_unique`,
  `Papers.arxiv_2207_12366.factorBasePow_mul_pow`.
* `Papers.arxiv_2207_12366.sum_div_pow_mod_mul_pow`,
  `Papers.arxiv_2207_12366.sum_digits_lt_pow`,
  `Papers.arxiv_2207_12366.div_pow_mod_sum_digits`,
  `Papers.arxiv_2207_12366.sum_digits_injOn`,
  `Papers.arxiv_2207_12366.glaisherBasisSum`,
  `Papers.arxiv_2207_12366.glaisherBasisSum_of_mem_restricted`,
  `Papers.arxiv_2207_12366.div_pow_mod_glaisherBasisSum`.
* `Papers.arxiv_2207_12366.glaisherMap`, `Papers.arxiv_2207_12366.glaisherInv`,
  `Papers.arxiv_2207_12366.glaisherBijection`,
  `Papers.arxiv_2207_12366.count_glaisherBijection_apply`,
  `Papers.arxiv_2207_12366.count_glaisherBijection_symm_of_not_dvd`,
  `Papers.arxiv_2207_12366.count_glaisherBijection_symm_of_dvd`,
  `Papers.arxiv_2207_12366.glaisherOddsDistinctsEquiv`,
  `Papers.arxiv_2207_12366.count_glaisherOddsDistinctsEquiv`,
  `Papers.arxiv_2207_12366.card_restricted_eq_card_countRestricted_bijective`.
* `Papers.arxiv_2207_12366.phiStep`, `Papers.arxiv_2207_12366.PhiStep`,
  `Papers.arxiv_2207_12366.phiStep_iff`, `Papers.arxiv_2207_12366.PhiSteps`,
  `Papers.arxiv_2207_12366.phiSteps_step_bound`,
  `Papers.arxiv_2207_12366.phiStep_glaisherBasisSum`, `Papers.arxiv_2207_12366.wf_phiStep`,
  `Papers.arxiv_2207_12366.exists_phiSteps_terminating`,
  `Papers.arxiv_2207_12366.phiStep_confluent`, `Papers.arxiv_2207_12366.phiSteps_confluent`.
* `Papers.arxiv_2207_12366.phiInvStep`, `Papers.arxiv_2207_12366.PhiInvStep`,
  `Papers.arxiv_2207_12366.phiInvStep_iff`, `Papers.arxiv_2207_12366.PhiInvSteps`,
  `Papers.arxiv_2207_12366.phiInvSteps_step_bound`,
  `Papers.arxiv_2207_12366.phiInvStep_glaisherBasisSum`,
  `Papers.arxiv_2207_12366.wf_phiInvStep`,
  `Papers.arxiv_2207_12366.exists_phiInvSteps_terminating`,
  `Papers.arxiv_2207_12366.phiInvStep_confluent`,
  `Papers.arxiv_2207_12366.phiInvSteps_confluent`.
* `Papers.arxiv_2207_12366.glaisherBijection_one_zero`,
  `Papers.arxiv_2207_12366.restricted_one_eq_empty`,
  `Papers.arxiv_2207_12366.countRestricted_one_eq_empty`,
  `Papers.arxiv_2207_12366.glaisherBijection_two_ones_six`,
  `Papers.arxiv_2207_12366.phiSteps_three_example`,
  `Papers.arxiv_2207_12366.phiInvSteps_three_example`,
  `Papers.arxiv_2207_12366.glaisherBijection_three_example`,
  `Papers.arxiv_2207_12366.glaisher_not_hold_zero`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:Glaisherbijection}`, lines 139–200) of
`main.tex`:

* Lines 146–148 ($\Phi_k$, $k = 1$): `glaisherMap`, `glaisherInv`, `glaisherBijection`,
  `glaisherBijection_one_zero`, `restricted_one_eq_empty`, `countRestricted_one_eq_empty`.
* Lines 150–156 (`\label{eq:sub}`, forward algorithm, confluence): `phiStep`,
  `PhiStep`, `PhiSteps`, `not_exists_phiStep_iff`, `exists_phiSteps_terminating`,
  `phiStep_confluent`, `phiSteps_confluent`.
* Lines 158–165 (inverse algorithm, termination, confluence): `phiInvStep`, `PhiInvStep`,
  `PhiInvSteps`, `not_exists_phiInvStep_iff`, `exists_phiInvSteps_terminating`,
  `phiInvStep_confluent`, `phiInvSteps_confluent`.
* Lines 170–172 ($S_i(t)$, $j = i \cdot k^u$): `factorBasePow`, `factorBasePow_unique`,
  `glaisherBasisSum`, `glaisherBasisSum_of_mem_restricted`.
* Lines 174–193 (`\label{eq:stept}`, $S_i(t)$ invariance, step bound): `phiStep_count_self`,
  `phiStep_count_mul`, `phiStep_count_of_ne`, `phiStep_glaisherBasisSum`,
  `phiSteps_glaisherBasisSum`, `phiSteps_card`, `phiSteps_step_bound`.
* Lines 194–199 (base-$k$ frequencies): `count_glaisherBijection_apply`,
  `count_glaisherBijection_symm_of_not_dvd`, `count_glaisherBijection_symm_of_dvd`,
  `card_restricted_eq_card_countRestricted_bijective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition

/-! ### Private Multiset and Arithmetic Helpers -/

private theorem mem_finset_sum_multiset {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (b : β) : b ∈ ∑ x ∈ s, f x ↔ ∃ x ∈ s, b ∈ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    exact ⟨by rintro (hb | ⟨x, hx, hbx⟩); exacts [⟨a, by simp, hb⟩, ⟨x, by simp [hx], hbx⟩],
      by rintro ⟨x, hx, hbx⟩; rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        [exact Or.inl hbx; exact Or.inr ⟨x, hxs, hbx⟩]⟩

private theorem count_finset_sum_multiset {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Multiset β) (b : β) : (∑ x ∈ s, f x).count b = ∑ x ∈ s, (f x).count b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

private theorem sum_finset_sum_multiset {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ x ∈ s, f x).sum = ∑ x ∈ s, (f x).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

private theorem count_mul_le_sum {n i : ℕ} (p : Partition n) : p.parts.count i * i ≤ n := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count i)))
  have hs := congrArg Multiset.sum ht
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs; omega

private theorem count_le_weight {n i : ℕ} (hi : 0 < i) (p : Partition n) :
    p.parts.count i ≤ n :=
  (Nat.le_mul_of_pos_right _ hi).trans (count_mul_le_sum p)

private theorem lt_pow_succ_of_le {k n S : ℕ} (hk : 2 ≤ k) (hS : S ≤ n) : S < k ^ (n + 1) :=
  (Nat.lt_succ_of_le hS).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk (n + 1)))

private theorem restricted_one_parts_eq_zero {n : ℕ} {p : Partition n}
    (hp : p ∈ restricted n (¬ 1 ∣ ·)) : p.parts = 0 := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦ (hp i hi) (one_dvd i)

private theorem countRestricted_one_parts_eq_zero {n : ℕ} {μ : Partition n}
    (hμ : μ ∈ countRestricted n 1) : μ.parts = 0 := by
  simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
  exact Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦
    by have := Multiset.count_pos.mpr hi; have := hμ i hi; omega

private theorem ofList_parts_eq {n : ℕ} (l : List ℕ) (hl : (l : Multiset ℕ).sum = n)
    (hpos : ∀ i ∈ l, 0 < i) : (Partition.ofSums n (l : Multiset ℕ) hl).parts = l := by
  simp only [Partition.ofSums_parts]
  exact Multiset.filter_eq_self.mpr fun i hi ↦ (hpos i (Multiset.mem_coe.mp hi)).ne'

private theorem sum_range_mul_pow_succ (k M : ℕ) (c : ℕ → ℕ) :
    ∑ h ∈ Finset.range M, c (h + 1) * k ^ (h + 1) =
      k * ∑ h ∈ Finset.range M, c (h + 1) * k ^ h := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [pow_succ', Nat.mul_left_comm]

/-! ### Unique Factorization into `i * k ^ u` with `¬ k ∣ i` -/

/-- Factorizes a positive integer `j` in base `k ≥ 2` as `(i, u)` with `¬ k ∣ i` and
`i * k ^ u = j`, returning `(j, 0)` when `k < 2` or `j = 0`. -/
@[expose] def factorBasePow (k j : ℕ) : ℕ × ℕ :=
  if hk : 2 ≤ k then
    if hj : 0 < j then
      if k ∣ j then
        let res := factorBasePow k (j / k)
        (res.1, res.2 + 1)
      else (j, 0)
    else (j, 0)
  else (j, 0)
termination_by j
decreasing_by exact Nat.div_lt_self hj hk

/-- Base-case evaluation of `Papers.arxiv_2207_12366.factorBasePow` when `k < 2`. -/
theorem factorBasePow_of_lt_two {k : ℕ} (hk : k < 2) (j : ℕ) : factorBasePow k j = (j, 0) := by
  rw [factorBasePow]; split_ifs <;> first | rfl | omega

/-- Base-case evaluation of `Papers.arxiv_2207_12366.factorBasePow` at `j = 0`. -/
@[simp]
theorem factorBasePow_zero (k : ℕ) : factorBasePow k 0 = (0, 0) := by
  rw [factorBasePow]; split_ifs <;> simp_all

/-- Evaluation of `Papers.arxiv_2207_12366.factorBasePow` when `¬ k ∣ j`. -/
theorem factorBasePow_of_not_dvd {k j : ℕ} (hd : ¬ k ∣ j) : factorBasePow k j = (j, 0) := by
  rw [factorBasePow]; split_ifs <;> rfl

/-- Recursive step of `Papers.arxiv_2207_12366.factorBasePow` when `2 ≤ k`, `0 < j`, and
`k ∣ j`. -/
theorem factorBasePow_of_dvd {k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hd : k ∣ j) :
    factorBasePow k j = ((factorBasePow k (j / k)).1, (factorBasePow k (j / k)).2 + 1) := by
  rw [factorBasePow]; split_ifs; rfl

/-- Reconstructing `j` from `factorBasePow k j`: `i * k ^ u = j` unconditionally. -/
@[simp]
theorem factorBasePow_fst_mul_pow (k j : ℕ) :
    (factorBasePow k j).1 * k ^ (factorBasePow k j).2 = j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hk : 2 ≤ k
    · by_cases hj : 0 < j
      · by_cases hd : k ∣ j
        · rw [factorBasePow_of_dvd hk hj hd]; dsimp only
          rw [pow_succ, ← mul_assoc, ih (j / k) (Nat.div_lt_self hj hk), Nat.div_mul_cancel hd]
        · simp [factorBasePow_of_not_dvd hd]
      · obtain rfl : j = 0 := Nat.eq_zero_of_not_pos hj; simp
    · simp [factorBasePow_of_lt_two (Nat.lt_of_not_ge hk)]

/-- The cofactor `(factorBasePow k j).1` is positive whenever `0 < j`. -/
theorem factorBasePow_fst_pos {k j : ℕ} (hj : 0 < j) : 0 < (factorBasePow k j).1 := by
  have hmul := factorBasePow_fst_mul_pow k j
  exact Nat.pos_of_ne_zero fun hz ↦ by rw [hz, zero_mul] at hmul; omega

/-- The cofactor `(factorBasePow k j).1` is at most `j`. -/
theorem factorBasePow_fst_le (k j : ℕ) : (factorBasePow k j).1 ≤ j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [factorBasePow_of_lt_two (by decide : 0 < 2)]
  · exact (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hk)).trans_eq
      (factorBasePow_fst_mul_pow k j)

/-- For `2 ≤ k` and `0 < j`, `k` does not divide `(factorBasePow k j).1`. -/
theorem not_dvd_factorBasePow_fst {k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) :
    ¬ k ∣ (factorBasePow k j).1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hd : k ∣ j
    · rw [factorBasePow_of_dvd hk hj hd]
      exact ih (j / k) (Nat.div_lt_self hj hk) (Nat.div_pos (Nat.le_of_dvd hj hd) (by omega))
    · rwa [factorBasePow_of_not_dvd hd]

/-- **Uniqueness of base-`k` factorization**: for `0 < k`, if `i₁ * k ^ u₁ = i₂ * k ^ u₂` with
`¬ k ∣ i₁` and `¬ k ∣ i₂`, then `i₁ = i₂` and `u₁ = u₂`. -/
theorem factorBasePow_unique {k i₁ u₁ i₂ u₂ : ℕ} (hk : 0 < k)
    (h : i₁ * k ^ u₁ = i₂ * k ^ u₂) (hi₁ : ¬ k ∣ i₁) (hi₂ : ¬ k ∣ i₂) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  induction u₁ generalizing u₂ with
  | zero =>
    cases u₂ with
    | zero => simpa using h
    | succ u₂ =>
      exfalso; apply hi₁; rw [pow_zero, mul_one] at h
      rw [h, pow_succ, ← mul_assoc]; exact dvd_mul_left k _
  | succ u₁ ih =>
    cases u₂ with
    | zero =>
      exfalso; apply hi₂; rw [pow_zero, mul_one] at h
      rw [← h, pow_succ, ← mul_assoc]; exact dvd_mul_left k _
    | succ u₂ =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      obtain ⟨rfl, rfl⟩ := ih (Nat.mul_right_cancel hk h); exact ⟨rfl, rfl⟩

/-- `factorBasePow k (i * k ^ u) = (i, u)` whenever `2 ≤ k` and `¬ k ∣ i`. -/
theorem factorBasePow_mul_pow {k i : ℕ} (hk : 2 ≤ k) (hi : ¬ k ∣ i) (u : ℕ) :
    factorBasePow k (i * k ^ u) = (i, u) := by
  have hipos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hi (h0 ▸ dvd_zero k)
  have huniq := factorBasePow_unique (by omega) (factorBasePow_fst_mul_pow k (i * k ^ u))
    (not_dvd_factorBasePow_fst hk (Nat.mul_pos hipos (Nat.pow_pos (by omega)))) hi
  exact Prod.ext huniq.1 huniq.2

/-- Multiplying `j > 0` by `k ≥ 2` increments the exponent in `factorBasePow k`. -/
theorem factorBasePow_mul_right {k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) :
    factorBasePow k (j * k) = ((factorBasePow k j).1, (factorBasePow k j).2 + 1) := by
  rw [factorBasePow_of_dvd hk (Nat.mul_pos hj (by omega)) (dvd_mul_left k j),
    Nat.mul_div_cancel _ (by omega)]

/-! ### Finite Base-`k` Digit Reconstruction and `glaisherBasisSum` -/

/-- Base-`k` reconstruction from quotients and remainders: if `S < k ^ N`, then
`∑ h ∈ Finset.range N, ((S / k ^ h) % k) * k ^ h = S`. -/
theorem sum_div_pow_mod_mul_pow {k N S : ℕ} (hS : S < k ^ N) :
    ∑ h ∈ Finset.range N, ((S / k ^ h) % k) * k ^ h = S := by
  induction N generalizing S with
  | zero => rw [pow_zero] at hS; simp [Nat.lt_one_iff.mp hS]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hdiv : S / k < k ^ N := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hS)
    have hshift : ∑ h ∈ Finset.range N, ((S / k ^ (h + 1)) % k) * k ^ (h + 1) =
        k * ∑ h ∈ Finset.range N, (((S / k) / k ^ h) % k) * k ^ h := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_left_comm]
    rw [hshift, ih hdiv, pow_zero, Nat.div_one, mul_one]; exact Nat.div_add_mod S k

/-- Any finite base-`k` digit sum `∑ h ∈ range N, c h * k ^ h` with `c h < k` is `< k ^ N`. -/
theorem sum_digits_lt_pow {k N : ℕ} {c : ℕ → ℕ} (hc : ∀ h < N, c h < k) :
    ∑ h ∈ Finset.range N, c h * k ^ h < k ^ N := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ', sum_range_mul_pow_succ, pow_zero, mul_one, pow_succ']
    have ih' := ih (c := fun h ↦ c (h + 1)) fun h hh ↦ hc (h + 1) (Nat.succ_lt_succ hh)
    calc k * ∑ h ∈ Finset.range N, c (h + 1) * k ^ h + c 0
        < k * ∑ h ∈ Finset.range N, c (h + 1) * k ^ h + k :=
          Nat.add_lt_add_left (hc 0 (Nat.succ_pos N)) _
      _ = k * (∑ h ∈ Finset.range N, c (h + 1) * k ^ h + 1) := (Nat.mul_succ _ _).symm
      _ ≤ k * k ^ N := Nat.mul_le_mul_left k ih'

/-- Extracting the `u`-th base-`k` digit from a finite base-`k` digit sum when `u < N`. -/
theorem div_pow_mod_sum_digits {k N u : ℕ} (hk : 0 < k) {c : ℕ → ℕ}
    (hc : ∀ h < N, c h < k) (hu : u < N) :
    ((∑ h ∈ Finset.range N, c h * k ^ h) / k ^ u) % k = c u := by
  induction u generalizing N c with
  | zero =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hu)
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one, sum_range_mul_pow_succ,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hc 0 (Nat.succ_pos M))]
  | succ u ih =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hu)
    rw [Finset.sum_range_succ', pow_zero, mul_one, sum_range_mul_pow_succ]
    have hdiv_step : (k * ∑ h ∈ Finset.range M, c (h + 1) * k ^ h + c 0) / k ^ (u + 1) =
        (∑ h ∈ Finset.range M, c (h + 1) * k ^ h) / k ^ u := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hk,
        Nat.div_eq_of_lt (hc 0 (Nat.succ_pos M)), add_zero]
    rw [hdiv_step]
    exact ih (fun h hh ↦ hc (h + 1) (Nat.succ_lt_succ hh)) (Nat.lt_of_succ_lt_succ hu)

/-- For `N ≤ u`, dividing a length-`N` base-`k` digit sum by `k ^ u` gives `0`. -/
theorem div_pow_mod_sum_digits_of_le {k N u : ℕ} (hk : 0 < k) {c : ℕ → ℕ}
    (hc : ∀ h < N, c h < k) (hu : N ≤ u) :
    ((∑ h ∈ Finset.range N, c h * k ^ h) / k ^ u) % k = 0 := by
  rw [Nat.div_eq_of_lt ((sum_digits_lt_pow hc).trans_le (Nat.pow_le_pow_right hk hu)),
    Nat.zero_mod]

/-- **Uniqueness of finite base-`k` digit expansions**: equal length-`N` base-`k` expansions with
digits `< k` have equal digits at every `h < N`. -/
theorem sum_digits_injOn {k N : ℕ} (hk : 0 < k) {c₁ c₂ : ℕ → ℕ}
    (hc₁ : ∀ h < N, c₁ h < k) (hc₂ : ∀ h < N, c₂ h < k)
    (hsum : ∑ h ∈ Finset.range N, c₁ h * k ^ h = ∑ h ∈ Finset.range N, c₂ h * k ^ h) :
    ∀ h < N, c₁ h = c₂ h := fun h hh ↦ by
  have h1 := div_pow_mod_sum_digits hk hc₁ hh
  rw [hsum] at h1
  exact h1.symm.trans (div_pow_mod_sum_digits hk hc₂ hh)

/-- The base-`k` frequency sum `S_i(p) = ∑_{h=0}^{n} f_{i k^h}(p) k^h`. -/
@[expose] def glaisherBasisSum (k : ℕ) {n : ℕ} (p : Partition n) (i : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (n + 1), p.parts.count (i * k ^ h) * k ^ h

/-- Definitional unfolding for `Papers.arxiv_2207_12366.glaisherBasisSum`. -/
theorem glaisherBasisSum_def (k : ℕ) {n : ℕ} (p : Partition n) (i : ℕ) :
    glaisherBasisSum k p i = ∑ h ∈ Finset.range (n + 1), p.parts.count (i * k ^ h) * k ^ h := rfl

@[simp]
theorem glaisherBasisSum_zero (k : ℕ) {n : ℕ} (p : Partition n) :
    glaisherBasisSum k p 0 = 0 := by simp [glaisherBasisSum_def]

/-- For `2 ≤ k` and `0 < i`, every `h ≥ n + 1` satisfies `p.parts.count (i * k ^ h) = 0`. -/
theorem count_mul_pow_eq_zero_of_le {k n i h : ℕ} (hk : 2 ≤ k) (hi : 0 < i)
    (p : Partition n) (hh : n + 1 ≤ h) : p.parts.count (i * k ^ h) = 0 := by
  have hlt : n < i * k ^ h := (Nat.lt_succ_self n).trans_le (hh.trans
    (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hk h).trans (Nat.le_mul_of_pos_left _ hi))))
  exact Multiset.count_eq_zero.mpr fun hmem ↦ Nat.not_le_of_gt hlt (le_of_mem_parts hmem)

/-- Truncation invariance of `glaisherBasisSum` at any `N ≥ n + 1` (`2 ≤ k`, `0 < i`). -/
theorem glaisherBasisSum_eq_sum_range {k n N : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi : 0 < i)
    (p : Partition n) (hN : n + 1 ≤ N) :
    glaisherBasisSum k p i = ∑ h ∈ Finset.range N, p.parts.count (i * k ^ h) * k ^ h := by
  rw [glaisherBasisSum_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun h _ hnot ↦ ?_
  rw [count_mul_pow_eq_zero_of_le hk hi p (by simpa [Finset.mem_range] using hnot), zero_mul]

/-- For `p ∈ restricted n (¬ k ∣ ·)`, `glaisherBasisSum k p i` collapses to `p.parts.count i`. -/
theorem glaisherBasisSum_of_mem_restricted {k n : ℕ} {p : Partition n}
    (hp : p ∈ restricted n (¬ k ∣ ·)) (i : ℕ) :
    glaisherBasisSum k p i = p.parts.count i := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [glaisherBasisSum_def, Finset.sum_range_succ', pow_zero, mul_one, mul_one]
  have hzero : ∑ h ∈ Finset.range n, p.parts.count (i * k ^ (h + 1)) * k ^ (h + 1) = 0 :=
    Finset.sum_eq_zero fun h _ ↦ by
      have hdvd : k ∣ i * k ^ (h + 1) := by rw [pow_succ, ← mul_assoc]; exact dvd_mul_left k _
      rw [Multiset.count_eq_zero.mpr fun hm ↦ hp _ hm hdvd, zero_mul]
  rw [hzero, zero_add]

/-- For `μ ∈ countRestricted n k` and `2 ≤ k`, `0 < i`, the `u`-th base-`k` digit of
`glaisherBasisSum k μ i` recovers `μ.parts.count (i * k ^ u)`. -/
theorem div_pow_mod_glaisherBasisSum {k n u : ℕ} (hk : 2 ≤ k) {μ : Partition n}
    (hμ : μ ∈ countRestricted n k) {i : ℕ} (hi : 0 < i) :
    (glaisherBasisSum k μ i / k ^ u) % k = μ.parts.count (i * k ^ u) := by
  simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
  have hdig : ∀ h < n + 1, μ.parts.count (i * k ^ h) < k := fun h _ ↦ by
    by_cases hmem : i * k ^ h ∈ μ.parts
    · exact hμ _ hmem
    · rw [Multiset.count_eq_zero.mpr hmem]; omega
  rw [glaisherBasisSum_def]
  by_cases hu : u < n + 1
  · exact div_pow_mod_sum_digits (by omega) hdig hu
  · have hle : n + 1 ≤ u := Nat.le_of_not_lt hu
    rw [div_pow_mod_sum_digits_of_le (by omega) hdig hle, count_mul_pow_eq_zero_of_le hk hi μ hle]

/-! ### Explicit Glaisher Bijection and Closed-Form Frequency Formulas -/

private theorem sum_Icc_filter_not_dvd_sum_range {k n : ℕ} (hk : 2 ≤ k) (f : ℕ → ℕ)
    (hf : ∀ j, n < j → f j = 0) :
    ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·), ∑ h ∈ Finset.range (n + 1), f (i * k ^ h) =
      ∑ j ∈ Finset.Icc 1 n, f j := by
  let S := ((Finset.Icc 1 n).filter (¬ k ∣ ·)) ×ˢ Finset.range (n + 1)
  have hprod :
      ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·), ∑ h ∈ Finset.range (n + 1), f (i * k ^ h) =
        ∑ x ∈ S, f (x.1 * k ^ x.2) := by rw [Finset.sum_product]
  have hfilt : ∑ x ∈ S, f (x.1 * k ^ x.2) =
      ∑ x ∈ S.filter (fun x : ℕ × ℕ ↦ x.1 * k ^ x.2 ≤ n), f (x.1 * k ^ x.2) := by
    refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
    by_contra hlt; exact hx (hf _ (Nat.lt_of_not_ge hlt))
  rw [hprod, hfilt]
  refine Finset.sum_bij' (fun x _ ↦ x.1 * k ^ x.2) (fun j _ ↦ factorBasePow k j)
    (fun x hx ↦ ?_) (fun j hj ↦ ?_) (fun x hx ↦ ?_) (fun j _ ↦ factorBasePow_fst_mul_pow k j)
    (fun _ _ ↦ rfl)
  · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hx.1.1.1.1 (Nat.pow_pos (by omega)), hx.2⟩
  · have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hfst_pos : 1 ≤ (factorBasePow k j).1 := factorBasePow_fst_pos hjpos
    have hmul : (factorBasePow k j).1 * k ^ (factorBasePow k j).2 = j :=
      factorBasePow_fst_mul_pow k j
    have hsnd_lt : (factorBasePow k j).2 < n + 1 := (Nat.pow_lt_pow_iff_right
      (by omega : 1 < k)).mp (lt_pow_succ_of_le hk
        ((Nat.le_mul_of_pos_left _ hfst_pos).trans (hmul.le.trans hjn)))
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨⟨hfst_pos, (factorBasePow_fst_le k j).trans hjn⟩,
      not_dvd_factorBasePow_fst hk hjpos⟩, hsnd_lt⟩, hmul.le.trans hjn⟩
  · simp only [S, Finset.mem_filter, Finset.mem_product] at hx
    exact factorBasePow_mul_pow hk hx.1.1.2 x.2

private def ofFreq (n : ℕ) (freq : ℕ → ℕ)
    (hsum : ∑ j ∈ Finset.Icc 1 n, freq j * j = n) : Partition n where
  parts := ∑ j ∈ Finset.Icc 1 n, Multiset.replicate (freq j) j
  parts_pos hi := by
    obtain ⟨j, hj, hij⟩ := (mem_finset_sum_multiset _ _ _).mp hi
    rw [Multiset.eq_of_mem_replicate hij]; exact (Finset.mem_Icc.mp hj).1
  parts_sum := by
    rw [sum_finset_sum_multiset]; simpa [Multiset.sum_replicate, smul_eq_mul] using hsum

private theorem count_ofFreq (n : ℕ) (freq : ℕ → ℕ)
    (hsum : ∑ j ∈ Finset.Icc 1 n, freq j * j = n) (a : ℕ) :
    (ofFreq n freq hsum).parts.count a = if a ∈ Finset.Icc 1 n then freq a else 0 := by
  dsimp [ofFreq]; rw [count_finset_sum_multiset]; simp [Multiset.count_replicate, eq_comm]

private def mapFreq (k : ℕ) {n : ℕ} (p : Partition n) (j : ℕ) : ℕ :=
  (p.parts.count (factorBasePow k j).1 / k ^ (factorBasePow k j).2) % k

private theorem mapFreq_eq_zero_of_lt {k n j : ℕ} (p : Partition n) (hj : n < j) :
    mapFreq k p j = 0 := by
  dsimp [mapFreq]
  have hcnt : p.parts.count (factorBasePow k j).1 < k ^ (factorBasePow k j).2 := by
    refine Nat.lt_of_mul_lt_mul_right (a := (factorBasePow k j).1) ?_
    rw [mul_comm (k ^ (factorBasePow k j).2), factorBasePow_fst_mul_pow]
    exact (count_mul_le_sum p).trans_lt hj
  rw [Nat.div_eq_of_lt hcnt, Nat.zero_mod]

private theorem mapFreq_sum {k n : ℕ} (hk : 2 ≤ k) {p : Partition n}
    (hp : p ∈ restricted n (¬ k ∣ ·)) : ∑ j ∈ Finset.Icc 1 n, mapFreq k p j * j = n := by
  rw [← sum_Icc_filter_not_dvd_sum_range hk (fun j ↦ mapFreq k p j * j) fun j hj ↦ by
    rw [mapFreq_eq_zero_of_lt p hj, zero_mul]]
  have hinner : ∀ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·),
      ∑ h ∈ Finset.range (n + 1), mapFreq k p (i * k ^ h) * (i * k ^ h) =
        i * p.parts.count i := fun i hi ↦ by
    have hnd : ¬ k ∣ i := (Finset.mem_filter.mp hi).2
    have hipos : 0 < i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have hrewrite : ∑ h ∈ Finset.range (n + 1), mapFreq k p (i * k ^ h) * (i * k ^ h) =
        i * ∑ h ∈ Finset.range (n + 1), ((p.parts.count i / k ^ h) % k) * k ^ h := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp [mapFreq]; rw [factorBasePow_mul_pow hk hnd h]; dsimp only
      rw [Nat.mul_left_comm _ i _]
    rw [hrewrite, sum_div_pow_mod_mul_pow (lt_pow_succ_of_le hk (count_le_weight hipos p))]
  rw [Finset.sum_congr rfl hinner]
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hsub : p.parts.toFinset ⊆ (Finset.Icc 1 n).filter (¬ k ∣ ·) := fun i hi ↦
    have him := Multiset.mem_toFinset.mp hi
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos him, le_of_mem_parts him⟩, hp i him⟩
  calc ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·), i * p.parts.count i
      = ∑ i ∈ p.parts.toFinset, i * p.parts.count i :=
          (Finset.sum_subset hsub fun i _ hnot ↦ by
            rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), mul_zero]).symm
    _ = p.parts.sum := by
          simpa [smul_eq_mul, mul_comm] using (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

private theorem invFreq_sum {k n : ℕ} (hk : 2 ≤ k) (μ : Partition n) :
    ∑ i ∈ Finset.Icc 1 n, (if ¬ k ∣ i then glaisherBasisSum k μ i else 0) * i = n := by
  have hite :
      ∑ i ∈ Finset.Icc 1 n, (if ¬ k ∣ i then glaisherBasisSum k μ i else 0) * i =
        ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·), glaisherBasisSum k μ i * i := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hmul :
      ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·), glaisherBasisSum k μ i * i =
        ∑ i ∈ (Finset.Icc 1 n).filter (¬ k ∣ ·),
          ∑ h ∈ Finset.range (n + 1), μ.parts.count (i * k ^ h) * (i * k ^ h) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [glaisherBasisSum_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [mul_assoc, mul_comm (k ^ h) i]
  rw [hite, hmul, sum_Icc_filter_not_dvd_sum_range hk (fun j ↦ μ.parts.count j * j) fun j hj ↦ by
    rw [Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_le_of_gt hj (le_of_mem_parts hm), zero_mul]]
  have hsub : μ.parts.toFinset ⊆ Finset.Icc 1 n := fun j hj ↦
    have hjm := Multiset.mem_toFinset.mp hj
    Finset.mem_Icc.mpr ⟨μ.parts_pos hjm, le_of_mem_parts hjm⟩
  calc ∑ j ∈ Finset.Icc 1 n, μ.parts.count j * j
      = ∑ j ∈ μ.parts.toFinset, μ.parts.count j * j :=
          (Finset.sum_subset hsub fun j _ hnot ↦ by
            rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), zero_mul]).symm
    _ = μ.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count μ.parts).symm
    _ = n := μ.parts_sum

/-- The forward Glaisher map `\Phi_k`, mapping `k`-regular partitions of `n`
(`restricted n (¬ k ∣ ·)`) to partitions of `n` with all multiplicities `< k`
(`countRestricted n k`) for `0 < k` (for `k = 1`, only `n = 0` is inhabited). -/
noncomputable def glaisherMap (k : ℕ) (hk : 0 < k) {n : ℕ}
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) :
    {q : Partition n // q ∈ countRestricted n k} :=
  if hk2 : 2 ≤ k then
    ⟨ofFreq n (mapFreq k p.1) (mapFreq_sum hk2 p.2), by
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j _; rw [count_ofFreq]; split_ifs <;> [exact Nat.mod_lt _ hk; exact hk]⟩
  else
    have hk1 : k = 1 := by omega
    ⟨p.1, by
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; rw [restricted_one_parts_eq_zero (by simpa [hk1] using p.2)] at hi; simp at hi⟩

/-- The inverse Glaisher map `\Phi_k^{-1}`, mapping partitions of `n` with all multiplicities `< k`
(`countRestricted n k`) to `k`-regular partitions of `n` (`restricted n (¬ k ∣ ·)`) for `0 < k`. -/
noncomputable def glaisherInv (k : ℕ) (hk : 0 < k) {n : ℕ}
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) :
    {p : Partition n // p ∈ restricted n (¬ k ∣ ·)} :=
  if hk2 : 2 ≤ k then
    ⟨ofFreq n (fun i ↦ if ¬ k ∣ i then glaisherBasisSum k μ.1 i else 0) (invFreq_sum hk2 μ.1), by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi hdvd
      have hpos : 0 < (ofFreq n _ (invFreq_sum hk2 μ.1)).parts.count i := Multiset.count_pos.mpr hi
      rw [count_ofFreq] at hpos; split_ifs at hpos <;> simp_all⟩
  else
    have hk1 : k = 1 := by omega
    ⟨μ.1, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi _; rw [countRestricted_one_parts_eq_zero (by simpa [hk1] using μ.2)] at hi
      simp at hi⟩

private theorem count_glaisherMap_pos {n k : ℕ} (hk2 : 2 ≤ k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) {j : ℕ} (hj : 0 < j) :
    (glaisherMap k (by omega) p).1.parts.count j = mapFreq k p.1 j := by
  dsimp [glaisherMap]; split_ifs
  rw [count_ofFreq]; split_ifs with hmem
  · rfl
  · rw [Finset.mem_Icc] at hmem; exact (mapFreq_eq_zero_of_lt p.1 (by omega)).symm

/-- Closed-form frequency of `i * k ^ u` (`¬ k ∣ i`) in `glaisherMap k hk p` (`2 ≤ k`):
it equals `(p.1.parts.count i / k ^ u) % k`. -/
theorem count_glaisherMap {n k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) {i : ℕ} (hi : ¬ k ∣ i) (u : ℕ) :
    (glaisherMap k hk p).1.parts.count (i * k ^ u) = (p.1.parts.count i / k ^ u) % k := by
  have hipos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hi (h0 ▸ dvd_zero k)
  rw [count_glaisherMap_pos hk2 p (Nat.mul_pos hipos (Nat.pow_pos hk))]
  dsimp [mapFreq]; rw [factorBasePow_mul_pow hk2 hi u]

/-- Closed-form frequency of `i` (`¬ k ∣ i`) in `glaisherInv k hk μ` (`2 ≤ k`):
it equals `glaisherBasisSum k μ.1 i`. -/
theorem count_glaisherInv_of_not_dvd {n k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {i : ℕ} (hi : ¬ k ∣ i) :
    (glaisherInv k hk μ).1.parts.count i = glaisherBasisSum k μ.1 i := by
  have hipos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hi (h0 ▸ dvd_zero k)
  dsimp [glaisherInv]
  split_ifs
  rw [count_ofFreq]
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_Icc] at hmem; rw [glaisherBasisSum_def]
    refine (Finset.sum_eq_zero fun h _ ↦ ?_).symm
    have hgt : n < i * k ^ h :=
      (by omega : n < i).trans_le (Nat.le_mul_of_pos_right i (Nat.pow_pos hk))
    rw [Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_le_of_gt hgt (le_of_mem_parts hm), zero_mul]

/-- Every multiple of `k` has multiplicity `0` in `glaisherInv k hk μ`. -/
theorem count_glaisherInv_of_dvd {n k : ℕ} (hk : 0 < k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {j : ℕ} (hj : k ∣ j) :
    (glaisherInv k hk μ).1.parts.count j = 0 := by
  have hp := (glaisherInv k hk μ).2
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Multiset.count_eq_zero.mpr fun hmem ↦ hp j hmem hj

/-- Left-inverse property `glaisherInv k hk (glaisherMap k hk p) = p`. -/
theorem glaisherInv_glaisherMap {n k : ℕ} (hk : 0 < k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) :
    glaisherInv k hk (glaisherMap k hk p) = p := by
  by_cases hk2 : 2 ≤ k
  · refine Subtype.ext (Partition.ext (parts_eq_of_count_succ fun m ↦ ?_))
    by_cases hdvd : k ∣ (m + 1)
    · rw [count_glaisherInv_of_dvd hk _ hdvd]
      have hp := p.2
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (Multiset.count_eq_zero.mpr fun hmem ↦ hp _ hmem hdvd).symm
    · rw [count_glaisherInv_of_not_dvd hk hk2 _ hdvd, glaisherBasisSum_def,
        Finset.sum_congr rfl fun h _ ↦ by rw [count_glaisherMap hk hk2 p hdvd h]]
      exact sum_div_pow_mod_mul_pow (lt_pow_succ_of_le hk2 (count_le_weight (Nat.succ_pos m) p.1))
  · obtain rfl : k = 1 := by omega
    exact Subtype.ext (Partition.ext (by dsimp [glaisherInv, glaisherMap]))

/-- Right-inverse property `glaisherMap k hk (glaisherInv k hk μ) = μ`. -/
theorem glaisherMap_glaisherInv {n k : ℕ} (hk : 0 < k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) :
    glaisherMap k hk (glaisherInv k hk μ) = μ := by
  by_cases hk2 : 2 ≤ k
  · refine Subtype.ext (Partition.ext (parts_eq_of_count_succ fun m ↦ ?_))
    have hjpos : 0 < m + 1 := Nat.succ_pos m
    set iu := factorBasePow k (m + 1)
    have hi_nd : ¬ k ∣ iu.1 := not_dvd_factorBasePow_fst hk2 hjpos
    rw [← factorBasePow_fst_mul_pow k (m + 1), count_glaisherMap hk hk2 _ hi_nd iu.2,
      count_glaisherInv_of_not_dvd hk hk2 μ hi_nd,
      div_pow_mod_glaisherBasisSum hk2 μ.2 (factorBasePow_fst_pos hjpos)]
  · obtain rfl : k = 1 := by omega
    exact Subtype.ext (Partition.ext (by dsimp [glaisherInv, glaisherMap]))

/-- **The Glaisher bijection** `\Phi_k` (`0 < k`, `n : ℕ`): explicit equivalence between
`k`-regular partitions (`restricted n (¬ k ∣ ·)`) and partitions with multiplicities `< k`
(`countRestricted n k`). -/
@[expose] noncomputable def glaisherBijection (n k : ℕ) (hk : 0 < k) :
    {p : Partition n // p ∈ restricted n (¬ k ∣ ·)} ≃
      {q : Partition n // q ∈ countRestricted n k} where
  toFun := glaisherMap k hk
  invFun := glaisherInv k hk
  left_inv := glaisherInv_glaisherMap hk
  right_inv := glaisherMap_glaisherInv hk

@[simp]
theorem glaisherBijection_apply (n k : ℕ) (hk : 0 < k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) :
    glaisherBijection n k hk p = glaisherMap k hk p := rfl

@[simp]
theorem glaisherBijection_symm_apply (n k : ℕ) (hk : 0 < k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) :
    (glaisherBijection n k hk).symm μ = glaisherInv k hk μ := rfl

/-- Closed-form frequency of `i * k ^ u` (`¬ k ∣ i`) under `glaisherBijection n k hk` (`2 ≤ k`). -/
theorem count_glaisherBijection_apply {n k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) {i : ℕ} (hi : ¬ k ∣ i) (u : ℕ) :
    (glaisherBijection n k hk p).1.parts.count (i * k ^ u) =
      (p.1.parts.count i / k ^ u) % k := count_glaisherMap hk hk2 p hi u

/-- Closed-form frequency of `i` (`¬ k ∣ i`) under `(glaisherBijection n k hk).symm` (`2 ≤ k`). -/
theorem count_glaisherBijection_symm_of_not_dvd {n k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {i : ℕ} (hi : ¬ k ∣ i) :
    ((glaisherBijection n k hk).symm μ).1.parts.count i = glaisherBasisSum k μ.1 i :=
  count_glaisherInv_of_not_dvd hk hk2 μ hi

/-- Every multiple of `k` has multiplicity `0` under `(glaisherBijection n k hk).symm`. -/
theorem count_glaisherBijection_symm_of_dvd {n k : ℕ} (hk : 0 < k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {j : ℕ} (hj : k ∣ j) :
    ((glaisherBijection n k hk).symm μ).1.parts.count j = 0 := count_glaisherInv_of_dvd hk μ hj

/-- For `k = 2`, `glaisherBijection` restricts to an explicit bijection between `odds n` and
`distincts n`. -/
@[expose] noncomputable def glaisherOddsDistinctsEquiv (n : ℕ) :
    {p : Partition n // p ∈ odds n} ≃ {q : Partition n // q ∈ distincts n} :=
  have hodd : restricted n (¬ 2 ∣ ·) = odds n := by ext p; simp [restricted, odds, even_iff_two_dvd]
  (Equiv.subtypeEquivRight fun _ ↦ by rw [← hodd]).trans
    ((glaisherBijection n 2 (by decide)).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [← countRestricted_two]))

/-- Base-`2` frequency formula for `glaisherOddsDistinctsEquiv`: part `i * 2 ^ u` (`¬ 2 ∣ i`)
occurs in the image iff the `u`-th binary digit of `p.1.parts.count i` is `1`. -/
theorem count_glaisherOddsDistinctsEquiv {n : ℕ} (p : {p : Partition n // p ∈ odds n})
    {i : ℕ} (hi : ¬ 2 ∣ i) (u : ℕ) :
    (glaisherOddsDistinctsEquiv n p).1.parts.count (i * 2 ^ u) =
      (p.1.parts.count i / 2 ^ u) % 2 := by
  have hp : p.1 ∈ restricted n (¬ 2 ∣ ·) := by
    simpa [restricted, odds, even_iff_two_dvd] using p.2
  exact count_glaisherBijection_apply (by decide) (by decide) ⟨p.1, hp⟩ hi u

/-- Purely bijective proof of Glaisher's partition theorem
(`(restricted n (¬ k ∣ ·)).card = (countRestricted n k).card`) via `glaisherBijection`. -/
theorem card_restricted_eq_card_countRestricted_bijective {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (restricted n (¬ k ∣ ·)).card = (countRestricted n k).card := by
  rw [← Fintype.card_coe (restricted n (¬ k ∣ ·)), ← Fintype.card_coe (countRestricted n k)]
  exact Fintype.card_congr (glaisherBijection n k hk)

/-! ### Forward Rewriting Algorithm: `phiStep`, Termination, Invariant, and Confluence -/

/-- Single forward Glaisher transformation (`\eqref{eq:sub}`, `\eqref{eq:add}`): removes `k`
copies of `i > 0` (`k ≤ p.parts.count i`) and inserts one copy of `i * k`. -/
@[expose] def phiStep (k i : ℕ) {n : ℕ} (p : Partition n) (_hi : 0 < i)
    (hk : k ≤ p.parts.count i) : Partition n :=
  Partition.ofSums n ((p.parts - Multiset.replicate k i) + {i * k}) (by
    have hle : Multiset.replicate k i ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hk
    have hsum : (p.parts - Multiset.replicate k i).sum + (Multiset.replicate k i).sum = n := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hle, p.parts_sum]
    have hrep : (Multiset.replicate k i).sum = i * k := by
      simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    rw [Multiset.sum_add, Multiset.sum_singleton]; omega)

/-- The multiset of parts after `phiStep k i p hi hk` for `0 < k`. -/
theorem phiStep_parts {k i n : ℕ} (hkpos : 0 < k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) :
    (phiStep k i p hi hk).parts = (p.parts - Multiset.replicate k i) + {i * k} := by
  dsimp [phiStep]; rw [Partition.ofSums_parts, Multiset.filter_eq_self]
  intro a ha; rcases Multiset.mem_add.mp ha with ha | ha
  · exact (p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)).ne'
  · rw [Multiset.mem_singleton.mp ha]; exact (Nat.mul_pos hi hkpos).ne'

/-- Frequency of `i` drops by `k` under `phiStep k i` (`\eqref{eq:stept}`, `2 ≤ k`). -/
theorem phiStep_count_self {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) : (phiStep k i p hi hk).parts.count i = p.parts.count i - k := by
  have hne : i ≠ i * k := ((Nat.lt_mul_iff_one_lt_right hi).mpr hk2).ne
  rw [phiStep_parts (by omega)]; simp [hne]

/-- Frequency of `i * k` increases by `1` under `phiStep k i` (`\eqref{eq:stept}`, `2 ≤ k`). -/
theorem phiStep_count_mul {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) :
    (phiStep k i p hi hk).parts.count (i * k) = p.parts.count (i * k) + 1 := by
  have hne : i ≠ i * k := ((Nat.lt_mul_iff_one_lt_right hi).mpr hk2).ne
  rw [phiStep_parts (by omega), Multiset.count_add, Multiset.count_sub,
    Multiset.count_replicate, Multiset.count_singleton_self]; simp [hne]

/-- Frequencies of all parts `h ≠ i, i * k` are unchanged under `phiStep k i` (`0 < k`). -/
theorem phiStep_count_of_ne {k i n h : ℕ} (hkpos : 0 < k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) (h1 : h ≠ i) (h2 : h ≠ i * k) :
    (phiStep k i p hi hk).parts.count h = p.parts.count h := by
  rw [phiStep_parts hkpos, Multiset.count_add, Multiset.count_sub,
    Multiset.count_replicate, Multiset.count_singleton]; simp [h1.symm, h2]

/-- Each forward step decreases the total number of parts by `k - 1` (`2 ≤ k`). -/
theorem phiStep_card {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) : (phiStep k i p hi hk).parts.card + (k - 1) = p.parts.card := by
  have hle : Multiset.replicate k i ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hk
  have hkcard : k ≤ p.parts.card := by
    simpa only [Multiset.card_replicate] using Multiset.card_le_card hle
  rw [phiStep_parts (by omega), Multiset.card_add, Multiset.card_singleton,
    Multiset.card_sub hle, Multiset.card_replicate]; omega

private theorem glaisherBasisSum_step_invariant {k i n g : ℕ} (hk2 : 2 ≤ k)
    {p q : Partition n} (hi : 0 < i) (hi_le : i * k ≤ n) (hg : ¬ k ∣ g)
    (hne : ∀ h, h ≠ i → h ≠ i * k → q.parts.count h = p.parts.count h)
    (hpair : q.parts.count i + q.parts.count (i * k) * k =
      p.parts.count i + p.parts.count (i * k) * k) :
    glaisherBasisSum k q g = glaisherBasisSum k p g := by
  set a := (factorBasePow k i).1
  set u := (factorBasePow k i).2
  have ha_nd : ¬ k ∣ a := not_dvd_factorBasePow_fst hk2 hi
  have hmul : a * k ^ u = i := factorBasePow_fst_mul_pow k i
  rcases eq_or_ne g a with rfl | hga
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ hg (h0 ▸ dvd_zero k)
    have hpow_le : k ^ (u + 1) ≤ n := by
      calc k ^ (u + 1) ≤ a * k ^ (u + 1) := Nat.le_mul_of_pos_left _ ha_pos
        _ = (a * k ^ u) * k := by rw [pow_succ, mul_assoc]
        _ = i * k := by rw [hmul]
        _ ≤ n := hi_le
    have hu1_lt : u + 1 < n + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp (lt_pow_succ_of_le hk2 hpow_le)
    let R := Finset.range (n + 1)
    let Ru := (R.erase (u + 1)).erase u
    have hsplit : ∀ r : Partition n, glaisherBasisSum k r a =
        r.parts.count i * k ^ u + r.parts.count (i * k) * k ^ (u + 1) +
          ∑ h ∈ Ru, r.parts.count (a * k ^ h) * k ^ h := fun r ↦ by
      rw [glaisherBasisSum_def, ← Finset.add_sum_erase R _ (Finset.mem_range.mpr hu1_lt),
        ← Finset.add_sum_erase (R.erase (u + 1)) _ (Finset.mem_erase.mpr
          ⟨Nat.ne_of_lt (Nat.lt_succ_self u), Finset.mem_range.mpr (Nat.lt_of_succ_lt hu1_lt)⟩),
        hmul, show a * k ^ (u + 1) = i * k by rw [pow_succ, ← mul_assoc, hmul], add_assoc]
      ac_rfl
    have hrest : ∑ h ∈ Ru, q.parts.count (a * k ^ h) * k ^ h =
        ∑ h ∈ Ru, p.parts.count (a * k ^ h) * k ^ h := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh1 : h ≠ u := (Finset.mem_erase.mp hh).1
      have hh2 : h ≠ u + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
      have hne1 : a * k ^ h ≠ i := fun heq ↦ hh1 (factorBasePow_unique (by omega)
        (heq.trans hmul.symm) hg ha_nd).2
      have hne2 : a * k ^ h ≠ i * k := fun heq ↦ hh2 (factorBasePow_unique (by omega)
        (heq.trans (by rw [← hmul, mul_assoc, ← pow_succ])) hg ha_nd).2
      rw [hne _ hne1 hne2]
    have hpair_pow := congrArg (· * k ^ u) hpair
    simp only [Nat.add_mul, mul_assoc, ← pow_succ'] at hpair_pow
    rw [hsplit q, hsplit p, hrest, hpair_pow]
  · rw [glaisherBasisSum_def, glaisherBasisSum_def]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hne1 : g * k ^ h ≠ i := fun heq ↦ hga (factorBasePow_unique (by omega)
      (heq.trans hmul.symm) hg ha_nd).1
    have hne2 : g * k ^ h ≠ i * k := fun heq ↦ hga (factorBasePow_unique (by omega)
      (heq.trans (by rw [← hmul, mul_assoc, ← pow_succ])) hg ha_nd).1
    rw [hne _ hne1 hne2]

/-- **Base-`k` frequency-sum invariant** (`S_g(t) = S_g(t - 1)`): `phiStep k i` preserves
`glaisherBasisSum k · g` for every `g` not divisible by `k` (`2 ≤ k`). -/
theorem phiStep_glaisherBasisSum {k i n g : ℕ} (hk2 : 2 ≤ k) (p : Partition n)
    (hi : 0 < i) (hk : k ≤ p.parts.count i) (hg : ¬ k ∣ g) :
    glaisherBasisSum k (phiStep k i p hi hk) g = glaisherBasisSum k p g := by
  have hi_le : i * k ≤ n := (mul_comm i k ▸ Nat.mul_le_mul_right i hk).trans (count_mul_le_sum p)
  refine glaisherBasisSum_step_invariant hk2 hi hi_le hg
    (fun h h1 h2 ↦ phiStep_count_of_ne (by omega) p hi hk h1 h2) ?_
  rw [phiStep_count_self hk2 p hi hk, phiStep_count_mul hk2 p hi hk, Nat.add_mul, one_mul]; omega

/-- Single-step relation for the forward Glaisher algorithm (`2 ≤ k`). -/
@[expose] def PhiStep (k : ℕ) {n : ℕ} (p q : Partition n) : Prop :=
  2 ≤ k ∧ ∃ (i : ℕ) (hi : 0 < i) (hk : k ≤ p.parts.count i), q = phiStep k i p hi hk

@[simp, grind =]
theorem phiStep_iff {k n : ℕ} {p q : Partition n} :
    PhiStep k p q ↔
      2 ≤ k ∧ ∃ (i : ℕ) (hi : 0 < i) (hk : k ≤ p.parts.count i), q = phiStep k i p hi hk :=
  Iff.rfl

/-- Convenience constructor for `PhiStep`. -/
theorem phiStep_rel {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hk : k ≤ p.parts.count i) : PhiStep k p (phiStep k i p hi hk) := ⟨hk2, i, hi, hk, rfl⟩

/-- Every `PhiStep k` preserves `glaisherBasisSum k · g` when `¬ k ∣ g`. -/
theorem phiStep_rel_glaisherBasisSum {k n g : ℕ} {p q : Partition n}
    (hstep : PhiStep k p q) (hg : ¬ k ∣ g) : glaisherBasisSum k q g = glaisherBasisSum k p g := by
  rcases hstep with ⟨hk2, i, hi, hk, rfl⟩; exact phiStep_glaisherBasisSum hk2 p hi hk hg

/-- Multi-step relation `PhiSteps k t p q` for the forward Glaisher algorithm. -/
inductive PhiSteps (k : ℕ) {n : ℕ} : ℕ → Partition n → Partition n → Prop
  | zero (p : Partition n) : PhiSteps k 0 p p
  | succ {t : ℕ} {p q r : Partition n} :
      PhiSteps k t p q → PhiStep k q r → PhiSteps k (t + 1) p r

private theorem phiSteps_head {k n t : ℕ} {p q r : Partition n}
    (hpq : PhiStep k p q) (hqr : PhiSteps k t q r) : PhiSteps k (t + 1) p r := by
  induction hqr with
  | zero => exact .succ (.zero p) hpq
  | succ _ hstep ih => exact .succ (ih hpq) hstep

/-- Equivalence between `∃ t, PhiSteps k t p q` and `Relation.ReflTransGen (PhiStep k) p q`. -/
theorem phiSteps_iff_reflTransGen {k n : ℕ} {p q : Partition n} :
    (∃ t, PhiSteps k t p q) ↔ Relation.ReflTransGen (PhiStep k) p q := by
  constructor
  · rintro ⟨t, h⟩; induction h with
    | zero => exact .refl
    | succ _ hstep ih => exact ih.tail hstep
  · intro h; induction h with
    | refl => exact ⟨0, .zero p⟩
    | tail _ hstep ih => obtain ⟨t, ht⟩ := ih; exact ⟨t + 1, .succ ht hstep⟩

/-- After `t` forward steps from `p` to `q` (`2 ≤ k`),
`q.parts.card + t * (k - 1) = p.parts.card`. -/
theorem phiSteps_card {k n t : ℕ} (hk2 : 2 ≤ k) {p q : Partition n}
    (h : PhiSteps k t p q) : q.parts.card + t * (k - 1) = p.parts.card := by
  induction h with
  | zero => simp
  | succ _ hstep ih =>
    rcases hstep with ⟨_, i, hi, hk, rfl⟩
    have hcard := phiStep_card hk2 _ hi hk; rw [Nat.succ_mul]; omega

/-- **Step-count bound** (lines 192–193): `t ≤ p.parts.card / (k - 1)` when `2 ≤ k`. -/
theorem phiSteps_step_bound {k n t : ℕ} (hk2 : 2 ≤ k) {p q : Partition n}
    (h : PhiSteps k t p q) : t ≤ p.parts.card / (k - 1) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by have := phiSteps_card hk2 h; omega)

/-- Multi-step invariance of `glaisherBasisSum k · g` under `PhiSteps` when `¬ k ∣ g`. -/
theorem phiSteps_glaisherBasisSum {k n t g : ℕ} {p q : Partition n}
    (h : PhiSteps k t p q) (hg : ¬ k ∣ g) : glaisherBasisSum k q g = glaisherBasisSum k p g := by
  induction h with
  | zero => rfl
  | succ _ hstep ih => exact (phiStep_rel_glaisherBasisSum hstep hg).trans ih

/-- Reflexive-transitive invariance of `glaisherBasisSum k · g` under `PhiStep` (`¬ k ∣ g`). -/
theorem reflTransGen_phiStep_glaisherBasisSum {k n g : ℕ} {p q : Partition n}
    (h : Relation.ReflTransGen (PhiStep k) p q) (hg : ¬ k ∣ g) :
    glaisherBasisSum k q g = glaisherBasisSum k p g :=
  let ⟨_, ht⟩ := phiSteps_iff_reflTransGen.mpr h; phiSteps_glaisherBasisSum ht hg

/-- For `2 ≤ k`, `q` has no outgoing `PhiStep k` iff `q ∈ countRestricted n k`. -/
theorem not_exists_phiStep_iff {k n : ℕ} (hk2 : 2 ≤ k) (q : Partition n) :
    (¬ ∃ r, PhiStep k q r) ↔ q ∈ countRestricted n k := by
  simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hstop i hi ↦ ?_, fun hq ⟨r, ⟨_, i, hi, hk, _⟩⟩ ↦ ?_⟩
  · by_contra! hle
    exact hstop ⟨phiStep k i q (q.parts_pos hi) hle, phiStep_rel hk2 q (q.parts_pos hi) hle⟩
  · exact Nat.not_lt_of_ge hk (hq i (Multiset.count_pos.mp (by omega)))

/-- Well-foundedness of `PhiStep k`. -/
theorem wf_phiStep (k n : ℕ) : WellFounded (fun q p : Partition n ↦ PhiStep k p q) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun p : Partition n ↦ p.parts.card) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro q p ⟨hk2, i, hi, hk, rfl⟩
  have hcard := phiStep_card hk2 p hi hk
  change (phiStep k i p hi hk).parts.card < p.parts.card; omega

/-- **Termination of the forward Glaisher algorithm**: for `2 ≤ k` and `p : Partition n`,
there exist `t ≤ p.parts.card / (k - 1)` and `q ∈ countRestricted n k` with `PhiSteps k t p q`. -/
theorem exists_phiSteps_terminating {k n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) :
    ∃ t ≤ p.parts.card / (k - 1), ∃ q ∈ countRestricted n k, PhiSteps k t p q := by
  have h : ∀ p : Partition n, ∃ t, ∃ q ∈ countRestricted n k, PhiSteps k t p q := fun p ↦ by
    induction p using (wf_phiStep k n).induction with
    | h p ih =>
      by_cases hq : p ∈ countRestricted n k
      · exact ⟨0, p, hq, .zero p⟩
      · have hcan : ∃ r, PhiStep k p r := by
          by_contra hnone; exact hq ((not_exists_phiStep_iff hk2 p).mp hnone)
        obtain ⟨r, hpr⟩ := hcan; obtain ⟨t, q, hq, hrq⟩ := ih r hpr
        exact ⟨t + 1, q, hq, phiSteps_head hpr hrq⟩
  obtain ⟨t, q, hq, hsteps⟩ := h p
  exact ⟨t, phiSteps_step_bound hk2 hsteps, q, hq, hsteps⟩

/-- **Confluence of the forward Glaisher algorithm**: every terminating `PhiStep k` sequence
from `p ∈ restricted n (¬ k ∣ ·)` reaches `q ∈ countRestricted n k` equal to
`(glaisherBijection n k _ p).1`. -/
theorem phiStep_confluent {n k : ℕ} (hk2 : 2 ≤ k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) {q : Partition n}
    (hreach : Relation.ReflTransGen (PhiStep k) p.1 q) (hstop : ¬ ∃ r, PhiStep k q r) :
    q ∈ countRestricted n k ∧ q = (glaisherBijection n k (by omega) p).1 := by
  have hq : q ∈ countRestricted n k := (not_exists_phiStep_iff hk2 q).mp hstop
  refine ⟨hq, Partition.ext (parts_eq_of_count_succ fun m ↦ ?_)⟩
  set iu := factorBasePow k (m + 1)
  have hjpos : 0 < m + 1 := Nat.succ_pos m
  have hi_nd : ¬ k ∣ iu.1 := not_dvd_factorBasePow_fst hk2 hjpos
  rw [← factorBasePow_fst_mul_pow k (m + 1),
    ← div_pow_mod_glaisherBasisSum hk2 hq (factorBasePow_fst_pos hjpos),
    reflTransGen_phiStep_glaisherBasisSum hreach hi_nd,
    glaisherBasisSum_of_mem_restricted p.2 iu.1,
    count_glaisherBijection_apply (by omega) hk2 p hi_nd iu.2]

/-- Step-counted form of forward confluence (`PhiSteps`). -/
theorem phiSteps_confluent {n k t : ℕ} (hk2 : 2 ≤ k)
    (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) {q : Partition n}
    (hsteps : PhiSteps k t p.1 q) (hstop : ¬ ∃ r, PhiStep k q r) :
    q ∈ countRestricted n k ∧ q = (glaisherBijection n k (by omega) p).1 :=
  phiStep_confluent hk2 p (phiSteps_iff_reflTransGen.mp ⟨t, hsteps⟩) hstop

/-! ### Inverse Rewriting Algorithm: `phiInvStep`, Termination, Invariant, and Confluence -/

/-- Single inverse Glaisher transformation (lines 158–165): removes one copy of `i * k`
(`0 < p.parts.count (i * k)`) and inserts `k` copies of `i` (`0 < i`). -/
@[expose] def phiInvStep (k i : ℕ) {n : ℕ} (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) : Partition n where
  parts := p.parts.erase (i * k) + Multiset.replicate k i
  parts_pos := fun {a} ha ↦ by
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact p.parts_pos (p.parts.erase_subset (i * k) ha)
    · rw [Multiset.eq_of_mem_replicate ha]; exact hi
  parts_sum := by
    have hmem : i * k ∈ p.parts := Multiset.count_pos.mp hm
    have hs : i * k + (p.parts.erase (i * k)).sum = n := by
      simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hmul : k * i = i * k := mul_comm k i; omega

/-- The multiset of parts after `phiInvStep k i p hi hm`. -/
theorem phiInvStep_parts {k i n : ℕ} (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) :
    (phiInvStep k i p hi hm).parts = p.parts.erase (i * k) + Multiset.replicate k i := rfl

/-- Frequency of `i * k` drops by `1` under `phiInvStep k i` (`2 ≤ k`). -/
theorem phiInvStep_count_mul {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) :
    (phiInvStep k i p hi hm).parts.count (i * k) = p.parts.count (i * k) - 1 := by
  have hne : i ≠ i * k := ((Nat.lt_mul_iff_one_lt_right hi).mpr hk2).ne
  rw [phiInvStep_parts, Multiset.count_add, Multiset.count_erase_self,
    Multiset.count_replicate]; simp [hne]

/-- Frequency of `i` increases by `k` under `phiInvStep k i` (`2 ≤ k`). -/
theorem phiInvStep_count_self {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) :
    (phiInvStep k i p hi hm).parts.count i = p.parts.count i + k := by
  have hne : i ≠ i * k := ((Nat.lt_mul_iff_one_lt_right hi).mpr hk2).ne
  rw [phiInvStep_parts, Multiset.count_add, Multiset.count_erase_of_ne hne,
    Multiset.count_replicate_self]

/-- Frequencies of all parts `h ≠ i, i * k` are unchanged under `phiInvStep k i`. -/
theorem phiInvStep_count_of_ne {k i n h : ℕ} (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) (h1 : h ≠ i) (h2 : h ≠ i * k) :
    (phiInvStep k i p hi hm).parts.count h = p.parts.count h := by
  rw [phiInvStep_parts, Multiset.count_add, Multiset.count_erase_of_ne h2,
    Multiset.count_replicate]; simp [h1.symm]

/-- Each inverse step increases the total number of parts by `k - 1` (`1 ≤ k`). -/
theorem phiInvStep_card {k i n : ℕ} (hk1 : 1 ≤ k) (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) :
    (phiInvStep k i p hi hm).parts.card = p.parts.card + (k - 1) := by
  have hmem : i * k ∈ p.parts := Multiset.count_pos.mp hm
  have hne : p.parts ≠ 0 := fun hz ↦ by simp [hz] at hmem
  have hpos : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  rw [phiInvStep_parts, Multiset.card_add, Multiset.card_erase_of_mem hmem,
    Nat.pred_eq_sub_one, Multiset.card_replicate]; omega

/-- **Base-`k` frequency-sum invariant** for `phiInvStep k i` (`2 ≤ k`, `¬ k ∣ g`). -/
theorem phiInvStep_glaisherBasisSum {k i n g : ℕ} (hk2 : 2 ≤ k) (p : Partition n)
    (hi : 0 < i) (hm : 0 < p.parts.count (i * k)) (hg : ¬ k ∣ g) :
    glaisherBasisSum k (phiInvStep k i p hi hm) g = glaisherBasisSum k p g := by
  have hi_le : i * k ≤ n := le_of_mem_parts (Multiset.count_pos.mp hm)
  refine glaisherBasisSum_step_invariant hk2 hi hi_le hg
    (fun h h1 h2 ↦ phiInvStep_count_of_ne p hi hm h1 h2) ?_
  rw [phiInvStep_count_self hk2 p hi hm, phiInvStep_count_mul hk2 p hi hm, Nat.sub_mul, one_mul]
  have h1 : k ≤ p.parts.count (i * k) * k := Nat.le_mul_of_pos_left k hm; omega

/-- Single-step relation for the inverse Glaisher algorithm (`2 ≤ k`). -/
@[expose] def PhiInvStep (k : ℕ) {n : ℕ} (p q : Partition n) : Prop :=
  2 ≤ k ∧ ∃ (i : ℕ) (hi : 0 < i) (hm : 0 < p.parts.count (i * k)), q = phiInvStep k i p hi hm

@[simp, grind =]
theorem phiInvStep_iff {k n : ℕ} {p q : Partition n} :
    PhiInvStep k p q ↔
      2 ≤ k ∧ ∃ (i : ℕ) (hi : 0 < i) (hm : 0 < p.parts.count (i * k)),
        q = phiInvStep k i p hi hm :=
  Iff.rfl

/-- Convenience constructor for `PhiInvStep`. -/
theorem phiInvStep_rel {k i n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) (hi : 0 < i)
    (hm : 0 < p.parts.count (i * k)) : PhiInvStep k p (phiInvStep k i p hi hm) :=
  ⟨hk2, i, hi, hm, rfl⟩

/-- Every `PhiInvStep k` preserves `glaisherBasisSum k · g` when `¬ k ∣ g`. -/
theorem phiInvStep_rel_glaisherBasisSum {k n g : ℕ} {p q : Partition n}
    (hstep : PhiInvStep k p q) (hg : ¬ k ∣ g) :
    glaisherBasisSum k q g = glaisherBasisSum k p g := by
  rcases hstep with ⟨hk2, i, hi, hm, rfl⟩; exact phiInvStep_glaisherBasisSum hk2 p hi hm hg

/-- Multi-step relation `PhiInvSteps k t p q` for the inverse Glaisher algorithm. -/
inductive PhiInvSteps (k : ℕ) {n : ℕ} : ℕ → Partition n → Partition n → Prop
  | zero (p : Partition n) : PhiInvSteps k 0 p p
  | succ {t : ℕ} {p q r : Partition n} :
      PhiInvSteps k t p q → PhiInvStep k q r → PhiInvSteps k (t + 1) p r

private theorem phiInvSteps_head {k n t : ℕ} {p q r : Partition n}
    (hpq : PhiInvStep k p q) (hqr : PhiInvSteps k t q r) : PhiInvSteps k (t + 1) p r := by
  induction hqr with
  | zero => exact .succ (.zero p) hpq
  | succ _ hstep ih => exact .succ (ih hpq) hstep

/-- Equivalence between `∃ t, PhiInvSteps k t p q` and
`Relation.ReflTransGen (PhiInvStep k) p q`. -/
theorem phiInvSteps_iff_reflTransGen {k n : ℕ} {p q : Partition n} :
    (∃ t, PhiInvSteps k t p q) ↔ Relation.ReflTransGen (PhiInvStep k) p q := by
  constructor
  · rintro ⟨t, h⟩; induction h with
    | zero => exact .refl
    | succ _ hstep ih => exact ih.tail hstep
  · intro h; induction h with
    | refl => exact ⟨0, .zero p⟩
    | tail _ hstep ih => obtain ⟨t, ht⟩ := ih; exact ⟨t + 1, .succ ht hstep⟩

/-- After `t` inverse steps from `q` to `r` (`2 ≤ k`),
`r.parts.card = q.parts.card + t * (k - 1)`. -/
theorem phiInvSteps_card {k n t : ℕ} (hk2 : 2 ≤ k) {q r : Partition n}
    (h : PhiInvSteps k t q r) : r.parts.card = q.parts.card + t * (k - 1) := by
  induction h with
  | zero => simp
  | succ _ hstep ih =>
    rcases hstep with ⟨_, i, hi, hm, rfl⟩
    rw [phiInvStep_card (by omega) _ hi hm, ih, Nat.succ_mul]; omega

/-- **Inverse step-count bound**: `t ≤ (n - q.parts.card) / (k - 1)` when `2 ≤ k`. -/
theorem phiInvSteps_step_bound {k n t : ℕ} (hk2 : 2 ≤ k) {q r : Partition n}
    (h : PhiInvSteps k t q r) : t ≤ (n - q.parts.card) / (k - 1) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    (by have := phiInvSteps_card hk2 h; have := card_parts_le r; omega)

/-- Multi-step invariance of `glaisherBasisSum k · g` under `PhiInvSteps` when `¬ k ∣ g`. -/
theorem phiInvSteps_glaisherBasisSum {k n t g : ℕ} {p q : Partition n}
    (h : PhiInvSteps k t p q) (hg : ¬ k ∣ g) :
    glaisherBasisSum k q g = glaisherBasisSum k p g := by
  induction h with
  | zero => rfl
  | succ _ hstep ih => exact (phiInvStep_rel_glaisherBasisSum hstep hg).trans ih

/-- Reflexive-transitive invariance of `glaisherBasisSum k · g` under `PhiInvStep` (`¬ k ∣ g`). -/
theorem reflTransGen_phiInvStep_glaisherBasisSum {k n g : ℕ} {p q : Partition n}
    (h : Relation.ReflTransGen (PhiInvStep k) p q) (hg : ¬ k ∣ g) :
    glaisherBasisSum k q g = glaisherBasisSum k p g :=
  let ⟨_, ht⟩ := phiInvSteps_iff_reflTransGen.mpr h; phiInvSteps_glaisherBasisSum ht hg

/-- For `2 ≤ k`, `p` has no outgoing `PhiInvStep k` iff `p ∈ restricted n (¬ k ∣ ·)`. -/
theorem not_exists_phiInvStep_iff {k n : ℕ} (hk2 : 2 ≤ k) (p : Partition n) :
    (¬ ∃ r, PhiInvStep k p r) ↔ p ∈ restricted n (¬ k ∣ ·) := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hstop j hj hdvd ↦ ?_, fun hp ⟨r, ⟨_, i, hi, hm, _⟩⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hdvd
    have hipos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ by have := p.parts_pos hj; simp [h0] at this
    rw [mul_comm k i] at hj
    have hm : 0 < p.parts.count (i * k) := Multiset.count_pos.mpr hj
    exact hstop ⟨phiInvStep k i p hipos hm, phiInvStep_rel hk2 p hipos hm⟩
  · exact (hp (i * k) (Multiset.count_pos.mp hm)) (dvd_mul_left k i)

/-- Well-foundedness of `PhiInvStep k`. -/
theorem wf_phiInvStep (k n : ℕ) : WellFounded (fun q p : Partition n ↦ PhiInvStep k p q) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun p : Partition n ↦ n - p.parts.card) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro q p ⟨hk2, i, hi, hm, rfl⟩
  have hcard := phiInvStep_card (by omega) p hi hm
  have hle := card_parts_le (phiInvStep k i p hi hm)
  change n - (phiInvStep k i p hi hm).parts.card < n - p.parts.card; omega

/-- **Termination of the inverse Glaisher algorithm**: for `2 ≤ k` and `q : Partition n`,
there exist `t ≤ (n - q.parts.card) / (k - 1)` and `p ∈ restricted n (¬ k ∣ ·)` with
`PhiInvSteps k t q p`. -/
theorem exists_phiInvSteps_terminating {k n : ℕ} (hk2 : 2 ≤ k) (q : Partition n) :
    ∃ t ≤ (n - q.parts.card) / (k - 1),
      ∃ p ∈ restricted n (¬ k ∣ ·), PhiInvSteps k t q p := by
  have h : ∀ q : Partition n, ∃ t, ∃ p ∈ restricted n (¬ k ∣ ·), PhiInvSteps k t q p := fun q ↦ by
    induction q using (wf_phiInvStep k n).induction with
    | h q ih =>
      by_cases hp : q ∈ restricted n (¬ k ∣ ·)
      · exact ⟨0, q, hp, .zero q⟩
      · have hcan : ∃ r, PhiInvStep k q r := by
          by_contra hnone; exact hp ((not_exists_phiInvStep_iff hk2 q).mp hnone)
        obtain ⟨r, hqr⟩ := hcan; obtain ⟨t, p, hp', hrp⟩ := ih r hqr
        exact ⟨t + 1, p, hp', phiInvSteps_head hqr hrp⟩
  obtain ⟨t, p, hp, hsteps⟩ := h q
  exact ⟨t, phiInvSteps_step_bound hk2 hsteps, p, hp, hsteps⟩

/-- **Confluence of the inverse Glaisher algorithm**: every terminating `PhiInvStep k` sequence
from `μ ∈ countRestricted n k` reaches `p ∈ restricted n (¬ k ∣ ·)` equal to
`((glaisherBijection n k _).symm μ).1`. -/
theorem phiInvStep_confluent {n k : ℕ} (hk2 : 2 ≤ k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {p : Partition n}
    (hreach : Relation.ReflTransGen (PhiInvStep k) μ.1 p) (hstop : ¬ ∃ r, PhiInvStep k p r) :
    p ∈ restricted n (¬ k ∣ ·) ∧ p = ((glaisherBijection n k (by omega)).symm μ).1 := by
  have hp : p ∈ restricted n (¬ k ∣ ·) := (not_exists_phiInvStep_iff hk2 p).mp hstop
  refine ⟨hp, Partition.ext (parts_eq_of_count_succ fun m ↦ ?_)⟩
  by_cases hdvd : k ∣ (m + 1)
  · rw [glaisherBijection_symm_apply, count_glaisherInv_of_dvd (by omega) μ hdvd]
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Multiset.count_eq_zero.mpr fun hmem ↦ hp _ hmem hdvd
  · rw [← glaisherBasisSum_of_mem_restricted hp (m + 1),
      reflTransGen_phiInvStep_glaisherBasisSum hreach hdvd,
      count_glaisherBijection_symm_of_not_dvd (by omega) hk2 μ hdvd]

/-- Step-counted form of inverse confluence (`PhiInvSteps`). -/
theorem phiInvSteps_confluent {n k t : ℕ} (hk2 : 2 ≤ k)
    (μ : {μ : Partition n // μ ∈ countRestricted n k}) {p : Partition n}
    (hsteps : PhiInvSteps k t μ.1 p) (hstop : ¬ ∃ r, PhiInvStep k p r) :
    p ∈ restricted n (¬ k ∣ ·) ∧ p = ((glaisherBijection n k (by omega)).symm μ).1 :=
  phiInvStep_confluent hk2 μ (phiInvSteps_iff_reflTransGen.mp ⟨t, hsteps⟩) hstop

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Trivial `k = 1`, `n = 0` behavior: `glaisherBijection 0 1 _` maps `default` to `default`. -/
theorem glaisherBijection_one_zero :
    (glaisherBijection 0 1 Nat.one_pos ⟨default, by simp [restricted]⟩).1 = default :=
  Subsingleton.elim _ default

/-- For `0 < n`, `restricted n (¬ 1 ∣ ·) = ∅`. -/
theorem restricted_one_eq_empty {n : ℕ} (hn : 0 < n) : restricted n (¬ 1 ∣ ·) = ∅ := by
  ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
  have hsum := p.parts_sum; rw [restricted_one_parts_eq_zero hp, Multiset.sum_zero] at hsum; omega

/-- For `0 < n`, `countRestricted n 1 = ∅`. -/
theorem countRestricted_one_eq_empty {n : ℕ} (hn : 0 < n) : countRestricted n 1 = ∅ := by
  ext μ; simp only [Finset.notMem_empty, iff_false]; intro hμ
  have hsum := μ.parts_sum; rw [countRestricted_one_parts_eq_zero hμ, Multiset.sum_zero] at hsum
  omega

private theorem phiStep_ofList (k i n : ℕ) (hk2 : 2 ≤ k) (hi : 0 < i)
    (l₁ l₂ : List ℕ) (hl₁ : (l₁ : Multiset ℕ).sum = n) (hl₂ : (l₂ : Multiset ℕ).sum = n)
    (hp₁ : ∀ a ∈ l₁, 0 < a) (hp₂ : ∀ a ∈ l₂, 0 < a) (hk : k ≤ l₁.count i)
    (hperm : (((l₁ : Multiset ℕ) - Multiset.replicate k i) + {i * k}) = (l₂ : Multiset ℕ)) :
    PhiStep k (Partition.ofSums n (l₁ : Multiset ℕ) hl₁)
      (Partition.ofSums n (l₂ : Multiset ℕ) hl₂) := by
  have hk' : k ≤ (Partition.ofSums n (l₁ : Multiset ℕ) hl₁).parts.count i := by
    rwa [ofList_parts_eq l₁ hl₁ hp₁, Multiset.coe_count]
  refine ⟨hk2, i, hi, hk', Partition.ext ?_⟩
  rw [phiStep_parts (by omega), ofList_parts_eq l₁ hl₁ hp₁, ofList_parts_eq l₂ hl₂ hp₂, hperm]

/-- Concrete `\Phi_2` witness on `n = 6`: `[1, 1, 1, 1, 1, 1]` maps to `[4, 2]`. -/
theorem glaisherBijection_two_ones_six :
    let p : Partition 6 := Partition.ofSums 6 ([1, 1, 1, 1, 1, 1] : List ℕ) (by decide)
    let hp : p ∈ restricted 6 (¬ 2 ∣ ·) := by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ofList_parts_eq _ _ (by decide)]; decide
    (glaisherBijection 6 2 (by decide) ⟨p, hp⟩).1 =
      Partition.ofSums 6 ([4, 2] : List ℕ) (by decide) := by
  intro p hp
  let p1 : Partition 6 := Partition.ofSums 6 ([2, 1, 1, 1, 1] : List ℕ) (by decide)
  let p2 : Partition 6 := Partition.ofSums 6 ([2, 2, 1, 1] : List ℕ) (by decide)
  let p3 : Partition 6 := Partition.ofSums 6 ([2, 2, 2] : List ℕ) (by decide)
  let q : Partition 6 := Partition.ofSums 6 ([4, 2] : List ℕ) (by decide)
  have s01 : PhiStep 2 p p1 := phiStep_ofList 2 1 6 (by decide) (by decide) _ _ _ _
    (by decide) (by decide) (by decide) (by decide)
  have s12 : PhiStep 2 p1 p2 := phiStep_ofList 2 1 6 (by decide) (by decide) _ _ _ _
    (by decide) (by decide) (by decide) (by decide)
  have s23 : PhiStep 2 p2 p3 := phiStep_ofList 2 1 6 (by decide) (by decide) _ _ _ _
    (by decide) (by decide) (by decide) (by decide)
  have s3q : PhiStep 2 p3 q := phiStep_ofList 2 2 6 (by decide) (by decide) _ _ _ _
    (by decide) (by decide) (by decide) (by decide)
  have hq : q ∈ countRestricted 6 2 := by
    simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ofList_parts_eq _ _ (by decide)]; decide
  exact (phiSteps_confluent (by decide) ⟨p, hp⟩
    (.succ (.succ (.succ (.succ (.zero p) s01) s12) s23) s3q)
    ((not_exists_phiStep_iff (by decide) q).mpr hq)).2.symm

/-- Explicit `1`-step execution of `PhiStep 3` on `[1, 1, 1, 1, 2]` terminating at `[3, 2, 1]`. -/
theorem phiSteps_three_example :
    let p : Partition 6 := Partition.ofSums 6 ([1, 1, 1, 1, 2] : List ℕ) (by decide)
    let q : Partition 6 := Partition.ofSums 6 ([3, 2, 1] : List ℕ) (by decide)
    PhiSteps 3 1 p q ∧ q ∈ countRestricted 6 3 := by
  intro p q
  have s01 : PhiStep 3 p q := phiStep_ofList 3 1 6 (by decide) (by decide) _ _ _ _
    (by decide) (by decide) (by decide) (by decide)
  have hq : q ∈ countRestricted 6 3 := by
    simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ofList_parts_eq _ _ (by decide)]; decide
  exact ⟨.succ (.zero p) s01, hq⟩

/-- Explicit `1`-step execution of `PhiInvStep 3` on `[3, 2, 1]` terminating at
`[1, 1, 1, 1, 2]`. -/
theorem phiInvSteps_three_example :
    let q : Partition 6 := Partition.ofSums 6 ([3, 2, 1] : List ℕ) (by decide)
    let p : Partition 6 := Partition.ofSums 6 ([1, 1, 1, 1, 2] : List ℕ) (by decide)
    PhiInvSteps 3 1 q p ∧ p ∈ restricted 6 (¬ 3 ∣ ·) := by
  intro q p
  have hm : 0 < q.parts.count (1 * 3) := by
    rw [ofList_parts_eq _ _ (by decide)]; decide
  have s01 : PhiInvStep 3 q p := by
    refine ⟨by decide, 1, Nat.one_pos, hm, Partition.ext ?_⟩
    rw [phiInvStep_parts, ofList_parts_eq _ _ (by decide), ofList_parts_eq _ _ (by decide)]
    decide
  have hp : p ∈ restricted 6 (¬ 3 ∣ ·) := by
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ofList_parts_eq _ _ (by decide)]; decide
  exact ⟨.succ (.zero q) s01, hp⟩

/-- Concrete `\Phi_3` witness on `n = 6`: `[1, 1, 1, 1, 2]` maps bijectively to `[3, 2, 1]`,
and `[3, 2, 1]` maps back to `[1, 1, 1, 1, 2]`. -/
theorem glaisherBijection_three_example :
    let p : Partition 6 := Partition.ofSums 6 ([1, 1, 1, 1, 2] : List ℕ) (by decide)
    let q : Partition 6 := Partition.ofSums 6 ([3, 2, 1] : List ℕ) (by decide)
    let hp : p ∈ restricted 6 (¬ 3 ∣ ·) := by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ofList_parts_eq _ _ (by decide)]; decide
    let hq : q ∈ countRestricted 6 3 := by
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ofList_parts_eq _ _ (by decide)]; decide
    (glaisherBijection 6 3 (by decide) ⟨p, hp⟩).1 = q ∧
      ((glaisherBijection 6 3 (by decide)).symm ⟨q, hq⟩).1 = p := by
  intro p q hp hq
  obtain ⟨hsteps, hq'⟩ := phiSteps_three_example
  have h1 : (glaisherBijection 6 3 (by decide) ⟨p, hp⟩).1 = q :=
    (phiSteps_confluent (by decide) ⟨p, hp⟩ hsteps
      ((not_exists_phiStep_iff (by decide) q).mpr hq')).2.symm
  refine ⟨h1, ?_⟩
  have heq : (⟨q, hq⟩ : {q : Partition 6 // q ∈ countRestricted 6 3}) =
      glaisherBijection 6 3 (by decide) ⟨p, hp⟩ := Subtype.ext h1.symm
  rw [heq, Equiv.symm_apply_apply]

/-- Sharpness witness for `0 < k`: at `k = 0` and `n = 1`,
`(restricted 1 (¬ 0 ∣ ·)).card = 1 ≠ 0 = (countRestricted 1 0).card`, so no bijection exists. -/
theorem glaisher_not_hold_zero :
    (restricted 1 (¬ 0 ∣ ·)).card ≠ (countRestricted 1 0).card ∧
      IsEmpty ({p : Partition 1 // p ∈ restricted 1 (¬ 0 ∣ ·)} ≃
        {q : Partition 1 // q ∈ countRestricted 1 0}) := by
  have h1 : (restricted 1 (¬ 0 ∣ ·)).card = 1 := by
    have hset : restricted 1 (¬ 0 ∣ ·) = {(default : Partition 1)} := by
      ext p; simp [Subsingleton.elim p default, restricted]
    rw [hset, Finset.card_singleton]
  have h2 : (countRestricted 1 0).card = 0 := by
    have hset : countRestricted 1 0 = ∅ := by
      ext q; simp [Subsingleton.elim q default, countRestricted]
    rw [hset, Finset.card_empty]
  refine ⟨by omega, ⟨fun e ↦ ?_⟩⟩
  have hp : (default : Partition 1) ∈ restricted 1 (¬ 0 ∣ ·) := by simp [restricted]
  have hq := (e ⟨default, hp⟩).2
  simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact Nat.not_lt_zero _ (hq 1 (by simp))

end Papers.arxiv_2207_12366
