module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_04622.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Sums over Square-Prime Twin Pairs (Section 6)

This module formalizes the SP-twin harmonic partial sum discussed in Section 6 ("Future work
and Conjectures") of `main.tex` (arXiv:2210.04622):
$$\sum_{\substack{s \le n \\ s, s+1 \in \mathrm{SP}}} \left(\frac{1}{s} + \frac{1}{s+1}\right),$$
preserving duplicate reciprocal contributions $1/y$ when $y$ belongs to two consecutive SP twin
pairs $(x, y)$ and $(y, z)$. Convergence of the full infinite series remains an open problem posed
in the source paper.

## Main declarations

- `spTwinHarmonicSum`: partial sum of `1 / s + 1 / (s + 1)` over SP twins `(s, s + 1)`
  with `s ≤ n`.
- `spTwinHarmonicSum_nonneg`, `spTwinHarmonicSum_mono`: nonnegativity and monotonicity.
- `spTwinHarmonicSum_triple_sub`: explicit consecutive-triple identity showing that when
  `x, x + 1, x + 2` are all SP, the reciprocal `1 / (x + 1)` is counted twice.
- `spTwinHarmonicSum_27_eq`, `spTwinHarmonicSum_triple_242`: concrete evaluations at
  the first SP twin `(27, 28)` and first SP triple `(242, 243, 244)`.

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 6: SP twin harmonic
  partial sum definition and consecutive-triple duplicate-counting observation.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2210_04622

/-- The partial sum `∑_{s ≤ n, s, s+1 ∈ SP} (1 / s + 1 / (s + 1))` over SP twin pairs
`(s, s + 1)` indexed by their smaller member `s ≤ n`. When `x, y, z` are consecutive SP
numbers (`y = x + 1`, `z = y + 1`), `1 / y` appears twice—once from `(x, y)` and once from
`(y, z)`. -/
noncomputable def spTwinHarmonicSum (n : ℕ) : ℝ :=
  ∑ s ∈ (spLEFinset n).filter (fun s ↦ IsSquarePrime (s + 1)),
    ((1 : ℝ) / (s : ℝ) + (1 : ℝ) / ((s : ℝ) + 1))

lemma spTwinHarmonicSum_def (n : ℕ) :
    spTwinHarmonicSum n =
      ∑ s ∈ (spLEFinset n).filter (fun s ↦ IsSquarePrime (s + 1)),
        ((1 : ℝ) / (s : ℝ) + (1 : ℝ) / ((s : ℝ) + 1)) :=
  rfl

theorem spTwinHarmonicSum_nonneg (n : ℕ) : 0 ≤ spTwinHarmonicSum n := by
  rw [spTwinHarmonicSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem spTwinHarmonicSum_mono : Monotone spTwinHarmonicSum := fun _ _ hmn ↦ by
  rw [spTwinHarmonicSum_def, spTwinHarmonicSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (spLEFinset_mono hmn)) fun _ _ _ ↦ by positivity

theorem spTwinHarmonicSum_eq_zero_of_lt_27 {n : ℕ} (hn : n < 27) :
    spTwinHarmonicSum n = 0 := by
  have h26 : spTwinHarmonicSum 26 = 0 := by
    rw [spTwinHarmonicSum_def]
    have hfilt : (spLEFinset 26).filter (fun s ↦ IsSquarePrime (s + 1)) = ∅ := by decide
    rw [hfilt, Finset.sum_empty]
  exact le_antisymm ((spTwinHarmonicSum_mono (by omega : n ≤ 26)).trans h26.le)
    (spTwinHarmonicSum_nonneg n)

/-- Step recurrence for `spTwinHarmonicSum` when `(n + 1, n + 2)` is an SP twin pair. -/
theorem spTwinHarmonicSum_succ_of_twin {n : ℕ} (h1 : IsSquarePrime (n + 1))
    (h2 : IsSquarePrime (n + 2)) :
    spTwinHarmonicSum (n + 1) =
      spTwinHarmonicSum n + ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) + (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
  rw [spTwinHarmonicSum_def, spTwinHarmonicSum_def]
  have hset : (spLEFinset (n + 1)).filter (fun s ↦ IsSquarePrime (s + 1)) =
      insert (n + 1) ((spLEFinset n).filter (fun s ↦ IsSquarePrime (s + 1))) := by
    ext s
    simp only [Finset.mem_filter, mem_spLEFinset, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hs_le, hs_sp⟩, hs1_sp⟩
      rcases eq_or_lt_of_le hs_le with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, hs_sp⟩, hs1_sp⟩
    · rintro (rfl | ⟨⟨hs_le, hs_sp⟩, hs1_sp⟩)
      · exact ⟨⟨le_rfl, h1⟩, h2⟩
      · exact ⟨⟨by omega, hs_sp⟩, hs1_sp⟩
  have hnot : n + 1 ∉ (spLEFinset n).filter (fun s ↦ IsSquarePrime (s + 1)) := by
    simp [mem_spLEFinset]
  rw [hset, Finset.sum_insert hnot, add_comm]

/-- Step recurrence for `spTwinHarmonicSum` when `(n + 1, n + 2)` is not an SP twin pair. -/
theorem spTwinHarmonicSum_succ_of_not_twin {n : ℕ}
    (hnot : ¬ (IsSquarePrime (n + 1) ∧ IsSquarePrime (n + 2))) :
    spTwinHarmonicSum (n + 1) = spTwinHarmonicSum n := by
  rw [spTwinHarmonicSum_def, spTwinHarmonicSum_def]
  congr 1
  ext s
  simp only [Finset.mem_filter, mem_spLEFinset]
  constructor
  · rintro ⟨⟨hs_le, hs_sp⟩, hs1_sp⟩
    refine ⟨⟨?_, hs_sp⟩, hs1_sp⟩
    by_contra hgt
    have heq : s = n + 1 := by omega
    subst heq
    exact hnot ⟨hs_sp, hs1_sp⟩
  · rintro ⟨⟨hs_le, hs_sp⟩, hs1_sp⟩
    exact ⟨⟨by omega, hs_sp⟩, hs1_sp⟩

/-- **Duplicate-counting identity for consecutive SP triples**: if `x, x + 1, x + 2` are three
consecutive SP numbers (with `1 ≤ x`), then advancing the cutoff from `x - 1` to `x + 1` adds
`1 / x + 1 / (x + 1) + 1 / (x + 1) + 1 / (x + 2)`, counting `1 / (x + 1)` twice. -/
theorem spTwinHarmonicSum_triple_sub {x : ℕ} (hx1 : IsSquarePrime x)
    (hx2 : IsSquarePrime (x + 1)) (hx3 : IsSquarePrime (x + 2)) :
    spTwinHarmonicSum (x + 1) - spTwinHarmonicSum (x - 1) =
      (1 : ℝ) / (x : ℝ) + (1 : ℝ) / ((x : ℝ) + 1) +
        (1 : ℝ) / ((x : ℝ) + 1) + (1 : ℝ) / ((x : ℝ) + 2) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx1.ne_zero
  have hstep1 := spTwinHarmonicSum_succ_of_twin hx1 hx2
  have hstep2 := spTwinHarmonicSum_succ_of_twin hx2 hx3
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hstep1 hstep2 ⊢
  push_cast at hstep1 hstep2 ⊢
  rw [show (y : ℝ) + 1 + 1 + 1 = ((y : ℝ) + 1) + 2 by ring,
    show (y : ℝ) + 1 + 1 = ((y : ℝ) + 1) + 1 by ring] at hstep2
  linarith

/-- Exact value at the smallest SP twin `(27, 28)`:
`spTwinHarmonicSum 27 = 1 / 27 + 1 / 28`. -/
theorem spTwinHarmonicSum_27_eq :
    spTwinHarmonicSum 27 = (1 : ℝ) / 27 + (1 : ℝ) / 28 := by
  have h0 := spTwinHarmonicSum_eq_zero_of_lt_27 (n := 26) (by omega)
  have h1 := spTwinHarmonicSum_succ_of_twin (n := 26)
    isSquarePrime_twin_27.1 isSquarePrime_twin_27.2
  rw [h0, zero_add] at h1
  norm_num at h1 ⊢
  exact h1

/-- Lower bound from the smallest SP twin `(27, 28)` for all `n ≥ 27`. -/
theorem spTwinHarmonicSum_ge_of_ge_27 {n : ℕ} (hn : 27 ≤ n) :
    (1 : ℝ) / 27 + (1 : ℝ) / 28 ≤ spTwinHarmonicSum n :=
  spTwinHarmonicSum_27_eq.symm.le.trans (spTwinHarmonicSum_mono hn)

/-- Concrete consecutive SP triple `(242, 243, 244)` (`242 = 2 * 11^2`, `243 = 3 * 9^2`,
`244 = 61 * 2^2`), witnessing duplicate counting of `1 / 243`. -/
theorem spTwinHarmonicSum_triple_242 :
    IsSquarePrime 242 ∧ IsSquarePrime 243 ∧ IsSquarePrime 244 ∧
      spTwinHarmonicSum 243 - spTwinHarmonicSum 241 =
        (1 : ℝ) / 242 + (1 : ℝ) / 243 + (1 : ℝ) / 243 + (1 : ℝ) / 244 := by
  have h242 : IsSquarePrime 242 := ⟨2, 11, Nat.prime_two, by decide, by norm_num⟩
  have h243 : IsSquarePrime 243 := ⟨3, 9, by decide, by decide, by norm_num⟩
  have h244 : IsSquarePrime 244 := ⟨61, 2, by decide, by decide, by norm_num⟩
  refine ⟨h242, h243, h244, ?_⟩
  have h := spTwinHarmonicSum_triple_sub h242 h243 h244
  norm_num at h ⊢
  exact h

end Papers.arxiv_2210_04622
