module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis,
   "Constructive Combinatorics of Dickson's Lemma", arXiv:2204.11298 (v1),
   https://arxiv.org/abs/2204.11298v1. Original paper copyright (c) 2022 Iosif Petrakis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_11298.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# One-Step Unprovability Results for Dickson's Lemma

This module formalizes the one-step unprovability results from Iosif Petrakis,
*Constructive Combinatorics of Dickson's Lemma* (`arXiv:2204.11298v1`), showing constructively that
lower-dimensional finite instances of Dickson's lemma cannot directly imply higher-dimensional
instances in a single coordinate-encoding step:

1. **Order-reflection obstruction on `ℕ × ℕ`**:
   `Papers.arxiv_2204_11298.forall_exists_le_not_le_prod2` and
   `Papers.arxiv_2204_11298.not_exists_monotone_reflecting_prod2`.
2. **Bounded monochromatic-subsequence versus cross-comparison dichotomy**:
   `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le_bounded`,
   `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le`, and
   `Papers.arxiv_2204_11298.exists_isMonochromaticSet_lt_or_cross_le`, valid for every `M : ℕ`
   (including `M = 0`) with explicit index bound `((l - 1) * M + 1) * (α n₁ + 1)`.
3. **One-step unprovability of `\mathrm{DL}(2, 2)` from `\mathrm{DL}(1, l)`**:
   `Papers.arxiv_2204_11298.exists_chain_le_not_le_prod2` (proved via `l = 2`, `l = 3`, and
   `l - 2 → l`) and `Papers.arxiv_2204_11298.not_exists_oneStep_dlOne_to_dlTwoTwo`.
4. **One-step unprovability of `\mathrm{DL}(3, 2)` from `\mathrm{DL}(2, 2)`**:
   `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3_of_eq_zero`,
   `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3`,
   `Papers.arxiv_2204_11298.exists_pair_le_not_le_prod3`, and
   `Papers.arxiv_2204_11298.not_exists_oneStep_dlTwoTwo_to_dlThreeTwo`.

## Main declarations

- `Papers.arxiv_2204_11298.forall_exists_le_not_le_prod2`,
  `Papers.arxiv_2204_11298.not_exists_monotone_reflecting_prod2`: positive and negative
  formulations of the impossibility of order-reflecting maps `ℕ × ℕ → ℕ`.
- `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le_bounded`,
  `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le`,
  `Papers.arxiv_2204_11298.exists_isMonochromaticSet_lt_or_cross_le`: bounded and unbounded
  monochromatic-subsequence versus cross-comparison dichotomy for two sequences.
- `Papers.arxiv_2204_11298.exists_chain_le_not_le_prod2`,
  `Papers.arxiv_2204_11298.not_exists_oneStep_dlOne_to_dlTwoTwo`: `f`-monotone coordinatewise bad
  chains of length `l > 1` in `ℕ × ℕ` and non-existence of one-step reductions from
  `\mathrm{DL}(1, l)` to `\mathrm{DL}(2, 2)`.
- `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3_of_eq_zero`,
  `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3`,
  `Papers.arxiv_2204_11298.exists_pair_le_not_le_prod3`,
  `Papers.arxiv_2204_11298.not_exists_oneStep_dlTwoTwo_to_dlThreeTwo`: basic zero-value step,
  inductive existence of `(f₁, f₂)`-monotone coordinatewise bad pairs in `ℕ × ℕ × ℕ`, and
  non-existence of one-step reductions from `\mathrm{DL}(2, 2)` to `\mathrm{DL}(3, 2)`.

## Source correspondence

- `\label{sec: un}` warmup (`main.tex`, lines 995–1011):
  `Papers.arxiv_2204_11298.not_exists_monotone_reflecting_prod2`,
  `Papers.arxiv_2204_11298.forall_exists_le_not_le_prod2`.
- `\label{lem-one}` and extracted-bound remark (`main.tex`,
  lines 1016–1053): `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le_bounded`,
  `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le`,
  `Papers.arxiv_2204_11298.exists_isMonochromaticSet_lt_or_cross_le`.
- `\label{thm-1l}` (`main.tex`, lines 1059–1117):
  `Papers.arxiv_2204_11298.exists_chain_le_not_le_prod2`.
- `\label{cor-1l}` (`main.tex`, lines 1124–1129):
  `Papers.arxiv_2204_11298.not_exists_oneStep_dlOne_to_dlTwoTwo`.
- `\label{thm-2232}` and basic proof-step (`main.tex`,
  lines 1144–1220): `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3_of_eq_zero`,
  `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3`,
  `Papers.arxiv_2204_11298.exists_pair_le_not_le_prod3`.
- `\label{cor-2232}` (`main.tex`, lines 1222–1228):
  `Papers.arxiv_2204_11298.not_exists_oneStep_dlTwoTwo_to_dlThreeTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11298

section WarmupProd2

/-- Constructive positive formulation of non-reflectivity on `ℕ × ℕ`: for every function
`f : ℕ × ℕ → ℕ`, there exist natural numbers `n₁, n₂, m₁, m₂` such that
`f (n₁, n₂) ≤ f (m₁, m₂)` while `¬ (n₁ ≤ m₁ ∧ n₂ ≤ m₂)`. -/
theorem forall_exists_le_not_le_prod2 (f : ℕ × ℕ → ℕ) :
    ∃ n₁ n₂ m₁ m₂ : ℕ, f (n₁, n₂) ≤ f (m₁, m₂) ∧ ¬ (n₁ ≤ m₁ ∧ n₂ ≤ m₂) := by
  rcases Nat.le_total (f (0, 1)) (f (1, 0)) with hle | hle
  · exact ⟨0, 1, 1, 0, hle, by omega⟩
  · exact ⟨1, 0, 0, 1, hle, by omega⟩

/-- No function `f : ℕ × ℕ → ℕ` reflects the natural order into the coordinatewise product order on
`ℕ × ℕ`: it is false that `f (n₁, n₂) ≤ f (m₁, m₂) → n₁ ≤ m₁ ∧ n₂ ≤ m₂` for all
`n₁, n₂, m₁, m₂ : ℕ`. -/
theorem not_exists_monotone_reflecting_prod2 :
    ¬ ∃ f : ℕ × ℕ → ℕ, ∀ n₁ n₂ m₁ m₂ : ℕ, f (n₁, n₂) ≤ f (m₁, m₂) → n₁ ≤ m₁ ∧ n₂ ≤ m₂ := by
  rintro ⟨f, hf⟩
  obtain ⟨n₁, n₂, m₁, m₂, hle, hnot⟩ := forall_exists_le_not_le_prod2 f
  exact hnot (hf n₁ n₂ m₁ m₂ hle)

end WarmupProd2

section MonochromaticOrCrossComparison

/-- Strong one-dimensional two-term Dickson step `\mathrm{DL}^*(1, 2)`: every sequence `α : ℕ → ℕ`
admits an index `i < α 0 + 1` with `α i ≤ α (i + 1)`. -/
private lemma exists_le_succ_lt (α : ℕ → ℕ) : ∃ i < α 0 + 1, α i ≤ α (i + 1) := by
  suffices haux : ∀ (n : ℕ) (β : ℕ → ℕ), β 0 ≤ n → ∃ i < β 0 + 1, β i ≤ β (i + 1) from
    haux (α 0) α le_rfl
  intro n
  induction n with
  | zero =>
    intro β hβ
    exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    intro β hβ
    rcases le_or_gt (β 0) n with hle | hgt
    · exact ih β hle
    · rcases le_or_gt (β 0) (β 1) with h01 | h01
      · exact ⟨0, Nat.zero_lt_succ (β 0), h01⟩
      · have h1 : (fun k ↦ β (k + 1)) 0 ≤ n := by
          change β (0 + 1) ≤ n
          rw [Nat.zero_add]
          omega
        obtain ⟨j, hj_lt, hj_le⟩ := ih (fun k ↦ β (k + 1)) h1
        change j < β (0 + 1) + 1 at hj_lt
        rw [Nat.zero_add] at hj_lt
        exact ⟨j + 1, by omega, hj_le⟩

/-- Finite pigeonhole extraction on `{0, …, (l - 1) * M}`: if `1 < l` and `γ i < M` for every
`i < (l - 1) * M + 1`, then `γ` admits a strictly monotone constant subsequence of length `l`
supported in `{0, …, (l - 1) * M}`. -/
private lemma exists_const_subseq_of_forall_lt {M l : ℕ} (hl : 1 < l) {γ : ℕ → ℕ}
    (hγ : ∀ i < (l - 1) * M + 1, γ i < M) :
    ∃ idx : Fin l → ℕ,
      StrictMono idx ∧
        (∀ r : Fin l, idx r < (l - 1) * M + 1) ∧
        (∀ r : Fin l, γ (idx r) = γ (idx ⟨0, Nat.zero_lt_of_lt hl⟩) ∧ γ (idx r) < M) := by
  let K : ℕ := (l - 1) * M + 1
  have hmaps : ∀ i ∈ Finset.range K, γ i ∈ Finset.range M := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact hγ i hi
  have hcard : (Finset.range M).card * (l - 1) < (Finset.range K).card := by
    simp only [Finset.card_range, K]
    rw [Nat.mul_comm]
    exact Nat.lt_succ_self ((l - 1) * M)
  obtain ⟨c, hc_mem, hc_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  rw [Finset.mem_range] at hc_mem
  let fiber : Finset ℕ := (Finset.range K).filter (fun i ↦ γ i = c)
  have hle_fiber : l ≤ fiber.card := by
    change l - 1 < fiber.card at hc_card
    omega
  let emb := fiber.orderEmbOfFin rfl
  let idx : Fin l → ℕ := fun r ↦ emb (Fin.castLE hle_fiber r)
  have hmono : StrictMono idx := fun _ _ hab ↦ emb.strictMono hab
  have hmem : ∀ r : Fin l, idx r ∈ fiber := fun r ↦
    Finset.orderEmbOfFin_mem fiber rfl (Fin.castLE hle_fiber r)
  have hlt_K : ∀ r : Fin l, idx r < K := fun r ↦
    Finset.mem_range.mp (Finset.mem_filter.mp (hmem r)).1
  have heq_c : ∀ r : Fin l, γ (idx r) = c := fun r ↦ (Finset.mem_filter.mp (hmem r)).2
  refine ⟨idx, hmono, hlt_K, fun r ↦ ?_⟩
  rw [heq_c r, heq_c ⟨0, Nat.zero_lt_of_lt hl⟩]
  exact ⟨rfl, hc_mem⟩

/-- Bounded monochromatic-subsequence versus cross-comparison dichotomy: for every `M : ℕ`
(including `M = 0`), `l > 1`, and `α, β : ℕ → ℕ`, with `K = (l - 1) * M + 1`, there exists an anchor
index `n₁ < K` such that either `α` or `β` is constant and strictly below `M` along a strictly
monotone length-`l` chain `idx` starting at `n₁` with `idx r ≤ K * (α n₁ + 1)`, or there exist
indices `n, m ≤ K * (α n₁ + 1)` with `(M ≤ α n ∧ α n ≤ β m) ∨ (M ≤ β n ∧ β n ≤ α m)`. -/
theorem exists_const_lt_or_cross_le_bounded (M : ℕ) {l : ℕ} (hl : 1 < l) (α β : ℕ → ℕ) :
    ∃ n₁ < (l - 1) * M + 1,
      (∃ idx : Fin l → ℕ,
        StrictMono idx ∧
          idx ⟨0, Nat.zero_lt_of_lt hl⟩ = n₁ ∧
          (∀ r : Fin l, idx r ≤ ((l - 1) * M + 1) * (α n₁ + 1)) ∧
          ((∀ r : Fin l,
              α (idx r) = α (idx ⟨0, Nat.zero_lt_of_lt hl⟩) ∧ α (idx r) < M) ∨
            (∀ r : Fin l,
              β (idx r) = β (idx ⟨0, Nat.zero_lt_of_lt hl⟩) ∧ β (idx r) < M))) ∨
      (∃ n m : ℕ,
        n ≤ ((l - 1) * M + 1) * (α n₁ + 1) ∧
          m ≤ ((l - 1) * M + 1) * (α n₁ + 1) ∧
          ((M ≤ α n ∧ α n ≤ β m) ∨ (M ≤ β n ∧ β n ≤ α m))) := by
  let K : ℕ := (l - 1) * M + 1
  have hK_le : ∀ x : ℕ, K ≤ K * (x + 1) := fun x ↦ Nat.le_mul_of_pos_right K (Nat.succ_pos x)
  by_cases hα : ∀ i < K, α i < M
  · obtain ⟨idx, hmono, hlt, hconst⟩ := exists_const_subseq_of_forall_lt hl hα
    let r₀ : Fin l := ⟨0, Nat.zero_lt_of_lt hl⟩
    refine ⟨idx r₀, hlt r₀, Or.inl ⟨idx, hmono, rfl, fun r ↦ ?_, Or.inl hconst⟩⟩
    exact Nat.le_trans (Nat.le_of_lt (hlt r)) (hK_le (α (idx r₀)))
  · by_cases hβ : ∀ i < K, β i < M
    · obtain ⟨idx, hmono, hlt, hconst⟩ := exists_const_subseq_of_forall_lt hl hβ
      let r₀ : Fin l := ⟨0, Nat.zero_lt_of_lt hl⟩
      refine ⟨idx r₀, hlt r₀, Or.inl ⟨idx, hmono, rfl, fun r ↦ ?_, Or.inr hconst⟩⟩
      exact Nat.le_trans (Nat.le_of_lt (hlt r)) (hK_le (α (idx r₀)))
    · push Not at hα hβ
      obtain ⟨n₁, hn₁_lt, hn₁_ge⟩ := hα
      obtain ⟨m₁, hm₁_lt, hm₁_ge⟩ := hβ
      have hn₁_le : n₁ ≤ K * (α n₁ + 1) :=
        Nat.le_trans (Nat.le_of_lt hn₁_lt) (hK_le (α n₁))
      have hm₁_le : m₁ ≤ K * (α n₁ + 1) :=
        Nat.le_trans (Nat.le_of_lt hm₁_lt) (hK_le (α n₁))
      rcases Nat.le_total (α n₁) (β m₁) with hle | hle
      · exact ⟨n₁, hn₁_lt, Or.inr ⟨n₁, m₁, hn₁_le, hm₁_le, Or.inl ⟨hn₁_ge, hle⟩⟩⟩
      · exact ⟨n₁, hn₁_lt, Or.inr ⟨m₁, n₁, hm₁_le, hn₁_le, Or.inr ⟨hm₁_ge, hle⟩⟩⟩

/-- Monochromatic-subsequence versus cross-comparison dichotomy for two sequences: for every
`M : ℕ`, `l > 1`, and `α, β : ℕ → ℕ`, either there exists a strictly monotone sequence of `l`
indices along which `α` (or `β`) is constant and strictly smaller than `M`, or there exist `n, m`
with `(M ≤ α n ∧ α n ≤ β m) ∨ (M ≤ β n ∧ β n ≤ α m)`. -/
theorem exists_const_lt_or_cross_le (M : ℕ) {l : ℕ} (hl : 1 < l) (α β : ℕ → ℕ) :
    (∃ idx : Fin l → ℕ,
      StrictMono idx ∧
        ((∀ r : Fin l,
            α (idx r) = α (idx ⟨0, Nat.zero_lt_of_lt hl⟩) ∧ α (idx r) < M) ∨
          (∀ r : Fin l,
            β (idx r) = β (idx ⟨0, Nat.zero_lt_of_lt hl⟩) ∧ β (idx r) < M))) ∨
      ∃ n m : ℕ, (M ≤ α n ∧ α n ≤ β m) ∨ (M ≤ β n ∧ β n ≤ α m) := by
  obtain ⟨_, _, ⟨idx, hmono, _, _, hconst⟩ | ⟨n, m, _, _, hcross⟩⟩ :=
    exists_const_lt_or_cross_le_bounded M hl α β
  · exact Or.inl ⟨idx, hmono, hconst⟩
  · exact Or.inr ⟨n, m, hcross⟩

/-- Reformulation of `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le` via
`Papers.arxiv_2204_11298.IsMonochromaticSet` on `Set.range idx`. -/
theorem exists_isMonochromaticSet_lt_or_cross_le (M : ℕ) {l : ℕ} (hl : 1 < l) (α β : ℕ → ℕ) :
    (∃ idx : Fin l → ℕ,
      StrictMono idx ∧
        ((IsMonochromaticSet α (Set.range idx) ∧ ∀ r : Fin l, α (idx r) < M) ∨
          (IsMonochromaticSet β (Set.range idx) ∧ ∀ r : Fin l, β (idx r) < M))) ∨
      ∃ n m : ℕ, (M ≤ α n ∧ α n ≤ β m) ∨ (M ≤ β n ∧ β n ≤ α m) := by
  rcases exists_const_lt_or_cross_le M hl α β with ⟨idx, hmono, hα | hβ⟩ | hcross
  · refine Or.inl ⟨idx, hmono, Or.inl ⟨isMonochromaticSet_range_iff.mpr fun r s ↦ ?_,
      fun r ↦ (hα r).2⟩⟩
    rw [(hα r).1, (hα s).1]
  · refine Or.inl ⟨idx, hmono, Or.inr ⟨isMonochromaticSet_range_iff.mpr fun r s ↦ ?_,
      fun r ↦ (hβ r).2⟩⟩
    rw [(hβ r).1, (hβ s).1]
  · exact Or.inr hcross

end MonochromaticOrCrossComparison

section OneStepUnprovabilityFromDlOne

/-- Builds a length-`2` chain `![p, q]` in `ℕ × ℕ` from two pairs `p, q` bounded below by `m` with
`f p ≤ f q` and `¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)`. -/
private lemma pair_chain_prod2 (m : ℕ) (f : ℕ × ℕ → ℕ) (p q : ℕ × ℕ)
    (hp : m ≤ p.1 ∧ m ≤ p.2) (hq : m ≤ q.1 ∧ m ≤ q.2)
    (hle : f p ≤ f q) (hbad : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) :
    ∃ idx : Fin 2 → ℕ × ℕ,
      (∀ s : Fin 2, m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin 2) (hr : r.1 + 1 < 2), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin 2, r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  let idx : Fin 2 → ℕ × ℕ := fun r ↦ if r.1 = 0 then p else q
  refine ⟨idx, fun s ↦ ?_, fun r hr ↦ ?_, fun r s hrs ↦ ?_⟩
  · dsimp only [idx]; split_ifs <;> assumption
  · dsimp only [idx]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    exact hle
  · dsimp only [idx]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    exact hbad

/-- Length-`2` base case for `exists_chain_le_not_le_prod2`, proved via `\mathrm{DL}^*(1, 2)` on the
interleaved sequence `2n ↦ f (m + n + 1, m)`, `2n + 1 ↦ f (m, m + n + 1)`. -/
private lemma exists_chain_prod2_two (m : ℕ) (f : ℕ × ℕ → ℕ) :
    ∃ idx : Fin 2 → ℕ × ℕ,
      (∀ s : Fin 2, m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin 2) (hr : r.1 + 1 < 2), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin 2, r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  let α : ℕ → ℕ := fun i ↦
    if i % 2 = 0 then f (m + (i / 2 + 1), m) else f (m, m + (i / 2 + 1))
  obtain ⟨i, _, hi_le⟩ := exists_le_succ_lt α
  let k : ℕ := i / 2
  rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
  · have hi_succ : (i + 1) % 2 = 1 := by omega
    have hdiv_succ : (i + 1) / 2 = k := by omega
    have hstep : f (m + (k + 1), m) ≤ f (m, m + (k + 1)) := by
      simpa only [α, hmod, ↓reduceIte, hi_succ, one_ne_zero, hdiv_succ, k] using hi_le
    exact pair_chain_prod2 m f (m + (k + 1), m) (m, m + (k + 1))
      ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩ hstep (by omega)
  · have hi_succ : (i + 1) % 2 = 0 := by omega
    have hdiv_succ : (i + 1) / 2 = k + 1 := by omega
    have hstep : f (m, m + (k + 1)) ≤ f (m + (k + 2), m) := by
      simpa only [α, hmod, one_ne_zero, ↓reduceIte, hi_succ, hdiv_succ, k] using hi_le
    exact pair_chain_prod2 m f (m, m + (k + 1)) (m + (k + 2), m)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ hstep (by omega)

/-- Reversing a strictly monotone constant subsequence along a slice `slice : ℕ → ℕ × ℕ` yields a
length-`l` `f`-monotone chain in `ℕ × ℕ` failing coordinatewise dominance on all `r < s`. -/
private lemma chain_of_const_subseq {l : ℕ} (hl : 1 < l) (m : ℕ) (f : ℕ × ℕ → ℕ)
    (slice : ℕ → ℕ × ℕ) (hslice_ge : ∀ n : ℕ, m ≤ (slice n).1 ∧ m ≤ (slice n).2)
    (hslice_bad : ∀ a b : ℕ, a < b → ¬ ((slice b).1 ≤ (slice a).1 ∧ (slice b).2 ≤ (slice a).2))
    {sub : Fin l → ℕ} (hmono : StrictMono sub)
    (hconst : ∀ r : Fin l, f (slice (sub r)) = f (slice (sub ⟨0, Nat.zero_lt_of_lt hl⟩))) :
    ∃ idx : Fin l → ℕ × ℕ,
      (∀ s : Fin l, m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin l) (hr : r.1 + 1 < l), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin l, r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  let idx : Fin l → ℕ × ℕ := fun r ↦ slice (sub r.rev)
  refine ⟨idx, fun s ↦ hslice_ge (sub s.rev), fun r hr ↦ ?_, fun r s hrs ↦ ?_⟩
  · dsimp only [idx]
    rw [hconst r.rev, hconst (⟨r.1 + 1, hr⟩ : Fin l).rev]
  · exact hslice_bad (sub s.rev) (sub r.rev) (hmono (Fin.rev_lt_rev.mpr hrs))

/-- Appends two boundary pairs `p, q : ℕ × ℕ` (each having at least one coordinate `≤ m`) to an
`(m + 1)`-bounded chain `prev : Fin d → ℕ × ℕ`, producing an `m`-bounded chain of length `d + 2`. -/
private lemma append_two_chain_prod2 {d : ℕ} (hd : 0 < d) (m : ℕ) (f : ℕ × ℕ → ℕ)
    (prev : Fin d → ℕ × ℕ)
    (hprev_ge : ∀ s : Fin d, m + 1 ≤ (prev s).1 ∧ m + 1 ≤ (prev s).2)
    (hprev_le : ∀ (r : Fin d) (hr : r.1 + 1 < d), f (prev r) ≤ f (prev ⟨r.1 + 1, hr⟩))
    (hprev_bad : ∀ r s : Fin d, r < s → ¬ ((prev r).1 ≤ (prev s).1 ∧ (prev r).2 ≤ (prev s).2))
    (p q : ℕ × ℕ)
    (hp_ge : m ≤ p.1 ∧ m ≤ p.2) (hp_bd : p.1 ≤ m ∨ p.2 ≤ m)
    (hq_ge : m ≤ q.1 ∧ m ≤ q.2) (hq_bd : q.1 ≤ m ∨ q.2 ≤ m)
    (hpq_bad : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2))
    (hlink : f (prev ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) ≤ f p)
    (hpq_le : f p ≤ f q) :
    ∃ idx : Fin (d + 2) → ℕ × ℕ,
      (∀ s : Fin (d + 2), m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin (d + 2)) (hr : r.1 + 1 < d + 2), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin (d + 2), r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  let idx : Fin (d + 2) → ℕ × ℕ := fun r ↦
    if hr : r.1 < d then prev ⟨r.1, hr⟩ else if r.1 = d then p else q
  refine ⟨idx, fun s ↦ ?_, fun r hr ↦ ?_, fun r s hrs ↦ ?_⟩
  · dsimp only [idx]
    split_ifs with hs1
    · have h := hprev_ge ⟨s.1, hs1⟩
      exact ⟨by omega, by omega⟩
    · exact hp_ge
    · exact hq_ge
  · dsimp only [idx]
    by_cases hr1 : r.1 + 1 < d
    · have hr0 : r.1 < d := by omega
      rw [dite_eq_left hr0, dite_eq_left hr1]
      exact hprev_le ⟨r.1, hr0⟩ hr1
    · by_cases hr0 : r.1 < d
      · have hrd : r.1 = d - 1 := by omega
        have hsucc_eq : r.1 + 1 = d := by omega
        have hnot_lt : ¬ r.1 + 1 < d := by omega
        rw [dite_eq_left hr0, dite_eq_right hnot_lt, ite_eq_left hsucc_eq]
        have hfin : (⟨r.1, hr0⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext hrd
        rwa [hfin]
      · have hrd : r.1 = d := by omega
        have hnot_lt : ¬ r.1 + 1 < d := by omega
        have hsucc_ne : r.1 + 1 ≠ d := by omega
        rw [dite_eq_right hr0, ite_eq_left hrd, dite_eq_right hnot_lt, ite_eq_right hsucc_ne]
        exact hpq_le
  · dsimp only [idx]
    by_cases hs1 : s.1 < d
    · have hr1 : r.1 < d := Nat.lt_trans hrs hs1
      rw [dite_eq_left hr1, dite_eq_left hs1]
      exact hprev_bad ⟨r.1, hr1⟩ ⟨s.1, hs1⟩ hrs
    · by_cases hr1 : r.1 < d
      · have hge := hprev_ge ⟨r.1, hr1⟩
        rw [dite_eq_left hr1, dite_eq_right hs1]
        split_ifs
        · rcases hp_bd with hp1 | hp2 <;> omega
        · rcases hq_bd with hq1 | hq2 <;> omega
      · have hrd : r.1 = d := by omega
        have hsd : s.1 ≠ d := by omega
        rw [dite_eq_right hr1, ite_eq_left hrd, dite_eq_right hs1, ite_eq_right hsd]
        exact hpq_bad

/-- Inductive step `d → d + 2` for `exists_chain_le_not_le_prod2`: extends any `(m + 1)`-bounded
chain of length `d ≥ 1` to an `m`-bounded chain of length `d + 2` via `exists_const_lt_or_cross_le`
with `M = f (prev ⟨d - 1, _⟩)`. -/
private lemma step_chain_prod2 {d : ℕ} (hd : 0 < d) (m : ℕ) (f : ℕ × ℕ → ℕ)
    (prev : Fin d → ℕ × ℕ)
    (hprev_ge : ∀ s : Fin d, m + 1 ≤ (prev s).1 ∧ m + 1 ≤ (prev s).2)
    (hprev_le : ∀ (r : Fin d) (hr : r.1 + 1 < d), f (prev r) ≤ f (prev ⟨r.1 + 1, hr⟩))
    (hprev_bad : ∀ r s : Fin d, r < s → ¬ ((prev r).1 ≤ (prev s).1 ∧ (prev r).2 ≤ (prev s).2)) :
    ∃ idx : Fin (d + 2) → ℕ × ℕ,
      (∀ s : Fin (d + 2), m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin (d + 2)) (hr : r.1 + 1 < d + 2), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin (d + 2), r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  have hl : 1 < d + 2 := by omega
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  rcases exists_const_lt_or_cross_le (f (prev last)) hl
      (fun n ↦ f (m, m + n + 1)) (fun n ↦ f (m + n + 1, m)) with
    ⟨sub, hmono, hα | hβ⟩ | ⟨i, j, hij | hji⟩
  · exact chain_of_const_subseq hl m f (fun n ↦ (m, m + n + 1))
      (fun _ ↦ ⟨le_rfl, by omega⟩) (fun _ _ hab ↦ by dsimp only; omega)
      hmono fun r ↦ (hα r).1
  · exact chain_of_const_subseq hl m f (fun n ↦ (m + n + 1, m))
      (fun _ ↦ ⟨by omega, le_rfl⟩) (fun _ _ hab ↦ by dsimp only; omega)
      hmono fun r ↦ (hβ r).1
  · exact append_two_chain_prod2 hd m f prev hprev_ge hprev_le hprev_bad
      (m, m + i + 1) (m + j + 1, m)
      ⟨le_rfl, by omega⟩ (Or.inl le_rfl) ⟨by omega, le_rfl⟩ (Or.inr le_rfl)
      (by omega) hij.1 hij.2
  · exact append_two_chain_prod2 hd m f prev hprev_ge hprev_le hprev_bad
      (m + i + 1, m) (m, m + j + 1)
      ⟨by omega, le_rfl⟩ (Or.inr le_rfl) ⟨le_rfl, by omega⟩ (Or.inl le_rfl)
      (by omega) hji.1 hji.2

/-- Positive arbitrary-length unprovability theorem on `ℕ × ℕ`: for every `l > 1`, lower bound
`m : ℕ`, and `f : ℕ × ℕ → ℕ`, there exists a length-`l` sequence `idx : Fin l → ℕ × ℕ` with both
coordinates bounded below by `m`, consecutive values `f (idx r) ≤ f (idx (r + 1))` nondecreasing,
and `(idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2` false for all `r < s`. -/
theorem exists_chain_le_not_le_prod2 {l : ℕ} (hl : 1 < l) (m : ℕ) (f : ℕ × ℕ → ℕ) :
    ∃ idx : Fin l → ℕ × ℕ,
      (∀ s : Fin l, m ≤ (idx s).1 ∧ m ≤ (idx s).2) ∧
        (∀ (r : Fin l) (hr : r.1 + 1 < l), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) ∧
        (∀ r s : Fin l, r < s → ¬ ((idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2)) := by
  induction l using Nat.strong_induction_on generalizing m with
  | ind l ih =>
    match l with
    | 0 | 1 => exact False.elim (by omega)
    | 2 => exact exists_chain_prod2_two m f
    | 3 =>
      exact step_chain_prod2 Nat.one_pos m f (fun _ ↦ (m + 1, m + 1))
        (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        (fun r hr ↦ False.elim (by omega))
        (fun r s hrs ↦ False.elim (by omega))
    | d + 4 =>
      obtain ⟨prev, hge, hle, hbad⟩ :=
        ih (d + 2) (by omega) (by omega) (m + 1)
      exact step_chain_prod2 (by omega : 0 < d + 2) m f prev hge hle hbad

/-- For every `l > 2`, no function `f : ℕ × ℕ → ℕ` forces every `f`-nondecreasing `l`-tuple in
`ℕ × ℕ` to contain an ordered pair `r < s` with coordinatewise dominance; thus `\mathrm{DL}(1, l)`
cannot prove `\mathrm{DL}(2, 2)` in one step. -/
theorem not_exists_oneStep_dlOne_to_dlTwoTwo {l : ℕ} (hl : 2 < l) :
    ¬ ∃ f : ℕ × ℕ → ℕ,
      ∀ idx : Fin l → ℕ × ℕ,
        (∀ (r : Fin l) (hr : r.1 + 1 < l), f (idx r) ≤ f (idx ⟨r.1 + 1, hr⟩)) →
          ∃ r s : Fin l, r < s ∧ (idx r).1 ≤ (idx s).1 ∧ (idx r).2 ≤ (idx s).2 := by
  rintro ⟨f, hf⟩
  obtain ⟨idx, _, hstep, hbad⟩ := exists_chain_le_not_le_prod2 (Nat.lt_of_succ_lt hl) 0 f
  obtain ⟨r, s, hrs, hdom⟩ := hf idx hstep
  exact hbad r s hrs hdom

end OneStepUnprovabilityFromDlOne

section OneStepUnprovabilityFromDlTwoTwo

/-- Consecutive monotonicity along `Fin L` extends by transitivity to all `r ≤ s` in `Fin L`. -/
private lemma le_of_forall_succ_le {L : ℕ} {g : Fin L → ℕ}
    (hstep : ∀ (r : Fin L) (hr : r.1 + 1 < L), g r ≤ g ⟨r.1 + 1, hr⟩)
    {r s : Fin L} (hrs : r ≤ s) : g r ≤ g s := by
  suffices haux : ∀ (d a : ℕ) (had : a + d < L), g ⟨a, by omega⟩ ≤ g ⟨a + d, had⟩ by
    have hadd : r.1 + (s.1 - r.1) = s.1 := Nat.add_sub_of_le hrs
    have hslt : r.1 + (s.1 - r.1) < L := by omega
    have hfin_r : (⟨r.1, by omega⟩ : Fin L) = r := Fin.ext rfl
    have hfin_s : (⟨r.1 + (s.1 - r.1), hslt⟩ : Fin L) = s := Fin.ext hadd
    simpa only [hfin_r, hfin_s] using haux (s.1 - r.1) r.1 hslt
  intro d
  induction d with
  | zero => intro _ _; exact le_rfl
  | succ d ih =>
    intro a had
    have had' : a + d < L := by omega
    exact Nat.le_trans (ih a had') (hstep ⟨a + d, had'⟩ had)

/-- For any nonzero triple `k ≠ (0, 0, 0)` in `ℕ × ℕ × ℕ`, embeds `ℕ × ℕ` into the coordinate plane
where a positive coordinate of `k` vanishes, ensuring nonzero images for positive inputs, failure of
coordinatewise dominance from `k`, and order isomorphism with `ℕ × ℕ`. -/
private lemma exists_coord_slice_of_ne_zero {k : ℕ × ℕ × ℕ} (hk : k ≠ (0, 0, 0)) :
    ∃ emb : ℕ × ℕ → ℕ × ℕ × ℕ,
      (∀ p : ℕ × ℕ, 1 ≤ p.1 → emb p ≠ (0, 0, 0)) ∧
        (∀ p : ℕ × ℕ, ¬ (k.1 ≤ (emb p).1 ∧ k.2.1 ≤ (emb p).2.1 ∧ k.2.2 ≤ (emb p).2.2)) ∧
        (∀ p q : ℕ × ℕ,
          ((emb p).1 ≤ (emb q).1 ∧ (emb p).2.1 ≤ (emb q).2.1 ∧ (emb p).2.2 ≤ (emb q).2.2) ↔
            p.1 ≤ q.1 ∧ p.2 ≤ q.2) := by
  rcases k with ⟨k₁, k₂, k₃⟩
  by_cases hk₁ : 0 < k₁
  · refine ⟨fun p ↦ (0, p.1, p.2), fun p hp h0 ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_⟩
    · injection h0 with _ htail; injection htail with hp0 _; omega
    · dsimp only; omega
    · dsimp only; omega
  · by_cases hk₂ : 0 < k₂
    · refine ⟨fun p ↦ (p.1, 0, p.2), fun p hp h0 ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_⟩
      · injection h0 with hp0 _; omega
      · dsimp only; omega
      · dsimp only; omega
    · have hk₃ : 0 < k₃ := by
        simp only [ne_eq, Prod.mk.injEq] at hk
        omega
      refine ⟨fun p ↦ (p.1, p.2, 0), fun p hp h0 ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_⟩
      · injection h0 with hp0 _; omega
      · dsimp only; omega
      · dsimp only; omega

/-- Basic proof-step when `f₁ k = 0` at a nonzero triple `k ≠ (0, 0, 0)`: produces nonzero triples
`u, v ≠ (0, 0, 0)` with `f₁ u ≤ f₁ v`, `f₂ u ≤ f₂ v`, and failure of coordinatewise dominance. -/
private lemma basic_step_prod3_left {f₁ f₂ : ℕ × ℕ × ℕ → ℕ} {k : ℕ × ℕ × ℕ}
    (hk : k ≠ (0, 0, 0)) (hf₁ : f₁ k = 0) :
    ∃ u v : ℕ × ℕ × ℕ,
      u ≠ (0, 0, 0) ∧ v ≠ (0, 0, 0) ∧
        f₁ u ≤ f₁ v ∧ f₂ u ≤ f₂ v ∧
        ¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) := by
  obtain ⟨emb, hemb_nz, hemb_k_bad, hemb_ord⟩ := exists_coord_slice_of_ne_zero hk
  rcases Nat.eq_zero_or_pos (f₂ k) with hf₂0 | hf₂_pos
  · exact ⟨k, emb (1, 1), hk, hemb_nz (1, 1) le_rfl, by omega, by omega, hemb_k_bad (1, 1)⟩
  · let l₂ : ℕ := f₂ k
    let L : ℕ := l₂ + 1
    have hL : 1 < L := by omega
    obtain ⟨idx, hge, hstep, hbad⟩ :=
      exists_chain_le_not_le_prod2 hL 1 (fun p ↦ f₁ (emb p))
    by_cases hex : ∃ t : Fin L, l₂ ≤ f₂ (emb (idx t))
    · obtain ⟨t, ht⟩ := hex
      exact ⟨k, emb (idx t), hk, hemb_nz (idx t) (hge t).1, by omega, ht, hemb_k_bad (idx t)⟩
    · push Not at hex
      have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin L)),
          f₂ (emb (idx t)) ∈ Finset.range l₂ := fun t _ ↦ Finset.mem_range.mpr (hex t)
      have hcard : (Finset.range l₂).card * 1 < (Finset.univ : Finset (Fin L)).card := by
        simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin, Nat.mul_one, L]
        exact Nat.lt_succ_self l₂
      obtain ⟨c, _, hc_card⟩ :=
        Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
      obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp hc_card
      have ha_eq : f₂ (emb (idx a)) = c := (Finset.mem_filter.mp ha).2
      have hb_eq : f₂ (emb (idx b)) = c := (Finset.mem_filter.mp hb).2
      have hval_eq : f₂ (emb (idx a)) = f₂ (emb (idx b)) := ha_eq.trans hb_eq.symm
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨emb (idx a), emb (idx b), hemb_nz (idx a) (hge a).1,
          hemb_nz (idx b) (hge b).1,
          le_of_forall_succ_le hstep (Nat.le_of_lt hlt),
          Nat.le_of_eq hval_eq, ?_⟩
        exact fun hdom ↦ hbad a b hlt ((hemb_ord (idx a) (idx b)).mp hdom)
      · exact False.elim (hab_ne rfl)
      · refine ⟨emb (idx b), emb (idx a), hemb_nz (idx b) (hge b).1,
          hemb_nz (idx a) (hge a).1,
          le_of_forall_succ_le hstep (Nat.le_of_lt hgt),
          Nat.le_of_eq hval_eq.symm, ?_⟩
        exact fun hdom ↦ hbad b a hgt ((hemb_ord (idx b) (idx a)).mp hdom)

/-- Basic proof-step on `ℕ × ℕ × ℕ`: if `k ≠ (0, 0, 0)` is a nonzero triple at which `f₁ k = 0` or
`f₂ k = 0`, then there exist nonzero triples `u ≠ (0, 0, 0)` and `v ≠ (0, 0, 0)` with
`f₁ u ≤ f₁ v`, `f₂ u ≤ f₂ v`, and `¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)`. -/
theorem exists_nonzero_pair_le_not_le_prod3_of_eq_zero {f₁ f₂ : ℕ × ℕ × ℕ → ℕ}
    {k : ℕ × ℕ × ℕ} (hk : k ≠ (0, 0, 0)) (hzero : f₁ k = 0 ∨ f₂ k = 0) :
    ∃ u v : ℕ × ℕ × ℕ,
      u ≠ (0, 0, 0) ∧ v ≠ (0, 0, 0) ∧
        f₁ u ≤ f₁ v ∧ f₂ u ≤ f₂ v ∧
        ¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) := by
  rcases hzero with hf₁ | hf₂
  · exact basic_step_prod3_left hk hf₁
  · obtain ⟨u, v, hu, hv, hle₂, hle₁, hbad⟩ := basic_step_prod3_left (f₁ := f₂) (f₂ := f₁) hk hf₂
    exact ⟨u, v, hu, hv, hle₁, hle₂, hbad⟩

/-- Truncated-subtraction descent step at a nonzero triple `k ≠ (0, 0, 0)` when `f₁ k ≤ f₂ k`:
either finds a valid nonzero pair directly or finds a nonzero triple `k'` with
`min (f₁ k') (f₂ k') < min (f₁ k) (f₂ k)`. -/
private lemma step_or_descent_prod3_left {f₁ f₂ : ℕ × ℕ × ℕ → ℕ} {k : ℕ × ℕ × ℕ}
    (hk : k ≠ (0, 0, 0)) (hl₁_le : f₁ k ≤ f₂ k) :
    (∃ u v : ℕ × ℕ × ℕ,
      u ≠ (0, 0, 0) ∧ v ≠ (0, 0, 0) ∧
        f₁ u ≤ f₁ v ∧ f₂ u ≤ f₂ v ∧
        ¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)) ∨
      ∃ k' : ℕ × ℕ × ℕ, k' ≠ (0, 0, 0) ∧ min (f₁ k') (f₂ k') < min (f₁ k) (f₂ k) := by
  let l₁ : ℕ := f₁ k
  have hmin_eq : min (f₁ k) (f₂ k) = l₁ := Nat.min_eq_left hl₁_le
  let g₁ : ℕ × ℕ × ℕ → ℕ := fun x ↦ f₁ x - l₁
  let g₂ : ℕ × ℕ × ℕ → ℕ := fun x ↦ f₂ x - l₁
  obtain ⟨u, v, hu, hv, hsub₁, hsub₂, hbad⟩ :=
    basic_step_prod3_left (f₁ := g₁) (f₂ := g₂) hk (Nat.sub_self l₁)
  dsimp only [g₁, g₂] at hsub₁ hsub₂
  by_cases hu_lt : f₁ u < l₁ ∨ f₂ u < l₁
  · refine Or.inr ⟨u, hu, ?_⟩
    rw [hmin_eq]
    rcases hu_lt with h1 | h2
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h1
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h2
  · by_cases hv_lt : f₁ v < l₁ ∨ f₂ v < l₁
    · refine Or.inr ⟨v, hv, ?_⟩
      rw [hmin_eq]
      rcases hv_lt with h1 | h2
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h1
      · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h2
    · push Not at hu_lt hv_lt
      exact Or.inl ⟨u, v, hu, hv, by omega, by omega, hbad⟩

/-- Constructive existence of nonzero coordinatewise bad pairs on `ℕ × ℕ × ℕ`: for every pair of
functions `f₁, f₂ : ℕ × ℕ × ℕ → ℕ`, there exist nonzero triples `u ≠ (0, 0, 0)` and `v ≠ (0, 0, 0)`
such that `f₁ u ≤ f₁ v`, `f₂ u ≤ f₂ v`, and `¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)`. -/
theorem exists_nonzero_pair_le_not_le_prod3 (f₁ f₂ : ℕ × ℕ × ℕ → ℕ) :
    ∃ u v : ℕ × ℕ × ℕ,
      u ≠ (0, 0, 0) ∧ v ≠ (0, 0, 0) ∧
        f₁ u ≤ f₁ v ∧ f₂ u ≤ f₂ v ∧
        ¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) := by
  suffices haux : ∀ (μ : ℕ) (k : ℕ × ℕ × ℕ),
      k ≠ (0, 0, 0) → min (f₁ k) (f₂ k) = μ →
        ∃ u v : ℕ × ℕ × ℕ,
          u ≠ (0, 0, 0) ∧ v ≠ (0, 0, 0) ∧
            f₁ u ≤ f₁ v ∧ f₂ u ≤ f₂ v ∧
            ¬ (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) by
    have hk₀ : ((1, 0, 0) : ℕ × ℕ × ℕ) ≠ (0, 0, 0) := by decide
    exact haux (min (f₁ (1, 0, 0)) (f₂ (1, 0, 0))) (1, 0, 0) hk₀ rfl
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    intro k hk hmin
    rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
    · have hzero : f₁ k = 0 ∨ f₂ k = 0 := by omega
      exact exists_nonzero_pair_le_not_le_prod3_of_eq_zero hk hzero
    · rcases Nat.le_total (f₁ k) (f₂ k) with hle | hle
      · rcases step_or_descent_prod3_left hk hle with hdone | ⟨k', hk', hlt⟩
        · exact hdone
        · rw [hmin] at hlt
          exact ih (min (f₁ k') (f₂ k')) hlt k' hk' rfl
      · rcases step_or_descent_prod3_left (f₁ := f₂) (f₂ := f₁) hk hle with
          ⟨u, v, hu, hv, h2, h1, hbad⟩ | ⟨k', hk', hlt⟩
        · exact ⟨u, v, hu, hv, h1, h2, hbad⟩
        · rw [Nat.min_comm (f₂ k') (f₁ k'), Nat.min_comm (f₂ k) (f₁ k), hmin] at hlt
          exact ih (min (f₁ k') (f₂ k')) hlt k' hk' rfl

/-- Positive unprovability theorem on `ℕ × ℕ × ℕ`: for every pair of functions
`f₁, f₂ : ℕ × ℕ × ℕ → ℕ`, there exist `n₁, n₂, n₃, m₁, m₂, m₃ : ℕ` such that
`f₁ (n₁, n₂, n₃) ≤ f₁ (m₁, m₂, m₃)`, `f₂ (n₁, n₂, n₃) ≤ f₂ (m₁, m₂, m₃)`, and
`¬ (n₁ ≤ m₁ ∧ n₂ ≤ m₂ ∧ n₃ ≤ m₃)`. -/
theorem exists_pair_le_not_le_prod3 (f₁ f₂ : ℕ × ℕ × ℕ → ℕ) :
    ∃ n₁ n₂ n₃ m₁ m₂ m₃ : ℕ,
      f₁ (n₁, n₂, n₃) ≤ f₁ (m₁, m₂, m₃) ∧
        f₂ (n₁, n₂, n₃) ≤ f₂ (m₁, m₂, m₃) ∧
        ¬ (n₁ ≤ m₁ ∧ n₂ ≤ m₂ ∧ n₃ ≤ m₃) := by
  obtain ⟨⟨n₁, n₂, n₃⟩, ⟨m₁, m₂, m₃⟩, _, _, hle₁, hle₂, hbad⟩ :=
    exists_nonzero_pair_le_not_le_prod3 f₁ f₂
  exact ⟨n₁, n₂, n₃, m₁, m₂, m₃, hle₁, hle₂, hbad⟩

/-- No pair of functions `f₁, f₂ : ℕ × ℕ × ℕ → ℕ` jointly reflects coordinatewise inequalities in
`ℕ × ℕ` back to coordinatewise dominance in `ℕ × ℕ × ℕ`; thus `\mathrm{DL}(2, 2)` cannot prove
`\mathrm{DL}(3, 2)` in one step. -/
theorem not_exists_oneStep_dlTwoTwo_to_dlThreeTwo :
    ¬ ∃ f₁ f₂ : ℕ × ℕ × ℕ → ℕ,
      ∀ n₁ n₂ n₃ m₁ m₂ m₃ : ℕ,
        f₁ (n₁, n₂, n₃) ≤ f₁ (m₁, m₂, m₃) →
          f₂ (n₁, n₂, n₃) ≤ f₂ (m₁, m₂, m₃) →
            n₁ ≤ m₁ ∧ n₂ ≤ m₂ ∧ n₃ ≤ m₃ := by
  rintro ⟨f₁, f₂, hf⟩
  obtain ⟨n₁, n₂, n₃, m₁, m₂, m₃, hle₁, hle₂, hbad⟩ := exists_pair_le_not_le_prod3 f₁ f₂
  exact hbad (hf n₁ n₂ n₃ m₁ m₂ m₃ hle₁ hle₂)

end OneStepUnprovabilityFromDlTwoTwo

end Papers.arxiv_2204_11298
