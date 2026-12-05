module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Walker, "Integer Sets of Large
   Harmonic Sum Which Avoid Long Arithmetic Progressions", arXiv:2203.06045v2,
   https://arxiv.org/abs/2203.06045v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06045.KempnerBounds

import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Explicit Progression-Free Kempner Sets, Harmonic Sum Bounds, and Density Comparisons

Formalizes the concrete constructions and main numerical bounds from Sections 4, 5, and 6 of
Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*
(`arXiv:2203.06045v2`), together with additional constructions retained from `arXiv:2203.06045v1`:

* **Section 4 (`arXiv:2203.06045v2`, `3`-free Kempner sets)**: the greedy `3`-free set
  $G_3 = \mathcal{K}(\{0, 1\}, 3) + 1$ satisfies $\mathcal{H}(G_3) > 3$ (and hence $M_3 > 3$).
* **Section 5 (`arXiv:2203.06045v2`, Table 1 / `tab:4_free`, main record bound)**: the base-`11`
  `6`-digit set $S_{11}$ yields a `4`-free shifted Kempner set with
  $\mathcal{H}(\mathcal{K}(S_{11}, 11) + 1) > 4.08$, and the record base-`55` `21`-digit set
  $S_{55}$ yields a `4`-free shifted Kempner set with
  $\mathcal{H}(\mathcal{K}(S_{55}, 55) + 1) > 4.32$ (establishing $M_4 > 4.32 > 4.3$, surpassing
  the Gerver--Ramsey heuristic bound).
* **Introduction & Section 6 (`arXiv:2203.06045v2`, `10`-free record construction)**: the
  base-`77` `55`-digit set $S_{77}$ yields a `10`-free shifted Kempner set
  $\mathcal{K}(S_{77}, 77) + 1 \in \mathcal{S}_{10}$.
* **Additional constructions from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`)**:
  the base-`82` `16`-digit `3`-free set $S_{82}$, the base-`61` `44`-digit `10`-free set
  $S_{61}$, and the base-`37` `10`-digit `3`-free set $S_{37}$ with logarithmic density
  $\delta(\mathcal{K}(S_{37}, 37)) = \log 10 / \log 37 > 7/11 > \log 2 / \log 3 =
  \delta(\mathcal{K}(\{0, 1\}, 3))$.

## Main declarations

* `digitSetG3`, `isAPFree_greedy3`, `three_lt_harmonicSum_greedy3`,
  `three_lt_maxAPFreeHarmonicSum`.
* `digitSetS11`, `isAPFree_S11`, `four_point_zero_eight_lt_harmonicSum_S11`.
* `digitSetS55`, `isAPFree_S55`, `four_point_three_two_lt_harmonicSum_S55`,
  `four_point_three_two_lt_maxAPFreeHarmonicSum_four`.
* `digitSetS77`, `isAPFree_S77`.
* `digitSetS82`, `isAPFree_S82`, `digitSetS61`, `isAPFree_S61`, `digitSetS37`, `isAPFree_S37`,
  `kempnerLogDensity_greedy3_lt_S37`.

## Source correspondence

Compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex`:
* Section 4: `digitSetG3`, `isAPFree_greedy3`, `three_lt_harmonicSum_greedy3`,
  `three_lt_maxAPFreeHarmonicSum`.
* Introduction & Section 5, Table 1 (`\label{tab:4_free}`): `digitSetS11`, `isAPFree_S11`,
  `four_point_zero_eight_lt_harmonicSum_S11`, `digitSetS55`, `isAPFree_S55`,
  `four_point_three_two_lt_harmonicSum_S55`,
  `four_point_three_two_lt_maxAPFreeHarmonicSum_four`.
* Introduction & Section 6: `digitSetS77`, `isAPFree_S77`.

Additional constructions retained from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`):
* `v1` Section 4 (`\label{tab:3_free}`): `digitSetS82`, `isAPFree_S82`.
* `v1` Section 6 (`10`-free example & `\label{tab:density}`): `digitSetS61`, `isAPFree_S61`,
  `digitSetS37`, `isAPFree_S37`, `kempnerLogDensity_greedy3_lt_S37`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06045

open Finset Set
open scoped BigOperators

section ReductionHelpers

private lemma isAPModFree_of_pair_check {k b : ℕ} {S : Finset ℕ} (hb : 0 < b) (hk : 2 ≤ k)
    (hSb : ∀ d ∈ S, d < b)
    (hcheck : ∀ r₀ ∈ S, ∀ r₁ ∈ S, r₀ ≠ r₁ →
      ¬ ∀ j < k, (r₀ + j * ((r₁ + b - r₀) % b)) % b ∈ S) :
    IsAPModFree k b (S : Set ℕ) := by
  intro c Δ hndvd hap
  let r₀ : ℕ := c % b
  let r₁ : ℕ := (c + 1 * Δ) % b
  have hr₀S : r₀ ∈ S := Finset.mem_coe.mp (by simpa [r₀] using hap 0 (by omega))
  have hr₁S : r₁ ∈ S := Finset.mem_coe.mp (by simpa [r₁] using hap 1 (by omega))
  have hr₀_lt : r₀ < b := hSb r₀ hr₀S
  have hr₁_lt : r₁ < b := hSb r₁ hr₁S
  have hΔ_mod_ne : Δ % b ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_ne : r₀ ≠ r₁ := by
    intro heq
    have hmod_eq : (c + Δ) % b = (c % b + Δ % b) % b := Nat.add_mod c Δ b
    have hr1' : r₁ = (c + Δ) % b := by simp [r₁]
    rw [← heq] at hr1'
    rw [← hr1'] at hmod_eq
    have hlt_b : Δ % b < b := Nat.mod_lt Δ hb
    set x := r₀ + Δ % b
    have hrem : x % b = r₀ := hmod_eq.symm
    have hx_lt : x < 2 * b := by omega
    have hq_lt : x / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr hx_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt) with hq0 | hq1
    · have h2 := Nat.div_add_mod x b
      rw [hq0, hrem, Nat.mul_zero, Nat.zero_add] at h2
      omega
    · have h2 := Nat.div_add_mod x b
      rw [hq1, hrem, Nat.mul_one] at h2
      omega
  let δ : ℕ := (r₁ + b - r₀) % b
  have hδ_eq : δ = Δ % b := by
    have hmod_eq : (c + Δ) % b = (r₀ + Δ % b) % b := Nat.add_mod c Δ b
    have hr1' : r₁ = (c + Δ) % b := by simp [r₁]
    rw [← hr1'] at hmod_eq
    have hlt_b : Δ % b < b := Nat.mod_lt Δ hb
    set x := r₀ + Δ % b
    have hrem : x % b = r₁ := hmod_eq.symm
    have hx_lt : x < 2 * b := by omega
    have hq_lt : x / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr hx_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt) with hq0 | hq1
    · have h2 := Nat.div_add_mod x b
      rw [hq0, hrem, Nat.mul_zero, Nat.zero_add] at h2
      have hdiff : r₁ + b - r₀ = b + Δ % b := by omega
      dsimp only [δ]
      rw [hdiff, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hlt_b]
    · have h2 := Nat.div_add_mod x b
      rw [hq1, hrem, Nat.mul_one] at h2
      have hdiff : r₁ + b - r₀ = Δ % b := by omega
      dsimp only [δ]
      rw [hdiff, Nat.mod_eq_of_lt hlt_b]
  refine hcheck r₀ hr₀S r₁ hr₁S hr_ne fun j hj ↦ ?_
  have hterm : (r₀ + j * δ) % b = (c + j * Δ) % b := by
    rw [hδ_eq]
    simp [r₀, Nat.add_mod, Nat.mul_mod]
  rw [hterm]
  exact Finset.mem_coe.mp (hap j hj)

private lemma posAPFree_shiftOne_of_modFree {k b : ℕ} {S : Finset ℕ} (hb : 3 ≤ b)
    (h0 : 0 ∈ S) (hSb : ∀ d ∈ S, d < b) (hmod : IsAPModFree k b (S : Set ℕ)) :
    shiftSet 1 (kempnerSet (S : Set ℕ) b) ∈ posAPFreeCollection k := by
  have hK_free : IsAPFree k (kempnerSet (S : Set ℕ) b) :=
    isAPFree_kempnerSet_of_subset hb
      (fun d hd ↦ Set.mem_Iio.mpr (hSb d (Finset.mem_coe.mp hd)))
      (Finset.mem_coe.mpr h0) hmod
  refine ⟨fun x hx ↦ ?_, isAPFree_shiftSet.mpr hK_free⟩
  obtain ⟨s, _, rfl⟩ := hx
  exact Nat.succ_pos s

end ReductionHelpers

section Section4_ThreeFree

/-- Digit set `{0, 1}` in base `3` for the greedy `3`-free set $G_3 = \mathcal{K}(\{0, 1\}, 3) + 1$
(Section 4 of `arXiv:2203.06045v2`). -/
def digitSetG3 : Finset ℕ := {0, 1}

private lemma isAPModFree_digitSetG3 : IsAPModFree 3 3 (digitSetG3 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  decide

/-- The greedy `3`-free set $G_3 = \mathcal{K}(\{0, 1\}, 3) + 1$ belongs to $\mathcal{S}_3$. -/
theorem isAPFree_greedy3 :
    shiftSet 1 (kempnerSet (digitSetG3 : Set ℕ) 3) ∈ posAPFreeCollection 3 :=
  posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide) isAPModFree_digitSetG3

/-- Base-`82` `16`-digit set from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`,
Section 4, `\label{tab:3_free}`, row 2). -/
def digitSetS82 : Finset ℕ :=
  {0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40}

private def digitSetS82Lo : Finset ℕ := {0, 1, 3, 4, 9, 10, 12, 13}
private def digitSetS82Hi : Finset ℕ := {27, 28, 30, 31, 36, 37, 39, 40}

private lemma digitSetS82_eq_union : digitSetS82 = digitSetS82Lo ∪ digitSetS82Hi := by decide

private def topBlockG3L5 : Finset ℕ :=
  {81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121}

private lemma filter_range243_G3 :
    (Finset.range (3 ^ 5)).filter (fun n ↦ ∀ d ∈ Nat.digits 3 n, d ∈ digitSetG3) =
      (digitSetS82Lo ∪ digitSetS82Hi) ∪ topBlockG3L5 := by
  decide

private lemma filter_Ico243_G3 :
    (Finset.Ico (3 ^ (5 - 1)) (3 ^ 5)).filter (fun m ↦ ∀ d ∈ Nat.digits 3 m, d ∈ digitSetG3) =
      topBlockG3L5 := by
  decide

private lemma rat_bound_greedy3 :
    (3 : ℚ) <
      (∑ n ∈ (digitSetS82Lo ∪ digitSetS82Hi) ∪ topBlockG3L5, (1 : ℚ) / ((n : ℚ) + 1)) +
        (2 : ℚ) * (∑ m ∈ topBlockG3L5, (1 : ℚ) / ((m : ℚ) + 1)) := by
  have hdisj1 : Disjoint (digitSetS82Lo ∪ digitSetS82Hi) topBlockG3L5 := by decide
  have hdisj2 : Disjoint digitSetS82Lo digitSetS82Hi := by decide
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hlo : ∑ n ∈ digitSetS82Lo, (1 : ℚ) / ((n : ℚ) + 1) =
      ([0, 1, 3, 4, 9, 10, 12, 13].map fun n : ℕ ↦ (1 : ℚ) / ((n : ℚ) + 1)).sum := rfl
  have hhi : ∑ m ∈ digitSetS82Hi, (1 : ℚ) / ((m : ℚ) + 1) =
      ([27, 28, 30, 31, 36, 37, 39, 40].map fun m : ℕ ↦ (1 : ℚ) / ((m : ℚ) + 1)).sum := rfl
  have htop : ∑ m ∈ topBlockG3L5, (1 : ℚ) / ((m : ℚ) + 1) =
      ([81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121].map
        fun m : ℕ ↦ (1 : ℚ) / ((m : ℚ) + 1)).sum := rfl
  rw [hlo, hhi, htop]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- **Section 4 (`arXiv:2203.06045v2`)**: $\mathcal{H}(G_3) > 3$ (certified via the $L = 5$
prefix and geometric tail bound, which already exceeds $3.0058$). -/
theorem three_lt_harmonicSum_greedy3 :
    (3 : ℝ) < harmonicSum (shiftSet 1 (kempnerSet (digitSetG3 : Set ℕ) 3)) := by
  have hlow := kempner_harmonic_prefix_plus_tail_le (S := digitSetG3) (b := 3) (L := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [filter_range243_G3, filter_Ico243_G3] at hlow
  have hc : digitSetG3.card = 2 := by decide
  rw [hc] at hlow
  have hrat := Rat.cast_lt (K := ℝ).mpr rat_bound_greedy3
  push_cast at hrat
  linarith

/-- Consequently, $M_3 = \sup_{T \in \mathcal{S}_3} \mathcal{H}(T) > 3$ whenever the supremum is
well-defined (bounded above). -/
theorem three_lt_maxAPFreeHarmonicSum
    (hbdd : BddAbove (harmonicSum '' posAPFreeCollection 3)) :
    (3 : ℝ) < maxAPFreeHarmonicSum 3 := by
  rw [maxAPFreeHarmonicSum_def]
  exact lt_of_lt_of_le three_lt_harmonicSum_greedy3
    (le_csSup hbdd ⟨_, isAPFree_greedy3, rfl⟩)

private lemma check_S82_LL :
    ∀ r₀ ∈ digitSetS82Lo, ∀ r₁ ∈ digitSetS82Lo, r₀ ≠ r₁ →
      ¬ ∀ j < 3, (r₀ + j * ((r₁ + 82 - r₀) % 82)) % 82 ∈ digitSetS82 := by decide

private lemma check_S82_LH :
    ∀ r₀ ∈ digitSetS82Lo, ∀ r₁ ∈ digitSetS82Hi, r₀ ≠ r₁ →
      ¬ ∀ j < 3, (r₀ + j * ((r₁ + 82 - r₀) % 82)) % 82 ∈ digitSetS82 := by decide

private lemma check_S82_HL :
    ∀ r₀ ∈ digitSetS82Hi, ∀ r₁ ∈ digitSetS82Lo, r₀ ≠ r₁ →
      ¬ ∀ j < 3, (r₀ + j * ((r₁ + 82 - r₀) % 82)) % 82 ∈ digitSetS82 := by decide

private lemma check_S82_HH :
    ∀ r₀ ∈ digitSetS82Hi, ∀ r₁ ∈ digitSetS82Hi, r₀ ≠ r₁ →
      ¬ ∀ j < 3, (r₀ + j * ((r₁ + 82 - r₀) % 82)) % 82 ∈ digitSetS82 := by decide

private lemma isAPModFree_digitSetS82 : IsAPModFree 3 82 (digitSetS82 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  intro r₀ hr₀ r₁ hr₁ hne
  rw [digitSetS82_eq_union, Finset.mem_union] at hr₀ hr₁
  rcases hr₀ with h0 | h0 <;> rcases hr₁ with h1 | h1
  · exact check_S82_LL r₀ h0 r₁ h1 hne
  · exact check_S82_LH r₀ h0 r₁ h1 hne
  · exact check_S82_HL r₀ h0 r₁ h1 hne
  · exact check_S82_HH r₀ h0 r₁ h1 hne

/-- **`arXiv:2203.06045v1` Section 4 (`tab:3_free`, row 2)**: $\mathcal{K}(S_{82}, 82) + 1$
belongs to $\mathcal{S}_3$. -/
theorem isAPFree_S82 :
    shiftSet 1 (kempnerSet (digitSetS82 : Set ℕ) 82) ∈ posAPFreeCollection 3 :=
  posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide) isAPModFree_digitSetS82

end Section4_ThreeFree

section Section5_FourFree

/-- Base-`11` `6`-digit set from the Introduction and Section 5, Table 1 (`\label{tab:4_free}`,
row 2) of `arXiv:2203.06045v2`. -/
def digitSetS11 : Finset ℕ := {0, 1, 2, 4, 5, 7}

private lemma isAPModFree_digitSetS11 : IsAPModFree 4 11 (digitSetS11 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  decide

/-- **Section 5 (`tab:4_free`, row 2)**: $\mathcal{K}(S_{11}, 11) + 1$ belongs to
$\mathcal{S}_4$. -/
theorem isAPFree_S11 :
    shiftSet 1 (kempnerSet (digitSetS11 : Set ℕ) 11) ∈ posAPFreeCollection 4 :=
  posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide) isAPModFree_digitSetS11

private def rowSumS11 (d₂ : ℕ) : ℚ :=
  ∑ d₁ ∈ digitSetS11, ∑ d₀ ∈ digitSetS11,
    (1 : ℚ) / (((11 ^ 2 * d₂ + 11 * d₁ + d₀ : ℕ) : ℚ) + 1)

private lemma rowSumS11_eq_list (d₂ : ℕ) :
    rowSumS11 d₂ =
      ([0, 1, 2, 4, 5, 7].map fun d₁ : ℕ ↦
        ([0, 1, 2, 4, 5, 7].map fun d₀ : ℕ ↦
          (1 : ℚ) / (((11 ^ 2 * d₂ + 11 * d₁ + d₀ : ℕ) : ℚ) + 1)).sum).sum := rfl

private lemma rowSumS11_bounds :
    (3160 / 1000 < rowSumS11 0) ∧
    (185 / 1000 < rowSumS11 1) ∧
    (104 / 1000 < rowSumS11 2) ∧
    (56 / 1000 < rowSumS11 4) ∧
    (45 / 1000 < rowSumS11 5) ∧
    (32 / 1000 < rowSumS11 7) := by
  simp only [rowSumS11_eq_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private lemma rat_bound_S11 :
    (408 / 100 : ℚ) <
      (∑ d₂ ∈ digitSetS11, rowSumS11 d₂) +
        (6 / 5 : ℚ) * (∑ d₂ ∈ digitSetS11.erase 0, rowSumS11 d₂) := by
  rcases rowSumS11_bounds with ⟨h0, h1, h2, h4, h5, h7⟩
  have hset : digitSetS11 = ({0, 1, 2, 4, 5, 7} : Finset ℕ) := rfl
  have herase : digitSetS11.erase 0 = ({1, 2, 4, 5, 7} : Finset ℕ) := by decide
  rw [herase, hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, or_false, Nat.reduceEqDiff,
    Finset.sum_insert, Finset.sum_singleton, not_false_eq_true]
  linarith

/-- **Section 5 (`tab:4_free`, row 2)**: $\mathcal{H}(\mathcal{K}(S_{11}, 11) + 1) > 4.08$
(certified via the $L = 3$ prefix and geometric tail bound). -/
theorem four_point_zero_eight_lt_harmonicSum_S11 :
    (408 / 100 : ℝ) < harmonicSum (shiftSet 1 (kempnerSet (digitSetS11 : Set ℕ) 11)) := by
  have hlow := kempner_harmonic_prefix_plus_tail_le (S := digitSetS11) (b := 11) (L := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sum_kempner_Iio_cube (by decide) (by decide) (by decide),
    sum_kempner_Ico_cube (by decide) (by decide) (by decide)] at hlow
  have hc : digitSetS11.card = 6 := by decide
  rw [hc] at hlow
  have hrat := Rat.cast_lt (K := ℝ).mpr rat_bound_S11
  dsimp only [rowSumS11] at hrat
  push_cast at hrat
  norm_num at hlow hrat
  linarith

/-- Record base-`55` `21`-digit set from the Introduction and Section 5, Table 1
(`\label{tab:4_free}`, row 1) of `arXiv:2203.06045v2`. -/
def digitSetS55 : Finset ℕ :=
  {0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47}

private def digitSetS55Lo : Finset ℕ := {0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17}
private def digitSetS55Hi : Finset ℕ := {18, 21, 24, 30, 37, 39, 41, 42, 45, 47}

private lemma digitSetS55_eq_union : digitSetS55 = digitSetS55Lo ∪ digitSetS55Hi := by decide

private lemma check_S55_LL :
    ∀ r₀ ∈ digitSetS55Lo, ∀ r₁ ∈ digitSetS55Lo, r₀ ≠ r₁ →
      ¬ ∀ j < 4, (r₀ + j * ((r₁ + 55 - r₀) % 55)) % 55 ∈ digitSetS55 := by decide

private lemma check_S55_LH :
    ∀ r₀ ∈ digitSetS55Lo, ∀ r₁ ∈ digitSetS55Hi, r₀ ≠ r₁ →
      ¬ ∀ j < 4, (r₀ + j * ((r₁ + 55 - r₀) % 55)) % 55 ∈ digitSetS55 := by decide

private lemma check_S55_HL :
    ∀ r₀ ∈ digitSetS55Hi, ∀ r₁ ∈ digitSetS55Lo, r₀ ≠ r₁ →
      ¬ ∀ j < 4, (r₀ + j * ((r₁ + 55 - r₀) % 55)) % 55 ∈ digitSetS55 := by decide

private lemma check_S55_HH :
    ∀ r₀ ∈ digitSetS55Hi, ∀ r₁ ∈ digitSetS55Hi, r₀ ≠ r₁ →
      ¬ ∀ j < 4, (r₀ + j * ((r₁ + 55 - r₀) % 55)) % 55 ∈ digitSetS55 := by decide

private lemma isAPModFree_digitSetS55 : IsAPModFree 4 55 (digitSetS55 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  intro r₀ hr₀ r₁ hr₁ hne
  rw [digitSetS55_eq_union, Finset.mem_union] at hr₀ hr₁
  rcases hr₀ with h0 | h0 <;> rcases hr₁ with h1 | h1
  · exact check_S55_LL r₀ h0 r₁ h1 hne
  · exact check_S55_LH r₀ h0 r₁ h1 hne
  · exact check_S55_HL r₀ h0 r₁ h1 hne
  · exact check_S55_HH r₀ h0 r₁ h1 hne

/-- **Section 5 (`tab:4_free`, row 1)**: $\mathcal{K}(S_{55}, 55) + 1$ belongs to
$\mathcal{S}_4$. -/
theorem isAPFree_S55 :
    shiftSet 1 (kempnerSet (digitSetS55 : Set ℕ) 55) ∈ posAPFreeCollection 4 :=
  posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide) isAPModFree_digitSetS55

private def rowSumS55 (d₁ : ℕ) : ℚ :=
  ∑ d₀ ∈ digitSetS55, (1 : ℚ) / (((55 * d₁ + d₀ : ℕ) : ℚ) + 1)

private lemma rowSumS55_eq_list (d₁ : ℕ) :
    rowSumS55 d₁ =
      ([0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47].map
        fun d₀ : ℕ ↦ (1 : ℚ) / (((55 * d₁ + d₀ : ℕ) : ℚ) + 1)).sum := rfl

private lemma rowSumS55_zero_bound :
    (2966 / 1000 : ℚ) < rowSumS55 0 := by
  simp only [rowSumS55_eq_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private lemma rowSumS55_hi_bound :
    (80 / 1000 : ℚ) < ∑ d₁ ∈ digitSetS55Hi, rowSumS55 d₁ := by
  have hlist : ∑ d₁ ∈ digitSetS55Hi, rowSumS55 d₁ =
      ([18, 21, 24, 30, 37, 39, 41, 42, 45, 47].map fun d₁ ↦ rowSumS55 d₁).sum := rfl
  rw [hlist]
  simp only [rowSumS55_eq_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private lemma rowSumS55_erase0_bound :
    (840 / 1000 : ℚ) < ∑ d₁ ∈ digitSetS55.erase 0, rowSumS55 d₁ := by
  have herase : digitSetS55Lo.erase 0 = {1, 2, 4, 5, 9, 10, 11, 14, 16, 17} := by decide
  have h1 : (760 / 1000 : ℚ) < ∑ d₁ ∈ digitSetS55Lo.erase 0, rowSumS55 d₁ := by
    have hlist : ∑ d₁ ∈ ({1, 2, 4, 5, 9, 10, 11, 14, 16, 17} : Finset ℕ), rowSumS55 d₁ =
        ([1, 2, 4, 5, 9, 10, 11, 14, 16, 17].map fun d₁ ↦ rowSumS55 d₁).sum := rfl
    rw [herase, hlist]
    simp only [rowSumS55_eq_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have h2 := rowSumS55_hi_bound
  have hsplit : digitSetS55.erase 0 = digitSetS55Lo.erase 0 ∪ digitSetS55Hi := by decide
  have hdisj : Disjoint (digitSetS55Lo.erase 0) digitSetS55Hi := by decide
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- **Section 5 (`arXiv:2203.06045v2`, record lower bound on $M_4$, Table 1 / `tab:4_free`,
row 1)**: $\mathcal{H}(\mathcal{K}(S_{55}, 55) + 1) > 4.32$ (certified via the $L = 2$ prefix
and geometric tail bound, surpassing the Gerver--Ramsey $4.3$ heuristic bound). -/
theorem four_point_three_two_lt_harmonicSum_S55 :
    (432 / 100 : ℝ) < harmonicSum (shiftSet 1 (kempnerSet (digitSetS55 : Set ℕ) 55)) := by
  have hlow := kempner_harmonic_prefix_plus_tail_le (S := digitSetS55) (b := 55) (L := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sum_kempner_Iio_sq (by decide) (by decide) (by decide),
    sum_kempner_Ico_sq (by decide) (by decide) (by decide)] at hlow
  have hc : digitSetS55.card = 21 := by decide
  rw [hc] at hlow
  have h_top : (840 / 1000 : ℝ) <
      ∑ d₁ ∈ digitSetS55.erase 0, ∑ d₀ ∈ digitSetS55,
        (1 : ℝ) / (((55 * d₁ + d₀ : ℕ) : ℝ) + 1) := by
    have htopR := Rat.cast_lt (K := ℝ).mpr rowSumS55_erase0_bound
    dsimp only [rowSumS55] at htopR
    push_cast at htopR ⊢
    exact htopR
  have h_all : (3806 / 1000 : ℝ) <
      ∑ d₁ ∈ digitSetS55, ∑ d₀ ∈ digitSetS55, (1 : ℝ) / (((55 * d₁ + d₀ : ℕ) : ℝ) + 1) := by
    have h0R := Rat.cast_lt (K := ℝ).mpr rowSumS55_zero_bound
    dsimp only [rowSumS55] at h0R
    push_cast at h0R
    have herase_sum := Finset.add_sum_erase digitSetS55
      (fun d₁ ↦ ∑ d₀ ∈ digitSetS55, (1 : ℝ) / (((55 * d₁ + d₀ : ℕ) : ℝ) + 1))
      (by decide : 0 ∈ digitSetS55)
    push_cast at herase_sum h_top ⊢
    linarith
  norm_num at hlow h_all h_top
  linarith

/-- Consequently, $M_4 = \sup_{T \in \mathcal{S}_4} \mathcal{H}(T) > 4.32 > 4.3$ whenever the
supremum is well-defined (bounded above). -/
theorem four_point_three_two_lt_maxAPFreeHarmonicSum_four
    (hbdd : BddAbove (harmonicSum '' posAPFreeCollection 4)) :
    (432 / 100 : ℝ) < maxAPFreeHarmonicSum 4 := by
  rw [maxAPFreeHarmonicSum_def]
  exact lt_of_lt_of_le four_point_three_two_lt_harmonicSum_S55
    (le_csSup hbdd ⟨_, isAPFree_S55, rfl⟩)

end Section5_FourFree

section Section6_NotableAndDensity

/-- Base-`77` `55`-digit record set from the Introduction and Section 6 of `arXiv:2203.06045v2`
(`kfree_harmonic_sums_2025.tex`). -/
def digitSetS77 : Finset ℕ :=
  ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11} : Finset ℕ) ∪
  {12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24} ∪
  {25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36} ∪
  {38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50} ∪
  {52, 53, 55, 56, 60, 61, 62, 68, 69, 71, 73}

private def digitSetS77A : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11}
private def digitSetS77B : Finset ℕ := {12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24}
private def digitSetS77C : Finset ℕ := {25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36}
private def digitSetS77D : Finset ℕ := {38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50}
private def digitSetS77E : Finset ℕ := {52, 53, 55, 56, 60, 61, 62, 68, 69, 71, 73}

private def inCompS77 (x : ℕ) : Bool :=
  cond (Nat.blt x 51)
    (cond (Nat.blt x 30)
      (cond (Nat.blt x 16) (Nat.beq x 9)
        (cond (Nat.blt x 23) (Nat.beq x 16) (Nat.beq x 23)))
      (cond (Nat.blt x 41) (Nat.beq x 30 || Nat.beq x 37)
        (Nat.beq x 41 || Nat.beq x 44)))
    (cond (Nat.blt x 63)
      (cond (Nat.blt x 57) (Nat.beq x 51 || Nat.beq x 54) (Nat.blt x 60))
      (cond (Nat.blt x 70) (Nat.blt x 68)
        (Nat.beq x 70 || Nat.beq x 72 || (Nat.ble 74 x && Nat.blt x 77))))

private lemma not_mem_digitSetS77_of_inCompS77 {x : ℕ} (h : inCompS77 x = true) :
    x ∉ digitSetS77 := by
  intro hx
  have hfalse : inCompS77 x = false := by
    simp only [digitSetS77, Finset.mem_union] at hx
    rcases hx with (((h' | h') | h') | h') | h'
    · exact (by decide : ∀ y ∈ digitSetS77A, inCompS77 y = false) x h'
    · exact (by decide : ∀ y ∈ digitSetS77B, inCompS77 y = false) x h'
    · exact (by decide : ∀ y ∈ digitSetS77C, inCompS77 y = false) x h'
    · exact (by decide : ∀ y ∈ digitSetS77D, inCompS77 y = false) x h'
    · exact (by decide : ∀ y ∈ digitSetS77E, inCompS77 y = false) x h'
  rw [h] at hfalse
  cases hfalse

private def hasHitS77Aux (c Δ : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => inCompS77 ((c + j * Δ) % 77) || hasHitS77Aux c Δ j

private lemma hasHitS77Aux_sound {c Δ : ℕ} :
    ∀ k : ℕ, hasHitS77Aux c Δ k = true → ∃ j < k, (c + j * Δ) % 77 ∉ digitSetS77
  | 0, h => by simp [hasHitS77Aux] at h
  | k + 1, h => by
    simp only [hasHitS77Aux, Bool.or_eq_true] at h
    rcases h with hk | hrest
    · exact ⟨k, Nat.lt_succ_self k, not_mem_digitSetS77_of_inCompS77 hk⟩
    · obtain ⟨j, hj, hmem⟩ := hasHitS77Aux_sound k hrest
      exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩

private def checkRowC_S77 (base Δ : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => hasHitS77Aux (base + r) Δ 10 && checkRowC_S77 base Δ r

private lemma checkRowC_S77_sound {base Δ : ℕ} :
    ∀ n : ℕ, checkRowC_S77 base Δ n = true → ∀ r < n, hasHitS77Aux (base + r) Δ 10 = true
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
    simp only [checkRowC_S77, Bool.and_eq_true] at h
    by_cases hrn : r = n
    · subst hrn; exact h.1
    · exact checkRowC_S77_sound n h.2 r (by omega)

private def checkBlocksC_S77 (Δ : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => checkRowC_S77 (11 * q) Δ 11 && checkBlocksC_S77 Δ q

private lemma checkBlocksC_S77_sound {Δ : ℕ} :
    ∀ m : ℕ, checkBlocksC_S77 Δ m = true → ∀ q < m, checkRowC_S77 (11 * q) Δ 11 = true
  | 0, _, _, hq => by omega
  | m + 1, h, q, hq => by
    simp only [checkBlocksC_S77, Bool.and_eq_true] at h
    by_cases hqm : q = m
    · subst hqm; exact h.1
    · exact checkBlocksC_S77_sound m h.2 q (by omega)

private lemma checkAllC_S77_sound {Δ : ℕ} (h : checkBlocksC_S77 Δ 7 = true) {c : ℕ}
    (hc : c < 77) : hasHitS77Aux c Δ 10 = true := by
  have hq : c / 11 < 7 := by omega
  have hr : c % 11 < 11 := Nat.mod_lt c (by decide)
  have hrow := checkBlocksC_S77_sound 7 h (c / 11) hq
  have hhit := checkRowC_S77_sound 11 hrow (c % 11) hr
  have hdecomp : 11 * (c / 11) + c % 11 = c := Nat.div_add_mod c 11
  rwa [hdecomp] at hhit

private def checkDeltaRange_S77 (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkBlocksC_S77 (lo + n) 7 && checkDeltaRange_S77 lo n

private lemma checkDeltaRange_S77_sound {lo : ℕ} :
    ∀ n : ℕ, checkDeltaRange_S77 lo n = true →
      ∀ d, lo ≤ d → d < lo + n → checkBlocksC_S77 d 7 = true
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, d, h1, h2 => by
    simp only [checkDeltaRange_S77, Bool.and_eq_true] at h
    by_cases hd : d = lo + n
    · subst hd; exact h.1
    · exact checkDeltaRange_S77_sound n h.2 d h1 (by omega)

private lemma check_S77_1 : checkDeltaRange_S77 1 8 = true := by decide
private lemma check_S77_2 : checkDeltaRange_S77 9 8 = true := by decide
private lemma check_S77_3 : checkDeltaRange_S77 17 8 = true := by decide
private lemma check_S77_4 : checkDeltaRange_S77 25 8 = true := by decide
private lemma check_S77_5 : checkDeltaRange_S77 33 6 = true := by decide

private lemma checkBlocksC_S77_of_le_38 {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 38) :
    checkBlocksC_S77 d 7 = true := by
  by_cases h1 : d < 9
  · exact checkDeltaRange_S77_sound 8 check_S77_1 d hd1 h1
  · by_cases h2 : d < 17
    · exact checkDeltaRange_S77_sound 8 check_S77_2 d (by omega) h2
    · by_cases h3 : d < 25
      · exact checkDeltaRange_S77_sound 8 check_S77_3 d (by omega) h3
      · by_cases h4 : d < 33
        · exact checkDeltaRange_S77_sound 8 check_S77_4 d (by omega) h4
        · exact checkDeltaRange_S77_sound 6 check_S77_5 d (by omega) (by omega)

private lemma isAPModFree_digitSetS77 : IsAPModFree 10 77 (digitSetS77 : Set ℕ) := by
  intro c Δ hndvd hap
  let δ : ℕ := Δ % 77
  have hδ_pos : 1 ≤ δ := by
    have : δ ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hδ_lt : δ < 77 := Nat.mod_lt Δ (by decide)
  have hap_δ : ∀ j < 10, (c + j * δ) % 77 ∈ digitSetS77 := by
    intro j hj
    have hmod_eq : (c + j * δ) % 77 = (c + j * Δ) % 77 := by
      simp [δ, Nat.add_mod, Nat.mul_mod]
    rw [hmod_eq]
    exact Finset.mem_coe.mp (hap j hj)
  by_cases hle : δ ≤ 38
  · have hhit := checkAllC_S77_sound (checkBlocksC_S77_of_le_38 hδ_pos hle)
      (Nat.mod_lt c (by decide))
    obtain ⟨j, hj, hnot⟩ := hasHitS77Aux_sound 10 hhit
    have hmod_eq : (c % 77 + j * δ) % 77 = (c + j * δ) % 77 := by
      simp [Nat.add_mod]
    rw [hmod_eq] at hnot
    exact hnot (hap_δ j hj)
  · let δ' : ℕ := 77 - δ
    have hδ'_1 : 1 ≤ δ' := by omega
    have hδ'_38 : δ' ≤ 38 := by omega
    let c₀ : ℕ := (c + 9 * δ) % 77
    have hc₀ : c₀ < 77 := Nat.mod_lt _ (by decide)
    have hhit := checkAllC_S77_sound (checkBlocksC_S77_of_le_38 hδ'_1 hδ'_38) hc₀
    obtain ⟨j, hj, hnot⟩ := hasHitS77Aux_sound 10 hhit
    have hsum_eq : c + 9 * δ + j * δ' = c + (9 - j) * δ + j * 77 := by
      have h1 : 9 * δ = (9 - j) * δ + j * δ := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have h2 : j * δ + j * δ' = j * 77 := by
        rw [← Nat.mul_add]
        congr 1
        omega
      calc
        c + 9 * δ + j * δ' = c + ((9 - j) * δ + j * δ) + j * δ' := by rw [h1]
        _ = c + (9 - j) * δ + (j * δ + j * δ') := by omega
        _ = c + (9 - j) * δ + j * 77 := by rw [h2]
    have hmod_eq : (c₀ + j * δ') % 77 = (c + (9 - j) * δ) % 77 := by
      calc
        (c₀ + j * δ') % 77 = (c + 9 * δ + j * δ') % 77 := by
          simp [c₀, Nat.add_mod]
        _ = (c + (9 - j) * δ + j * 77) % 77 := by rw [hsum_eq]
        _ = (c + (9 - j) * δ) % 77 := by simp [Nat.add_mod, Nat.mul_mod]
    rw [hmod_eq] at hnot
    exact hnot (hap_δ (9 - j) (by omega))

private lemma zero_mem_digitSetS77 : (0 : ℕ) ∈ digitSetS77 := by
  simp only [digitSetS77, Finset.mem_union]
  left; left; left; left
  exact (by decide : (0 : ℕ) ∈ digitSetS77A)

private lemma digitSetS77_lt : ∀ d ∈ digitSetS77, d < 77 := by
  intro d hd
  simp only [digitSetS77, Finset.mem_union] at hd
  rcases hd with (((h | h) | h) | h) | h
  · exact (by decide : ∀ y ∈ digitSetS77A, y < 77) d h
  · exact (by decide : ∀ y ∈ digitSetS77B, y < 77) d h
  · exact (by decide : ∀ y ∈ digitSetS77C, y < 77) d h
  · exact (by decide : ∀ y ∈ digitSetS77D, y < 77) d h
  · exact (by decide : ∀ y ∈ digitSetS77E, y < 77) d h

/-- **Introduction & Section 6 (`arXiv:2203.06045v2`, `10`-free Kempner set)**:
$\mathcal{K}(S_{77}, 77) + 1$ belongs to $\mathcal{S}_{10}$. -/
theorem isAPFree_S77 :
    shiftSet 1 (kempnerSet (digitSetS77 : Set ℕ) 77) ∈ posAPFreeCollection 10 :=
  posAPFree_shiftOne_of_modFree (by decide) zero_mem_digitSetS77 digitSetS77_lt
    isAPModFree_digitSetS77

/-- Base-`61` `44`-digit set from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`,
Section 6 and Table 4, row 8). -/
def digitSetS61 : Finset ℕ :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24,
   26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 42, 43, 46, 47, 49, 51, 52, 53, 54, 59}

private def digitSetS61A : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11}
private def digitSetS61B : Finset ℕ := {12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24}
private def digitSetS61C : Finset ℕ := {26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38}
private def digitSetS61D : Finset ℕ := {39, 42, 43, 46, 47, 49, 51, 52, 53, 54, 59}

private lemma digitSetS61_eq_union :
    digitSetS61 = digitSetS61A ∪ digitSetS61B ∪ digitSetS61C ∪ digitSetS61D := by decide

private lemma check_S61_AA :
    ∀ r₀ ∈ digitSetS61A, ∀ r₁ ∈ digitSetS61A, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_AB :
    ∀ r₀ ∈ digitSetS61A, ∀ r₁ ∈ digitSetS61B, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_AC :
    ∀ r₀ ∈ digitSetS61A, ∀ r₁ ∈ digitSetS61C, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_AD :
    ∀ r₀ ∈ digitSetS61A, ∀ r₁ ∈ digitSetS61D, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide

private lemma check_S61_BA :
    ∀ r₀ ∈ digitSetS61B, ∀ r₁ ∈ digitSetS61A, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_BB :
    ∀ r₀ ∈ digitSetS61B, ∀ r₁ ∈ digitSetS61B, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_BC :
    ∀ r₀ ∈ digitSetS61B, ∀ r₁ ∈ digitSetS61C, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_BD :
    ∀ r₀ ∈ digitSetS61B, ∀ r₁ ∈ digitSetS61D, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide

private lemma check_S61_CA :
    ∀ r₀ ∈ digitSetS61C, ∀ r₁ ∈ digitSetS61A, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_CB :
    ∀ r₀ ∈ digitSetS61C, ∀ r₁ ∈ digitSetS61B, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_CC :
    ∀ r₀ ∈ digitSetS61C, ∀ r₁ ∈ digitSetS61C, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_CD :
    ∀ r₀ ∈ digitSetS61C, ∀ r₁ ∈ digitSetS61D, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide

private lemma check_S61_DA :
    ∀ r₀ ∈ digitSetS61D, ∀ r₁ ∈ digitSetS61A, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_DB :
    ∀ r₀ ∈ digitSetS61D, ∀ r₁ ∈ digitSetS61B, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_DC :
    ∀ r₀ ∈ digitSetS61D, ∀ r₁ ∈ digitSetS61C, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide
private lemma check_S61_DD :
    ∀ r₀ ∈ digitSetS61D, ∀ r₁ ∈ digitSetS61D, r₀ ≠ r₁ →
      ¬ ∀ j < 10, (r₀ + j * ((r₁ + 61 - r₀) % 61)) % 61 ∈ digitSetS61 := by decide

private lemma isAPModFree_digitSetS61 : IsAPModFree 10 61 (digitSetS61 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  intro r₀ hr₀ r₁ hr₁ hne
  rw [digitSetS61_eq_union] at hr₀ hr₁
  simp only [Finset.mem_union] at hr₀ hr₁
  rcases hr₀ with ((h0 | h0) | h0) | h0 <;> rcases hr₁ with ((h1 | h1) | h1) | h1
  · exact check_S61_AA r₀ h0 r₁ h1 hne
  · exact check_S61_AB r₀ h0 r₁ h1 hne
  · exact check_S61_AC r₀ h0 r₁ h1 hne
  · exact check_S61_AD r₀ h0 r₁ h1 hne
  · exact check_S61_BA r₀ h0 r₁ h1 hne
  · exact check_S61_BB r₀ h0 r₁ h1 hne
  · exact check_S61_BC r₀ h0 r₁ h1 hne
  · exact check_S61_BD r₀ h0 r₁ h1 hne
  · exact check_S61_CA r₀ h0 r₁ h1 hne
  · exact check_S61_CB r₀ h0 r₁ h1 hne
  · exact check_S61_CC r₀ h0 r₁ h1 hne
  · exact check_S61_CD r₀ h0 r₁ h1 hne
  · exact check_S61_DA r₀ h0 r₁ h1 hne
  · exact check_S61_DB r₀ h0 r₁ h1 hne
  · exact check_S61_DC r₀ h0 r₁ h1 hne
  · exact check_S61_DD r₀ h0 r₁ h1 hne

/-- **`arXiv:2203.06045v1` Section 6 (`10`-free Kempner set)**:
$\mathcal{K}(S_{61}, 61) + 1$ belongs to $\mathcal{S}_{10}$. -/
theorem isAPFree_S61 :
    shiftSet 1 (kempnerSet (digitSetS61 : Set ℕ) 61) ∈ posAPFreeCollection 10 :=
  posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide) isAPModFree_digitSetS61

/-- Base-`37` `10`-digit set from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`,
Section 6, `\label{tab:density}`, row 2). -/
def digitSetS37 : Finset ℕ := {0, 1, 3, 7, 17, 24, 25, 28, 29, 35}

private lemma isAPModFree_digitSetS37 : IsAPModFree 3 37 (digitSetS37 : Set ℕ) := by
  refine isAPModFree_of_pair_check (by decide) (by decide) (by decide) ?_
  decide

/-- **`arXiv:2203.06045v1` Section 6**: $\mathcal{K}(S_{37}, 37)$ is `3`-free and its upward shift
$\mathcal{K}(S_{37}, 37) + 1$ belongs to $\mathcal{S}_3$. -/
theorem isAPFree_S37 :
    IsAPFree 3 (kempnerSet (digitSetS37 : Set ℕ) 37) ∧
      shiftSet 1 (kempnerSet (digitSetS37 : Set ℕ) 37) ∈ posAPFreeCollection 3 := by
  have hcol := posAPFree_shiftOne_of_modFree (by decide) (by decide) (by decide)
    isAPModFree_digitSetS37
  exact ⟨isAPFree_shiftSet.mp hcol.2, hcol⟩

/-- **`arXiv:2203.06045v1` Section 6 (`tab:density`, row 2)**: the `3`-free Kempner set
$\mathcal{K}(S_{37}, 37)$ strictly surpasses the greedy `3`-free set's logarithmic density:
$$\delta(\mathcal{K}(\{0, 1\}, 3)) = \frac{\log 2}{\log 3} < \frac{7}{11} <
  \frac{\log 10}{\log 37} = \delta(\mathcal{K}(S_{37}, 37)).$$ -/
theorem kempnerLogDensity_greedy3_lt_S37 :
    kempnerLogDensity digitSetG3 3 < (7 / 11 : ℝ) ∧
      (7 / 11 : ℝ) < kempnerLogDensity digitSetS37 37 ∧
      kempnerLogDensity digitSetG3 3 < kempnerLogDensity digitSetS37 37 := by
  have hcG : digitSetG3.card = 2 := by decide
  have hcS : digitSetS37.card = 10 := by decide
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog37_pos : 0 < Real.log (37 : ℝ) := Real.log_pos (by norm_num)
  have h1 : kempnerLogDensity digitSetG3 3 < (7 / 11 : ℝ) := by
    rw [kempnerLogDensity_def, hcG]
    push_cast
    rw [div_lt_div_iff₀ hlog3_pos (by norm_num)]
    have hpow : Real.log ((2 : ℝ) ^ (11 : ℕ)) < Real.log ((3 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have h2 : (7 / 11 : ℝ) < kempnerLogDensity digitSetS37 37 := by
    rw [kempnerLogDensity_def, hcS]
    push_cast
    rw [div_lt_div_iff₀ (by norm_num) hlog37_pos]
    have hpow : Real.log ((37 : ℝ) ^ (7 : ℕ)) < Real.log ((10 : ℝ) ^ (11 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  exact ⟨h1, h2, lt_trans h1 h2⟩

end Section6_NotableAndDensity

end Papers.arxiv_2203_06045
