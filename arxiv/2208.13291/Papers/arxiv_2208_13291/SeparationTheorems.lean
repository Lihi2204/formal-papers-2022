module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291, https://arxiv.org/abs/2208.13291. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13291.EnlargedRPG
public import Papers.arxiv_2208_13291.SeparationSpace

/-!
# Separation Between Enlarged Reverse Partially Greedy Bases of Type II and RPG Bases

Formalizes Section 4 and Theorem `\ref{m8}` of Hung Viet Chu, *Larger greedy sums for reverse
partially greedy bases* (`arXiv:2208.13291`):
1. Theorem `\ref{m8}` (item i, `isEnlargedRPGII_of_isReversePartiallyGreedy`): for `1 ≤ λ`, every
   reverse partially greedy basis is `(λ, RPGII)`.
2. Section 4, Claim 4.1 (`not_isReverseConservative_sepBiorthogonalBasis`,
   `not_isReversePartiallyGreedy_sepBiorthogonalBasis`): the canonical basis of
   `SeparationSpace 𝕜` is not reverse conservative and hence not reverse partially greedy.
3. Section 4, Claim 4.2 (`isEnlargedReverseConservative_sepBiorthogonalBasis`,
   `isEnlargedRPGII_sepBiorthogonalBasis`): for every `λ > 1`, the canonical basis of
   `SeparationSpace 𝕜` is `(λ, reverse conservative of type II)` and hence `(λ, RPGII)`.
4. Theorem `\ref{m8}` (item ii,
   `exists_unconditional_isEnlargedRPGII_not_isReversePartiallyGreedy`): for every `λ > 1`, there
   exists a Banach space over `𝕜` (`𝕜 ∈ {ℝ, ℂ}`) with a `1`-unconditional normalized basis that is
   `(λ, RPGII)` but not reverse partially greedy.

## Main declarations

- `Papers.arxiv_2208_13291.isEnlargedRPGII_of_isReversePartiallyGreedy`
- `Papers.arxiv_2208_13291.not_isReverseConservative_sepBiorthogonalBasis`
- `Papers.arxiv_2208_13291.not_isReversePartiallyGreedy_sepBiorthogonalBasis`
- `Papers.arxiv_2208_13291.isEnlargedReverseConservative_sepBiorthogonalBasis`
- `Papers.arxiv_2208_13291.isEnlargedRPGII_sepBiorthogonalBasis`
- `Papers.arxiv_2208_13291.sepBiorthogonalBasis_norm_multiplier_le`
- `Papers.arxiv_2208_13291.exists_unconditional_isEnlargedRPGII_not_isReversePartiallyGreedy`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`):
Theorem `\ref{m8}` (items i and ii) and Section 4 (Claims 4.1 and 4.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_13291

open Filter Finset Function Set GreedyBasis
open scoped BigOperators Topology

/-! ### Theorem `\ref{m8}` (item i): RPG implies `(λ, RPGII)` -/

section ItemI

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every `C`-reverse conservative basis is `C`-`(λ, reverse conservative of type II)` for
`1 ≤ λ`. -/
theorem isEnlargedReverseConservativeWith_of_isReverseConservativeWith
    {b : BiorthogonalBasis 𝕜 X} {lam C : ℝ} (hlam : 1 ≤ lam)
    (hrc : b.IsReverseConservativeWith C) :
    IsEnlargedReverseConservativeWith b lam C := by
  obtain ⟨hCpos, hbound⟩ := (b.isReverseConservativeWith_iff C).mp hrc
  refine (isEnlargedReverseConservativeWith_iff b lam C).mpr ⟨hCpos, fun A B hcard hBA ↦ ?_⟩
  have hnonneg : 0 ≤ (lam - 1) * (natIntervalSpan A : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hlam) (Nat.cast_nonneg _)
  have hreal : (A.card : ℝ) ≤ (B.card : ℝ) := by linarith
  exact hbound A B (Nat.cast_le.mp hreal) hBA

/-- **Theorem `\ref{m8}` (item i)**: for `1 ≤ λ` (in particular `λ > 1`), if `b` is reverse
partially greedy, then `b` is `(λ, RPGII)`. -/
theorem isEnlargedRPGII_of_isReversePartiallyGreedy {b : BiorthogonalBasis 𝕜 X} {lam : ℝ}
    (hlam : 1 ≤ lam) (hrpg : b.IsReversePartiallyGreedy) :
    IsEnlargedRPGII b lam := by
  obtain ⟨hq, hrc⟩ :=
    (b.isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative).mp hrpg
  obtain ⟨C, hC⟩ := (b.isReverseConservative_iff).mp hrc
  exact (isEnlargedRPGII_iff_isQuasiGreedyProj_and_isEnlargedReverseConservative hlam).mpr
    ⟨hq, (isEnlargedReverseConservative_iff b lam).mpr
      ⟨C, isEnlargedReverseConservativeWith_of_isReverseConservativeWith hlam hC⟩⟩

end ItemI

/-! ### Section 4, Claim 4.1: `sepBiorthogonalBasis` is not reverse conservative or RPG -/

section ClaimOne

private def dyadicTestSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc (2 * N + 1) (3 * N)).image (fun k ↦ 2 ^ k)

private def triadicTestSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image (fun k ↦ 3 ^ k)

private lemma card_dyadicTestSet (N : ℕ) : (dyadicTestSet N).card = N := by
  rw [dyadicTestSet, Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)),
    Nat.card_Icc]
  omega

private lemma card_triadicTestSet (N : ℕ) : (triadicTestSet N).card = N := by
  rw [triadicTestSet, Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)),
    Nat.card_Icc]
  omega

private lemma dyadicTestSet_subset_dyadicSet (N : ℕ) :
    ∀ n ∈ dyadicTestSet N, n ∈ dyadicSet := by
  intro n hn
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
  exact (mem_dyadicSet_iff _).mpr ⟨k, rfl⟩

private lemma triadicTestSet_not_mem_dyadicSet (N : ℕ) :
    ∀ n ∈ triadicTestSet N, n ∉ dyadicSet := by
  intro n hn hmem
  obtain ⟨m, hm⟩ := (mem_dyadicSet_iff n).mp hmem
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [pow_zero] at hm
    have h3 : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  · have heven : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, hmpos.ne'⟩)
    have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rw [hm] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma finsetLt_triadic_dyadic {N : ℕ} (hN : 1 ≤ N) :
    FinsetLt (triadicTestSet N) (dyadicTestSet N) :=
  (finsetLt_iff _ _).mpr fun a ha b hb ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hkN : 2 * N + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hN0 : N ≠ 0 := by omega
    calc 3 ^ j ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) hjN
      _ < 4 ^ N := Nat.pow_lt_pow_left (by norm_num) hN0
      _ = 2 ^ (2 * N) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ < 2 ^ (2 * N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkN

private lemma sqrt_le_sum_range_uWeight (N : ℕ) :
    Real.sqrt (N : ℝ) ≤ ∑ k ∈ Finset.range N, uWeight k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hterm : ∀ k ∈ Finset.range N, 1 / Real.sqrt (N : ℝ) ≤ uWeight k := fun k hk ↦ by
      rw [uWeight_def]
      refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
      exact_mod_cast (Finset.mem_range.mp hk)
    calc Real.sqrt (N : ℝ) = (N : ℝ) * (1 / Real.sqrt (N : ℝ)) := by
          have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
          rw [mul_one_div, eq_div_iff hpos.ne', Real.mul_self_sqrt (Nat.cast_nonneg N)]
      _ = ∑ _k ∈ Finset.range N, (1 / Real.sqrt (N : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, uWeight k := Finset.sum_le_sum hterm

private lemma norm_dyadicTestSet {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) :
    ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum (dyadicTestSet N)‖ =
      ∑ k ∈ Finset.range N, uWeight k := by
  classical
  rw [norm_unsignedIndicatorSum_sepBiorthogonalBasis]
  have hf1 : (dyadicTestSet N).filter (· ∈ dyadicSet) = dyadicTestSet N :=
    Finset.filter_true_of_mem (dyadicTestSet_subset_dyadicSet N)
  have hf2 : (dyadicTestSet N).filter (· ∉ dyadicSet) = ∅ :=
    Finset.filter_false_of_mem fun n hn hnot ↦ hnot (dyadicTestSet_subset_dyadicSet N n hn)
  rw [hf1, hf2, card_dyadicTestSet, Finset.card_empty, Finset.range_zero, Finset.sum_empty,
    add_zero]

private lemma norm_triadicTestSet {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) :
    ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum (triadicTestSet N)‖ =
      ∑ k ∈ Finset.range N, vWeight k := by
  classical
  rw [norm_unsignedIndicatorSum_sepBiorthogonalBasis]
  have hf1 : (triadicTestSet N).filter (· ∈ dyadicSet) = ∅ :=
    Finset.filter_false_of_mem (triadicTestSet_not_mem_dyadicSet N)
  have hf2 : (triadicTestSet N).filter (· ∉ dyadicSet) = triadicTestSet N :=
    Finset.filter_true_of_mem (triadicTestSet_not_mem_dyadicSet N)
  rw [hf1, hf2, Finset.card_empty, Finset.range_zero, Finset.sum_empty, zero_add,
    card_triadicTestSet]

private lemma exists_pow_two_sub_one_gt_sq (M : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ M * m ^ 2 < 2 ^ m - 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M : ℝ)
  let m : ℕ := max 10 (2 * k + 10)
  have hm10 : 10 ≤ m := le_max_left _ _
  have hmk : 2 * k + 10 ≤ m := le_max_right _ _
  have hM : M ≤ k := by exact_mod_cast hk.le
  have hpow_ge : ∀ n : ℕ, 10 ≤ n → n ^ 3 < 2 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have h1 : (d + 1) ^ 3 ≤ 2 * d ^ 3 := by
        have : 3 * d ^ 2 + 3 * d + 1 ≤ d ^ 3 := by nlinarith
        linarith [show (d + 1) ^ 3 = d ^ 3 + (3 * d ^ 2 + 3 * d + 1) by ring]
      calc (d + 1) ^ 3 ≤ 2 * d ^ 3 := h1
        _ < 2 * 2 ^ d := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (d + 1) := by rw [pow_succ']
  refine ⟨m, by omega, ?_⟩
  have h1 : M * m ^ 2 + 1 ≤ m ^ 3 := by nlinarith
  have h2 : m ^ 3 < 2 ^ m := hpow_ge m hm10
  omega

/-- **Section 4, Claim 4.1**: the canonical basis of `SeparationSpace 𝕜` is not reverse
conservative. -/
theorem not_isReverseConservative_sepBiorthogonalBasis {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (sepBiorthogonalBasis (𝕜 := 𝕜)).IsReverseConservative := by
  intro h
  obtain ⟨C, hrc⟩ := ((sepBiorthogonalBasis (𝕜 := 𝕜)).isReverseConservative_iff).mp h
  obtain ⟨hCpos, hbound⟩ := ((sepBiorthogonalBasis (𝕜 := 𝕜)).isReverseConservativeWith_iff C).mp hrc
  obtain ⟨M, hM⟩ := exists_nat_gt (C ^ 2)
  obtain ⟨m, hm1, hm_gt⟩ := exists_pow_two_sub_one_gt_sq M
  let N : ℕ := 2 ^ m - 1
  have hN1 : 1 ≤ N := by
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  have hcard : (dyadicTestSet N).card ≤ (triadicTestSet N).card := by
    rw [card_dyadicTestSet, card_triadicTestSet]
  have h1 := hbound (dyadicTestSet N) (triadicTestSet N) hcard (finsetLt_triadic_dyadic hN1)
  rw [norm_dyadicTestSet, norm_triadicTestSet] at h1
  have hlow : Real.sqrt (N : ℝ) ≤ ∑ k ∈ Finset.range N, uWeight k := sqrt_le_sum_range_uWeight N
  have hhigh : ∑ k ∈ Finset.range N, vWeight k ≤ m := sum_range_pred_pow_two_vWeight_le m
  have hsq_le : Real.sqrt (N : ℝ) ≤ C * (m : ℝ) :=
    hlow.trans (h1.trans (mul_le_mul_of_nonneg_left hhigh hCpos.le))
  have hN_le : (N : ℝ) ≤ (C * (m : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  have hlt_real : (C * (m : ℝ)) ^ 2 < (N : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have h1' : (C * (m : ℝ)) ^ 2 = C ^ 2 * (m : ℝ) ^ 2 := by ring
    have h2' : C ^ 2 * (m : ℝ) ^ 2 < (M : ℝ) * (m : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hM hm_pos
    have h3' : (M : ℝ) * (m : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hm_gt
    linarith
  linarith

/-- **Section 4, Claim 4.1 (corollary)**: the canonical basis of `SeparationSpace 𝕜` is not reverse
partially greedy. -/
theorem not_isReversePartiallyGreedy_sepBiorthogonalBasis {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (sepBiorthogonalBasis (𝕜 := 𝕜)).IsReversePartiallyGreedy := fun hrpg ↦
  not_isReverseConservative_sepBiorthogonalBasis
    ((sepBiorthogonalBasis (𝕜 := 𝕜)
      |>.isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative.mp hrpg).2)

end ClaimOne

/-! ### Section 4, Claim 4.2 and Theorem `\ref{m8}` (item ii) -/

section ClaimTwo

private lemma sum_range_uWeight_le_two_sqrt (N : ℕ) :
    ∑ k ∈ Finset.range N, uWeight k ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, uWeight_def]
    push_cast
    have h1 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    suffices hstep : 2 * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + 1 ≤
        2 * ((n : ℝ) + 1) by
      have hdiv : 2 * Real.sqrt (n : ℝ) + 1 / Real.sqrt ((n : ℝ) + 1) ≤
          2 * Real.sqrt ((n : ℝ) + 1) := by
        rw [add_div' _ _ _ hpos.ne', div_le_iff₀ hpos]
        calc 2 * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + 1
            ≤ 2 * ((n : ℝ) + 1) := hstep
          _ = 2 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
              rw [Real.mul_self_sqrt (by positivity)]
          _ = 2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by ring
      linarith
    have hsq : (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
      nlinarith
    have hprod : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 :=
      le_of_sq_le_sq hsq (by positivity)
    linarith

private lemma sum_range_vWeight_add_le {𝕜 : Type*} [RCLike 𝕜] (B : Finset ℕ) {n : ℕ}
    (hn : n ≤ B.card) :
    ∑ k ∈ Finset.range n, vWeight k ≤
      ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ := by
  classical
  let M₁ : ℕ := (B.filter (· ∈ dyadicSet)).card
  let M₂ : ℕ := (B.filter (· ∉ dyadicSet)).card
  have hM : M₁ + M₂ = B.card := by
    dsimp only [M₁, M₂]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _x ∈ B, 1
    · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    · simp
  rw [norm_unsignedIndicatorSum_sepBiorthogonalBasis]
  have h1 : ∑ k ∈ Finset.range n, vWeight k ≤ ∑ k ∈ Finset.range (M₁ + M₂), vWeight k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hM ▸ hn))
      fun _ _ _ ↦ vWeight_nonneg _
  have hsplit : Finset.range (M₁ + M₂) = Finset.range M₁ ∪ Finset.Ico M₁ (M₁ + M₂) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M₁) (Finset.Ico M₁ (M₁ + M₂)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  have hleft : ∑ k ∈ Finset.range M₁, vWeight k ≤ ∑ k ∈ Finset.range M₁, uWeight k :=
    Finset.sum_le_sum fun k _ ↦ vWeight_le_uWeight k
  have hright : ∑ k ∈ Finset.Ico M₁ (M₁ + M₂), vWeight k ≤ ∑ k ∈ Finset.range M₂, vWeight k := by
    have hbij : ∑ k ∈ Finset.Ico M₁ (M₁ + M₂), vWeight k =
        ∑ j ∈ Finset.range M₂, vWeight (M₁ + j) := by
      refine Finset.sum_bij' (fun k _ ↦ k - M₁) (fun j _ ↦ M₁ + j)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun k hk ↦ by have := Finset.mem_Ico.mp hk; omega)
        (fun j _ ↦ by omega)
        (fun k hk ↦ by have := Finset.mem_Ico.mp hk; congr 1; omega)
    rw [hbij]
    exact Finset.sum_le_sum fun j _ ↦ vWeight_antitone (Nat.le_add_left j M₁)
  calc ∑ k ∈ Finset.range n, vWeight k
      ≤ ∑ k ∈ Finset.range (M₁ + M₂), vWeight k := h1
    _ = (∑ k ∈ Finset.range M₁, vWeight k) + (∑ k ∈ Finset.Ico M₁ (M₁ + M₂), vWeight k) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ (∑ k ∈ Finset.range M₁, uWeight k) + (∑ k ∈ Finset.range M₂, vWeight k) :=
        add_le_add hleft hright

private lemma one_le_norm_unsignedIndicatorSum_sep {𝕜 : Type*} [RCLike 𝕜] {B : Finset ℕ}
    (hB : B.Nonempty) :
    1 ≤ ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ := by
  have h1 : ∑ k ∈ Finset.range 1, vWeight k ≤
      ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ :=
    sum_range_vWeight_add_le B (Nat.succ_le_of_lt (Finset.card_pos.mpr hB))
  simpa using h1

private lemma natIntervalSpan_ge_two_pow_of_dyadic {A : Finset ℕ} (hAne : A.Nonempty)
    (hN2 : 2 ≤ (A.filter (· ∈ dyadicSet)).card) :
    2 ^ ((A.filter (· ∈ dyadicSet)).card - 2) ≤ natIntervalSpan A := by
  classical
  let A_D : Finset ℕ := A.filter (· ∈ dyadicSet)
  have hex : ∀ a : A_D, ∃ k : ℕ, 2 ^ k = a.1 := fun a ↦
    (mem_dyadicSet_iff a.1).mp (Finset.mem_filter.mp a.2).2
  choose f hf using hex
  have hfinj : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    rw [← hf a, ← hf b, hab]
  let E : Finset ℕ := Finset.univ.image f
  have hEcard : E.card = (A.filter (· ∈ dyadicSet)).card := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe]
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  let k₁ : ℕ := E.min' hEne
  let k₂ : ℕ := E.max' hEne
  have hEsub : E ⊆ Finset.Icc k₁ k₂ := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le E k hk, Finset.le_max' E k hk⟩
  have hcard_le : E.card ≤ k₂ + 1 - k₁ := by
    simpa [Nat.card_Icc] using Finset.card_le_card hEsub
  have hk1_mem : k₁ ∈ E := Finset.min'_mem E hEne
  have hk2_mem : k₂ ∈ E := Finset.max'_mem E hEne
  obtain ⟨a₁, _, ha₁_eq⟩ := Finset.mem_image.mp hk1_mem
  obtain ⟨a₂, _, ha₂_eq⟩ := Finset.mem_image.mp hk2_mem
  have ha₁A : a₁.1 ∈ A := (Finset.mem_filter.mp a₁.2).1
  have ha₂A : a₂.1 ∈ A := (Finset.mem_filter.mp a₂.2).1
  have hmin_le : A.min' hAne ≤ 2 ^ f a₁ := (hf a₁).symm ▸ Finset.min'_le A a₁.1 ha₁A
  have hmax_ge : 2 ^ f a₂ ≤ A.max' hAne := (hf a₂).symm ▸ Finset.le_max' A a₂.1 ha₂A
  have hf_gap : f a₁ + 1 ≤ f a₂ := by omega
  have hpow_le : 2 ^ f a₁ ≤ 2 ^ (f a₂ - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_split : 2 ^ f a₂ = 2 ^ (f a₂ - 1) + 2 ^ (f a₂ - 1) := by
    have heq : f a₂ = (f a₂ - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    omega
  have hspan_ge : 2 ^ (f a₂ - 1) ≤ natIntervalSpan A := by
    rw [natIntervalSpan_of_nonempty hAne]
    omega
  have hN_le : (A.filter (· ∈ dyadicSet)).card - 2 ≤ f a₂ - 1 := by omega
  exact (Nat.pow_le_pow_right (by norm_num) hN_le).trans hspan_ge

private lemma exists_pow_two_mul_ge_one {lam : ℝ} (hlam : 1 < lam) :
    ∃ K : ℕ, 1 ≤ (lam - 1) * (2 : ℝ) ^ K := by
  have hpos : 0 < lam - 1 := sub_pos.mpr hlam
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / (lam - 1))
  have hK_le_pow : (K : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  refine ⟨K, ?_⟩
  calc (1 : ℝ) = (lam - 1) * (1 / (lam - 1)) := by field_simp
    _ ≤ (lam - 1) * (K : ℝ) := mul_le_mul_of_nonneg_left hK hpos.le
    _ ≤ (lam - 1) * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_left hK_le_pow hpos.le

/-- **Section 4, Claim 4.2**: for every `λ > 1`, the canonical basis of `SeparationSpace 𝕜` is
`(λ, reverse conservative of type II)`. -/
theorem isEnlargedReverseConservative_sepBiorthogonalBasis {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (hlam : 1 < lam) :
    IsEnlargedReverseConservative (sepBiorthogonalBasis (𝕜 := 𝕜)) lam := by
  classical
  obtain ⟨K, hK⟩ := exists_pow_two_mul_ge_one hlam
  let C : ℝ := max 2 (8 * ((K : ℝ) + 2))
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCK : 8 * ((K : ℝ) + 2) ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  refine (isEnlargedReverseConservative_iff _ lam).mpr
    ⟨C, (isEnlargedReverseConservativeWith_iff _ lam C).mpr ⟨hCpos, fun A B hcard _ ↦ ?_⟩⟩
  by_cases hAne : A.Nonempty
  · have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hAne)
    have hnonneg : 0 ≤ (lam - 1) * (natIntervalSpan A : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hlam.le) (Nat.cast_nonneg _)
    have hBpos : 0 < (B.card : ℝ) := by linarith
    have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
    have hnormB1 : 1 ≤ ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ :=
      one_le_norm_unsignedIndicatorSum_sep hBne
    let N₁ : ℕ := (A.filter (· ∈ dyadicSet)).card
    let N₂ : ℕ := (A.filter (· ∉ dyadicSet)).card
    have hNsum : N₁ + N₂ = A.card := by
      dsimp only [N₁, N₂]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _x ∈ A, 1
      · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      · simp
    let S₁ : ℝ := ∑ k ∈ Finset.range N₁, uWeight k
    let S₂ : ℝ := ∑ k ∈ Finset.range N₂, vWeight k
    have hnormA : ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A‖ = S₁ + S₂ :=
      norm_unsignedIndicatorSum_sepBiorthogonalBasis A
    by_cases hcase : S₁ ≤ S₂
    · have h1 : (N₂ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show N₂ ≤ A.card by omega)
      have h2 : (N₂ : ℝ) ≤ (B.card : ℝ) := by linarith
      have hS2B : S₂ ≤ ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ :=
        sum_range_vWeight_add_le B (Nat.cast_le.mp h2)
      rw [hnormA]
      nlinarith
    · push Not at hcase
      have hN1_pos : 1 ≤ N₁ := by
        by_contra h0
        have hN1_0 : N₁ = 0 := by omega
        have hS1_0 : S₁ = 0 := by simp [S₁, hN1_0]
        have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ vWeight_nonneg _
        linarith
      let M₁ : ℕ := (B.filter (· ∈ dyadicSet)).card
      by_cases hM1 : N₁ ≤ M₁
      · have hS1B : S₁ ≤ ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ := by
          rw [norm_unsignedIndicatorSum_sepBiorthogonalBasis]
          have hle : S₁ ≤ ∑ k ∈ Finset.range M₁, uWeight k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM1)
              fun _ _ _ ↦ uWeight_nonneg _
          have hr_nn : 0 ≤ ∑ k ∈ Finset.range (B.filter (· ∉ dyadicSet)).card, vWeight k :=
            Finset.sum_nonneg fun _ _ ↦ vWeight_nonneg _
          linarith
        rw [hnormA]
        nlinarith
      · by_cases hN1_one : N₁ = 1
        · have hS1_eq : S₁ = 1 := by simp [S₁, hN1_one]
          rw [hnormA]
          nlinarith
        · have hN1_ge2 : 2 ≤ N₁ := by omega
          have hspan : 2 ^ (N₁ - 2) ≤ natIntervalSpan A :=
            natIntervalSpan_ge_two_pow_of_dyadic hAne hN1_ge2
          have hB_ge : (lam - 1) * (2 : ℝ) ^ (N₁ - 2) ≤ (B.card : ℝ) := by
            have hspan' : ((2 ^ (N₁ - 2) : ℕ) : ℝ) ≤ (natIntervalSpan A : ℝ) :=
              Nat.cast_le.mpr hspan
            push_cast at hspan'
            have hmul := mul_le_mul_of_nonneg_left hspan' (sub_nonneg.mpr hlam.le)
            linarith
          have hnormA_le : ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A‖ ≤
              4 * (N₁ : ℝ) := by
            have hsqrt : Real.sqrt (N₁ : ℝ) ≤ (N₁ : ℝ) := by
              have h1 : (1 : ℝ) ≤ (N₁ : ℝ) := Nat.one_le_cast.mpr hN1_pos
              calc Real.sqrt (N₁ : ℝ) ≤ Real.sqrt ((N₁ : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (le_self_pow₀ h1 (by norm_num : 2 ≠ 0))
                _ = (N₁ : ℝ) := Real.sqrt_sq (by positivity)
            have hS1_le : S₁ ≤ 2 * Real.sqrt (N₁ : ℝ) := sum_range_uWeight_le_two_sqrt N₁
            rw [hnormA]
            linarith
          by_cases hsmall : N₁ ≤ K + 2
          · have hN1_real : (N₁ : ℝ) ≤ (K : ℝ) + 2 := by exact_mod_cast hsmall
            calc ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A‖
                ≤ 4 * (N₁ : ℝ) := hnormA_le
              _ ≤ 4 * ((K : ℝ) + 2) := by linarith
              _ ≤ C := by linarith
              _ ≤ C * ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ := by
                  nlinarith
          · let m : ℕ := Nat.log 2 B.card
            have hm_le : 2 ^ m ≤ B.card := Nat.pow_log_le_self 2 (Finset.card_pos.mpr hBne).ne'
            have hm_lt : B.card < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) B.card
            have hnormB_ge : 1 + (m : ℝ) / 2 ≤
                ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ :=
              (one_add_half_mul_le_sum_range_vWeight m).trans (sum_range_vWeight_add_le B hm_le)
            have hpow_lt : (2 : ℝ) ^ (N₁ - 2 - K) < (2 : ℝ) ^ (m + 1) := by
              have hexp : N₁ - 2 = K + (N₁ - 2 - K) := by omega
              have hsplit_pow : (2 : ℝ) ^ (N₁ - 2) = (2 : ℝ) ^ K * (2 : ℝ) ^ (N₁ - 2 - K) := by
                conv_lhs => rw [hexp, pow_add]
              calc (2 : ℝ) ^ (N₁ - 2 - K)
                  = 1 * (2 : ℝ) ^ (N₁ - 2 - K) := (one_mul _).symm
                _ ≤ ((lam - 1) * (2 : ℝ) ^ K) * (2 : ℝ) ^ (N₁ - 2 - K) :=
                    mul_le_mul_of_nonneg_right hK (by positivity)
                _ = (lam - 1) * ((2 : ℝ) ^ K * (2 : ℝ) ^ (N₁ - 2 - K)) := by ring
                _ = (lam - 1) * (2 : ℝ) ^ (N₁ - 2) := by rw [← hsplit_pow]
                _ ≤ (B.card : ℝ) := hB_ge
                _ < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm_lt
            have hexp_lt : N₁ - 2 - K < m + 1 :=
              (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
            have hN1_bound : (N₁ : ℝ) ≤ (m : ℝ) + (K : ℝ) + 2 := by
              have : N₁ ≤ m + K + 2 := by omega
              exact_mod_cast this
            calc ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A‖
                ≤ 4 * (N₁ : ℝ) := hnormA_le
              _ ≤ 4 * ((m : ℝ) + (K : ℝ) + 2) := by linarith
              _ ≤ 8 * ((K : ℝ) + 2) * (1 + (m : ℝ) / 2) := by
                  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
                  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                  nlinarith
              _ ≤ C * ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum B‖ := by
                  nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne,
      (sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum_empty, norm_zero]
    exact mul_nonneg hCpos.le (norm_nonneg _)

/-- **Section 4, Claim 4.2 (corollary)**: for every `λ > 1`, the canonical basis of
`SeparationSpace 𝕜` is `(λ, RPGII)`. -/
theorem isEnlargedRPGII_sepBiorthogonalBasis {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (hlam : 1 < lam) :
    IsEnlargedRPGII (sepBiorthogonalBasis (𝕜 := 𝕜)) lam :=
  (isEnlargedRPGII_iff_isQuasiGreedyProj_and_isEnlargedReverseConservative hlam.le).mpr
    ⟨((sepBiorthogonalBasis (𝕜 := 𝕜)).isQuasiGreedyProj_iff).mpr
       ⟨1, sepBiorthogonalBasis_isUnconditionalWith_one.isQuasiGreedyProjWith⟩,
     isEnlargedReverseConservative_sepBiorthogonalBasis hlam⟩

/-- Strong (`1`-multiplier / sign) unconditionality of `sepBiorthogonalBasis`: multiplying
coordinates on any finite set `A` by scalars of modulus `≤ 1` does not increase the norm. -/
theorem sepBiorthogonalBasis_norm_multiplier_le {𝕜 : Type*} [RCLike 𝕜] (A : Finset ℕ)
    (θ : ℕ → 𝕜) (hθ : ∀ n ∈ A, ‖θ n‖ ≤ 1) (x : SeparationSpace 𝕜) :
    ‖∑ n ∈ A, (θ n * (sepBiorthogonalBasis (𝕜 := 𝕜)).coord n x) •
      (sepBiorthogonalBasis (𝕜 := 𝕜)) n‖ ≤ ‖x‖ := by
  classical
  have hb_apply (n m : ℕ) :
      ((sepBiorthogonalBasis (𝕜 := 𝕜)) n) m = if m = n then (1 : 𝕜) else 0 := by
    have h1 := unsignedIndicatorSum_sepBiorthogonalBasis_apply (𝕜 := 𝕜) {n} m
    rw [BiorthogonalBasis.unsignedIndicatorSum_def, Finset.sum_singleton] at h1
    simp only [Finset.mem_singleton] at h1
    exact h1
  have hcoord (n : ℕ) : (sepBiorthogonalBasis (𝕜 := 𝕜)).coord n x = x n := by
    have h1 := proj_sepBiorthogonalBasis_apply (𝕜 := 𝕜) {n} x n
    rw [BiorthogonalBasis.proj_def, Finset.sum_singleton, SeparationSpace.smul_apply,
      hb_apply] at h1
    simp only [Finset.mem_singleton, ↓reduceIte, mul_one] at h1
    exact h1
  refine SeparationSpace.norm_le_of_norm_coord_le fun m ↦ ?_
  rw [SeparationSpace.finset_sum_apply]
  simp only [SeparationSpace.smul_apply, hcoord, hb_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with hm
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ m hm)
  · simp [norm_nonneg]

universe u

/-- **Theorem `\ref{m8}` (item ii)**: for every `λ > 1`, there exists an infinite-dimensional
Banach space over `𝕜` (`𝕜 ∈ {ℝ, ℂ}`) with a `1`-unconditional normalized basis that is
`(λ, RPGII)` but not reverse partially greedy. -/
theorem exists_unconditional_isEnlargedRPGII_not_isReversePartiallyGreedy {𝕜 : Type u}
    [RCLike 𝕜] {lam : ℝ} (hlam : 1 < lam) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (b : BiorthogonalBasis 𝕜 X),
      b.IsUnconditionalWith 1 ∧ IsEnlargedRPGII b lam ∧ ¬ b.IsReversePartiallyGreedy :=
  ⟨SeparationSpace 𝕜, inferInstance, inferInstance, inferInstance,
   sepBiorthogonalBasis, sepBiorthogonalBasis_isUnconditionalWith_one,
   isEnlargedRPGII_sepBiorthogonalBasis hlam,
   not_isReversePartiallyGreedy_sepBiorthogonalBasis⟩

end ClaimTwo

end Papers.arxiv_2208_13291
