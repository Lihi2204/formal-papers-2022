module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.PrimeConstant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Profile Counting, Stirling Bounds, and Entropy Subadditivity for Coprime Permutations

This module develops the combinatorial, Stirling, and information-theoretic upper-bound machinery
of Section 2 of Ashwin Sah and Mehtaab Sawhney, *Enumerating coprime permutations*
(arXiv:2203.06268):

- **Elementary Stirling bounds**: `Papers.arxiv_2203_06268.pow_div_exp_le_factorial` and
  `Papers.arxiv_2203_06268.factorial_le_three_mul_pow_div_exp`.
- **Expected divisibility-class weights and product identities**:
  `Papers.arxiv_2203_06268.primeClassWeight`, `Papers.arxiv_2203_06268.sum_primeClassWeight`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_rpow_self`,
  `Papers.arxiv_2203_06268.prod_expectedWeightOdd_rpow_self`,
  and `Papers.arxiv_2203_06268.prod_expectedWeightA_scaled_rpow`.
- **Permutation profiles and exact fiber bounds**: `Papers.arxiv_2203_06268.permProfile`, its
marginal and
  coprime-disjointness properties, `Papers.arxiv_2203_06268.card_filter_permProfile_mul_eq`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le_num_trunc`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le_trunc`,
  `Papers.arxiv_2203_06268.card_image_permProfile_le`, and
  `Papers.arxiv_2203_06268.coprimePermCount_le_exists_profile`.
- **Shannon entropy subadditivity and prime-marginal bounds**:
  `Papers.arxiv_2203_06268.idealPrimeEntropy`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_sq_mul_exp_idealPrimeEntropy`,
  `Papers.arxiv_2203_06268.entropy_subadditivity_profile`,
  `Papers.arxiv_2203_06268.prod_inv_factorial_le_exp_entropy`,
  and `Papers.arxiv_2203_06268.prod_inv_factorial_permProfile_le`.

## Main declarations

- `Papers.arxiv_2203_06268.pow_div_exp_le_factorial`,
`Papers.arxiv_2203_06268.factorial_le_three_mul_pow_div_exp`
- `Papers.arxiv_2203_06268.primeClassWeight`,
`Papers.arxiv_2203_06268.prod_expectedWeightA_rpow_self`,
  `Papers.arxiv_2203_06268.prod_expectedWeightOdd_rpow_self`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_scaled_rpow`
- `Papers.arxiv_2203_06268.permProfile`, `Papers.arxiv_2203_06268.sum_permProfile_right`,
  `Papers.arxiv_2203_06268.sum_permProfile_left`,
  `Papers.arxiv_2203_06268.permProfile_eq_zero_of_not_disjoint`
- `Papers.arxiv_2203_06268.card_filter_permProfile_le`,
`Papers.arxiv_2203_06268.card_filter_permProfile_le_num_trunc`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le_trunc`
- `Papers.arxiv_2203_06268.card_image_permProfile_le`,
`Papers.arxiv_2203_06268.coprimePermCount_le_exists_profile`
- `Papers.arxiv_2203_06268.idealPrimeEntropy`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_sq_mul_exp_idealPrimeEntropy`,
  `Papers.arxiv_2203_06268.entropy_subadditivity_profile`,
  `Papers.arxiv_2203_06268.prod_inv_factorial_le_exp_entropy`,
  `Papers.arxiv_2203_06268.prod_inv_factorial_permProfile_le`

## Source correspondence

Formalizes the profile-counting, factorial, Stirling, and entropy-subadditivity steps of
`main.tex` (arXiv:2203.06268):
-  (Section 2.1, lines 245–258): `Papers.arxiv_2203_06268.permProfile`,
  `Papers.arxiv_2203_06268.card_image_permProfile_le`,
  `Papers.arxiv_2203_06268.coprimePermCount_le_exists_profile`.
-  (Section 2.2, lines 269–276):
  `Papers.arxiv_2203_06268.card_filter_permProfile_le`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le_num_trunc`,
  `Papers.arxiv_2203_06268.card_filter_permProfile_le_trunc`.
-  (Section 2.2, lines 278–299):
  `Papers.arxiv_2203_06268.pow_div_exp_le_factorial`,
  `Papers.arxiv_2203_06268.factorial_le_three_mul_pow_div_exp`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_rpow_self`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_scaled_rpow`,
  `Papers.arxiv_2203_06268.entropy_subadditivity_profile`,
  `Papers.arxiv_2203_06268.prod_inv_factorial_le_exp_entropy`,
  `Papers.arxiv_2203_06268.prod_inv_factorial_permProfile_le`,
  `Papers.arxiv_2203_06268.prod_expectedWeightA_sq_mul_exp_idealPrimeEntropy`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Finset

@[expose] public section

/-! ### Elementary Stirling Inequalities -/

/-- Elementary Stirling lower bound: $(m / e)^m \le m!$ for all $m \in \mathbb{N}$. -/
theorem pow_div_exp_le_factorial (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
        = 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ ≤ ((k + 1).factorial : ℝ) := Stirling.le_factorial_stirling (k + 1)

/-- Elementary Stirling upper bound: $m! \le 3 (m + 1) (m / e)^m$ for all $m \in \mathbb{N}$. -/
theorem factorial_le_three_mul_pow_div_exp (m : ℕ) :
    (m.factorial : ℝ) ≤ 3 * ((m : ℝ) + 1) * ((m : ℝ) / Real.exp 1) ^ m := by
  cases m with
  | zero => norm_num
  | succ k =>
    have hant := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    change Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 at hant
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hant
    have hsqrt_eq : (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) =
        Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [h2]
    have hsqrt_le : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    have hcoeff := mul_le_mul Real.exp_one_lt_three.le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
    calc ((k + 1).factorial : ℝ)
        ≤ (Real.exp 1 / Real.sqrt 2) *
            (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) :=
          (div_le_iff₀ (by positivity)).mp hant
      _ = (Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by rw [← mul_assoc, hsqrt_eq]
      _ ≤ 3 * (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-! ### Expected Divisibility-Class Weights and Product Identities -/

/-- The independent-divisibility weight
$w_P(S) = \prod_{p \in S} p^{-1} \prod_{p \in P \setminus S} (1 - p^{-1})$ for $S \subseteq P$. -/
noncomputable def primeClassWeight (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ P \ S, (1 - (1 : ℝ) / p))

lemma primeClassWeight_def (P S : Finset ℕ) :
    primeClassWeight P S = (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ P \ S, (1 - (1 : ℝ) / p)) := rfl

lemma expectedWeightA_eq_primeClassWeight (n : ℕ) (S : Finset ℕ) :
    expectedWeightA n S = primeClassWeight (primesW n) S := rfl

lemma expectedWeightOdd_eq_primeClassWeight (n : ℕ) (S : Finset ℕ) :
    expectedWeightOdd n S = primeClassWeight (oddPrimesW n) S := rfl

end

public section

/-- Positivity of `primeClassWeight P S` when every element of `P` exceeds `1` and `S ⊆ P`. -/
theorem primeClassWeight_pos {P S : Finset ℕ} (hP : ∀ p ∈ P, 1 < p) (hS : S ⊆ P) :
    0 < primeClassWeight P S := by
  rw [primeClassWeight_def]
  refine mul_pos (prod_pos fun p hp ↦ ?_) (prod_pos fun p hp ↦ ?_)
  · have : (1 : ℝ) < p := by exact_mod_cast hP p (hS hp)
    positivity
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
    linarith [(div_lt_one (by linarith)).mpr hp1]

/-- Upper bound `primeClassWeight P S ≤ 1` when every element of `P` exceeds `1` and `S ⊆ P`. -/
theorem primeClassWeight_le_one {P S : Finset ℕ} (hP : ∀ p ∈ P, 1 < p) (hS : S ⊆ P) :
    primeClassWeight P S ≤ 1 := by
  rw [primeClassWeight_def]
  have h1 : ∏ p ∈ S, (1 : ℝ) / p ≤ 1 := prod_le_one₀
    (fun _ _ ↦ by positivity) fun p hp ↦ by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p (hS hp)
      exact (div_le_one (by linarith)).mpr hp1.le
  have h2 : ∏ p ∈ P \ S, (1 - (1 : ℝ) / p) ≤ 1 := prod_le_one₀
    (fun p hp ↦ by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
      linarith [(div_lt_one (by linarith)).mpr hp1])
    fun p hp ↦ by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
      linarith [show (0 : ℝ) ≤ 1 / p by positivity]
  have h1_nn : 0 ≤ ∏ p ∈ S, (1 : ℝ) / p := prod_nonneg fun _ _ ↦ by positivity
  have h2_nn : 0 ≤ ∏ p ∈ P \ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp ↦ by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
    linarith [(div_lt_one (by linarith)).mpr hp1]
  nlinarith

private lemma primeClassWeight_insert_of_notMem {P S : Finset ℕ} {a : ℕ}
    (haP : a ∉ P) (hS : S ⊆ P) :
    primeClassWeight (insert a P) S = (1 - (1 : ℝ) / a) * primeClassWeight P S := by
  have hsdiff : insert a P \ S = insert a (P \ S) := by
    ext x; simp only [mem_sdiff, mem_insert]
    exact ⟨fun ⟨hx, hxn⟩ ↦ hx.imp id fun h ↦ ⟨h, hxn⟩,
      fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun hs ↦ haP (h ▸ hS hs)⟩)
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
  rw [primeClassWeight_def, primeClassWeight_def, hsdiff,
    prod_insert fun h ↦ haP (mem_sdiff.mp h).1]; ring

private lemma primeClassWeight_insert_insert {P S : Finset ℕ} {a : ℕ}
    (haP : a ∉ P) (hS : S ⊆ P) :
    primeClassWeight (insert a P) (insert a S) = ((1 : ℝ) / a) * primeClassWeight P S := by
  have hsdiff : insert a P \ insert a S = P \ S := by
    ext x; simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun ⟨hx, hne, hxn⟩ ↦ ⟨hx.resolve_left hne, hxn⟩,
      fun ⟨hxP, hxn⟩ ↦ ⟨Or.inr hxP, fun h ↦ haP (h ▸ hxP), hxn⟩⟩
  rw [primeClassWeight_def, primeClassWeight_def, prod_insert (fun h ↦ haP (hS h)), hsdiff]; ring

private lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {P : Finset α} (ha : a ∉ P) (f : Finset α → β) :
    ∑ S ∈ (insert a P).powerset, f S =
      (∑ S ∈ P.powerset, f S) + (∑ S ∈ P.powerset, f (insert a S)) := by
  rw [powerset_insert]
  have hdisj : Disjoint P.powerset (P.powerset.image (insert a)) :=
    disjoint_left.mpr fun S hS1 hS2 ↦ by
      rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (mem_powerset.mp hS1 (mem_insert_self a T))
  have hinj : Set.InjOn (insert a) (P.powerset : Set (Finset α)) := fun S₁ hS₁ S₂ hS₂ heq ↦ by
    have ha1 : a ∉ S₁ := fun h ↦ ha (mem_powerset.mp hS₁ h)
    have ha2 : a ∉ S₂ := fun h ↦ ha (mem_powerset.mp hS₂ h)
    ext x; by_cases hxa : x = a
    · subst hxa; simp [ha1, ha2]
    · simpa [hxa] using congrArg (fun T : Finset α ↦ x ∈ T) heq
  rw [sum_union hdisj, sum_image hinj]

/-- The independent-divisibility weights sum to $1$ over all $S \subseteq P$. -/
theorem sum_primeClassWeight (P : Finset ℕ) :
    ∑ S ∈ P.powerset, primeClassWeight P S = 1 := by
  induction P using Finset.induction_on with
  | empty => simp [primeClassWeight_def]
  | insert a P ha ih =>
    rw [sum_powerset_insert ha]
    have h1 : ∑ S ∈ P.powerset, primeClassWeight (insert a P) S =
        (1 - (1 : ℝ) / a) * ∑ S ∈ P.powerset, primeClassWeight P S := by
      rw [mul_sum]
      exact sum_congr rfl fun S hS ↦ primeClassWeight_insert_of_notMem ha (mem_powerset.mp hS)
    have h2 : ∑ S ∈ P.powerset, primeClassWeight (insert a P) (insert a S) =
        ((1 : ℝ) / a) * ∑ S ∈ P.powerset, primeClassWeight P S := by
      rw [mul_sum]
      exact sum_congr rfl fun S hS ↦ primeClassWeight_insert_insert ha (mem_powerset.mp hS)
    rw [h1, h2, ih]; ring

/-- Logarithmic product identity for `primeClassWeight`: the sum of $w_P(S) \log w_P(S)$ over
$S \subseteq P$ decomposes into a sum of single-prime binary entropies. -/
theorem sum_primeClassWeight_mul_log {P : Finset ℕ} (hP : ∀ p ∈ P, 1 < p) :
    ∑ S ∈ P.powerset, primeClassWeight P S * Real.log (primeClassWeight P S) =
      ∑ p ∈ P,
        ((1 - 1 / (p : ℝ)) * Real.log (1 - 1 / (p : ℝ)) +
          (1 / (p : ℝ)) * Real.log (1 / (p : ℝ))) := by
  induction P using Finset.induction_on with
  | empty => simp [primeClassWeight_def]
  | insert a P ha ih =>
    have ha1 : (1 : ℝ) < a := by exact_mod_cast hP a (mem_insert_self a P)
    have hP' : ∀ p ∈ P, 1 < p := fun p hp ↦ hP p (mem_insert_of_mem hp)
    have ha_inv_pos : (0 : ℝ) < 1 / (a : ℝ) := by positivity
    have ha_sub_pos : (0 : ℝ) < 1 - 1 / (a : ℝ) := by
      have : (1 : ℝ) / a < 1 := (div_lt_one (by linarith)).mpr ha1
      linarith
    rw [sum_powerset_insert ha, sum_insert ha]
    have h1 : ∑ S ∈ P.powerset,
        primeClassWeight (insert a P) S * Real.log (primeClassWeight (insert a P) S) =
        (1 - 1 / (a : ℝ)) * Real.log (1 - 1 / (a : ℝ)) * (∑ S ∈ P.powerset, primeClassWeight P S) +
        (1 - 1 / (a : ℝ)) *
          (∑ S ∈ P.powerset, primeClassWeight P S * Real.log (primeClassWeight P S)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun S hS ↦ ?_
      rw [primeClassWeight_insert_of_notMem ha (mem_powerset.mp hS),
        Real.log_mul ha_sub_pos.ne' (primeClassWeight_pos hP' (mem_powerset.mp hS)).ne']; ring
    have h2 : ∑ S ∈ P.powerset,
        primeClassWeight (insert a P) (insert a S) *
          Real.log (primeClassWeight (insert a P) (insert a S)) =
        (1 / (a : ℝ)) * Real.log (1 / (a : ℝ)) * (∑ S ∈ P.powerset, primeClassWeight P S) +
        (1 / (a : ℝ)) *
          (∑ S ∈ P.powerset, primeClassWeight P S * Real.log (primeClassWeight P S)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun S hS ↦ ?_
      rw [primeClassWeight_insert_insert ha (mem_powerset.mp hS),
        Real.log_mul ha_inv_pos.ne' (primeClassWeight_pos hP' (mem_powerset.mp hS)).ne']; ring
    rw [h1, h2, sum_primeClassWeight P, ih hP']; ring

/-- Product identity for `primeClassWeight`:
$\prod_{S \subseteq P} w_P(S)^{w_P(S)} = \prod_{p \in P} (1 - 1/p)^{1 - 1/p} (1/p)^{1/p}$. -/
theorem prod_primeClassWeight_rpow_self {P : Finset ℕ} (hP : ∀ p ∈ P, 1 < p) :
    ∏ S ∈ P.powerset, (primeClassWeight P S) ^ (primeClassWeight P S) =
      ∏ p ∈ P, ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) := by
  have hp_pos : ∀ p ∈ P, (0 : ℝ) < 1 - 1 / (p : ℝ) ∧ (0 : ℝ) < 1 / (p : ℝ) := fun p hp ↦ by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hP p hp
    exact ⟨by linarith [(div_lt_one (by linarith)).mpr hp1], by positivity⟩
  have hlhs_pos : 0 < ∏ S ∈ P.powerset, (primeClassWeight P S) ^ (primeClassWeight P S) :=
    prod_pos fun S hS ↦ Real.rpow_pos_of_pos (primeClassWeight_pos hP (mem_powerset.mp hS)) _
  have hrhs_pos : 0 < ∏ p ∈ P,
      ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) :=
    prod_pos fun p hp ↦ mul_pos (Real.rpow_pos_of_pos (hp_pos p hp).1 _)
      (Real.rpow_pos_of_pos (hp_pos p hp).2 _)
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
  congr 1
  rw [Real.log_prod fun S hS ↦
        (Real.rpow_pos_of_pos (primeClassWeight_pos hP (mem_powerset.mp hS)) _).ne',
      Real.log_prod fun p hp ↦ (mul_pos (Real.rpow_pos_of_pos (hp_pos p hp).1 _)
        (Real.rpow_pos_of_pos (hp_pos p hp).2 _)).ne']
  have hl : ∑ S ∈ P.powerset, Real.log ((primeClassWeight P S) ^ (primeClassWeight P S)) =
      ∑ S ∈ P.powerset, primeClassWeight P S * Real.log (primeClassWeight P S) :=
    sum_congr rfl fun S hS ↦ Real.log_rpow (primeClassWeight_pos hP (mem_powerset.mp hS)) _
  have hr : ∑ p ∈ P,
      Real.log ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) =
      ∑ p ∈ P, ((1 - 1 / (p : ℝ)) * Real.log (1 - 1 / (p : ℝ)) +
        (1 / (p : ℝ)) * Real.log (1 / (p : ℝ))) := sum_congr rfl fun p hp ↦ by
    rw [Real.log_mul (Real.rpow_pos_of_pos (hp_pos p hp).1 _).ne'
      (Real.rpow_pos_of_pos (hp_pos p hp).2 _).ne',
      Real.log_rpow (hp_pos p hp).1, Real.log_rpow (hp_pos p hp).2]
  rw [hl, hr, sum_primeClassWeight_mul_log hP]

/-- Exact algebraic product identity for `expectedWeightA` over all
$S \subseteq \mathcal{P}_W(n)$. -/
theorem prod_expectedWeightA_rpow_self (n : ℕ) :
    ∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S) =
      ∏ p ∈ primesW n,
        ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) :=
  prod_primeClassWeight_rpow_self fun _ hp ↦ (mem_primesW.mp hp).1.one_lt

/-- Exact algebraic product identity for `expectedWeightOdd` over all
$S \subseteq \mathcal{P}_W'(n)$. -/
theorem prod_expectedWeightOdd_rpow_self (n : ℕ) :
    ∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S) =
      ∏ p ∈ oddPrimesW n,
        ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) :=
  prod_primeClassWeight_rpow_self fun _ hp ↦ (mem_oddPrimesW.mp hp).1.one_lt

/-- Scaled product identity:
$\prod_{S \subseteq \mathcal{P}_W} (n w_S / e)^{n w_S} = (n/e)^n \big(\prod_{p \in \mathcal{P}_W}
(1 - 1/p)^{1 - 1/p} (1/p)^{1/p}\big)^n$ for $n > 0$. -/
theorem prod_expectedWeightA_scaled_rpow {n : ℕ} (hn : 0 < n) :
    ∏ S ∈ (primesW n).powerset,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) =
      ((n : ℝ) / Real.exp 1) ^ n *
        (∏ p ∈ primesW n,
          ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne_pos : (0 : ℝ) < (n : ℝ) / Real.exp 1 := div_pos hn_pos (Real.exp_pos 1)
  have hterm : ∀ S ∈ (primesW n).powerset,
      ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) =
        ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) *
          ((expectedWeightA n S) ^ (expectedWeightA n S)) ^ n := fun S hS ↦ by
    have hw : 0 < expectedWeightA n S := expectedWeightA_pos (mem_powerset.mp hS)
    rw [show (n : ℝ) * expectedWeightA n S / Real.exp 1 =
          ((n : ℝ) / Real.exp 1) * expectedWeightA n S by ring,
      Real.mul_rpow hne_pos.le hw.le, mul_comm (n : ℝ) (expectedWeightA n S),
      Real.rpow_mul hw.le, Real.rpow_natCast]
  rw [prod_congr rfl hterm, prod_mul_distrib,
    ← Real.rpow_sum_of_pos hne_pos, ← mul_sum, sum_expectedWeightA, mul_one,
    Real.rpow_natCast, Finset.prod_pow, prod_expectedWeightA_rpow_self]

/-! ### Permutation Profiles, Marginals, and Exact Fiber Bounds -/

end

@[expose] public section

/-- The divisibility-class transition profile
$\beta_{S_1, S_2}(\sigma) = |\{m \in [n] : \mathrm{smallPrimeDivisors}(m) = S_1,\;
\mathrm{smallPrimeDivisors}(\sigma(m)) = S_2\}|$ for a permutation $\sigma$ of $[n]$. -/
noncomputable def permProfile (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n))
    (S₁ S₂ : Finset ℕ) : ℕ :=
  (Finset.univ.filter (fun m : Finset.Icc 1 n ↦
    smallPrimeDivisors n m = S₁ ∧ smallPrimeDivisors n (σ m) = S₂)).card

lemma permProfile_def (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n)) (S₁ S₂ : Finset ℕ) :
    permProfile n σ S₁ S₂ =
      (Finset.univ.filter (fun m : Finset.Icc 1 n ↦
        smallPrimeDivisors n m = S₁ ∧ smallPrimeDivisors n (σ m) = S₂)).card := rfl

end

public section

/-- When $S_1, S_2 \subseteq \mathcal{P}_W(n)$, `permProfile n σ S₁ S₂` counts elements of
$A_{S_1}(n)$ mapped by $\sigma$ into $A_{S_2}(n)$. -/
theorem permProfile_eq_card_classA_filter {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ⊆ primesW n) (hS₂ : S₂ ⊆ primesW n) :
    permProfile n σ S₁ S₂ =
      ((classA n S₁).filter
        (fun m ↦ ∃ hm : m ∈ Finset.Icc 1 n, (σ ⟨m, hm⟩ : ℕ) ∈ classA n S₂)).card := by
  classical
  rw [permProfile_def]
  refine Finset.card_bij (fun m _ ↦ (m : ℕ)) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ?_)
  · rw [mem_filter] at hm ⊢
    exact ⟨(mem_classA_iff_smallPrimeDivisors hS₁).mpr ⟨m.2, hm.2.1⟩,
      ⟨m.2, (mem_classA_iff_smallPrimeDivisors hS₂).mpr ⟨(σ m).2, hm.2.2⟩⟩⟩
  · rw [mem_filter] at hm
    rcases hm.2 with ⟨hmI, hσm⟩
    refine ⟨⟨m, hmI⟩, mem_filter.mpr ⟨mem_univ _,
      ((mem_classA_iff_smallPrimeDivisors hS₁).mp hm.1).2,
      ((mem_classA_iff_smallPrimeDivisors hS₂).mp hσm).2⟩, rfl⟩

lemma permProfile_eq_zero_of_not_subset_left {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {S₁ S₂ : Finset ℕ} (hS₁ : ¬ S₁ ⊆ primesW n) : permProfile n σ S₁ S₂ = 0 := by
  rw [permProfile_def, card_eq_zero, filter_eq_empty_iff]
  intro m _ hm; exact hS₁ (hm.1 ▸ smallPrimeDivisors_subset_primesW n m)

lemma permProfile_eq_zero_of_not_subset_right {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {S₁ S₂ : Finset ℕ} (hS₂ : ¬ S₂ ⊆ primesW n) : permProfile n σ S₁ S₂ = 0 := by
  rw [permProfile_def, card_eq_zero, filter_eq_empty_iff]
  intro m _ hm; exact hS₂ (hm.2 ▸ smallPrimeDivisors_subset_primesW n (σ m))

/-- Reversing a permutation transposes its profile. -/
theorem permProfile_symm (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n)) (S₁ S₂ : Finset ℕ) :
    permProfile n σ.symm S₁ S₂ = permProfile n σ S₂ S₁ := by
  rw [permProfile_def, permProfile_def]
  refine Finset.card_bij (fun m _ ↦ σ.symm m) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ σ.symm.injective h) (fun m hm ↦ ?_)
  · rw [mem_filter] at hm ⊢; exact ⟨mem_univ _, hm.2.2, by simpa using hm.2.1⟩
  · rw [mem_filter] at hm
    refine ⟨σ m, mem_filter.mpr ⟨mem_univ _, hm.2.2, by simpa using hm.2.1⟩, by simp⟩

private lemma card_subtype_smallPrimeDivisors_eq {n : ℕ} {S : Finset ℕ} (hS : S ⊆ primesW n) :
    (Finset.univ.filter (fun m : Finset.Icc 1 n ↦ smallPrimeDivisors n m = S)).card =
      (classA n S).card := by
  refine Finset.card_bij (fun m _ ↦ (m : ℕ)) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ?_)
  · rw [mem_filter] at hm; exact (mem_classA_iff_smallPrimeDivisors hS).mpr ⟨m.2, hm.2⟩
  · have h := (mem_classA_iff_smallPrimeDivisors hS).mp hm
    exact ⟨⟨m, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩

/-- Row marginal of `permProfile`: $\sum_{S_2 \subseteq \mathcal{P}_W} \beta_{S_1, S_2}(\sigma)
= |A_{S_1}|$ for $S_1 \subseteq \mathcal{P}_W(n)$. -/
theorem sum_permProfile_right {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ primesW n) :
    ∑ S₂ ∈ (primesW n).powerset, permProfile n σ S₁ S₂ = (classA n S₁).card := by
  rw [← card_subtype_smallPrimeDivisors_eq hS₁]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun m : Finset.Icc 1 n ↦ smallPrimeDivisors n m = S₁))
    (t := (primesW n).powerset)
    (f := fun m : Finset.Icc 1 n ↦ smallPrimeDivisors n (σ m))
    (fun m _ ↦ mem_powerset.mpr (smallPrimeDivisors_subset_primesW n (σ m)))
  rw [hpart]
  refine sum_congr rfl fun S₂ _ ↦ ?_
  rw [permProfile_def]; congr 1; ext m; simp

/-- Column marginal of `permProfile`: $\sum_{S_1 \subseteq \mathcal{P}_W} \beta_{S_1, S_2}(\sigma)
= |A_{S_2}|$ for $S_2 \subseteq \mathcal{P}_W(n)$. -/
theorem sum_permProfile_left {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {S₂ : Finset ℕ} (hS₂ : S₂ ⊆ primesW n) :
    ∑ S₁ ∈ (primesW n).powerset, permProfile n σ S₁ S₂ = (classA n S₂).card := by
  have h := sum_permProfile_right σ.symm hS₂
  refine (sum_congr rfl fun S₁ _ ↦ ?_).trans h
  exact (permProfile_symm n σ S₂ S₁).symm

/-- Total mass of `permProfile`:
$\sum_{S_1, S_2 \subseteq \mathcal{P}_W} \beta_{S_1, S_2}(\sigma) = n$. -/
theorem sum_sum_permProfile (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n)) :
    ∑ S₁ ∈ (primesW n).powerset, ∑ S₂ ∈ (primesW n).powerset, permProfile n σ S₁ S₂ = n := by
  rw [sum_congr rfl fun S₁ hS₁ ↦ sum_permProfile_right σ (mem_powerset.mp hS₁),
    sum_card_classA_eq]

/-- Coprime-disjointness support: if $\sigma$ is coprime and $S_1 \cap S_2 \neq \emptyset$, then
$\beta_{S_1, S_2}(\sigma) = 0$. -/
theorem permProfile_eq_zero_of_not_disjoint {n : ℕ} {σ : Equiv.Perm (Finset.Icc 1 n)}
    (hσ : IsCoprimePerm σ) {S₁ S₂ : Finset ℕ} (hnd : ¬ Disjoint S₁ S₂) :
    permProfile n σ S₁ S₂ = 0 := by
  rw [permProfile_def, card_eq_zero, filter_eq_empty_iff]
  intro m _ ⟨hm1, hm2⟩
  rcases Finset.not_disjoint_iff.mp hnd with ⟨p, hp1, hp2⟩
  rw [← hm1, mem_smallPrimeDivisors] at hp1
  rw [← hm2, mem_smallPrimeDivisors] at hp2
  have hdvd : p ∣ Nat.gcd (m : ℕ) (σ m : ℕ) := Nat.dvd_gcd hp1.2 hp2.2
  rw [(hσ m).gcd_eq_one] at hdvd
  exact (mem_primesW.mp hp1.1).1.not_dvd_one hdvd

private def permOfFiberEquiv {α ι : Type*} (f₀ f₁ : α → ι)
    (e : ∀ q : ι, {x : α // f₀ x = q} ≃ {x : α // f₁ x = q}) : Equiv.Perm α where
  toFun x := (e (f₀ x) ⟨x, rfl⟩).1
  invFun x := ((e (f₁ x)).symm ⟨x, rfl⟩).1
  left_inv x := by
    have h1 : f₁ (e (f₀ x) ⟨x, rfl⟩).1 = f₀ x := (e (f₀ x) ⟨x, rfl⟩).2
    have harg : ∀ {q₁ q₂ : ι} (_ : q₁ = q₂)
        (u : {z : α // f₁ z = q₁}) (v : {z : α // f₁ z = q₂}),
        u.1 = v.1 → ((e q₂).symm v).1 = ((e q₁).symm u).1 := by
      rintro q₁ _ rfl u v huv; rw [Subtype.ext huv]
    have hx := harg h1.symm (e (f₀ x) ⟨x, rfl⟩) ⟨(e (f₀ x) ⟨x, rfl⟩).1, rfl⟩ rfl
    exact hx.trans (congrArg Subtype.val ((e (f₀ x)).symm_apply_apply ⟨x, rfl⟩))
  right_inv x := by
    have h1 : f₀ ((e (f₁ x)).symm ⟨x, rfl⟩).1 = f₁ x := ((e (f₁ x)).symm ⟨x, rfl⟩).2
    have harg : ∀ {q₁ q₂ : ι} (_ : q₁ = q₂)
        (u : {z : α // f₀ z = q₁}) (v : {z : α // f₀ z = q₂}),
        u.1 = v.1 → (e q₂ v).1 = (e q₁ u).1 := by
      rintro q₁ _ rfl u v huv; rw [Subtype.ext huv]
    have hx := harg h1.symm ((e (f₁ x)).symm ⟨x, rfl⟩) ⟨((e (f₁ x)).symm ⟨x, rfl⟩).1, rfl⟩ rfl
    exact hx.trans (congrArg Subtype.val ((e (f₁ x)).apply_symm_apply ⟨x, rfl⟩))

private def fiberPermEquiv {α ι : Type*} (f : α → ι) :
    {π : Equiv.Perm α // ∀ x, f (π x) = f x} ≃ ∀ i : ι, Equiv.Perm {x : α // f x = i} where
  toFun π i :=
    { toFun := fun x ↦ ⟨π.1 x.1, (π.2 x.1).trans x.2⟩
      invFun := fun x ↦ ⟨π.1.symm x.1, by have h := π.2 (π.1.symm x.1); simpa [x.2] using h.symm⟩
      left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (π.1.apply_symm_apply x.1) }
  invFun e := ⟨permOfFiberEquiv f f e, fun x ↦ (e (f x) ⟨x, rfl⟩).2⟩
  left_inv π := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv e := funext fun i ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by subst hx; rfl)

private lemma card_fiberPerm {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (f : α → ι) :
    Fintype.card {π : Equiv.Perm α // ∀ x, f (π x) = f x} =
      ∏ i : ι, (Finset.univ.filter (fun x : α ↦ f x = i)).card.factorial := by
  classical
  rw [Fintype.card_congr (fiberPermEquiv f), Fintype.card_pi]
  exact prod_congr rfl fun i _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]

/-- Exact orbit-stabilizer identity for the profile fiber of any realized profile $\beta$:
$|\{\sigma : \beta(\sigma) = \beta\}| \cdot \prod_{S_1, S_2} \beta_{S_1, S_2}!
= \big(\prod_{S_1} |A_{S_1}|!\big)\big(\prod_{S_2} |A_{S_2}|!\big)$. -/
theorem card_filter_permProfile_mul_eq (n : ℕ) {β : Finset ℕ → Finset ℕ → ℕ}
    (hβ : ∃ σ₀ : Equiv.Perm (Finset.Icc 1 n), permProfile n σ₀ = β) :
    (let _dec : DecidablePred (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n σ = β) :=
        Classical.decPred _;
      (Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n σ = β)).card) *
        (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, (β S₁ S₂).factorial) =
      (∏ S₁ ∈ (primesW n).powerset, (classA n S₁).card.factorial) *
        (∏ S₂ ∈ (primesW n).powerset, (classA n S₂).card.factorial) := by
  classical
  rcases hβ with ⟨σ₀, rfl⟩
  let P := (primesW n).powerset
  let f : Finset.Icc 1 n → P :=
    fun m ↦ ⟨smallPrimeDivisors n m, mem_powerset.mpr (smallPrimeDivisors_subset_primesW n m)⟩
  let G := {π : Equiv.Perm (Finset.Icc 1 n) // ∀ m, f (π m) = f m}
  let g : Finset.Icc 1 n → P × P := fun m ↦ (f m, f (σ₀ m))
  let H := {π : Equiv.Perm (Finset.Icc 1 n) // ∀ m, g (π m) = g m}
  let F := Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
    permProfile n σ = permProfile n σ₀)
  have hcardG : Fintype.card G = ∏ S ∈ P, (classA n S).card.factorial := by
    rw [card_fiberPerm f, ← Finset.prod_coe_sort P]
    refine prod_congr rfl fun S _ ↦ ?_
    congr 1; rw [← card_subtype_smallPrimeDivisors_eq (mem_powerset.mp S.2)]
    congr 1; ext m; simp [f, Subtype.ext_iff]
  have hcardH : Fintype.card H = ∏ S₁ ∈ P, ∏ S₂ ∈ P, (permProfile n σ₀ S₁ S₂).factorial := by
    rw [card_fiberPerm g, Fintype.prod_prod_type, ← Finset.prod_coe_sort P]
    refine prod_congr rfl fun S₁ _ ↦ ?_; rw [← Finset.prod_coe_sort P]
    refine prod_congr rfl fun S₂ _ ↦ ?_
    congr 1; rw [permProfile_def]; congr 1; ext m; simp [g, f, Prod.ext_iff, Subtype.ext_iff]
  have hG_inv : ∀ π : G, ∀ m, f (π.1.symm m) = f m := fun π m ↦ by
    have h := π.2 (π.1.symm m); simpa using h.symm
  let act : G × G → Equiv.Perm (Finset.Icc 1 n) := fun p ↦ p.2.1 * σ₀ * p.1.1⁻¹
  have hact_mem : ∀ p : G × G, act p ∈ F := fun ⟨π₁, π₂⟩ ↦ by
    rw [mem_filter]; refine ⟨mem_univ _, funext fun S₁ ↦ funext fun S₂ ↦ ?_⟩
    rw [permProfile_def, permProfile_def]
    refine Finset.card_bij (fun m _ ↦ π₁.1.symm m) (fun m hm ↦ ?_)
      (fun _ _ _ _ h ↦ π₁.1.symm.injective h) (fun m hm ↦ ?_)
    · rw [mem_filter] at hm ⊢
      exact ⟨mem_univ _, (congrArg Subtype.val (hG_inv π₁ m)).trans hm.2.1,
        (congrArg Subtype.val (π₂.2 (σ₀ (π₁.1.symm m)))).symm.trans hm.2.2⟩
    · rw [mem_filter] at hm
      refine ⟨π₁.1 m, mem_filter.mpr ⟨mem_univ _,
        (congrArg Subtype.val (π₁.2 m)).trans hm.2.1, ?_⟩, π₁.1.symm_apply_apply m⟩
      change smallPrimeDivisors n (π₂.1 (σ₀ (π₁.1.symm (π₁.1 m)))) = S₂
      rw [π₁.1.symm_apply_apply]
      exact (congrArg Subtype.val (π₂.2 (σ₀ m))).trans hm.2.2
  have htrans : ∀ σ ∈ F, ∃ p : G × G, act p = σ := fun σ hσ ↦ by
    have hprof : permProfile n σ = permProfile n σ₀ := (mem_filter.mp hσ).2
    let e_pair : ∀ q : P × P,
        {m : Finset.Icc 1 n // (f m, f (σ₀ m)) = q} ≃
          {m : Finset.Icc 1 n // (f m, f (σ m)) = q} := fun ⟨S₁, S₂⟩ ↦
      Fintype.equivOfCardEq (by
        have hEq := congrFun (congrFun hprof S₁.1) S₂.1
        rw [permProfile_def, permProfile_def, Fintype.card_subtype, Fintype.card_subtype] at *
        convert hEq.symm using 2 <;> ext m <;> simp [f, Prod.ext_iff, Subtype.ext_iff])
    let τ₁ := permOfFiberEquiv (fun m ↦ (f m, f (σ₀ m))) (fun m ↦ (f m, f (σ m))) e_pair
    have hτ₁ : ∀ m, f (τ₁ m) = f m ∧ f (σ (τ₁ m)) = f (σ₀ m) := fun m ↦
      Prod.ext_iff.mp (e_pair (f m, f (σ₀ m)) ⟨m, rfl⟩).2
    refine ⟨(⟨τ₁, fun m ↦ (hτ₁ m).1⟩, ⟨σ * τ₁ * σ₀⁻¹, fun m ↦ by
      change f (σ (τ₁ (σ₀.symm m))) = f m; rw [(hτ₁ (σ₀.symm m)).2, σ₀.apply_symm_apply]⟩), ?_⟩
    ext m; simp [act]
  have hfiber : ∀ σ ∈ F, (Finset.univ.filter (fun p : G × G ↦ act p = σ)).card =
      Fintype.card H := fun σ hσ ↦ by
    obtain ⟨⟨π₁₀, π₂₀⟩, hact₀⟩ := htrans σ hσ
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨π₁, π₂⟩, hp⟩ ↦ ⟨π₁₀.1⁻¹ * π₁.1, fun m ↦ by
          have heq : π₂.1 * σ₀ * π₁.1⁻¹ = π₂₀.1 * σ₀ * π₁₀.1⁻¹ := hp.trans hact₀.symm
          have hconj : σ₀ * (π₁₀.1⁻¹ * π₁.1) = (π₂₀.1⁻¹ * π₂.1) * σ₀ := by
            have h1 : π₂₀.1⁻¹ * (π₂.1 * σ₀ * π₁.1⁻¹) * π₁.1 =
                π₂₀.1⁻¹ * (π₂₀.1 * σ₀ * π₁₀.1⁻¹) * π₁.1 := by rw [heq]
            simpa [mul_assoc] using h1.symm
          refine Prod.ext (by change f (π₁₀.1.symm (π₁.1 m)) = f m; rw [hG_inv π₁₀, π₁.2]) ?_
          change f ((σ₀ * (π₁₀.1⁻¹ * π₁.1)) m) = f (σ₀ m); rw [hconj]
          change f (π₂₀.1.symm (π₂.1 (σ₀ m))) = f (σ₀ m); rw [hG_inv π₂₀, π₂.2]⟩
        invFun := fun h ↦
          let π₁' : G := ⟨π₁₀.1 * h.1, fun m ↦ by
            change f (π₁₀.1 (h.1 m)) = f m
            have hm1 : f (h.1 m) = f m := congrArg Prod.fst (h.2 m)
            rw [π₁₀.2, hm1]⟩
          let π₂' : G := ⟨π₂₀.1 * (σ₀ * h.1 * σ₀⁻¹), fun m ↦ by
            change f (π₂₀.1 (σ₀ (h.1 (σ₀.symm m)))) = f m
            have hm2 : f (σ₀ (h.1 (σ₀.symm m))) = f (σ₀ (σ₀.symm m)) :=
              congrArg Prod.snd (h.2 (σ₀.symm m))
            rw [π₂₀.2, hm2, σ₀.apply_symm_apply]⟩
          ⟨(π₁', π₂'), (by ext m; simp [act, π₁', π₂'] :
            act (π₁', π₂') = π₂₀.1 * σ₀ * π₁₀.1⁻¹).trans hact₀⟩
        left_inv := fun ⟨⟨π₁, π₂⟩, hp⟩ ↦ by
          have heq : π₂.1 * σ₀ * π₁.1⁻¹ = π₂₀.1 * σ₀ * π₁₀.1⁻¹ := hp.trans hact₀.symm
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
          · simp
          · change π₂₀.1 * (σ₀ * (π₁₀.1⁻¹ * π₁.1) * σ₀⁻¹) = π₂.1
            have h1 : (π₂₀.1 * σ₀ * π₁₀.1⁻¹) * π₁.1 * σ₀⁻¹ =
                (π₂.1 * σ₀ * π₁.1⁻¹) * π₁.1 * σ₀⁻¹ := by rw [heq]
            simpa [mul_assoc] using h1
        right_inv := fun h ↦ Subtype.ext (by simp) }
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (G × G)))
    (t := F) (f := act) (fun p _ ↦ hact_mem p)
  rw [Finset.card_univ, Fintype.card_prod,
    sum_congr rfl fun σ hσ ↦ hfiber σ hσ, sum_const, smul_eq_mul, hcardG, hcardH] at hsum
  convert hsum.symm

/-- Exact factorial upper bound on the fiber of a profile $\beta$:
$|\{\sigma : \beta(\sigma) = \beta\}| \le \big(\prod_{S \subseteq \mathcal{P}_W} |A_S|!\big)^2 /
\prod_{S_1, S_2 \subseteq \mathcal{P}_W} \beta_{S_1, S_2}!$. -/
theorem card_filter_permProfile_le (n : ℕ) (β : Finset ℕ → Finset ℕ → ℕ) :
    (let _dec : DecidablePred (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n σ = β) :=
        Classical.decPred _;
      ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
        permProfile n σ = β)).card : ℝ)) ≤
      (∏ S₁ ∈ (primesW n).powerset, ((classA n S₁).card.factorial : ℝ)) *
        (∏ S₂ ∈ (primesW n).powerset, ((classA n S₂).card.factorial : ℝ)) /
        (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ)) := by
  classical
  have hden_pos : (0 : ℝ) <
      ∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ) :=
    prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ by exact_mod_cast Nat.factorial_pos _
  by_cases hne : (Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
      permProfile n σ = β)).Nonempty
  · rcases hne with ⟨σ₀, hσ₀⟩
    rw [le_div_iff₀ hden_pos]
    have hreal : ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n σ = β)).card : ℝ) *
          (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ)) =
        (∏ S₁ ∈ (primesW n).powerset, ((classA n S₁).card.factorial : ℝ)) *
          (∏ S₂ ∈ (primesW n).powerset, ((classA n S₂).card.factorial : ℝ)) := by
      exact_mod_cast card_filter_permProfile_mul_eq n ⟨σ₀, (mem_filter.mp hσ₀).2⟩
    convert hreal.le
  · have h0 : (Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
        permProfile n σ = β)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hlhs : (let _dec : DecidablePred (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n σ = β) := Classical.decPred _;
        ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n σ = β)).card : ℝ)) = 0 := by
      convert (by exact_mod_cast h0 : ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n σ = β)).card : ℝ) = 0)
    rw [hlhs]; positivity

private lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

private lemma sum_card_classA_ge_eq (n : ℕ) :
    ∑ S ∈ (primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n), (classA n S).card =
      (classAGe n).card := by
  have h1 := sum_filter_add_sum_filter_not (primesW n).powerset
    (fun S ↦ S.card < paramK n) (fun S ↦ (classA n S).card)
  rw [sum_card_classA_eq] at h1; have h2 := sum_card_classA_lt_add_card_classAGe n; omega

/-- Numerator-truncated fiber bound: combines all $|S| \ge k$ numerator factorials into
$|A_{\ge k}|!^2$ while retaining the full denominator $\prod_{S_1, S_2} \beta_{S_1, S_2}!$. -/
theorem card_filter_permProfile_le_num_trunc (n : ℕ) (β : Finset ℕ → Finset ℕ → ℕ) :
    (let _dec : DecidablePred (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n σ = β) :=
        Classical.decPred _;
      ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
        permProfile n σ = β)).card : ℝ)) ≤
      (((classAGe n).card.factorial : ℝ) ^ 2) *
        (∏ S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
          ((classA n S).card.factorial : ℝ)) ^ 2 /
        (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ)) := by
  have hnum : (∏ S ∈ (primesW n).powerset, ((classA n S).card.factorial : ℝ)) ≤
      ((classAGe n).card.factorial : ℝ) *
        ∏ S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
          ((classA n S).card.factorial : ℝ) := by
    exact_mod_cast show ∏ S ∈ (primesW n).powerset, (classA n S).card.factorial ≤
        (classAGe n).card.factorial *
          ∏ S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
            (classA n S).card.factorial by
      rw [← prod_filter_mul_prod_filter_not (primesW n).powerset (fun S ↦ S.card < paramK n),
        mul_comm]
      refine Nat.mul_le_mul_right _ ?_
      have hprod := prod_factorial_le_factorial_sum
        ((primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n)) (fun S ↦ (classA n S).card)
      rwa [sum_card_classA_ge_eq n] at hprod
  have hden_pos : (0 : ℝ) <
      ∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ) :=
    prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ by exact_mod_cast Nat.factorial_pos _
  refine (card_filter_permProfile_le n β).trans (div_le_div_of_nonneg_right ?_ hden_pos.le)
  have hsq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a * a ≤ b ^ 2 := fun a b ha hab ↦
    (mul_le_mul hab hab ha (ha.trans hab)).trans_eq (sq b).symm
  exact (hsq _ _ (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hnum).trans_eq (by ring)

/-- Fully truncated factorial upper bound on a profile fiber (retaining only $|S_1|, |S_2| < k$
in both numerator and denominator). -/
theorem card_filter_permProfile_le_trunc (n : ℕ) (β : Finset ℕ → Finset ℕ → ℕ) :
    (let _dec : DecidablePred (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n σ = β) :=
        Classical.decPred _;
      ((Finset.univ.filter (fun σ : Equiv.Perm (Finset.Icc 1 n) ↦
        permProfile n σ = β)).card : ℝ)) ≤
      (((classAGe n).card.factorial : ℝ) ^ 2) *
        (∏ S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
          ((classA n S).card.factorial : ℝ)) ^ 2 /
        (∏ S₁ ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
          ∏ S₂ ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n),
          ((β S₁ S₂).factorial : ℝ)) := by
  let P := (primesW n).powerset
  let P_lt := P.filter (fun S ↦ S.card < paramK n)
  have hden_sub :
      (∏ S₁ ∈ P_lt, ∏ S₂ ∈ P_lt, ((β S₁ S₂).factorial : ℝ)) ≤
        ∏ S₁ ∈ P, ∏ S₂ ∈ P, ((β S₁ S₂).factorial : ℝ) :=
    (prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) fun S₁ _ ↦
      Finset.prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ ↦ Nat.cast_nonneg _)
        fun _ _ _ ↦ by exact_mod_cast Nat.factorial_pos _).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
        (fun _ _ ↦ prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) fun _ _ _ ↦
        Finset.one_le_prod₀ fun _ _ ↦ by exact_mod_cast Nat.factorial_pos _)
  exact (card_filter_permProfile_le_num_trunc n β).trans
    (div_le_div_of_nonneg_left (by positivity)
      (prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ by exact_mod_cast Nat.factorial_pos _) hden_sub)

/-! ### Profile Count Upper Bound and Single-Profile Reduction -/

private lemma card_bounded_sum_le (t M : ℕ) :
    (Finset.univ.filter (fun g : Fin t → Fin (M + 1) ↦
      ∑ i : Fin t, (g i : ℕ) ≤ M)).card ≤ (t + 1) ^ M := by
  classical
  let S := Finset.univ.filter (fun g : Fin t → Fin (M + 1) ↦ ∑ i : Fin t, (g i : ℕ) ≤ M)
  let pref : (Fin t → Fin (M + 1)) → ℕ → ℕ :=
    fun g k ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < k), (g j : ℕ)
  have hpref_succ : ∀ (g : Fin t → Fin (M + 1)) (j : Fin t),
      pref g (j.1 + 1) = pref g j.1 + (g j : ℕ) := fun g j ↦ by
    have hset : Finset.univ.filter (fun i : Fin t ↦ i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin t ↦ i.1 < j.1)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin t ↦ i.1 < j.1) := by simp
    simp only [pref, hset, sum_insert hnot]; ring
  have hpref_mono : ∀ (g : Fin t → Fin (M + 1)) {a b : ℕ}, a ≤ b → pref g a ≤ pref g b :=
    fun g _ _ hab ↦ sum_le_sum_of_subset fun i hi ↦ by
      rw [mem_filter] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 hab⟩
  let encode : S → (Fin M → Option (Fin t)) := fun ⟨g, _⟩ k ↦
    if h : ∃ j : Fin t, pref g j.1 ≤ k.1 ∧ k.1 < pref g (j.1 + 1) then some h.choose else none
  have huniq : ∀ (g : Fin t → Fin (M + 1)) (j₁ j₂ : Fin t) (k : ℕ),
      pref g j₁.1 ≤ k → k < pref g (j₁.1 + 1) →
      pref g j₂.1 ≤ k → k < pref g (j₂.1 + 1) → j₁ = j₂ := fun g j₁ j₂ k _ _ _ _ ↦ by
    by_contra hne
    rcases (by have : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h); omega :
        j₁.1 + 1 ≤ j₂.1 ∨ j₂.1 + 1 ≤ j₁.1) with h | h <;> have := hpref_mono g h <;> omega
  have hcount : ∀ (g : S) (j : Fin t),
      (Finset.univ.filter (fun k : Fin M ↦ encode g k = some j)).card = (g.1 j : ℕ) :=
    fun ⟨g, hg⟩ j ↦ by
    have hleM : pref g (j.1 + 1) ≤ M := (hpref_mono g j.2).trans
      ((by simp [pref, Fin.is_lt] : pref g t = ∑ i : Fin t, (g i : ℕ)).le.trans
        (mem_filter.mp hg).2)
    have hiff : ∀ k : Fin M, encode ⟨g, hg⟩ k = some j ↔
        pref g j.1 ≤ k.1 ∧ k.1 < pref g (j.1 + 1) := fun k ↦ ⟨fun h ↦ by
      by_cases hex : ∃ i : Fin t, pref g i.1 ≤ k.1 ∧ k.1 < pref g (i.1 + 1)
      · simp only [encode, hex, ↓reduceDIte, Option.some.injEq] at h
        rw [← h]; exact hex.choose_spec
      · simp [encode, hex] at h, fun hk ↦ by
      have hex : ∃ i : Fin t, pref g i.1 ≤ k.1 ∧ k.1 < pref g (i.1 + 1) := ⟨j, hk⟩
      simp only [encode, hex, ↓reduceDIte, Option.some.injEq]
      exact huniq g hex.choose j k.1 hex.choose_spec.1 hex.choose_spec.2 hk.1 hk.2⟩
    have hbij : (Finset.univ.filter (fun k : Fin M ↦ encode ⟨g, hg⟩ k = some j)).card =
        (Finset.Ico (pref g j.1) (pref g (j.1 + 1))).card := by
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ mem_Ico.mpr ((hiff k).mp (mem_filter.mp hk).2)) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ by
          rw [mem_Ico] at ha
          exact ⟨⟨a, lt_of_lt_of_le ha.2 hleM⟩, mem_filter.mpr ⟨mem_univ _, (hiff _).mpr ha⟩, rfl⟩)
    rw [hbij, Nat.card_Ico, hpref_succ, Nat.add_sub_cancel_left]
  have hinj : Function.Injective encode := fun g₁ g₂ h ↦ Subtype.ext <| funext fun j ↦
    Fin.ext (by rw [← hcount g₁ j, ← hcount g₂ j, h])
  have hle := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe] at hle; simpa [S, Fintype.card_option] using hle

/-- Unconditional upper bound on the number of realizable permutation profiles $\beta(\sigma)$. -/
theorem card_image_permProfile_le (n : ℕ) :
    (let _dec : DecidableEq (Finset ℕ → Finset ℕ → ℕ) := Classical.decEq _;
      (Finset.univ.image (permProfile n)).card) ≤
      (n + 1) ^ (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card ^ 2) *
        (n ^ 2 + 1) ^ (2 * (classAGe n).card) := by
  classical
  let P := (primesW n).powerset
  let P_lt := P.filter (fun S ↦ S.card < paramK n)
  let NE := P.filter (fun S ↦ (classA n S).Nonempty)
  let Big := (NE ×ˢ NE).filter (fun p ↦ ¬ (p.1.card < paramK n ∧ p.2.card < paramK n))
  have hNE_le : NE.card ≤ n := calc NE.card = ∑ S ∈ NE, 1 := by simp
    _ ≤ ∑ S ∈ NE, (classA n S).card :=
        sum_le_sum fun S hS ↦ Nat.succ_le_of_lt (card_pos.mpr (mem_filter.mp hS).2)
    _ ≤ ∑ S ∈ P, (classA n S).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = n := sum_card_classA_eq n
  have hBig_le : Big.card ≤ n ^ 2 :=
    calc Big.card ≤ (NE ×ˢ NE).card := card_le_card (filter_subset _ _)
      _ = NE.card * NE.card := card_product _ _
      _ ≤ n * n := Nat.mul_le_mul hNE_le hNE_le
      _ = n ^ 2 := (sq n).symm
  let M : ℕ := 2 * (classAGe n).card
  let eBig : Big ≃ Fin Big.card := Big.equivFin
  let SmallType := (P_lt ×ˢ P_lt) → Fin (n + 1)
  let BigSet := Finset.univ.filter (fun g : Fin Big.card → Fin (M + 1) ↦
    ∑ i : Fin Big.card, (g i : ℕ) ≤ M)
  have hle_n : ∀ (σ : Equiv.Perm (Finset.Icc 1 n)) (S₁ S₂ : Finset ℕ),
      permProfile n σ S₁ S₂ ≤ n := fun σ S₁ S₂ ↦ by
    rw [permProfile_def]; exact (card_le_univ _).trans (by simp)
  have hsum_big : ∀ σ : Equiv.Perm (Finset.Icc 1 n),
      ∑ p ∈ Big, permProfile n σ p.1 p.2 ≤ M := fun σ ↦ by
    let P_ge := P.filter (fun S ↦ ¬ S.card < paramK n)
    have hsub : Big ⊆ (P_ge ×ˢ P) ∪ (P ×ˢ P_ge) := fun ⟨S₁, S₂⟩ hp ↦ by
      rw [mem_filter, mem_product] at hp
      rw [mem_union, mem_product, mem_product]
      by_cases hk1 : S₁.card < paramK n
      · exact Or.inr ⟨(mem_filter.mp hp.1.1).1,
          mem_filter.mpr ⟨(mem_filter.mp hp.1.2).1, fun hk2 ↦ hp.2 ⟨hk1, hk2⟩⟩⟩
      · exact Or.inl ⟨mem_filter.mpr ⟨(mem_filter.mp hp.1.1).1, hk1⟩,
          (mem_filter.mp hp.1.2).1⟩
    have hunion_le : ∑ p ∈ (P_ge ×ˢ P) ∪ (P ×ˢ P_ge), permProfile n σ p.1 p.2 ≤
        (∑ p ∈ P_ge ×ˢ P, permProfile n σ p.1 p.2) +
          (∑ p ∈ P ×ˢ P_ge, permProfile n σ p.1 p.2) := by
      have h := Finset.sum_union_inter (s₁ := P_ge ×ˢ P) (s₂ := P ×ˢ P_ge)
        (f := fun p : Finset ℕ × Finset ℕ ↦ permProfile n σ p.1 p.2)
      omega
    calc ∑ p ∈ Big, permProfile n σ p.1 p.2
        ≤ ∑ p ∈ (P_ge ×ˢ P) ∪ (P ×ˢ P_ge), permProfile n σ p.1 p.2 := sum_le_sum_of_subset hsub
      _ ≤ (∑ p ∈ P_ge ×ˢ P, permProfile n σ p.1 p.2) +
            (∑ p ∈ P ×ˢ P_ge, permProfile n σ p.1 p.2) := hunion_le
      _ = (∑ S₁ ∈ P_ge, ∑ S₂ ∈ P, permProfile n σ S₁ S₂) +
            (∑ S₂ ∈ P_ge, ∑ S₁ ∈ P, permProfile n σ S₁ S₂) := by
          rw [sum_product, sum_product_right]
      _ = (∑ S₁ ∈ P_ge, (classA n S₁).card) + (∑ S₂ ∈ P_ge, (classA n S₂).card) := by
          congr 1
          · exact sum_congr rfl fun S₁ hS₁ ↦
              sum_permProfile_right σ (mem_powerset.mp (mem_filter.mp hS₁).1)
          · exact sum_congr rfl fun S₂ hS₂ ↦
              sum_permProfile_left σ (mem_powerset.mp (mem_filter.mp hS₂).1)
      _ = M := by rw [sum_card_classA_ge_eq n]; omega
  let φ : {β // β ∈ Finset.univ.image (permProfile n)} → SmallType × BigSet :=
    fun ⟨β, hβ⟩ ↦
      (fun p ↦ ⟨β p.1.1 p.1.2, Nat.lt_succ_of_le (by
          rcases mem_image.mp hβ with ⟨σ, _, rfl⟩; exact hle_n σ p.1.1 p.1.2)⟩,
       ⟨fun i ↦ ⟨β (eBig.symm i).1.1 (eBig.symm i).1.2, Nat.lt_succ_of_le (by
          rcases mem_image.mp hβ with ⟨σ, _, rfl⟩
          exact (Finset.single_le_sum (f := fun p : Finset ℕ × Finset ℕ ↦ permProfile n σ p.1 p.2)
            (fun _ _ ↦ Nat.zero_le _) (eBig.symm i).2).trans (hsum_big σ))⟩,
        mem_filter.mpr ⟨mem_univ _, by
          rcases mem_image.mp hβ with ⟨σ, _, rfl⟩
          have hsum_eq : ∑ i : Fin Big.card, permProfile n σ (eBig.symm i).1.1 (eBig.symm i).1.2 =
              ∑ p ∈ Big, permProfile n σ p.1 p.2 := by
            rw [← Finset.sum_coe_sort Big]
            exact Equiv.sum_comp eBig.symm (fun p : Big ↦ permProfile n σ p.1.1 p.1.2)
          simpa [hsum_eq] using hsum_big σ⟩⟩)
  have hzero_of_not_NE : ∀ (σ : Equiv.Perm (Finset.Icc 1 n)) (S₁ S₂ : Finset ℕ),
      (S₁ ∉ NE ∨ S₂ ∉ NE) → permProfile n σ S₁ S₂ = 0 := fun σ S₁ S₂ h ↦ by
    by_cases h1 : S₁ ∈ P
    · by_cases h2 : S₂ ∈ P
      · rcases h with h1n | h2n
        · have hemp : (classA n S₁).card = 0 := card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ h1n (mem_filter.mpr ⟨h1, hne⟩))
          have hle : permProfile n σ S₁ S₂ ≤ (classA n S₁).card := by
            rw [← sum_permProfile_right σ (mem_powerset.mp h1)]
            exact Finset.single_le_sum (f := fun T₂ ↦ permProfile n σ S₁ T₂)
              (fun _ _ ↦ Nat.zero_le _) h2
          omega
        · have hemp : (classA n S₂).card = 0 := card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ h2n (mem_filter.mpr ⟨h2, hne⟩))
          have hle : permProfile n σ S₁ S₂ ≤ (classA n S₂).card := by
            rw [← sum_permProfile_left σ (mem_powerset.mp h2)]
            exact Finset.single_le_sum (f := fun T₁ ↦ permProfile n σ T₁ S₂)
              (fun _ _ ↦ Nat.zero_le _) h1
          omega
      · exact permProfile_eq_zero_of_not_subset_right σ (fun hs ↦ h2 (mem_powerset.mpr hs))
    · exact permProfile_eq_zero_of_not_subset_left σ (fun hs ↦ h1 (mem_powerset.mpr hs))
  have hinj : Function.Injective φ := fun ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ heq ↦ by
    rcases mem_image.mp hβ₁ with ⟨σ₁, _, rfl⟩; rcases mem_image.mp hβ₂ with ⟨σ₂, _, rfl⟩
    apply Subtype.ext; funext S₁ S₂
    by_cases hNE : S₁ ∈ NE ∧ S₂ ∈ NE
    · by_cases hlt : S₁.card < paramK n ∧ S₂.card < paramK n
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst heq) ⟨(S₁, S₂), mem_product.mpr
          ⟨mem_filter.mpr ⟨(mem_filter.mp hNE.1).1, hlt.1⟩,
           mem_filter.mpr ⟨(mem_filter.mp hNE.2).1, hlt.2⟩⟩⟩)
      · have hp : (S₁, S₂) ∈ Big := mem_filter.mpr ⟨mem_product.mpr hNE, hlt⟩
        have hfun := congrArg Fin.val
          (congrFun (congrArg (fun x ↦ x.2.1) heq) (eBig ⟨(S₁, S₂), hp⟩))
        change permProfile n σ₁ (eBig.symm (eBig ⟨(S₁, S₂), hp⟩)).1.1
          (eBig.symm (eBig ⟨(S₁, S₂), hp⟩)).1.2 =
          permProfile n σ₂ (eBig.symm (eBig ⟨(S₁, S₂), hp⟩)).1.1
          (eBig.symm (eBig ⟨(S₁, S₂), hp⟩)).1.2 at hfun
        simpa using hfun
    · have hor : S₁ ∉ NE ∨ S₂ ∉ NE := by tauto
      change permProfile n σ₁ S₁ S₂ = permProfile n σ₂ S₁ S₂
      rw [hzero_of_not_NE σ₁ S₁ S₂ hor, hzero_of_not_NE σ₂ S₁ S₂ hor]
  have hcard_le := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe] at hcard_le
  have hsmall : Fintype.card SmallType = (n + 1) ^ (P_lt.card ^ 2) := by
    simp [SmallType, card_product, sq]
  have hbig : BigSet.card ≤ (n ^ 2 + 1) ^ M :=
    (card_bounded_sum_le Big.card M).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hBig_le 1) M)
  have hbound : (Finset.univ.image (permProfile n)).card ≤
      (n + 1) ^ (P_lt.card ^ 2) * (n ^ 2 + 1) ^ M :=
    hcard_le.trans (by rw [hsmall]; exact Nat.mul_le_mul_left _ hbig)
  convert hbound

private lemma exists_coprimePerm (n : ℕ) :
    ∃ σ : Equiv.Perm (Finset.Icc 1 n), IsCoprimePerm σ := by
  cases n with
  | zero => exact ⟨1, fun m ↦ by have := Finset.mem_Icc.mp m.2; omega⟩
  | succ k =>
    let toF : Finset.Icc 1 (k + 1) → Finset.Icc 1 (k + 1) := fun m ↦
      if h : (m : ℕ) < k + 1 then ⟨m.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      else ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let invF : Finset.Icc 1 (k + 1) → Finset.Icc 1 (k + 1) := fun m ↦
      if h : 1 < (m : ℕ) then ⟨m.1 - 1, mem_Icc.mpr ⟨by omega, by
        have := (mem_Icc.mp m.2).2; omega⟩⟩
      else ⟨k + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    have hto_val : ∀ m, (toF m : ℕ) = if (m : ℕ) < k + 1 then m.1 + 1 else 1 := fun m ↦ by
      dsimp only [toF]; split_ifs <;> rfl
    have hinv_val : ∀ m, (invF m : ℕ) = if 1 < (m : ℕ) then m.1 - 1 else k + 1 := fun m ↦ by
      dsimp only [invF]; split_ifs <;> rfl
    refine ⟨⟨toF, invF, fun m ↦ Subtype.ext ?_, fun m ↦ Subtype.ext ?_⟩, fun m ↦ ?_⟩
    · have hm := mem_Icc.mp m.2; rw [hinv_val, hto_val]; split_ifs <;> omega
    · have hm := mem_Icc.mp m.2; rw [hto_val, hinv_val]; split_ifs <;> omega
    · change Nat.Coprime (m : ℕ) (toF m : ℕ); rw [hto_val]
      split_ifs
      · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m.1)
      · exact Nat.coprime_one_right m.1

/-- Reduction of `coprimePermCount n` to the number of profiles times the fiber size of a single
coprime permutation $\sigma$. -/
theorem coprimePermCount_le_exists_profile (n : ℕ) :
    ∃ σ : Equiv.Perm (Finset.Icc 1 n), IsCoprimePerm σ ∧
      coprimePermCount n ≤
        (let _dec : DecidableEq (Finset ℕ → Finset ℕ → ℕ) := Classical.decEq _;
          (Finset.univ.image (permProfile n)).card) *
          (let _decp : DecidablePred (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
              permProfile n τ = permProfile n σ) := Classical.decPred _;
            (Finset.univ.filter (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
              permProfile n τ = permProfile n σ)).card) := by
  classical
  let C := Finset.univ.filter (@IsCoprimePerm n)
  obtain ⟨σ₀, hσ₀⟩ := exists_coprimePerm n
  have hC_ne : C.Nonempty := ⟨σ₀, mem_filter.mpr ⟨mem_univ _, hσ₀⟩⟩
  let fiberCard : (Finset ℕ → Finset ℕ → ℕ) → ℕ :=
    fun β ↦ (Finset.univ.filter (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦ permProfile n τ = β)).card
  obtain ⟨σ, hσC, hmax⟩ := Finset.exists_max_image C (fun τ ↦ fiberCard (permProfile n τ)) hC_ne
  refine ⟨σ, (mem_filter.mp hσC).2, ?_⟩
  rw [coprimePermCount_def, Fintype.card_subtype]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := C) (t := C.image (permProfile n)) (f := permProfile n)
    (fun τ hτ ↦ mem_image_of_mem _ hτ)
  have hle : C.card ≤ (Finset.univ.image (permProfile n)).card * fiberCard (permProfile n σ) := by
    calc C.card
        = ∑ β ∈ C.image (permProfile n), (C.filter (fun τ ↦ permProfile n τ = β)).card := hpart
      _ ≤ ∑ β ∈ C.image (permProfile n), fiberCard (permProfile n σ) := by
          refine sum_le_sum fun β hβ ↦ ?_
          rcases mem_image.mp hβ with ⟨τ, hτC, rfl⟩
          exact (card_le_card (filter_subset_filter _ (subset_univ C))).trans (hmax τ hτC)
      _ = (C.image (permProfile n)).card * fiberCard (permProfile n σ) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (Finset.univ.image (permProfile n)).card * fiberCard (permProfile n σ) :=
          Nat.mul_le_mul_right _ (card_le_card (image_subset_image (subset_univ C)))
  convert hle

/-! ### Shannon Entropy Subadditivity and Prime-Marginal Bounds -/

end

@[expose] public section

/-- The ideal single-prime coprime marginal entropy
$H_{\mathrm{ideal}}(p) = -(2/p) \log(1/p) - (1 - 2/p) \log(1 - 2/p)$ (which equals $\log 2$ at
$p = 2$ since $\mathrm{negMulLog}(0) = 0$). -/
noncomputable def idealPrimeEntropy (p : ℕ) : ℝ :=
  2 * Real.negMulLog (1 / (p : ℝ)) + Real.negMulLog (1 - 2 / (p : ℝ))

lemma idealPrimeEntropy_def (p : ℕ) :
    idealPrimeEntropy p =
      2 * Real.negMulLog (1 / (p : ℝ)) + Real.negMulLog (1 - 2 / (p : ℝ)) := rfl

end

public section

/-- At $p = 2$, $\exp(H_{\mathrm{ideal}}(2)) = (1/2)^{-1} = 2$. -/
theorem exp_idealPrimeEntropy_two :
    Real.exp (idealPrimeEntropy 2) = (1 / (2 : ℝ)) ^ (-(1 : ℝ)) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [idealPrimeEntropy_def, Real.rpow_def_of_pos h12]
  congr 1
  rw [show (1 : ℝ) - 2 / (2 : ℕ) = 0 by norm_num, Real.negMulLog_zero, add_zero,
    Real.negMulLog_def, Nat.cast_ofNat]
  ring

/-- For every integer $p > 2$,
$\exp(H_{\mathrm{ideal}}(p)) = (1 - 2/p)^{-(1 - 2/p)} (1/p)^{-2/p}$. -/
theorem exp_idealPrimeEntropy_of_two_lt {p : ℕ} (hp2 : 2 < p) :
    Real.exp (idealPrimeEntropy p) =
      (1 - 2 / (p : ℝ)) ^ (-(1 - 2 / (p : ℝ))) * (1 / (p : ℝ)) ^ (-(2 / (p : ℝ))) := by
  have hp_real : (2 : ℝ) < p := by exact_mod_cast hp2
  have h1p : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have hsub : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
    have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_real
    linarith
  rw [Real.rpow_def_of_pos hsub, Real.rpow_def_of_pos h1p, ← Real.exp_add, idealPrimeEntropy_def]
  congr 1; simp only [Real.negMulLog_def]; ring

/-- Exact combination of expected-weight products and ideal prime entropies recovering
$\prod_{p \in \mathcal{P}_W(n)} \mathrm{coprimeConstFactor}(p)$. -/
theorem prod_expectedWeightA_sq_mul_exp_idealPrimeEntropy (n : ℕ) :
    (∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^ 2 *
        (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) =
      ∏ p ∈ primesW n, coprimeConstFactor p := by
  rw [prod_expectedWeightA_rpow_self, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := (mem_primesW.mp hp).1
  by_cases h2 : p = 2
  · subst h2; rw [exp_idealPrimeEntropy_two, Nat.cast_ofNat]
    exact coprimeConstFactor_two_eq_entropy_ratio
  · have hp2 : 2 < p := lt_of_le_of_ne hprime.two_le (Ne.symm h2)
    rw [exp_idealPrimeEntropy_of_two_lt hp2]
    exact coprimeConstFactor_eq_entropy_ratio hprime hp2

private lemma sum_prod_bool_powerset (P : Finset ℕ) (μ : ℕ → Bool → Bool → ℝ)
    (hμ : ∀ p ∈ P, ∑ a : Bool, ∑ b : Bool, μ p a b = 1) :
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
        ∏ p ∈ P, μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)) = 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hμ' : ∀ p ∈ P, ∑ a : Bool, ∑ b : Bool, μ p a b = 1 :=
      fun p hp ↦ hμ p (mem_insert_of_mem hp)
    have hrest : ∀ (T₁ T₂ : Finset ℕ), ∏ p ∈ P, μ p (decide (p ∈ insert q T₁)) (decide (p ∈ T₂)) =
        ∏ p ∈ P, μ p (decide (p ∈ T₁)) (decide (p ∈ T₂)) := fun T₁ T₂ ↦
      prod_congr rfl fun p hp ↦ by
        have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
        simp [hpq]
    have hrest2 : ∀ (T₁ T₂ : Finset ℕ),
        ∏ p ∈ P, μ p (decide (p ∈ T₁)) (decide (p ∈ insert q T₂)) =
          ∏ p ∈ P, μ p (decide (p ∈ T₁)) (decide (p ∈ T₂)) := fun T₁ T₂ ↦
      prod_congr rfl fun p hp ↦ by
        have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
        simp [hpq]
    have hrest12 : ∀ (T₁ T₂ : Finset ℕ),
        ∏ p ∈ P, μ p (decide (p ∈ insert q T₁)) (decide (p ∈ insert q T₂)) =
          ∏ p ∈ P, μ p (decide (p ∈ T₁)) (decide (p ∈ T₂)) := fun T₁ T₂ ↦
      prod_congr rfl fun p hp ↦ by
        have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
        simp [hpq]
    rw [sum_powerset_insert hq]
    have hstep : ∀ (a : Bool) (g : Finset ℕ → Finset ℕ),
        (∀ T ∈ P.powerset, (decide (q ∈ g T) = a) ∧
          (∀ T₂ ∈ P.powerset, ∏ p ∈ P, μ p (decide (p ∈ g T)) (decide (p ∈ T₂)) =
            ∏ p ∈ P, μ p (decide (p ∈ T)) (decide (p ∈ T₂))) ∧
          (∀ T₂ ∈ P.powerset, ∏ p ∈ P, μ p (decide (p ∈ g T)) (decide (p ∈ insert q T₂)) =
            ∏ p ∈ P, μ p (decide (p ∈ T)) (decide (p ∈ T₂)))) →
        ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (insert q P).powerset,
          ∏ p ∈ insert q P, μ p (decide (p ∈ g S₁)) (decide (p ∈ S₂)) =
        (μ q a false + μ q a true) * ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
          ∏ p ∈ P, μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)) := by
      intro a g hg
      rw [mul_sum]; refine sum_congr rfl fun S₁ hS₁ ↦ ?_
      obtain ⟨ha1, h2a, h2b⟩ := hg S₁ hS₁
      rw [sum_powerset_insert hq, ← sum_add_distrib]
      have hadd : ∑ S₂ ∈ P.powerset,
          (∏ p ∈ insert q P, μ p (decide (p ∈ g S₁)) (decide (p ∈ S₂)) +
            ∏ p ∈ insert q P, μ p (decide (p ∈ g S₁)) (decide (p ∈ insert q S₂))) =
          ∑ S₂ ∈ P.powerset, (μ q a false + μ q a true) *
            ∏ p ∈ P, μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)) :=
        sum_congr rfl fun S₂ hS₂ ↦ by
          rw [prod_insert hq, prod_insert hq, ha1,
            decide_eq_false (fun h ↦ hq (mem_powerset.mp hS₂ h)),
            decide_eq_true (mem_insert_self q S₂), h2a S₂ hS₂, h2b S₂ hS₂]
          ring
      rw [hadd, ← mul_sum, mul_sum]
    have hff := hstep false (fun T ↦ T) fun T hT ↦
      ⟨decide_eq_false (fun h ↦ hq (mem_powerset.mp hT h)), fun _ _ ↦ rfl, fun T₂ _ ↦ hrest2 T T₂⟩
    have htt := hstep true (insert q) fun T _ ↦ ⟨decide_eq_true (mem_insert_self q T),
      fun T₂ _ ↦ hrest T T₂, fun T₂ _ ↦ hrest12 T T₂⟩
    rw [show ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (insert q P).powerset,
        ∏ p ∈ insert q P, μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)) =
        ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (insert q P).powerset,
          ∏ p ∈ insert q P, μ p (decide (p ∈ (fun T : Finset ℕ ↦ T) S₁)) (decide (p ∈ S₂)) from rfl,
      hff, htt, ih hμ', mul_one, mul_one]
    have hq1 := hμ q (mem_insert_self q P)
    simp only [Fintype.sum_bool] at hq1; linarith

private lemma sum_swap_bool_powerset {P : Finset ℕ} (f : Finset ℕ → Finset ℕ → Bool → Bool → ℝ) :
    ∑ a : Bool, ∑ b : Bool, ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, f S₁ S₂ a b =
      ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ a : Bool, ∑ b : Bool, f S₁ S₂ a b := by
  calc ∑ a : Bool, ∑ b : Bool, ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, f S₁ S₂ a b
      = ∑ a : Bool, ∑ S₁ ∈ P.powerset, ∑ b : Bool, ∑ S₂ ∈ P.powerset, f S₁ S₂ a b :=
        sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ a : Bool, ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ b : Bool, f S₁ S₂ a b :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ S₁ ∈ P.powerset, ∑ a : Bool, ∑ S₂ ∈ P.powerset, ∑ b : Bool, f S₁ S₂ a b := sum_comm
    _ = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ a : Bool, ∑ b : Bool, f S₁ S₂ a b :=
        sum_congr rfl fun _ _ ↦ sum_comm

private lemma entropy_subadditivity_powerset (P : Finset ℕ) (ρ : Finset ℕ → Finset ℕ → ℝ)
    (hρ_nn : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset, 0 ≤ ρ S₁ S₂)
    (hρ_sum : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ = 1) :
    let μ : ℕ → Bool → Bool → ℝ := fun p a b ↦
      ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
        if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, Real.negMulLog (ρ S₁ S₂) ≤
      ∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, Real.negMulLog (μ p a b) := by
  intro μ
  let q : Finset ℕ → Finset ℕ → ℝ :=
    fun S₁ S₂ ↦ ∏ p ∈ P, μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))
  have hμ_nn : ∀ p a b, 0 ≤ μ p a b := fun p a b ↦
    sum_nonneg fun S₁ hS₁ ↦ sum_nonneg fun S₂ hS₂ ↦ by
      split_ifs <;> [exact hρ_nn S₁ hS₁ S₂ hS₂; exact le_rfl]
  have hμ_sum : ∀ p, ∑ a : Bool, ∑ b : Bool, μ p a b = 1 := fun p ↦ by
    have hinner : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
        ∑ a : Bool, ∑ b : Bool,
          (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) = ρ S₁ S₂ :=
      fun S₁ _ S₂ _ ↦ by cases h1 : decide (p ∈ S₁) <;> cases h2 : decide (p ∈ S₂) <;> simp
    calc ∑ a : Bool, ∑ b : Bool, μ p a b
        = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ a : Bool, ∑ b : Bool,
            (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) :=
          sum_swap_bool_powerset _
      _ = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ :=
          sum_congr rfl fun S₁ hS₁ ↦ sum_congr rfl fun S₂ hS₂ ↦ hinner S₁ hS₁ S₂ hS₂
      _ = 1 := hρ_sum
  have hq_sum : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, q S₁ S₂ = 1 :=
    sum_prod_bool_powerset P μ (fun p _ ↦ hμ_sum p)
  have hμ_ge : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset, ∀ p ∈ P,
      ρ S₁ S₂ ≤ μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)) := fun S₁ hS₁ S₂ hS₂ p _ ↦ by
    let f : Finset ℕ → Finset ℕ → ℝ :=
      fun T₁ T₂ ↦ if decide (p ∈ T₁) = decide (p ∈ S₁) ∧ decide (p ∈ T₂) = decide (p ∈ S₂) then
        ρ T₁ T₂ else 0
    have h1 : f S₁ S₂ ≤ ∑ T₂ ∈ P.powerset, f S₁ T₂ :=
      single_le_sum (fun T₂ hT₂ ↦ by
        dsimp [f]; split_ifs <;> [exact hρ_nn S₁ hS₁ T₂ hT₂; exact le_rfl]) hS₂
    have h2 : (∑ T₂ ∈ P.powerset, f S₁ T₂) ≤ ∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset, f T₁ T₂ :=
      single_le_sum (fun T₁ hT₁ ↦ sum_nonneg fun T₂ hT₂ ↦ by
        dsimp [f]; split_ifs <;> [exact hρ_nn T₁ hT₁ T₂ hT₂; exact le_rfl]) hS₁
    simpa [f, μ] using h1.trans h2
  have hgibbs_pt : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
      Real.negMulLog (ρ S₁ S₂) + ρ S₁ S₂ * Real.log (q S₁ S₂) ≤ q S₁ S₂ - ρ S₁ S₂ := by
    intro S₁ hS₁ S₂ hS₂
    rcases eq_or_lt_of_le (hρ_nn S₁ hS₁ S₂ hS₂) with h0 | hpos
    · rw [← h0, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact prod_nonneg fun p _ ↦ hμ_nn p _ _
    · have hqpos : 0 < q S₁ S₂ :=
        prod_pos fun p hp ↦ lt_of_lt_of_le hpos (hμ_ge S₁ hS₁ S₂ hS₂ p hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div hqpos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hmul
      rw [Real.negMulLog_def]; linarith
  have hgibbs : (∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, Real.negMulLog (ρ S₁ S₂)) +
      (∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ * Real.log (q S₁ S₂)) ≤ 0 := by
    have hle : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
        (Real.negMulLog (ρ S₁ S₂) + ρ S₁ S₂ * Real.log (q S₁ S₂)) ≤
        ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, (q S₁ S₂ - ρ S₁ S₂) :=
      sum_le_sum fun S₁ hS₁ ↦ sum_le_sum fun S₂ hS₂ ↦ hgibbs_pt S₁ hS₁ S₂ hS₂
    simp only [sum_add_distrib, sum_sub_distrib, hq_sum, hρ_sum, sub_self] at hle; exact hle
  have hcross : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ * Real.log (q S₁ S₂) =
      -(∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, Real.negMulLog (μ p a b)) := by
    have hlog_expand : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset, ρ S₁ S₂ * Real.log (q S₁ S₂) =
        ∑ p ∈ P, ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))) :=
      fun S₁ hS₁ S₂ hS₂ ↦ by
      rcases eq_or_lt_of_le (hρ_nn S₁ hS₁ S₂ hS₂) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_prod fun p hp ↦ (lt_of_lt_of_le hpos (hμ_ge S₁ hS₁ S₂ hS₂ p hp)).ne', mul_sum]
    have hpart : ∀ (p : ℕ) (S₁ S₂ : Finset ℕ),
        ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))) =
          ∑ a : Bool, ∑ b : Bool,
            (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) *
              Real.log (μ p a b) := fun p S₁ S₂ ↦ by
      cases h1 : decide (p ∈ S₁) <;> cases h2 : decide (p ∈ S₂) <;> simp
    calc ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ * Real.log (q S₁ S₂)
        = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ p ∈ P,
            ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))) :=
          sum_congr rfl fun S₁ hS₁ ↦ sum_congr rfl fun S₂ hS₂ ↦ hlog_expand S₁ hS₁ S₂ hS₂
      _ = ∑ S₁ ∈ P.powerset, ∑ p ∈ P, ∑ S₂ ∈ P.powerset,
            ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ p ∈ P, ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
            ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂))) := sum_comm
      _ = ∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, μ p a b * Real.log (μ p a b) :=
          sum_congr rfl fun p _ ↦ by
            calc ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
                  ρ S₁ S₂ * Real.log (μ p (decide (p ∈ S₁)) (decide (p ∈ S₂)))
                = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ a : Bool, ∑ b : Bool,
                    (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) *
                      Real.log (μ p a b) :=
                  sum_congr rfl fun S₁ _ ↦ sum_congr rfl fun S₂ _ ↦ hpart p S₁ S₂
              _ = ∑ a : Bool, ∑ b : Bool, ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
                    (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) *
                      Real.log (μ p a b) := (sum_swap_bool_powerset _).symm
              _ = ∑ a : Bool, ∑ b : Bool, μ p a b * Real.log (μ p a b) :=
                  sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by simp only [μ, sum_mul]
      _ = -(∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, Real.negMulLog (μ p a b)) := by
          simp only [Real.negMulLog_def, neg_mul, sum_neg_distrib, neg_neg]
  linarith [hgibbs, hcross]

private lemma negMulLog_sub_le_negMulLog_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.negMulLog y - Real.negMulLog x ≤ Real.negMulLog (y - x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · simp
    · have hy_pos : 0 < y := hx_pos.trans hxy_lt
      have hd_pos : 0 < y - x := sub_pos.mpr hxy_lt
      have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
      have h2 : Real.log (y - x) ≤ Real.log y := Real.log_le_log hd_pos (by linarith)
      simp only [Real.negMulLog_def]; nlinarith

private lemma negMulLog_sub_le_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.negMulLog x - Real.negMulLog y ≤ y - x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.negMulLog_zero, zero_sub, sub_zero]
    have hnn := Real.negMulLog_nonneg hxy hy; linarith
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    have hlog_y : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy
    have hlog_div : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    rw [Real.log_div hy_pos.ne' hx_pos.ne'] at hlog_div
    have hmul := mul_le_mul_of_nonneg_left hlog_div hx_pos.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hx_pos.ne'] at hmul
    simp only [Real.negMulLog_def]; nlinarith

private lemma negMulLog_le_two_div_mul_log_add {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 2 / (n : ℝ)) :
    Real.negMulLog d ≤ (2 * Real.log (n : ℝ) + 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · rw [Real.negMulLog_zero]; positivity
  · have hmul : d * Real.log (2 / ((n : ℝ) * d)) ≤ 2 / (n : ℝ) - d := by
      have hlog : Real.log (2 / ((n : ℝ) * d)) ≤ 2 / ((n : ℝ) * d) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h := mul_le_mul_of_nonneg_left hlog hd_pos.le
      rw [mul_sub, mul_one] at h
      have heq : d * (2 / ((n : ℝ) * d)) = 2 / (n : ℝ) := by field_simp [hd_pos.ne', hn_pos.ne']
      rwa [heq] at h
    have hsplit : Real.negMulLog d =
        d * Real.log (2 / ((n : ℝ) * d)) + d * Real.log ((n : ℝ) / 2) := by
      rw [Real.negMulLog_def, Real.log_div (by positivity) (by positivity),
        Real.log_mul hn_pos.ne' hd_pos.ne', Real.log_div hn_pos.ne' (by norm_num)]; ring
    have hterm2 : d * Real.log ((n : ℝ) / 2) ≤ (2 / (n : ℝ)) * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hd_pos.le).trans
        (mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by exact_mod_cast hn)))
    rw [hsplit]
    linarith [show 2 / (n : ℝ) - d + (2 / (n : ℝ)) * Real.log (n : ℝ) ≤
      (2 * Real.log (n : ℝ) + 2) / (n : ℝ) by
      rw [show (2 * Real.log (n : ℝ) + 2) / (n : ℝ) =
        2 / (n : ℝ) + (2 / (n : ℝ)) * Real.log (n : ℝ) by ring]; linarith]

private lemma card_filter_dvd_Icc (n p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 n).filter (p ∣ ·)).card = n / p := by
  have hbij : ((Finset.Icc 1 n).filter (p ∣ ·)).card = (Finset.Icc 1 (n / p)).card := by
    refine Finset.card_bij (fun m _ ↦ m / p) (fun m hm ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun k hk ↦ ?_)
    · rw [mem_filter, mem_Icc] at hm; rcases hm.2 with ⟨k, rfl⟩
      rw [mem_Icc, Nat.mul_div_cancel_left k hp]
      exact ⟨by nlinarith, (Nat.le_div_iff_mul_le hp).mpr (by linarith)⟩
    · rw [mem_filter] at ha hb; rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, heq]
    · rw [mem_Icc] at hk
      refine ⟨p * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right p k⟩,
        Nat.mul_div_cancel_left k hp⟩
      calc p * k ≤ p * (n / p) := Nat.mul_le_mul_left p hk.2
        _ ≤ n := Nat.mul_div_le n p
  rw [hbij, Nat.card_Icc]; cases h : n / p <;> omega

private lemma sum_card_classA_mem (n : ℕ) {p : ℕ} (hp : p ∈ primesW n) :
    ∑ S ∈ (primesW n).powerset with p ∈ S, (classA n S).card = n / p := by
  have hdisj : (((primesW n).powerset.filter (fun S ↦ p ∈ S) : Finset (Finset ℕ)) :
      Set (Finset ℕ)).PairwiseDisjoint (classA n) := fun _ hS₁ _ hS₂ hne ↦
    disjoint_classA (mem_powerset.mp (mem_filter.mp hS₁).1)
      (mem_powerset.mp (mem_filter.mp hS₂).1) hne
  rw [← Finset.card_biUnion hdisj, ← card_filter_dvd_Icc n p (mem_primesW.mp hp).1.pos]
  congr 1; ext m; simp only [mem_biUnion, mem_filter, mem_powerset]
  exact ⟨fun ⟨S, ⟨_, hpS⟩, hmS⟩ ↦ ⟨(mem_classA_iff.mp hmS).1, (mem_classA_iff.mp hmS).2.1 p hpS⟩,
    fun ⟨hmI, hpm⟩ ↦ ⟨smallPrimeDivisors n m,
      ⟨smallPrimeDivisors_subset_primesW n m, mem_smallPrimeDivisors.mpr ⟨hp, hpm⟩⟩,
      (mem_classA_iff_smallPrimeDivisors (smallPrimeDivisors_subset_primesW n m)).mpr ⟨hmI, rfl⟩⟩⟩

/-- Shannon entropy subadditivity and prime-marginal comparison for any coprime profile $\beta$:
$\exp\big(n \sum_{S_1, S_2} \mathrm{negMulLog}(\beta_{S_1, S_2} / n)\big) \le
\exp(|\mathcal{P}_W(n)| (2 \log n + 4)) \big(\prod_{p \in \mathcal{P}_W(n)}
\exp(H_{\mathrm{ideal}}(p))\big)^n$. -/
theorem entropy_subadditivity_profile {n : ℕ} (hn : 0 < n) {β : Finset ℕ → Finset ℕ → ℕ}
    (hrow : ∀ S₁ ∈ (primesW n).powerset,
      ∑ S₂ ∈ (primesW n).powerset, β S₁ S₂ = (classA n S₁).card)
    (hcol : ∀ S₂ ∈ (primesW n).powerset,
      ∑ S₁ ∈ (primesW n).powerset, β S₁ S₂ = (classA n S₂).card)
    (hdisj : ∀ S₁ ∈ (primesW n).powerset, ∀ S₂ ∈ (primesW n).powerset,
      ¬ Disjoint S₁ S₂ → β S₁ S₂ = 0) :
    Real.exp ((n : ℝ) * ∑ S₁ ∈ (primesW n).powerset, ∑ S₂ ∈ (primesW n).powerset,
        Real.negMulLog ((β S₁ S₂ : ℝ) / (n : ℝ))) ≤
      Real.exp (((primesW n).card : ℝ) * (2 * Real.log (n : ℝ) + 4)) *
        (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let P := primesW n
  let ρ : Finset ℕ → Finset ℕ → ℝ := fun S₁ S₂ ↦ (β S₁ S₂ : ℝ) / (n : ℝ)
  have hρ_nn : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset, 0 ≤ ρ S₁ S₂ := fun _ _ _ _ ↦ by positivity
  have hρ_sum : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ = 1 := by
    have hnat : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, β S₁ S₂ = n := by
      rw [sum_congr rfl fun S₁ hS₁ ↦ hrow S₁ hS₁, sum_card_classA_eq]
    have hcast : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, (β S₁ S₂ : ℝ) = (n : ℝ) := by
      exact_mod_cast hnat
    simp only [ρ, ← sum_div, hcast, div_self hn_pos.ne']
  let μ : ℕ → Bool → Bool → ℝ := fun p a b ↦
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
      if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0
  have hsub := entropy_subadditivity_powerset P ρ hρ_nn hρ_sum
  have hprime_bound : ∀ p ∈ P,
      ∑ a : Bool, ∑ b : Bool, Real.negMulLog (μ p a b) ≤
        idealPrimeEntropy p + (2 * Real.log (n : ℝ) + 4) / (n : ℝ) := fun p hp ↦ by
    have hprime : p.Prime := (mem_primesW.mp hp).1
    have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hμ_tt : μ p true true = 0 := by
      refine sum_eq_zero fun S₁ hS₁ ↦ sum_eq_zero fun S₂ hS₂ ↦ ?_
      split_ifs with h
      · simp [ρ, hdisj S₁ hS₁ S₂ hS₂
          (Finset.not_disjoint_iff.mpr ⟨p, decide_eq_true_eq.mp h.1, decide_eq_true_eq.mp h.2⟩)]
      · rfl
    have hμ_tf : μ p true false = ((n / p : ℕ) : ℝ) / (n : ℝ) := by
      have hadd : μ p true false + μ p true true =
          ∑ S₁ ∈ P.powerset with p ∈ S₁, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ := by
        simp only [μ, ← sum_add_distrib]; rw [sum_filter]
        refine sum_congr rfl fun S₁ _ ↦ ?_
        by_cases hp1 : p ∈ S₁
        · simp only [hp1, decide_true, true_and, ↓reduceIte]
          exact sum_congr rfl fun S₂ _ ↦ by cases decide (p ∈ S₂) <;> simp
        · simp [hp1]
      rw [hμ_tt, add_zero] at hadd; rw [hadd, ← sum_card_classA_mem n hp]
      simp only [ρ, ← sum_div]; congr 1; push_cast
      exact sum_congr rfl fun S₁ hS₁ ↦ by exact_mod_cast hrow S₁ (mem_filter.mp hS₁).1
    have hμ_ft : μ p false true = ((n / p : ℕ) : ℝ) / (n : ℝ) := by
      have hadd : μ p false true + μ p true true =
          ∑ S₂ ∈ P.powerset with p ∈ S₂, ∑ S₁ ∈ P.powerset, ρ S₁ S₂ := by
        simp only [μ, ← sum_add_distrib]; rw [sum_comm, sum_filter]
        refine sum_congr rfl fun S₂ _ ↦ ?_
        by_cases hp2 : p ∈ S₂
        · simp only [hp2, decide_true, and_true, ↓reduceIte]
          exact sum_congr rfl fun S₁ _ ↦ by cases decide (p ∈ S₁) <;> simp
        · simp [hp2]
      rw [hμ_tt, add_zero] at hadd; rw [hadd, ← sum_card_classA_mem n hp]
      simp only [ρ, ← sum_div]; congr 1; push_cast
      exact sum_congr rfl fun S₂ hS₂ ↦ by exact_mod_cast hcol S₂ (mem_filter.mp hS₂).1
    have hμ_sum1 : μ p true true + μ p true false + (μ p false true + μ p false false) = 1 := by
      have hinner : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
          ∑ a : Bool, ∑ b : Bool,
            (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) = ρ S₁ S₂ :=
        fun S₁ _ S₂ _ ↦ by cases h1 : decide (p ∈ S₁) <;> cases h2 : decide (p ∈ S₂) <;> simp
      have hall : ∑ a : Bool, ∑ b : Bool, μ p a b = 1 := by
        calc ∑ a : Bool, ∑ b : Bool, μ p a b
            = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ∑ a : Bool, ∑ b : Bool,
                (if decide (p ∈ S₁) = a ∧ decide (p ∈ S₂) = b then ρ S₁ S₂ else 0) :=
              sum_swap_bool_powerset _
          _ = ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, ρ S₁ S₂ :=
              sum_congr rfl fun S₁ hS₁ ↦ sum_congr rfl fun S₂ hS₂ ↦ hinner S₁ hS₁ S₂ hS₂
          _ = 1 := hρ_sum
      simpa [Fintype.sum_bool] using hall
    set qp : ℝ := ((n / p : ℕ) : ℝ) / (n : ℝ)
    have hμ_ff : μ p false false = 1 - 2 * qp := by linarith
    have hqp_le : qp ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ hn_pos (by linarith : (0 : ℝ) < p), one_mul]
      exact_mod_cast Nat.div_mul_le_self n p
    have hdiff_le : 1 / (p : ℝ) - qp ≤ 1 / (n : ℝ) := by
      have hlt : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
        have := Nat.div_add_mod n p; have := Nat.mod_lt n hprime.pos
        exact_mod_cast (by nlinarith : n < (n / p + 1) * p)
      have h1 : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : (0 : ℝ) < p)]; linarith
      have heq : ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) / (n : ℝ) = 1 / (p : ℝ) - qp := by
        simp only [qp]; field_simp [hn_pos.ne', (by linarith : (p : ℝ) ≠ 0)]
      exact heq ▸ div_le_div_of_nonneg_right h1 hn_pos.le
    have h1p_le : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    have h12p_nn : 0 ≤ 1 - 2 / (p : ℝ) := by
      have : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr hp_real; linarith
    have hterm1 : Real.negMulLog qp - Real.negMulLog (1 / (p : ℝ)) ≤ 1 / (n : ℝ) :=
      (negMulLog_sub_le_sub (by positivity) hqp_le h1p_le).trans hdiff_le
    have hterm2 : Real.negMulLog (1 - 2 * qp) - Real.negMulLog (1 - 2 / (p : ℝ)) ≤
        (2 * Real.log (n : ℝ) + 2) / (n : ℝ) := by
      have hsub_eq : (1 - 2 * qp) - (1 - 2 / (p : ℝ)) = 2 * (1 / (p : ℝ) - qp) := by ring
      have h2_le : 2 * (1 / (p : ℝ) - qp) ≤ 2 / (n : ℝ) := by
        calc 2 * (1 / (p : ℝ) - qp) ≤ 2 * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_le (by norm_num)
          _ = 2 / (n : ℝ) := by ring
      refine (negMulLog_sub_le_negMulLog_sub h12p_nn (by linarith)).trans ?_
      rw [hsub_eq]
      exact negMulLog_le_two_div_mul_log_add hn (mul_nonneg (by norm_num) (by linarith)) h2_le
    simp only [Fintype.sum_bool, hμ_tt, hμ_tf, hμ_ft, hμ_ff, Real.negMulLog_zero, zero_add,
      idealPrimeEntropy_def]
    have hlin : (2 * Real.log (n : ℝ) + 4) / (n : ℝ) =
        2 * (1 / (n : ℝ)) + (2 * Real.log (n : ℝ) + 2) / (n : ℝ) := by ring
    linarith
  have hsum_bound : ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset, Real.negMulLog (ρ S₁ S₂) ≤
      (∑ p ∈ P, idealPrimeEntropy p) +
        ((P.card : ℝ) * ((2 * Real.log (n : ℝ) + 4) / (n : ℝ))) :=
    (hsub.trans (sum_le_sum hprime_bound)).trans_eq
      (by rw [sum_add_distrib, sum_const, nsmul_eq_mul])
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hsum_bound hn_pos.le
  rw [mul_add, show (n : ℝ) * ((P.card : ℝ) * ((2 * Real.log (n : ℝ) + 4) / (n : ℝ))) =
    (P.card : ℝ) * (2 * Real.log (n : ℝ) + 4) by field_simp [hn_pos.ne']] at hmul
  linarith

/-- Stirling lower-bound conversion of $\prod_{S_1, S_2} (\beta_{S_1, S_2}!)^{-1}$ into
$(e/n)^n \exp\big(n \sum_{S_1, S_2} \mathrm{negMulLog}(\beta_{S_1, S_2} / n)\big)$. -/
theorem prod_inv_factorial_le_exp_entropy {n : ℕ} (hn : 0 < n) {β : Finset ℕ → Finset ℕ → ℕ}
    (hsum : ∑ S₁ ∈ (primesW n).powerset, ∑ S₂ ∈ (primesW n).powerset, β S₁ S₂ = n) :
    (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset, ((β S₁ S₂).factorial : ℝ))⁻¹ ≤
      (Real.exp 1 / (n : ℝ)) ^ n *
        Real.exp ((n : ℝ) * ∑ S₁ ∈ (primesW n).powerset, ∑ S₂ ∈ (primesW n).powerset,
          Real.negMulLog ((β S₁ S₂ : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ m : ℕ, ((m.factorial : ℝ))⁻¹ ≤
      (Real.exp 1 / (n : ℝ)) ^ m * Real.exp ((n : ℝ) * Real.negMulLog ((m : ℝ) / (n : ℝ))) := by
    intro m; cases m with
    | zero => simp
    | succ k =>
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      refine (inv_anti₀ (by positivity) (pow_div_exp_le_factorial (k + 1))).trans (le_of_eq ?_)
      rw [← Real.exp_log (by positivity : 0 < ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))⁻¹),
        ← Real.exp_log (by positivity : 0 < (Real.exp 1 / (n : ℝ)) ^ (k + 1) *
          Real.exp ((n : ℝ) * Real.negMulLog (((k + 1 : ℕ) : ℝ) / (n : ℝ))))]
      congr 1; simp only [Real.negMulLog_def]
      rw [Real.log_inv, Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
        Real.log_div (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp, Real.log_exp,
        Real.log_div hm_pos.ne' hn_pos.ne']
      field_simp [hn_pos.ne']; ring
  have hprod : (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset,
        ((β S₁ S₂).factorial : ℝ))⁻¹ ≤
      ∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset,
        ((Real.exp 1 / (n : ℝ)) ^ (β S₁ S₂) *
          Real.exp ((n : ℝ) * Real.negMulLog ((β S₁ S₂ : ℝ) / (n : ℝ)))) := by
    rw [← prod_inv_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun S₁ _ ↦ ?_
    rw [← prod_inv_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun S₂ _ ↦ hpt (β S₁ S₂)
  refine hprod.trans (le_of_eq ?_)
  have hexp_prod : ∀ S₁ ∈ (primesW n).powerset,
      ∏ S₂ ∈ (primesW n).powerset,
        ((Real.exp 1 / (n : ℝ)) ^ (β S₁ S₂) *
          Real.exp ((n : ℝ) * Real.negMulLog ((β S₁ S₂ : ℝ) / (n : ℝ)))) =
        (Real.exp 1 / (n : ℝ)) ^ (∑ S₂ ∈ (primesW n).powerset, β S₁ S₂) *
          Real.exp (∑ S₂ ∈ (primesW n).powerset,
            (n : ℝ) * Real.negMulLog ((β S₁ S₂ : ℝ) / (n : ℝ))) := fun S₁ _ ↦ by
    rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
  rw [prod_congr rfl hexp_prod, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, hsum]
  congr 2; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

/-- Combined denominator bound for any coprime permutation $\sigma$ on $[n]$ ($n > 0$):
$\big(\prod_{S_1, S_2 \subseteq \mathcal{P}_W} \beta_{S_1, S_2}(\sigma)!\big)^{-1} \le
(e/n)^n \exp(|\mathcal{P}_W(n)| (2 \log n + 4))
\big(\prod_{p \in \mathcal{P}_W(n)} \exp(H_{\mathrm{ideal}}(p))\big)^n$. -/
theorem prod_inv_factorial_permProfile_le {n : ℕ} (hn : 0 < n)
    {σ : Equiv.Perm (Finset.Icc 1 n)} (hσ : IsCoprimePerm σ) :
    (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset,
        ((permProfile n σ S₁ S₂).factorial : ℝ))⁻¹ ≤
      (Real.exp 1 / (n : ℝ)) ^ n *
        Real.exp (((primesW n).card : ℝ) * (2 * Real.log (n : ℝ) + 4)) *
        (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n := by
  have h1 := prod_inv_factorial_le_exp_entropy hn (sum_sum_permProfile n σ)
  have h2 := entropy_subadditivity_profile hn
    (fun _ hS₁ ↦ sum_permProfile_right σ (mem_powerset.mp hS₁))
    (fun _ hS₂ ↦ sum_permProfile_left σ (mem_powerset.mp hS₂))
    (fun _ _ _ _ hnd ↦ permProfile_eq_zero_of_not_disjoint hσ hnd)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

end

end Papers.arxiv_2203_06268
