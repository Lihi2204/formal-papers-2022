module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs

import PaperLib.NumberTheory.Sieve.BrunPureSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_06268.Chernoff
import Papers.arxiv_2203_06268.PrimeConstant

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
# Balanced Small-Prime Bucket Assignments for Coprime Permutations

This module constructs the balanced small-prime label assignment maps
$\varphi_1 \colon [n] \to \mathcal{M}_B$ and $\varphi_2 \colon [n]_{\mathrm{o}} \to \mathcal{M}_C$
used in the lower bound for coprime permutations (Sah and Sawhney,
*Enumerating coprime permutations*, arXiv:2203.06268).

## Main declarations

- **Joint and conditional odd-prime bucket weights**: `Papers.arxiv_2203_06268.jointOddWeight`,
  `Papers.arxiv_2203_06268.condOddWeight`,
  `Papers.arxiv_2203_06268.expectedWeightOdd_mul_condOddWeight`,
  `Papers.arxiv_2203_06268.sum_condOddWeight`, `Papers.arxiv_2203_06268.sum_jointOddWeight`.
- **Conditional transition PMF**: `Papers.arxiv_2203_06268.transitionPMF`,
  `Papers.arxiv_2203_06268.transitionPMF_apply_some`,
  `Papers.arxiv_2203_06268.transitionPMF_apply_none`,
  `Papers.arxiv_2203_06268.mem_support_transitionPMF_iff`,
  `Papers.arxiv_2203_06268.mem_support_transitionPMF_imp`.
- **Balanced assignment and existence theorem**:
  `Papers.arxiv_2203_06268.BalancedAssignment`,
  `Papers.arxiv_2203_06268.BalancedAssignment.betaStar₁`,
  `Papers.arxiv_2203_06268.BalancedAssignment.betaStar₂`,
  `Papers.arxiv_2203_06268.exists_balancedAssignment`.

## Source correspondence

Formalizes Section 3.2, Lemma  (lines 390–433) of
`main.tex` (arXiv:2203.06268):
- Label sets $\mathcal{M}_B, \mathcal{M}_C$ and transition weights (lines 390, 406–410):
  `Papers.arxiv_2203_06268.condOddWeight`, `Papers.arxiv_2203_06268.transitionPMF`.
- Joint odd-prime density identity (lines 412–419): `Papers.arxiv_2203_06268.jointOddWeight`,
  `Papers.arxiv_2203_06268.expectedWeightOdd_mul_condOddWeight`.
- Balanced assignment existence (Lemma , lines 392–433):
  `Papers.arxiv_2203_06268.BalancedAssignment`,
  `Papers.arxiv_2203_06268.exists_balancedAssignment`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset
open scoped ENNReal

@[expose] public section

/-! ### Joint and Conditional Odd-Prime Bucket Weights -/

/-- The joint odd-prime bucket density for $S_1, S_2 \subseteq \mathcal{P}_W'(n)$. -/
noncomputable def jointOddWeight (n : ℕ) (S₁ S₂ : Finset ℕ) : ℝ :=
  (∏ p ∈ S₁, (1 : ℝ) / p) * (∏ p ∈ S₂, (1 : ℝ) / p) *
    (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ)))

/-- Defining equation for `Papers.arxiv_2203_06268.jointOddWeight`. -/
lemma jointOddWeight_def (n : ℕ) (S₁ S₂ : Finset ℕ) :
    jointOddWeight n S₁ S₂ =
      (∏ p ∈ S₁, (1 : ℝ) / p) * (∏ p ∈ S₂, (1 : ℝ) / p) *
        (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ))) := rfl

/-- Symmetry of `jointOddWeight` in $S_1$ and $S_2$. -/
lemma jointOddWeight_comm (n : ℕ) (S₁ S₂ : Finset ℕ) :
    jointOddWeight n S₁ S₂ = jointOddWeight n S₂ S₁ := by
  simp only [jointOddWeight_def, Finset.union_comm]; ring

/-- For subsets $S_1, S_2 \subseteq \mathcal{P}_W'(n)$, `jointOddWeight n S₁ S₂` is positive. -/
theorem jointOddWeight_pos {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ oddPrimesW n) (hS₂ : S₂ ⊆ oddPrimesW n) :
    0 < jointOddWeight n S₁ S₂ := by
  rw [jointOddWeight_def]
  refine mul_pos (mul_pos
    (Finset.prod_pos fun p hp ↦
      one_div_pos.mpr (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₁ hp)).1.pos))
    (Finset.prod_pos fun p hp ↦
      one_div_pos.mpr (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₂ hp)).1.pos)))
    (Finset.prod_pos fun p hp ↦ ?_)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by have := (mem_oddPrimesW.mp (Finset.mem_sdiff.mp hp).1).2.1; omega : 3 ≤ p)
  linarith [(div_lt_one (by linarith)).mpr (by linarith : (2 : ℝ) < p)]

/-- For subsets $S_1, S_2 \subseteq \mathcal{P}_W'(n)$, `jointOddWeight n S₁ S₂` is nonnegative. -/
theorem jointOddWeight_nonneg {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ oddPrimesW n) (hS₂ : S₂ ⊆ oddPrimesW n) :
    0 ≤ jointOddWeight n S₁ S₂ := (jointOddWeight_pos hS₁ hS₂).le

/-- Conditional transition weight from $S_1$ to $T \subseteq \mathcal{P}_W'(n) \setminus S_1$. -/
noncomputable def condOddWeight (n : ℕ) (S₁ T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)) *
    (∏ p ∈ oddPrimesW n \ (S₁ ∪ T), (1 - (1 : ℝ) / ((p : ℝ) - 1)))

/-- Defining equation for `Papers.arxiv_2203_06268.condOddWeight`. -/
lemma condOddWeight_def (n : ℕ) (S₁ T : Finset ℕ) :
    condOddWeight n S₁ T =
      (∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ oddPrimesW n \ (S₁ ∪ T), (1 - (1 : ℝ) / ((p : ℝ) - 1))) := rfl

/-- For any $S_1$ and $T \subseteq \mathcal{P}_W'(n) \setminus S_1$, `condOddWeight n S₁ T` is
positive. -/
theorem condOddWeight_pos {n : ℕ} {S₁ T : Finset ℕ} (hT : T ⊆ oddPrimesW n \ S₁) :
    0 < condOddWeight n S₁ T := by
  rw [condOddWeight_def]
  have hp3 : ∀ p ∈ oddPrimesW n, (3 : ℝ) ≤ (p : ℝ) := fun p hp ↦ by
    exact_mod_cast (by have := (mem_oddPrimesW.mp hp).2.1; omega : 3 ≤ p)
  refine mul_pos
    (Finset.prod_pos fun p hp ↦
      one_div_pos.mpr (by linarith [hp3 p (Finset.mem_sdiff.mp (hT hp)).1]))
    (Finset.prod_pos fun p hp ↦ ?_)
  have h := hp3 p (Finset.mem_sdiff.mp hp).1
  linarith [(div_lt_one (by linarith)).mpr (by linarith : (1 : ℝ) < (p : ℝ) - 1)]

/-- For any $S_1$ and $T \subseteq \mathcal{P}_W'(n) \setminus S_1$, `condOddWeight n S₁ T` is
nonnegative. -/
theorem condOddWeight_nonneg {n : ℕ} {S₁ T : Finset ℕ} (hT : T ⊆ oddPrimesW n \ S₁) :
    0 ≤ condOddWeight n S₁ T := (condOddWeight_pos hT).le

/-- Factorization of the joint odd-prime bucket weight: for disjoint
$S_1, S_2 \subseteq \mathcal{P}_W'(n)$,
`expectedWeightOdd n S₁ * condOddWeight n S₁ S₂ = jointOddWeight n S₁ S₂`. -/
theorem expectedWeightOdd_mul_condOddWeight {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₂ : S₂ ⊆ oddPrimesW n) (hdisj : Disjoint S₁ S₂) :
    expectedWeightOdd n S₁ * condOddWeight n S₁ S₂ = jointOddWeight n S₁ S₂ := by
  have hS₂_sub : S₂ ⊆ oddPrimesW n \ S₁ := Finset.subset_sdiff.mpr ⟨hS₂, hdisj.symm⟩
  have hsdiff : (oddPrimesW n \ S₁) \ S₂ = oddPrimesW n \ (S₁ ∪ S₂) := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [expectedWeightOdd_def, condOddWeight_def, jointOddWeight_def,
    ← Finset.prod_sdiff hS₂_sub, hsdiff]
  have hp3_of_odd : ∀ p ∈ oddPrimesW n, (3 : ℝ) ≤ (p : ℝ) := fun p hp ↦ by
    exact_mod_cast (by have := (mem_oddPrimesW.mp hp).2.1; omega : 3 ≤ p)
  have h1 : (∏ p ∈ S₂, (1 - (1 : ℝ) / p)) * (∏ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ S₂, (1 : ℝ) / p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp3 := hp3_of_odd p (hS₂ hp)
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h2 : (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / p)) *
      (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / ((p : ℝ) - 1))) =
      ∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp3 := hp3_of_odd p (Finset.mem_sdiff.mp hp).1
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc ((∏ p ∈ S₁, (1 : ℝ) / p) *
          ((∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / p)) *
            ∏ p ∈ S₂, (1 - (1 : ℝ) / p))) *
        ((∏ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 1)) *
          ∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / ((p : ℝ) - 1)))
      = (∏ p ∈ S₁, (1 : ℝ) / p) *
          ((∏ p ∈ S₂, (1 - (1 : ℝ) / p)) * (∏ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 1))) *
          ((∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / p)) *
            (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - (1 : ℝ) / ((p : ℝ) - 1)))) := by ring
    _ = (∏ p ∈ S₁, (1 : ℝ) / p) * (∏ p ∈ S₂, (1 : ℝ) / p) *
          (∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ))) := by rw [h1, h2]

/-- Normalization of the conditional transition weights: for every $S_1$,
$\sum_{T \subseteq \mathcal{P}_W'(n) \setminus S_1} \mathrm{condOddWeight}(n, S_1, T) = 1$. -/
@[simp]
theorem sum_condOddWeight (n : ℕ) (S₁ : Finset ℕ) :
    ∑ T ∈ (oddPrimesW n \ S₁).powerset, condOddWeight n S₁ T = 1 := by
  have hsdiff : ∀ T : Finset ℕ, oddPrimesW n \ (S₁ ∪ T) = (oddPrimesW n \ S₁) \ T := fun T ↦ by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [Finset.sum_congr rfl fun T _ ↦ by rw [condOddWeight_def, hsdiff]]
  have hprod := Finset.prod_add
    (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) (fun p : ℕ ↦ 1 - (1 : ℝ) / ((p : ℝ) - 1))
    (oddPrimesW n \ S₁)
  rw [Finset.prod_eq_one fun _ _ ↦ by ring] at hprod
  exact hprod.symm

/-- Normalization of the joint odd-prime bucket weights over all disjoint pairs
$S_1, S_2 \subseteq \mathcal{P}_W'(n)$. -/
@[simp]
theorem sum_jointOddWeight (n : ℕ) :
    ∑ S₁ ∈ (oddPrimesW n).powerset, ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
      jointOddWeight n S₁ S₂ = 1 := by
  rw [Finset.sum_congr rfl fun S₁ _ ↦ ?_, sum_expectedWeightOdd]
  have hterm : ∀ S₂ ∈ (oddPrimesW n \ S₁).powerset,
      jointOddWeight n S₁ S₂ = expectedWeightOdd n S₁ * condOddWeight n S₁ S₂ := fun S₂ hS₂ ↦ by
    have hsub := Finset.mem_powerset.mp hS₂
    exact (expectedWeightOdd_mul_condOddWeight
      (hsub.trans Finset.sdiff_subset)
      (Finset.disjoint_of_subset_right hsub Finset.disjoint_sdiff)).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_condOddWeight, mul_one]

end

public section

/-! ### Conditional Transition PMF -/

private noncomputable def smallDisjOddSubsets (n : ℕ) (S₁ : Finset ℕ) : Finset (Finset ℕ) :=
  (oddPrimesW n \ S₁).powerset.filter (fun T ↦ T.card < paramK n)

private lemma mem_smallDisjOddSubsets_iff {n : ℕ} {S₁ T : Finset ℕ} :
    T ∈ smallDisjOddSubsets n S₁ ↔ T ⊆ oddPrimesW n \ S₁ ∧ T.card < paramK n := by
  simp [smallDisjOddSubsets]

private noncomputable def transitionWeightENN (n : ℕ) (S₁ : Finset ℕ) :
    Option (Finset ℕ) → ℝ≥0∞
  | some T =>
      if T ∈ smallDisjOddSubsets n S₁ then ENNReal.ofReal (condOddWeight n S₁ T) else 0
  | none =>
      ENNReal.ofReal (1 - ∑ T ∈ smallDisjOddSubsets n S₁, condOddWeight n S₁ T)

private lemma sum_smallDisjOddSubsets_condOddWeight_le_one (n : ℕ) (S₁ : Finset ℕ) :
    ∑ T ∈ smallDisjOddSubsets n S₁, condOddWeight n S₁ T ≤ 1 := by
  calc ∑ T ∈ smallDisjOddSubsets n S₁, condOddWeight n S₁ T
      ≤ ∑ T ∈ (oddPrimesW n \ S₁).powerset, condOddWeight n S₁ T :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun T hT _ ↦ condOddWeight_nonneg (Finset.mem_powerset.mp hT)
    _ = 1 := sum_condOddWeight n S₁

private lemma hasSum_transitionWeightENN (n : ℕ) (S₁ : Finset ℕ) :
    HasSum (transitionWeightENN n S₁) 1 := by
  refine (hasSum_sum_of_ne_finset_zero (s := insert none ((smallDisjOddSubsets n S₁).image some))
    fun x hx ↦ ?_).trans_eq ?_
  · cases x with
    | none => exact False.elim (hx (Finset.mem_insert_self _ _))
    | some T =>
      have hT : T ∉ smallDisjOddSubsets n S₁ := fun hmem ↦
        hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hmem))
      simp [transitionWeightENN, hT]
  · rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    have hsum_some :
        ∑ T ∈ smallDisjOddSubsets n S₁, transitionWeightENN n S₁ (some T) =
          ENNReal.ofReal (∑ T ∈ smallDisjOddSubsets n S₁, condOddWeight n S₁ T) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun T hT ↦
        condOddWeight_nonneg (mem_smallDisjOddSubsets_iff.mp hT).1]
      exact Finset.sum_congr rfl fun T hT ↦ by simp [transitionWeightENN, hT]
    rw [hsum_some]
    simp only [transitionWeightENN]
    rw [← ENNReal.ofReal_add
      (sub_nonneg.mpr (sum_smallDisjOddSubsets_condOddWeight_le_one n S₁))
      (Finset.sum_nonneg fun T hT ↦ condOddWeight_nonneg (mem_smallDisjOddSubsets_iff.mp hT).1),
      sub_add_cancel, ENNReal.ofReal_one]

/-- Conditional label transition PMF on `Option (Finset ℕ)` from bucket $S_1$. -/
noncomputable def transitionPMF (n : ℕ) (S₁ : Finset ℕ) : PMF (Option (Finset ℕ)) :=
  ⟨transitionWeightENN n S₁, hasSum_transitionWeightENN n S₁⟩

/-- Real probability of assigning label `some T` under `transitionPMF n S₁`. -/
theorem transitionPMF_apply_some (n : ℕ) (S₁ T : Finset ℕ) :
    (transitionPMF n S₁ (some T)).toReal =
      if T ⊆ oddPrimesW n \ S₁ ∧ T.card < paramK n then condOddWeight n S₁ T else 0 := by
  change (transitionWeightENN n S₁ (some T)).toReal = _
  simp only [transitionWeightENN, mem_smallDisjOddSubsets_iff]
  split_ifs with h
  · exact ENNReal.toReal_ofReal (condOddWeight_nonneg h.1)
  · simp

/-- Real probability of assigning the unallocated label `none` under `transitionPMF n S₁`. -/
theorem transitionPMF_apply_none (n : ℕ) (S₁ : Finset ℕ) :
    (transitionPMF n S₁ none).toReal =
      1 - ∑ T ∈ (oddPrimesW n \ S₁).powerset.filter (fun T ↦ T.card < paramK n),
        condOddWeight n S₁ T := by
  change (transitionWeightENN n S₁ none).toReal = _
  simp only [transitionWeightENN, smallDisjOddSubsets]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (sum_smallDisjOddSubsets_condOddWeight_le_one n S₁))

/-- Exact support characterization for `transitionPMF n S₁`. -/
theorem mem_support_transitionPMF_iff (n : ℕ) (S₁ : Finset ℕ) (x : Option (Finset ℕ)) :
    x ∈ (transitionPMF n S₁).support ↔
      (x = none ∧
        ∑ T ∈ (oddPrimesW n \ S₁).powerset.filter (fun T ↦ T.card < paramK n),
          condOddWeight n S₁ T < 1) ∨
      ∃ T : Finset ℕ, x = some T ∧ T ⊆ oddPrimesW n \ S₁ ∧ T.card < paramK n := by
  rw [PMF.mem_support_iff]
  change transitionWeightENN n S₁ x ≠ 0 ↔ _
  cases x with
  | none => simp [transitionWeightENN, smallDisjOddSubsets]
  | some T =>
    simp only [transitionWeightENN, mem_smallDisjOddSubsets_iff, ne_eq, reduceCtorEq, false_and,
      Option.some.injEq, exists_eq_left', false_or]
    split_ifs with h
    · simp [h, (condOddWeight_pos h.1).not_ge]
    · simp [h]

/-- Every outcome in the support of `transitionPMF n S₁` is `none` or `some T` with $|T| < k(n)$. -/
theorem mem_support_transitionPMF_imp {n : ℕ} {S₁ : Finset ℕ} {x : Option (Finset ℕ)}
    (hx : x ∈ (transitionPMF n S₁).support) :
    x = none ∨ ∃ T : Finset ℕ, x = some T ∧ T ⊆ oddPrimesW n \ S₁ ∧ T.card < paramK n := by
  rcases (mem_support_transitionPMF_iff n S₁ x).mp hx with ⟨h, _⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-! ### Balanced Small-Prime Assignment Structure -/

/-- Small-prime label assignment maps $\varphi_1 \colon [n] \to \mathcal{M}_B$,
$\varphi_2 \colon [n]_{\mathrm{o}} \to \mathcal{M}_C$, and balanced counts $\beta(S_1, S_2)$. -/
@[ext]
structure BalancedAssignment (n : ℕ) where
  /-- Assignment map $\varphi_1 \colon [n] \to \mathcal{M}_B$ (`none` for $\ast$). -/
  φ₁ : Finset.Icc 1 n → Option (Finset ℕ)
  /-- Assignment map $\varphi_2 \colon [n]_{\mathrm{o}} \to \mathcal{M}_C$ (`none` for $\ast$). -/
  φ₂ : oddIntervalSet n → Option (Finset ℕ)
  /-- Balanced bucket-pair count $\beta(S_1, S_2)$ for $S_1, S_2 \subseteq \mathcal{P}_W'(n)$. -/
  β : Finset ℕ → Finset ℕ → ℕ

/-- The count $\beta_\ast^1 = |\{m_1 \in [n] \colon \varphi_1(m_1) = \ast\}|$. -/
@[expose] def BalancedAssignment.betaStar₁ {n : ℕ} (A : BalancedAssignment n) : ℕ :=
  (Finset.univ.filter (fun m₁ : Finset.Icc 1 n ↦ A.φ₁ m₁ = none)).card

/-- Defining equation for `BalancedAssignment.betaStar₁`. -/
lemma BalancedAssignment.betaStar₁_def {n : ℕ} (A : BalancedAssignment n) :
    A.betaStar₁ = (Finset.univ.filter (fun m₁ : Finset.Icc 1 n ↦ A.φ₁ m₁ = none)).card := rfl

/-- The count $\beta_\ast^2 = |\{m_2 \in [n]_{\mathrm{o}} \colon \varphi_2(m_2) = \ast\}|$. -/
@[expose] def BalancedAssignment.betaStar₂ {n : ℕ} (A : BalancedAssignment n) : ℕ :=
  (Finset.univ.filter (fun m₂ : oddIntervalSet n ↦ A.φ₂ m₂ = none)).card

/-- Defining equation for `BalancedAssignment.betaStar₂`. -/
lemma BalancedAssignment.betaStar₂_def {n : ℕ} (A : BalancedAssignment n) :
    A.betaStar₂ = (Finset.univ.filter (fun m₂ : oddIntervalSet n ↦ A.φ₂ m₂ = none)).card := rfl

end

section Helpers

/-! ### Asymptotic Tail, Concentration, and Deterministic Balancing Helpers -/

private lemma eventually_log_le_mul_assign {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [(isLittleO_log_rpow_atTop zero_lt_one).bound hc,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] using hx

private lemma tendsto_log_natCast_assign : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_assign :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_assign

private lemma eventually_sum_inv_primesW_le_assign :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ primesW n, (1 : ℝ) / p ≤ 2 * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [tendsto_paramW.eventually eventually_sum_inv_prime_le,
    eventually_paramW_pow_paramK_le, tendsto_paramK.eventually (eventually_ge_atTop 1),
    tendsto_paramW.eventually (eventually_ge_atTop (Real.exp 1)), eventually_ge_atTop 3]
    with n hsum hpow hk1 hW hn3
  have hW_le_n : paramW n ≤ (n : ℝ) :=
    ((by linarith [paramW_pos n] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
      ((pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)).trans
        (hpow.trans (by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
            (by norm_num : (1 / 8 : ℝ) ≤ 1))))
  have hlogW_pos : 0 < Real.log (paramW n) := by
    have := Real.log_le_log (Real.exp_pos 1) hW; rw [Real.log_exp] at this; linarith
  have hll := Real.log_le_log hlogW_pos (Real.log_le_log (paramW_pos n) hW_le_n)
  rw [primesW_def]; linarith

private lemma eventually_jointOddWeight_ge :
    ∀ᶠ n : ℕ in atTop, ∀ S₁ ∈ (oddPrimesW n).powerset, ∀ S₂ ∈ (oddPrimesW n).powerset,
      S₁.card < paramK n → S₂.card < paramK n →
        (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ jointOddWeight n S₁ S₂ := by
  obtain ⟨c, hc, hprod2⟩ := eventually_prod_one_sub_two_inv_oddPrime_ge
  filter_upwards [tendsto_paramW.eventually hprod2,
    tendsto_paramK.eventually (eventually_ge_atTop 3),
    tendsto_paramW.eventually (eventually_ge_atTop (max 2 (1 / c))),
    eventually_paramW_pow_paramK_le, eventually_ge_atTop 1]
    with n hprodW hk3 hWbig hpow hn1
  have hW2 : 2 ≤ paramW n := (le_max_left _ _).trans hWbig
  have hWc : 1 / c ≤ paramW n := (le_max_right _ _).trans hWbig
  have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
  have hlogW_le : Real.log (paramW n) ≤ paramW n :=
    (Real.log_le_sub_one_of_pos (paramW_pos n)).trans (by linarith)
  have hc_lb : ((2 * paramW n) ^ paramK n)⁻¹ ≤ c / (Real.log (paramW n)) ^ 2 := by
    have hlog_sq : (Real.log (paramW n)) ^ 2 ≤ c * (2 * paramW n) ^ paramK n := by
      have h1 : (Real.log (paramW n)) ^ 2 ≤ (paramW n) ^ 2 :=
        pow_le_pow_left₀ hlogW_pos.le hlogW_le 2
      have h2 : (paramW n) ^ 2 = c * ((1 / c) * (paramW n) ^ 2) := by field_simp [hc.ne']
      have h3 : (1 / c) * (paramW n) ^ 2 ≤ (2 * paramW n) ^ paramK n :=
        (mul_le_mul_of_nonneg_right hWc (sq_nonneg _)).trans
          ((by ring : paramW n * (paramW n) ^ 2 = (paramW n) ^ 3).le.trans
            ((pow_le_pow_left₀ (paramW_pos n).le (by linarith) 3).trans
              (pow_le_pow_right₀ (by linarith) hk3)))
      nlinarith
    rw [inv_le_iff_one_le_mul₀ (pow_pos (by positivity) _)]
    have hdiv : 1 ≤ c * (2 * paramW n) ^ paramK n / (Real.log (paramW n)) ^ 2 :=
      (one_le_div (sq_pos_of_pos hlogW_pos)).mpr hlog_sq
    linarith [show c / (Real.log (paramW n)) ^ 2 * (2 * paramW n) ^ paramK n =
      c * (2 * paramW n) ^ paramK n / (Real.log (paramW n)) ^ 2 by ring]
  have hprodS_lb : ∀ S ⊆ oddPrimesW n, S.card < paramK n →
      ((2 * paramW n) ^ paramK n)⁻¹ ≤ ∏ p ∈ S, (1 : ℝ) / p := fun S hS hScard ↦ by
    have hle : ∏ p ∈ S, (p : ℝ) ≤ (2 * paramW n) ^ paramK n :=
      ((Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        fun p hp ↦ by linarith [(mem_oddPrimesW.mp (hS hp)).2.2, paramW_pos n]).trans_eq
        (Finset.prod_const _)).trans (pow_le_pow_right₀ (by linarith) hScard.le)
    exact (inv_anti₀ (Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS hp)).1.pos)
      hle).trans_eq (by
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm)
  intro S₁ hS₁ S₂ hS₂ hS₁card hS₂card
  have hS₁sub : S₁ ⊆ oddPrimesW n := Finset.mem_powerset.mp hS₁
  have hS₂sub : S₂ ⊆ oddPrimesW n := Finset.mem_powerset.mp hS₂
  have hprod_rem : c / (Real.log (paramW n)) ^ 2 ≤
      ∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ)) := by
    have hodd_eq : oddPrimesW n = ((Finset.Icc 1 ⌊paramW n⌋₊).filter Nat.Prime).erase 2 := by
      rw [oddPrimesW_def, primesW_def]
    refine (hodd_eq ▸ hprodW).trans ?_
    rw [← Finset.prod_sdiff (Finset.sdiff_subset : oddPrimesW n \ (S₁ ∪ S₂) ⊆ oddPrimesW n)]
    have hp_factor : ∀ p ∈ oddPrimesW n, 0 ≤ 1 - 2 / (p : ℝ) ∧ 1 - 2 / (p : ℝ) ≤ 1 := fun p hp ↦ by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by have := (mem_oddPrimesW.mp hp).2.1; omega : 3 ≤ p)
      exact ⟨by linarith [(div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (2 : ℝ) < p)],
        sub_le_self 1 (by positivity)⟩
    have hnn : 0 ≤ ∏ p ∈ oddPrimesW n \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp ↦ (hp_factor p (Finset.mem_sdiff.mp hp).1).1
    have hle1 : ∏ p ∈ oddPrimesW n \ (oddPrimesW n \ (S₁ ∪ S₂)), (1 - 2 / (p : ℝ)) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun p hp ↦ (hp_factor p (Finset.mem_sdiff.mp hp).1).1)
        (fun p hp ↦ (hp_factor p (Finset.mem_sdiff.mp hp).1).2)).trans_eq Finset.prod_const_one
    nlinarith
  have hmul3 : ((2 * paramW n) ^ (3 * paramK n))⁻¹ ≤ jointOddWeight n S₁ S₂ := by
    have hpow3 : ((2 * paramW n) ^ (3 * paramK n))⁻¹ = ((2 * paramW n) ^ paramK n)⁻¹ *
        ((2 * paramW n) ^ paramK n)⁻¹ * ((2 * paramW n) ^ paramK n)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; omega
    rw [hpow3, jointOddWeight_def]
    exact mul_le_mul (mul_le_mul (hprodS_lb S₁ hS₁sub hS₁card) (hprodS_lb S₂ hS₂sub hS₂card)
      (by positivity) (by positivity)) (hc_lb.trans hprod_rem) (by positivity) (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.rpow_neg hn_pos.le (1 / 8 : ℝ)]
  exact (inv_anti₀ (pow_pos (by positivity) _)
    ((pow_le_pow_right₀ (by linarith) (by omega)).trans hpow)).trans hmul3

private lemma sum_one_half_pow_le (N : ℕ) : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
    linarith

private lemma pow_div_factorial_add_le {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hxk : 2 * x ≤ (k : ℝ)) (m : ℕ) :
    x ^ (k + m) / (((k + m).factorial : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ m * (x ^ k / ((k.factorial : ℕ) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hden_pos : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) := by positivity
    have hratio : x / ((k + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; push_cast; linarith
    calc x ^ (k + m) * x / (((k + m + 1 : ℕ) : ℝ) * ((k + m).factorial : ℝ))
        = (x / ((k + m + 1 : ℕ) : ℝ)) * (x ^ (k + m) / ((k + m).factorial : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (x ^ k / (k.factorial : ℝ))) :=
          mul_le_mul hratio ih (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (m + 1) * (x ^ k / (k.factorial : ℝ)) := by rw [pow_succ']; ring

private lemma transitionPMF_none_le_tail_pow (n : ℕ) (S₁ : Finset ℕ)
    (hsum_le : 2 * (∑ p ∈ primesW n, (2 : ℝ) / p) ≤ (paramK n : ℝ)) :
    (transitionPMF n S₁ none).toReal ≤
      2 * ((∑ p ∈ primesW n, (2 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ)) := by
  let V : Finset ℕ := oddPrimesW n \ S₁
  let F_ge : Finset (Finset ℕ) := V.powerset.filter (fun T ↦ ¬ T.card < paramK n)
  rw [transitionPMF_apply_none, ← sum_condOddWeight n S₁,
    ← Finset.sum_filter_add_sum_filter_not V.powerset (fun T ↦ T.card < paramK n),
    add_sub_cancel_left]
  have hp3_of_odd : ∀ p ∈ oddPrimesW n, (3 : ℝ) ≤ (p : ℝ) := fun p hp ↦ by
    exact_mod_cast (by have := (mem_oddPrimesW.mp hp).2.1; omega : 3 ≤ p)
  have hterm_le : ∀ T ∈ F_ge, condOddWeight n S₁ T ≤ ∏ p ∈ T, (2 : ℝ) / p := fun T hT ↦ by
    have hTV : T ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [condOddWeight_def]
    have hrem1 : ∏ p ∈ oddPrimesW n \ (S₁ ∪ T), (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 :=
      (Finset.prod_le_prod₀
        (fun p hp ↦ by
          have hp3 := hp3_of_odd p (Finset.mem_sdiff.mp hp).1
          linarith [(div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr
            (by linarith : (1 : ℝ) < (p : ℝ) - 1)])
        (fun p hp ↦ sub_le_self 1
          (one_div_nonneg.mpr (by linarith [hp3_of_odd p (Finset.mem_sdiff.mp hp).1])))).trans_eq
        Finset.prod_const_one
    have hmain_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp ↦
        one_div_nonneg.mpr (by linarith [hp3_of_odd p (Finset.mem_sdiff.mp (hTV hp)).1])
    have hmain : ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ≤ ∏ p ∈ T, (2 : ℝ) / p := by
      refine Finset.prod_le_prod₀
        (fun p hp ↦ one_div_nonneg.mpr
          (by linarith [hp3_of_odd p (Finset.mem_sdiff.mp (hTV hp)).1]))
        fun p hp ↦ ?_
      have hp3 := hp3_of_odd p (Finset.mem_sdiff.mp (hTV hp)).1
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact ((mul_le_mul_of_nonneg_left hrem1 hmain_nn).trans_eq (mul_one _)).trans hmain
  let imgRange : Finset ℕ := (Finset.range (V.card + 1)).image (fun m ↦ paramK n + m)
  have hmaps : ∀ T ∈ F_ge, T.card ∈ imgRange := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hTge⟩
    have hle : T.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hTpow)
    exact Finset.mem_image.mpr ⟨T.card - paramK n, Finset.mem_range.mpr (by omega), by omega⟩
  let sumV : ℝ := ∑ p ∈ V, (2 : ℝ) / p
  let sumW : ℝ := ∑ p ∈ primesW n, (2 : ℝ) / p
  have hsumW_nn : 0 ≤ sumW := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsumV_le : sumV ≤ sumW := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset.trans (oddPrimesW_subset_primesW n)) fun _ _ _ ↦ by positivity
  calc ∑ T ∈ F_ge, condOddWeight n S₁ T
      ≤ ∑ T ∈ F_ge, ∏ p ∈ T, (2 : ℝ) / p := Finset.sum_le_sum hterm_le
    _ = ∑ j ∈ imgRange, ∑ T ∈ F_ge with T.card = j, ∏ p ∈ T, (2 : ℝ) / p :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ imgRange, ∑ T ∈ V.powersetCard j, ∏ p ∈ T, (2 : ℝ) / p :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun T hT ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1,
              (Finset.mem_filter.mp hT).2⟩)
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ j ∈ imgRange, sumV ^ j / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun j _ ↦
          Finset.sum_powersetCard_prod_le_pow_div_factorial (fun _ _ ↦ by positivity) j
    _ ≤ ∑ j ∈ imgRange, sumW ^ j / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hsumV_le j) (Nat.cast_nonneg _)
    _ = ∑ m ∈ Finset.range (V.card + 1),
          sumW ^ (paramK n + m) / (((paramK n + m).factorial : ℕ) : ℝ) :=
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)
    _ ≤ ∑ m ∈ Finset.range (V.card + 1),
          (1 / 2 : ℝ) ^ m * (sumW ^ (paramK n) / ((paramK n).factorial : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ pow_div_factorial_add_le hsumW_nn hsum_le m
    _ = (∑ m ∈ Finset.range (V.card + 1), (1 / 2 : ℝ) ^ m) *
          (sumW ^ (paramK n) / ((paramK n).factorial : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (sumW ^ (paramK n) / ((paramK n).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_one_half_pow_le _) (by positivity)

private lemma eventually_transitionPMF_none_le :
    ∀ᶠ n : ℕ in atTop, ∀ S₁ : Finset ℕ,
      (transitionPMF n S₁ none).toReal ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_sum_inv_primesW_le_assign,
    tendsto_paramKReal.eventually (eventually_ge_atTop (Real.exp 4)),
    tendsto_log_natCast_assign.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_natCast_assign.eventually (eventually_ge_atTop (100 : ℝ)),
    tendsto_log_log_natCast_assign.eventually
      (eventually_log_le_mul_assign (by norm_num : (0 : ℝ) < 1 / 32)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ 4))]
    with n hsum hkR hlu hlv100 hlogv halpha_small
  have hlv : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hkR_pos : 0 < paramKReal n := lt_of_lt_of_le (Real.exp_pos 4) hkR
  have hkR_ge4 : 4 ≤ paramKReal n := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlogkR_ge4 : 4 ≤ Real.log (paramKReal n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hkR
  have hk_pos : 1 ≤ paramK n := by
    exact_mod_cast (by linarith [paramKReal_le_paramK n] : (1 : ℝ) ≤ paramK n)
  let sumW : ℝ := ∑ p ∈ primesW n, (2 : ℝ) / p
  have hsumW_nn : 0 ≤ sumW := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2 : sumW = 2 * ∑ p ∈ primesW n, (1 : ℝ) / p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsumW_le : sumW ≤ 4 * Real.log (Real.log (n : ℝ)) := by linarith
  have hlogkR_eq : Real.log (paramKReal n) =
      -5 * Real.log 2 + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [paramKReal_def, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (div_pos hlu hlv)).ne',
      Real.log_pow, Real.log_inv, Real.log_sqrt (div_nonneg hlu.le hlv.le),
      Real.log_div hlu.ne' hlv.ne']; ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    simpa [Real.log_exp] using Real.log_le_log zero_lt_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  have hratio : Real.exp 1 * sumW / (paramK n : ℝ) ≤
      Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n)) := by
    refine ((div_le_div_of_nonneg_left (by positivity) hkR_pos (paramKReal_le_paramK n)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsumW_le (Real.exp_pos 1).le) hkR_pos.le)).trans ?_
    rw [← Real.exp_log (by positivity :
        0 < Real.exp 1 * (4 * Real.log (Real.log (n : ℝ))) / paramKReal n),
      Real.exp_le_exp, Real.log_div (by positivity) hkR_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul (by norm_num) hlv.ne']
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4e : (4 : ℝ) ≤ Real.exp 2 := ((by norm_num : (4 : ℝ) = 2 * 2).trans_le
        (mul_le_mul h1e h1e zero_le_two (Real.exp_pos 1).le)).trans_eq
        (by rw [← Real.exp_add]; norm_num)
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4e
    linarith
  have hsum_le_k : 2 * sumW ≤ (paramK n : ℝ) := by
    have hratio1 : Real.exp 1 * sumW / (paramK n : ℝ) ≤ 1 :=
      hratio.trans (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := (div_le_one (Nat.cast_pos.mpr hk_pos : (0 : ℝ) < (paramK n : ℝ))).mp hratio1
    nlinarith
  have hfac_ge : ((paramK n : ℝ) / Real.exp 1) ^ (paramK n) ≤ ((paramK n).factorial : ℝ) := by
    have hexp_ge : ((paramK n : ℝ) ^ (paramK n)) / ((paramK n).factorial : ℝ) ≤
        Real.exp (paramK n : ℝ) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (paramK n : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg _) _)
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) _), ← Real.exp_nat_mul, mul_one]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hexp_ge]
  have htail_bound : sumW ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ (3 / 4 : ℝ) := by
    have hk_ne : (paramK n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc sumW ^ (paramK n) / ((paramK n).factorial : ℝ)
        ≤ sumW ^ (paramK n) / ((paramK n : ℝ) / Real.exp 1) ^ (paramK n) :=
          div_le_div_of_nonneg_left (pow_nonneg hsumW_nn _)
            (pow_pos (div_pos (Nat.cast_pos.mpr hk_pos) (Real.exp_pos 1)) _) hfac_ge
      _ = (Real.exp 1 * sumW / (paramK n : ℝ)) ^ (paramK n) := by
          rw [div_pow, div_pow, mul_pow]; field_simp [(Real.exp_pos 1).ne', hk_ne]
      _ ≤ (Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n))) ^ (paramK n) :=
          pow_le_pow_left₀ (by positivity) hratio _
      _ = Real.exp ((paramK n : ℝ) * (-(3 / 4 : ℝ) * Real.log (paramKReal n))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(3 / 4 : ℝ) * (paramKReal n * Real.log (paramKReal n))) :=
          Real.exp_le_exp.mpr (by nlinarith [paramKReal_le_paramK n])
      _ = (paramAlpha n) ^ (3 / 4 : ℝ) := by rw [paramAlpha_def, ← Real.exp_mul]; congr 1; ring
  have halpha_quarter : (paramAlpha n) ^ (1 / 4 : ℝ) ≤ 1 / 8 :=
    (Real.rpow_le_rpow (paramAlpha_pos n).le halpha_small (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hsplit_alpha : (paramAlpha n) ^ (3 / 4 : ℝ) =
      (paramAlpha n) ^ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
  intro S₁
  have hnone := transitionPMF_none_le_tail_pow n S₁ hsum_le_k
  rw [hsplit_alpha] at htail_bound
  nlinarith [Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 2 : ℝ)]

private lemma eventually_chernoff_sum_lt_one_of_bucket :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι] (S₁ : Finset ℕ),
      S₁ ∈ (oddPrimesW n).powerset → S₁.card < paramK n →
      (1 / 2 : ℝ) * ((n : ℝ) * expectedWeightOdd n S₁) ≤ (Fintype.card ι : ℝ) →
      let δ : ℝ := (1 / 2 : ℝ) * (paramAlpha n) ^ 2
      let s : Finset (Option (Finset ℕ)) := (smallDisjOddSubsets n S₁).image some
      ∑ T ∈ s,
        (Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / (2 + δ)) +
          Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / 2)) < 1 := by
  have hexp_tend : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (1 / 8 : ℝ) * (2 * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)))) atTop
      (nhds 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    have hpow0 : Tendsto (fun x : ℝ ↦ (24 * x) ^ (1 / 4 : ℝ) * (2 * Real.exp (-x)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hdom : ∀ᶠ x : ℝ in atTop,
          (24 * x) ^ (1 / 4 : ℝ) * (2 * Real.exp (-x)) ≤ 48 * (x ^ 1 * Real.exp (-x)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        have h24 : (24 * x) ^ (1 / 4 : ℝ) ≤ 24 * x := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num : (1 / 4 : ℝ) ≤ 1)
        exact (mul_le_mul_of_nonneg_right h24 (by positivity)).trans_eq (by ring)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h1.const_mul 48)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1; positivity) hdom
    refine (hpow0.comp hsub).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp only [Function.comp_def]
    rw [show -(1 / 24 * (n : ℝ) ^ (1 / 2 : ℝ)) = -(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) by ring]
    congr 1
    rw [show (24 : ℝ) * ((1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) by ring,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  filter_upwards [eventually_jointOddWeight_ge, eventually_exp_neg_sqrt_le_paramAlpha,
    tendsto_log_natCast_assign.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_natCast_assign.eventually
      (eventually_log_le_mul_assign (by norm_num : (0 : ℝ) < 1)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_paramW_pow_paramK_le, hexp_tend.eventually (Iio_mem_nhds zero_lt_one),
    eventually_ge_atTop 1]
    with n hjoint halpha_lb hlu hlog_u halpha1 hWpow hexp1 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans (le_of_eq (Real.sqrt_sq hlu.le))
  have halpha_rpow : (n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ paramAlpha n :=
    (Real.rpow_def_of_pos hn_pos _).trans_le ((Real.exp_le_exp.mpr (by
      have hcoeff : (2 : ℝ)⁻¹ ^ 5 ≤ (1 / 32 : ℝ) := by norm_num
      nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))])).trans
      halpha_lb)
  intro ι _ S₁ hS₁ hS₁card hcard_lb
  dsimp only
  set δ : ℝ := (1 / 2 : ℝ) * (paramAlpha n) ^ 2
  set s : Finset (Option (Finset ℕ)) := (smallDisjOddSubsets n S₁).image some
  have hδ0 : 0 ≤ δ := by positivity
  have ha2_le1 : (paramAlpha n) ^ 2 ≤ 1 := by nlinarith [paramAlpha_pos n]
  have hδ1 : δ ≤ 1 := by simp only [δ]; linarith
  have hδ4_lb : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ ^ 2 := by
    have hpow4 : ((n : ℝ) ^ (-(1 / 32 : ℝ))) ^ 4 ≤ (paramAlpha n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) halpha_rpow 4
    have heq4 : ((n : ℝ) ^ (-(1 / 32 : ℝ))) ^ 4 = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [heq4] at hpow4; simp only [δ]; linarith [show ((1 / 2 : ℝ) * paramAlpha n ^ 2) ^ 2 =
      (1 / 4 : ℝ) * paramAlpha n ^ 4 by ring]
  have hterm : ∀ x ∈ s,
      Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ x).toReal) / (2 + δ)) +
        Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ x).toReal) / 2) ≤
      2 * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨T, hT, rfl⟩
    obtain ⟨hTsub, hTcard⟩ := mem_smallDisjOddSubsets_iff.mp hT
    have hT_odd : T ⊆ oddPrimesW n := hTsub.trans Finset.sdiff_subset
    have hdisj : Disjoint S₁ T := Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
    have hcond_nn : 0 ≤ condOddWeight n S₁ T := condOddWeight_nonneg hTsub
    rw [transitionPMF_apply_some]; simp only [hTsub, hTcard, and_self, ↓reduceIte]
    have hμ_lb : (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) ≤
        (Fintype.card ι : ℝ) * condOddWeight n S₁ T := by
      have h1 : (1 / 2 : ℝ) * ((n : ℝ) * jointOddWeight n S₁ T) ≤
          (Fintype.card ι : ℝ) * condOddWeight n S₁ T :=
        ((by rw [← expectedWeightOdd_mul_condOddWeight hT_odd hdisj]; ring :
          (1 / 2 : ℝ) * ((n : ℝ) * jointOddWeight n S₁ T) =
            ((1 / 2 : ℝ) * ((n : ℝ) * expectedWeightOdd n S₁)) * condOddWeight n S₁ T)).trans_le
          (mul_le_mul_of_nonneg_right hcard_lb hcond_nn)
      have h2 : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) * jointOddWeight n S₁ T := by
        calc (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ))) := by norm_num
          _ = (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
          _ ≤ (n : ℝ) * jointOddWeight n S₁ T := mul_le_mul_of_nonneg_left
              (hjoint S₁ hS₁ T (Finset.mem_powerset.mpr hT_odd) hS₁card hTcard) hn_pos.le
      linarith
    have hδ2μ_nn : 0 ≤ δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) :=
      mul_nonneg (sq_nonneg δ) (mul_nonneg (Nat.cast_nonneg _) hcond_nn)
    have hδ2μ : (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
        δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) := by
      have hpow : (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)) (by norm_num)
        _ = ((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)) := by
            linarith
        _ ≤ δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) :=
            mul_le_mul hδ4_lb hμ_lb (by positivity) (by positivity)
    have hexp_a : Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) / (2 + δ)) ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hdiv : ((1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / 3 ≤
            (δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T)) / (2 + δ) :=
          div_le_div₀ (by positivity) hδ2μ (by linarith) (by linarith)
        linarith [show -δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) / (2 + δ) =
          -((δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T)) / (2 + δ)) by ring])
    have hexp_b : Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) / 2) ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by
        linarith [show -δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T) / 2 =
          -(1 / 2 : ℝ) * (δ ^ 2 * ((Fintype.card ι : ℝ) * condOddWeight n S₁ T)) by ring])
    linarith
  have hscard : (s.card : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    (Nat.cast_le.mpr Finset.card_image_le).trans
      ((Nat.cast_le.mpr (Finset.card_le_card fun T hT ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((mem_smallDisjOddSubsets_iff.mp hT).1.trans Finset.sdiff_subset),
          (mem_smallDisjOddSubsets_iff.mp hT).2⟩)).trans
        ((card_oddPrimesW_powerset_lt_k_le n).trans
          ((pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)).trans hWpow)))
  calc ∑ T ∈ s,
          (Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / (2 + δ)) +
            Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / 2))
      ≤ ∑ _T ∈ s, (2 * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * (2 * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (2 * Real.exp (-(1 / 24 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hscard (by positivity)
    _ < 1 := hexp1

private noncomputable def trimBucketMap {ι : Type*} [Fintype ι]
    (f : ι → Option (Finset ℕ)) (b : Finset ℕ → ℕ) (x : ι) : Option (Finset ℕ) :=
  match h : f x with
  | none => none
  | some T =>
    let F : Finset ι := Finset.univ.filter (fun y : ι ↦ f y = some T)
    if (F.equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩).1 < b T then some T else none

private lemma trimBucketMap_eq_some_imp {ι : Type*} [Fintype ι]
    {f : ι → Option (Finset ℕ)} {b : Finset ℕ → ℕ} {x : ι} {T : Finset ℕ}
    (h : trimBucketMap f b x = some T) : f x = some T := by
  unfold trimBucketMap at h; split at h
  · cases h
  · rename_i S hfx; dsimp only at h; split_ifs at h; cases h; exact hfx

private lemma card_filter_trimBucketMap_eq_some {ι : Type*} [Fintype ι]
    (f : ι → Option (Finset ℕ)) {b : Finset ℕ → ℕ} {T : Finset ℕ}
    (hb : b T ≤ countLabel (some T) f) :
    (Finset.univ.filter (fun x : ι ↦ trimBucketMap f b x = some T)).card = b T := by
  let F : Finset ι := Finset.univ.filter (fun y : ι ↦ f y = some T)
  have hFcard : F.card = countLabel (some T) f := (countLabel_def (some T) f).symm
  have hbij : (Finset.univ.filter (fun x : ι ↦ trimBucketMap f b x = some T)).card =
      (Finset.univ.filter (fun j : Fin F.card ↦ j.1 < b T)).card := by
    refine Finset.card_bij
      (fun x hx ↦ F.equivFin ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, trimBucketMap_eq_some_imp (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x hx ↦ by
        have hfx := trimBucketMap_eq_some_imp (Finset.mem_filter.mp hx).2
        have htr : trimBucketMap f b x = some T := (Finset.mem_filter.mp hx).2
        unfold trimBucketMap at htr; split at htr
        · cases htr
        · rename_i S hfx'; have hST : S = T := Option.some.inj (hfx'.symm.trans hfx)
          subst hST; dsimp only at htr; split_ifs at htr with hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (F.equivFin.injective heq))
      (fun j hj ↦ by
        let u := F.equivFin.symm j
        have hfu : f u.1 = some T := (Finset.mem_filter.mp u.2).2
        have hlt : (F.equivFin ⟨u.1, u.2⟩).1 < b T := by simpa [u] using (Finset.mem_filter.mp hj).2
        refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [u]⟩
        unfold trimBucketMap; split
        · rename_i hnone; rw [hfu] at hnone; cases hnone
        · rename_i S hfx'; have hST : S = T := Option.some.inj (hfx'.symm.trans hfu)
          subst hST; dsimp only
          simp only [Subtype.coe_eta, ite_eq_left_iff, not_lt, reduceCtorEq, imp_false, not_le,
            gt_iff_lt]
          exact hlt)
  rw [hbij]
  refine (Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (hFcard ▸ hb)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range (b T))

private lemma card_filter_eq_none_add_sum_some {ι : Type*} [Fintype ι]
    (g : ι → Option (Finset ℕ)) (s : Finset (Finset ℕ))
    (hs : ∀ x : ι, ∀ T : Finset ℕ, g x = some T → T ∈ s) :
    (Finset.univ.filter (fun x : ι ↦ g x = none)).card +
      ∑ T ∈ s, countLabel (some T) g =
    Fintype.card ι := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := g)
    (s := (Finset.univ : Finset ι)) (t := insert none (s.image some)) fun x _ ↦ by
      cases hgx : g x with
      | none => exact Finset.mem_insert_self _ _
      | some T => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hs x T hgx))
  rw [Finset.card_univ] at hfib
  rw [hfib, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp only [countLabel_def]

private lemma card_filter_trimBucketMap_eq_none {ι : Type*} [Fintype ι]
    (f : ι → Option (Finset ℕ)) (b : Finset ℕ → ℕ) (s : Finset (Finset ℕ))
    (hs : ∀ x : ι, ∀ T : Finset ℕ, f x = some T → T ∈ s)
    (hb : ∀ T ∈ s, b T ≤ countLabel (some T) f) :
    (Finset.univ.filter (fun x : ι ↦ trimBucketMap f b x = none)).card =
      (Finset.univ.filter (fun x : ι ↦ f x = none)).card +
        ∑ T ∈ s, (countLabel (some T) f - b T) := by
  have h1 := card_filter_eq_none_add_sum_some f s hs
  have h2 := card_filter_eq_none_add_sum_some (trimBucketMap f b) s
    (fun x T h ↦ hs x T (trimBucketMap_eq_some_imp h))
  have hsum2 : ∑ T ∈ s, countLabel (some T) (trimBucketMap f b) = ∑ T ∈ s, b T := by
    simp only [countLabel_def]
    exact Finset.sum_congr rfl fun T hT ↦ card_filter_trimBucketMap_eq_some f (hb T hT)
  have hsum_split : ∑ T ∈ s, countLabel (some T) f =
      ∑ T ∈ s, (b T + (countLabel (some T) f - b T)) :=
    Finset.sum_congr rfl fun T hT ↦ (Nat.add_sub_cancel' (hb T hT)).symm
  rw [Finset.sum_add_distrib] at hsum_split
  omega

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha trimBucketMap

private noncomputable def glueBucketFn {n : ℕ} (U : Finset ℕ) (B : Finset ℕ → Finset ℕ)
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    (gBucket : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n →
      B S → Option (Finset ℕ))
    (m : U) : Option (Finset ℕ) :=
  let S := smallOddPrimeDivisors n (m : ℕ)
  if hcard : S.card < paramK n then
    have hSsub : S ⊆ oddPrimesW n := smallOddPrimeDivisors_subset_oddPrimesW n _
    have hm : (m : ℕ) ∈ B S := by
      rw [hB_def]
      refine Finset.mem_filter.mpr ⟨m.2, fun p hp ↦ (mem_smallOddPrimeDivisors.mp hp).2,
        fun p hp hpm ↦ (Finset.mem_sdiff.mp hp).2
          (mem_smallOddPrimeDivisors.mpr ⟨(Finset.mem_sdiff.mp hp).1, hpm⟩)⟩
    gBucket S hSsub hcard ⟨(m : ℕ), hm⟩
  else
    none

private lemma smallOddPrimeDivisors_eq_of_mem_bucket {n m : ℕ}
    {U : Finset ℕ} {B : Finset ℕ → Finset ℕ}
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    {S : Finset ℕ} (hSsub : S ⊆ oddPrimesW n) (hm : m ∈ B S) :
    smallOddPrimeDivisors n m = S := by
  rw [hB_def] at hm
  rcases Finset.mem_filter.mp hm with ⟨_, hdvd, hndvd⟩
  ext p
  simp only [mem_smallOddPrimeDivisors]
  refine ⟨fun ⟨hpO, hpm⟩ ↦ ?_, fun hpS ↦ ⟨hSsub hpS, hdvd p hpS⟩⟩
  by_contra hpS
  exact hndvd p (Finset.mem_sdiff.mpr ⟨hpO, hpS⟩) hpm

private lemma glueBucketFn_eq_of_mem_bucket {n : ℕ} {U : Finset ℕ} {B : Finset ℕ → Finset ℕ}
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    (gBucket : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n →
      B S → Option (Finset ℕ))
    {S : Finset ℕ} (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n)
    (m : U) (hm : (m : ℕ) ∈ B S) :
    glueBucketFn U B hB_def gBucket m = gBucket S hSsub hScard ⟨(m : ℕ), hm⟩ := by
  have heq : smallOddPrimeDivisors n (m : ℕ) = S :=
    smallOddPrimeDivisors_eq_of_mem_bucket hB_def hSsub hm
  have hlt : (smallOddPrimeDivisors n (m : ℕ)).card < paramK n := by rwa [heq]
  simp only [glueBucketFn, dite_eq_left hlt]
  subst heq; rfl

private lemma mem_of_mem_bucket {n m : ℕ} {U : Finset ℕ} {B : Finset ℕ → Finset ℕ}
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    {S : Finset ℕ} (hm : m ∈ B S) : m ∈ U := by
  rw [hB_def] at hm; exact (Finset.mem_filter.mp hm).1

private lemma card_filter_glued_eq_some {n : ℕ} (U : Finset ℕ) (B : Finset ℕ → Finset ℕ)
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    (gBucket : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n → B S → Option (Finset ℕ))
    {S₁ S₂ : Finset ℕ} (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₁card : S₁.card < paramK n) :
    (Finset.univ.filter (fun x : B S₁ ↦ gBucket S₁ hS₁sub hS₁card x = some S₂)).card =
      (Finset.univ.filter (fun m : U ↦
        (m : ℕ) ∈ B S₁ ∧ glueBucketFn U B hB_def gBucket m = some S₂)).card :=
  Finset.card_bij
    (fun x _ ↦ ⟨(x : ℕ), mem_of_mem_bucket hB_def x.2⟩)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, by
      rw [glueBucketFn_eq_of_mem_bucket hB_def gBucket hS₁sub hS₁card _ x.2]
      exact (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨_, hmB, hφm⟩
      rw [glueBucketFn_eq_of_mem_bucket hB_def gBucket hS₁sub hS₁card m hmB] at hφm
      exact ⟨⟨(m : ℕ), hmB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφm⟩, rfl⟩)

private lemma card_glue_none_le_of_bucket_bounds {n : ℕ}
    (U : Finset ℕ) (B : Finset ℕ → Finset ℕ) (BGe : Finset ℕ)
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    (hBGe_def : BGe = U \ ((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion B)
    (hsum_n : (∑ S ∈ (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n),
      (B S).card) + BGe.card = n)
    (hBGe_le : (BGe.card : ℝ) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ))
    (f : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n → B S → Option (Finset ℕ))
    (b : Finset ℕ → Finset ℕ → ℕ)
    (hf_supp : ∀ S (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n),
      ∀ x : B S, f S hSsub hScard x ∈ (transitionPMF n S).support)
    (hf_bounds : ∀ S (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n),
      ∀ T ∈ smallDisjOddSubsets n S,
        ((1 - (1 / 2 : ℝ) * (paramAlpha n) ^ 2) * ((B S).card : ℝ) * condOddWeight n S T) ≤
          (countLabel (some T) (f S hSsub hScard) : ℝ) ∧
        (countLabel (some T) (f S hSsub hScard) : ℝ) ≤
          (1 + 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S T))
    (hb_le : ∀ S (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n),
      ∀ T ∈ smallDisjOddSubsets n S,
        b S T ≤ countLabel (some T) (f S hSsub hScard) ∧
        (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S T) ≤ (b S T : ℝ))
    (hnone_le : ∀ S : Finset ℕ,
      (transitionPMF n S none).toReal ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ))
    (halpha_half : paramAlpha n ≤ 1 / 2) (halpha_32 : 8 * (paramAlpha n) ^ (3 / 2 : ℝ) ≤ 1)
    (hn1 : 1 ≤ n) :
    ((Finset.univ.filter (fun m : U ↦
      glueBucketFn U B hB_def
        (fun S hSsub hScard ↦ trimBucketMap (f S hSsub hScard) (fun T ↦ b S T)) m = none)).card :
      ℝ) ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
  let F_lt := (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)
  let gB := fun S hSsub hScard ↦ trimBucketMap (f S hSsub hScard) (fun T ↦ b S T)
  let φ := glueBucketFn U B hB_def gB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have halpha0 : 0 ≤ paramAlpha n := (paramAlpha_pos n).le
  set δ : ℝ := (1 / 2 : ℝ) * (paramAlpha n) ^ 2
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have ha2 : (paramAlpha n) ^ 2 ≤ 1 := by nlinarith
    simp only [δ]; linarith
  have hmem_B_of_eq : ∀ (x : U) {S : Finset ℕ}, smallOddPrimeDivisors n (x : ℕ) = S →
      (x : ℕ) ∈ B S := fun x {S} heq ↦ by
    rw [hB_def]
    refine Finset.mem_filter.mpr ⟨x.2,
      fun p hp ↦ (mem_smallOddPrimeDivisors.mp (heq.symm ▸ hp)).2,
      fun p hp hdvd ↦ (Finset.mem_sdiff.mp hp).2
        (heq ▸ mem_smallOddPrimeDivisors.mpr ⟨(Finset.mem_sdiff.mp hp).1, hdvd⟩)⟩
  have hmem_ge : ∀ x : U, (x : ℕ) ∈ BGe ↔ ¬ (smallOddPrimeDivisors n (x : ℕ)).card < paramK n := by
    intro x
    rw [hBGe_def, Finset.mem_sdiff]
    simp only [x.2, true_and, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun hnot hlt ↦ hnot ⟨smallOddPrimeDivisors n (x : ℕ),
        ⟨smallOddPrimeDivisors_subset_oddPrimesW n _, hlt⟩, hmem_B_of_eq x rfl⟩,
      fun hge ⟨S, ⟨hSsub, hScard⟩, hm⟩ ↦ ?_⟩
    rw [smallOddPrimeDivisors_eq_of_mem_bucket hB_def hSsub hm] at hge
    exact hge hScard
  have hsplit : (Finset.univ.filter (fun x : U ↦ φ x = none)).card =
      (Finset.univ.filter (fun x : U ↦ ¬ (smallOddPrimeDivisors n (x : ℕ)).card < paramK n)).card +
      (Finset.univ.filter (fun x : U ↦
        (smallOddPrimeDivisors n (x : ℕ)).card < paramK n ∧ φ x = none)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hlt : (smallOddPrimeDivisors n (x : ℕ)).card < paramK n
      · simp [hlt]
      · dsimp only [φ, glueBucketFn]; rw [dite_eq_right hlt]; simp [hlt]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2.1
  have hpart1 : (Finset.univ.filter (fun x : U ↦
      ¬ (smallOddPrimeDivisors n (x : ℕ)).card < paramK n)).card = BGe.card := by
    refine Finset.card_bij (fun x _ ↦ (x : ℕ))
      (fun x hx ↦ (hmem_ge x).mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ?_)
    have hmU : m ∈ U := by rw [hBGe_def] at hm; exact (Finset.mem_sdiff.mp hm).1
    exact ⟨⟨m, hmU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_ge ⟨m, hmU⟩).mp hm⟩, rfl⟩
  let rawNoneCard : Finset ℕ → ℕ := fun S ↦
    if h : S ⊆ oddPrimesW n ∧ S.card < paramK n then
      (Finset.univ.filter (fun y : B S ↦ f S h.1 h.2 y = none)).card
    else 0
  let trimCard : Finset ℕ → ℕ := fun S ↦
    if h : S ⊆ oddPrimesW n ∧ S.card < paramK n then
      ∑ T ∈ smallDisjOddSubsets n S, (countLabel (some T) (f S h.1 h.2) - b S T)
    else 0
  have hpart2 : (Finset.univ.filter (fun x : U ↦
      (smallOddPrimeDivisors n (x : ℕ)).card < paramK n ∧ φ x = none)).card =
      ∑ S ∈ F_lt, (rawNoneCard S + trimCard S) := by
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x : U ↦
        (smallOddPrimeDivisors n (x : ℕ)).card < paramK n ∧ φ x = none),
        smallOddPrimeDivisors n (x : ℕ) ∈ F_lt := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (smallOddPrimeDivisors_subset_oddPrimesW n _),
        (Finset.mem_filter.mp hx).2.1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card < paramK n := (Finset.mem_filter.mp hS).2
    have hSsub : S ⊆ oddPrimesW n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    simp only [rawNoneCard, trimCard,
      dite_eq_left (⟨hSsub, hScard⟩ : S ⊆ oddPrimesW n ∧ S.card < paramK n)]
    rw [← card_filter_trimBucketMap_eq_none (f S hSsub hScard) (fun T ↦ b S T)
      (smallDisjOddSubsets n S)
      (fun x T hfx ↦ by
        rcases mem_support_transitionPMF_imp (hf_supp S hSsub hScard x) with
          hnone | ⟨T', hT', hsub, hlt⟩
        · rw [hfx] at hnone; cases hnone
        · rw [hfx] at hT'; cases hT'; exact mem_smallDisjOddSubsets_iff.mpr ⟨hsub, hlt⟩)
      (fun T hT ↦ (hb_le S hSsub hScard T hT).1)]
    refine Finset.card_bij
      (fun x hx ↦ ⟨(x : ℕ), hmem_B_of_eq x (Finset.mem_filter.mp hx).2⟩)
      (fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hx1, heq⟩
        rcases Finset.mem_filter.mp hx1 with ⟨_, _, hφx⟩
        dsimp only [φ] at hφx
        rw [glueBucketFn_eq_of_mem_bucket hB_def gB hSsub hScard x (hmem_B_of_eq x heq)] at hφx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφx⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun y hy ↦ by
        have hyU : (y : ℕ) ∈ U := mem_of_mem_bucket hB_def y.2
        have heq : smallOddPrimeDivisors n (y : ℕ) = S :=
          smallOddPrimeDivisors_eq_of_mem_bucket hB_def hSsub y.2
        have hlt : (smallOddPrimeDivisors n (y : ℕ)).card < paramK n := by rwa [heq]
        have hφy : φ ⟨(y : ℕ), hyU⟩ = none := by
          dsimp only [φ]
          rw [glueBucketFn_eq_of_mem_bucket hB_def gB hSsub hScard ⟨(y : ℕ), hyU⟩ y.2]
          exact (Finset.mem_filter.mp hy).2
        exact ⟨⟨(y : ℕ), hyU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hφy⟩, heq⟩, rfl⟩)
  have hnone_raw_sum : (∑ S ∈ F_lt, (rawNoneCard S : ℝ)) ≤
      (1 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
    have hper_bucket : ∀ S ∈ F_lt,
        (rawNoneCard S : ℝ) ≤
          (δ + (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) * ((B S).card : ℝ) := by
      intro S hS
      have hSsub : S ⊆ oddPrimesW n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hScard : S.card < paramK n := (Finset.mem_filter.mp hS).2
      simp only [rawNoneCard,
        dite_eq_left (⟨hSsub, hScard⟩ : S ⊆ oddPrimesW n ∧ S.card < paramK n)]
      change ((Finset.univ.filter (fun x : B S ↦ f S hSsub hScard x = none)).card : ℝ) ≤ _
      have hpart := card_filter_eq_none_add_sum_some (f S hSsub hScard) (smallDisjOddSubsets n S)
        (fun x T hfx ↦ by
          rcases mem_support_transitionPMF_imp (hf_supp S hSsub hScard x) with
            hnone | ⟨T', hT', hsub, hlt⟩
          · rw [hfx] at hnone; cases hnone
          · rw [hfx] at hT'; cases hT'; exact mem_smallDisjOddSubsets_iff.mpr ⟨hsub, hlt⟩)
      rw [Fintype.card_coe] at hpart
      have hpartR :
          ((Finset.univ.filter (fun x : B S ↦ f S hSsub hScard x = none)).card : ℝ) +
          ∑ T ∈ smallDisjOddSubsets n S, (countLabel (some T) (f S hSsub hScard) : ℝ) =
          ((B S).card : ℝ) := by exact_mod_cast hpart
      have hlo_sum : (1 - δ) * ((B S).card : ℝ) * (1 - (transitionPMF n S none).toReal) ≤
          ∑ T ∈ smallDisjOddSubsets n S, (countLabel (some T) (f S hSsub hScard) : ℝ) := by
        rw [transitionPMF_apply_none, sub_sub_cancel]
        calc (1 - δ) * ((B S).card : ℝ) * ∑ T ∈ smallDisjOddSubsets n S, condOddWeight n S T
            = ∑ T ∈ smallDisjOddSubsets n S,
                (1 - δ) * ((B S).card : ℝ) * condOddWeight n S T := by rw [Finset.mul_sum]
          _ ≤ ∑ T ∈ smallDisjOddSubsets n S, (countLabel (some T) (f S hSsub hScard) : ℝ) :=
              Finset.sum_le_sum fun T hT ↦ (hf_bounds S hSsub hScard T hT).1
      have hp_none := hnone_le S
      have hp_nn : 0 ≤ (transitionPMF n S none).toReal := ENNReal.toReal_nonneg
      have hB_nn : (0 : ℝ) ≤ ((B S).card : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hB_nn (mul_nonneg hδ0 hp_nn)]
    have hB_sum_le : (∑ S ∈ F_lt, ((B S).card : ℝ)) ≤ (n : ℝ) := by
      have hcast : (∑ S ∈ F_lt, ((B S).card : ℝ)) + (BGe.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_n
      linarith [(Nat.cast_nonneg BGe.card : (0 : ℝ) ≤ (BGe.card : ℝ))]
    have hδ_le : δ ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
      have h2 : (paramAlpha n) ^ 2 =
          (paramAlpha n) ^ (3 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
      have h3 : (paramAlpha n) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by linarith
      simp only [δ]; nlinarith [Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 2 : ℝ)]
    calc (∑ S ∈ F_lt, (rawNoneCard S : ℝ))
        ≤ ∑ S ∈ F_lt,
            (δ + (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) * ((B S).card : ℝ) :=
          Finset.sum_le_sum hper_bucket
      _ = (δ + (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) *
            ∑ S ∈ F_lt, ((B S).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (δ + (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hB_sum_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by nlinarith
  have htrim_sum : (∑ S ∈ F_lt, (trimCard S : ℝ)) ≤
      (1 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
    have hterm_trim : ∀ S ∈ F_lt,
        (trimCard S : ℝ) ≤ ∑ T ∈ smallDisjOddSubsets n S,
          4 * (paramAlpha n) ^ 2 * ((n : ℝ) * jointOddWeight n S T) := by
      intro S hS
      have hSsub : S ⊆ oddPrimesW n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hScard : S.card < paramK n := (Finset.mem_filter.mp hS).2
      simp only [trimCard, dite_eq_left (⟨hSsub, hScard⟩ : S ⊆ oddPrimesW n ∧ S.card < paramK n),
        Nat.cast_sum]
      refine Finset.sum_le_sum fun T hT ↦ ?_
      obtain ⟨hle, hb_lo⟩ := hb_le S hSsub hScard T hT
      rw [Nat.cast_sub hle]; linarith [(hf_bounds S hSsub hScard T hT).2]
    have hjoint_sum_le :
        (∑ S ∈ F_lt, ∑ T ∈ smallDisjOddSubsets n S, jointOddWeight n S T) ≤ 1 := by
      calc ∑ S ∈ F_lt, ∑ T ∈ smallDisjOddSubsets n S, jointOddWeight n S T
          ≤ ∑ S ∈ F_lt, ∑ T ∈ (oddPrimesW n \ S).powerset, jointOddWeight n S T :=
            Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun T hT _ ↦ jointOddWeight_nonneg
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
                ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)
        _ ≤ ∑ S ∈ (oddPrimesW n).powerset,
              ∑ T ∈ (oddPrimesW n \ S).powerset, jointOddWeight n S T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S hS _ ↦ Finset.sum_nonneg fun T hT ↦ jointOddWeight_nonneg
                (Finset.mem_powerset.mp hS) ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)
        _ = 1 := sum_jointOddWeight n
    have h2 : (paramAlpha n) ^ 2 =
        (paramAlpha n) ^ (3 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
    calc (∑ S ∈ F_lt, (trimCard S : ℝ))
        ≤ ∑ S ∈ F_lt, ∑ T ∈ smallDisjOddSubsets n S,
            4 * (paramAlpha n) ^ 2 * ((n : ℝ) * jointOddWeight n S T) :=
          Finset.sum_le_sum hterm_trim
      _ = 4 * (paramAlpha n) ^ 2 * (n : ℝ) *
            ∑ S ∈ F_lt, ∑ T ∈ smallDisjOddSubsets n S, jointOddWeight n S T := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ 4 * (paramAlpha n) ^ 2 * (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hjoint_sum_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
          nlinarith [Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 2 : ℝ)]
  have hnat : (Finset.univ.filter (fun m : U ↦ φ m = none)).card =
      BGe.card + (∑ S ∈ F_lt, rawNoneCard S) + (∑ S ∈ F_lt, trimCard S) := by
    rw [hsplit, hpart1, hpart2, Finset.sum_add_distrib, add_assoc]
  have htotal : ((Finset.univ.filter (fun m : U ↦ φ m = none)).card : ℝ) =
      (BGe.card : ℝ) + (∑ S ∈ F_lt, (rawNoneCard S : ℝ)) + (∑ S ∈ F_lt, (trimCard S : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma exists_bucket_assignment {n : ℕ} (B : Finset ℕ → Finset ℕ)
    (hB_approx : ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
      |((B S).card : ℝ) - (n : ℝ) * expectedWeightOdd n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightOdd n S))
    (hchernoff : ∀ (ι : Type) [Fintype ι] (S₁ : Finset ℕ),
      S₁ ∈ (oddPrimesW n).powerset → S₁.card < paramK n →
      (1 / 2 : ℝ) * ((n : ℝ) * expectedWeightOdd n S₁) ≤ (Fintype.card ι : ℝ) →
      let δ : ℝ := (1 / 2 : ℝ) * (paramAlpha n) ^ 2
      let s : Finset (Option (Finset ℕ)) := (smallDisjOddSubsets n S₁).image some
      ∑ T ∈ s,
        (Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / (2 + δ)) +
          Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (transitionPMF n S₁ T).toReal) / 2)) < 1)
    (halpha_half : paramAlpha n ≤ 1 / 2) (hn1 : 1 ≤ n) :
    ∃ f : ∀ (S : Finset ℕ), S ⊆ oddPrimesW n → S.card < paramK n → B S → Option (Finset ℕ),
      (∀ (S : Finset ℕ) (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n) (x : B S),
        f S hSsub hScard x ∈ (transitionPMF n S).support) ∧
      (∀ (S : Finset ℕ) (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n) (T : Finset ℕ),
        T ∈ smallDisjOddSubsets n S →
        ((1 - (1 / 2 : ℝ) * (paramAlpha n) ^ 2) * ((B S).card : ℝ) * condOddWeight n S T) ≤
          (countLabel (some T) (f S hSsub hScard) : ℝ)) ∧
      (∀ (S₁ S₂ : Finset ℕ) (hS₁sub : S₁ ⊆ oddPrimesW n), S₂ ⊆ oddPrimesW n →
        ∀ (hS₁card : S₁.card < paramK n), S₂.card < paramK n → Disjoint S₁ S₂ →
        (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂) ≤
          (countLabel (some S₂) (f S₁ hS₁sub hS₁card) : ℝ) ∧
        (countLabel (some S₂) (f S₁ hS₁sub hS₁card) : ℝ) ≤
          (1 + 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have halpha0 : 0 ≤ paramAlpha n := (paramAlpha_pos n).le
  set δ : ℝ := (1 / 2 : ℝ) * (paramAlpha n) ^ 2
  have hδ0 : 0 ≤ δ := by positivity
  have hex : ∀ (S : Finset ℕ) (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n),
      ∃ g : B S → Option (Finset ℕ),
        (∀ x : B S, g x ∈ (transitionPMF n S).support) ∧
        ∀ T ∈ smallDisjOddSubsets n S,
          (1 - δ) * ((B S).card : ℝ) * condOddWeight n S T ≤ (countLabel (some T) g : ℝ) ∧
          (countLabel (some T) g : ℝ) ≤ (1 + δ) * ((B S).card : ℝ) * condOddWeight n S T := by
    intro S hSsub hScard
    have hSpow : S ∈ (oddPrimesW n).powerset := Finset.mem_powerset.mpr hSsub
    have hBlb : (1 / 2 : ℝ) * ((n : ℝ) * expectedWeightOdd n S) ≤ ((B S).card : ℝ) := by
      have habs := abs_le.mp (hB_approx S hSpow hScard)
      have ha2 : (paramAlpha n) ^ 2 ≤ 1 / 2 := by nlinarith
      have hEw : 0 ≤ (n : ℝ) * expectedWeightOdd n S :=
        mul_nonneg hn_pos.le (expectedWeightOdd_nonneg hSsub)
      nlinarith
    obtain ⟨g, hsupp, hgood⟩ := exists_assignment_of_chernoff_sum_lt_one
      (transitionPMF n S) ((smallDisjOddSubsets n S).image some) hδ0
      (hchernoff (B S) S hSpow hScard (by simpa using hBlb))
    refine ⟨g, hsupp, fun T hT ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hgood (some T) (Finset.mem_image_of_mem some hT)
    obtain ⟨hTsub, hTcard⟩ := mem_smallDisjOddSubsets_iff.mp hT
    rw [Fintype.card_coe, transitionPMF_apply_some] at hlo hhi
    simp only [hTsub, hTcard, and_self, ↓reduceIte] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  let f : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n → B S → Option (Finset ℕ) :=
    fun S hSsub hScard ↦ Classical.choose (hex S hSsub hScard)
  have hf_spec : ∀ S hSsub hScard,
      (∀ x : B S, f S hSsub hScard x ∈ (transitionPMF n S).support) ∧
      ∀ T ∈ smallDisjOddSubsets n S,
        (1 - δ) * ((B S).card : ℝ) * condOddWeight n S T ≤
          (countLabel (some T) (f S hSsub hScard) : ℝ) ∧
        (countLabel (some T) (f S hSsub hScard) : ℝ) ≤
          (1 + δ) * ((B S).card : ℝ) * condOddWeight n S T :=
    fun S hSsub hScard ↦ Classical.choose_spec (hex S hSsub hScard)
  refine ⟨f, fun S hSsub hScard ↦ (hf_spec S hSsub hScard).1,
    fun S hSsub hScard T hT ↦ ((hf_spec S hSsub hScard).2 T hT).1, ?_⟩
  intro S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card hdisj
  obtain ⟨hlo, hhi⟩ := (hf_spec S₁ hS₁sub hS₁card).2 S₂
    (mem_smallDisjOddSubsets_iff.mpr ⟨Finset.subset_sdiff.mpr ⟨hS₂sub, hdisj.symm⟩, hS₂card⟩)
  have hB_abs := abs_le.mp (hB_approx S₁ (Finset.mem_powerset.mpr hS₁sub) hS₁card)
  set W12 : ℝ := (n : ℝ) * jointOddWeight n S₁ S₂
  have hW12_nn : 0 ≤ W12 := mul_nonneg hn_pos.le (jointOddWeight_nonneg hS₁sub hS₂sub)
  have hW12_eq : W12 = (n : ℝ) * expectedWeightOdd n S₁ * condOddWeight n S₁ S₂ := by
    simp only [W12, mul_assoc, expectedWeightOdd_mul_condOddWeight hS₂sub hdisj]
  have hcond_nn : 0 ≤ condOddWeight n S₁ S₂ :=
    condOddWeight_nonneg (Finset.subset_sdiff.mpr ⟨hS₂sub, hdisj.symm⟩)
  have ha2_le1 : (paramAlpha n) ^ 2 ≤ 1 := by nlinarith
  have ha4_le : (paramAlpha n) ^ 4 ≤ (paramAlpha n) ^ 2 := by nlinarith
  have hprod_lo : 1 - 2 * (paramAlpha n) ^ 2 ≤ (1 - δ) * (1 - (paramAlpha n) ^ 2) := by
    simp only [δ]; nlinarith
  have hprod_hi : (1 + δ) * (1 + (paramAlpha n) ^ 2) ≤ 1 + 2 * (paramAlpha n) ^ 2 := by
    simp only [δ]; nlinarith
  have hδ1 : δ ≤ 1 := by simp only [δ]; linarith
  refine ⟨?_, ?_⟩
  · calc (1 - 2 * (paramAlpha n) ^ 2) * W12
        ≤ ((1 - δ) * (1 - (paramAlpha n) ^ 2)) * W12 := mul_le_mul_of_nonneg_right hprod_lo hW12_nn
      _ = (1 - δ) * ((1 - (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightOdd n S₁)) *
            condOddWeight n S₁ S₂ := by rw [hW12_eq]; ring
      _ ≤ (1 - δ) * ((B S₁).card : ℝ) * condOddWeight n S₁ S₂ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hB_abs.1]) (by linarith)) hcond_nn
      _ ≤ (countLabel (some S₂) (f S₁ hS₁sub hS₁card) : ℝ) := hlo
  · calc (countLabel (some S₂) (f S₁ hS₁sub hS₁card) : ℝ)
        ≤ (1 + δ) * ((B S₁).card : ℝ) * condOddWeight n S₁ S₂ := hhi
      _ ≤ (1 + δ) * ((1 + (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightOdd n S₁)) *
            condOddWeight n S₁ S₂ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hB_abs.2]) (by linarith)) hcond_nn
      _ = ((1 + δ) * (1 + (paramAlpha n) ^ 2)) * W12 := by rw [hW12_eq]; ring
      _ ≤ (1 + 2 * (paramAlpha n) ^ 2) * W12 := mul_le_mul_of_nonneg_right hprod_hi hW12_nn

private noncomputable def balancedPairCount (n : ℕ)
    (f₁ : ∀ S₁ : Finset ℕ, S₁ ⊆ oddPrimesW n → S₁.card < paramK n →
      classB n S₁ → Option (Finset ℕ))
    (f₂ : ∀ S₂ : Finset ℕ, S₂ ⊆ oddPrimesW n → S₂.card < paramK n →
      classC n S₂ → Option (Finset ℕ))
    (S₁ S₂ : Finset ℕ) : ℕ :=
  if h : (S₁ ⊆ oddPrimesW n ∧ S₁.card < paramK n) ∧
      (S₂ ⊆ oddPrimesW n ∧ S₂.card < paramK n) ∧ Disjoint S₁ S₂ then
    min (countLabel (some S₂) (f₁ S₁ h.1.1 h.1.2))
      (countLabel (some S₁) (f₂ S₂ h.2.1.1 h.2.1.2))
  else 0

private lemma glueBucketFn_trim_eq_some_imp {n : ℕ}
    {U : Finset ℕ} {B : Finset ℕ → Finset ℕ}
    (hB_def : ∀ S, B S = U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧
      (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)))
    {f : ∀ S : Finset ℕ, S ⊆ oddPrimesW n → S.card < paramK n → B S → Option (Finset ℕ)}
    (hf_supp : ∀ (S : Finset ℕ) (hSsub : S ⊆ oddPrimesW n) (hScard : S.card < paramK n) (x : B S),
      f S hSsub hScard x ∈ (transitionPMF n S).support)
    (b : Finset ℕ → Finset ℕ → ℕ) {m : U} {T : Finset ℕ}
    (h : glueBucketFn U B hB_def
      (fun S hSsub hScard ↦ trimBucketMap (f S hSsub hScard) (fun T' ↦ b S T')) m = some T) :
    T ⊆ oddPrimesW n \ smallOddPrimeDivisors n (m : ℕ) ∧ T.card < paramK n := by
  dsimp only [glueBucketFn] at h; split_ifs at h with hcard
  have hfeq := trimBucketMap_eq_some_imp h
  rcases mem_support_transitionPMF_imp
    (hf_supp _ (smallOddPrimeDivisors_subset_oddPrimesW n _) hcard _) with
    hnone | ⟨T', hT', hTsub, hTcard⟩
  · rw [hfeq] at hnone; cases hnone
  · rw [hfeq] at hT'; cases hT'; exact ⟨hTsub, hTcard⟩

private lemma balancedPairCount_le_and_lo {n : ℕ}
    {f₁ : ∀ S₁ : Finset ℕ, S₁ ⊆ oddPrimesW n → S₁.card < paramK n →
      classB n S₁ → Option (Finset ℕ)}
    {f₂ : ∀ S₂ : Finset ℕ, S₂ ⊆ oddPrimesW n → S₂.card < paramK n →
      classC n S₂ → Option (Finset ℕ)}
    {S₁ S₂ : Finset ℕ} (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₂sub : S₂ ⊆ oddPrimesW n)
    (hS₁card : S₁.card < paramK n) (hS₂card : S₂.card < paramK n) (hdisj : Disjoint S₁ S₂)
    (h1 : (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂) ≤
      (countLabel (some S₂) (f₁ S₁ hS₁sub hS₁card) : ℝ))
    (h2 : (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂) ≤
      (countLabel (some S₁) (f₂ S₂ hS₂sub hS₂card) : ℝ)) :
    balancedPairCount n f₁ f₂ S₁ S₂ ≤ countLabel (some S₂) (f₁ S₁ hS₁sub hS₁card) ∧
    balancedPairCount n f₁ f₂ S₁ S₂ ≤ countLabel (some S₁) (f₂ S₂ hS₂sub hS₂card) ∧
    (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂) ≤
      (balancedPairCount n f₁ f₂ S₁ S₂ : ℝ) := by
  have heq : balancedPairCount n f₁ f₂ S₁ S₂ =
      min (countLabel (some S₂) (f₁ S₁ hS₁sub hS₁card))
        (countLabel (some S₁) (f₂ S₂ hS₂sub hS₂card)) := by
    simp only [balancedPairCount,
      dite_eq_left (⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, hdisj⟩ :
        (S₁ ⊆ oddPrimesW n ∧ S₁.card < paramK n) ∧
        (S₂ ⊆ oddPrimesW n ∧ S₂.card < paramK n) ∧ Disjoint S₁ S₂)]
  refine ⟨by rw [heq]; exact Nat.min_le_left _ _, by rw [heq]; exact Nat.min_le_right _ _, ?_⟩
  rw [heq, Nat.cast_min]; exact le_min h1 h2

end Helpers

public section

/-! ### Existence of Balanced Small-Prime Assignments -/

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha trimBucketMap

/-- Existence of balanced small-prime label assignment functions:
for all sufficiently large $n$, there exist $\varphi_1 \colon [n] \to \mathcal{M}_B$,
$\varphi_2 \colon [n]_{\mathrm{o}} \to \mathcal{M}_C$, and symmetric balanced counts
$\beta(S_1, S_2)$ satisfying all six conditions of . -/
theorem exists_balancedAssignment :
    ∀ᶠ n : ℕ in atTop, ∃ A : BalancedAssignment n,
      (∀ m₁ : Finset.Icc 1 n, (m₁ : ℕ) ∈ classBGe n → A.φ₁ m₁ = none) ∧
      (∀ m₂ : oddIntervalSet n, (m₂ : ℕ) ∈ classCGe n → A.φ₂ m₂ = none) ∧
      (∀ (m₁ : Finset.Icc 1 n) (T : Finset ℕ),
        A.φ₁ m₁ = some T → T ⊆ oddPrimesW n ∧ T.card < paramK n) ∧
      (∀ (m₂ : oddIntervalSet n) (S : Finset ℕ),
        A.φ₂ m₂ = some S → S ⊆ oddPrimesW n ∧ S.card < paramK n) ∧
      (∀ (S T : Finset ℕ), ¬ Disjoint S T →
        (∀ m₁ : Finset.Icc 1 n, (m₁ : ℕ) ∈ classB n S → A.φ₁ m₁ ≠ some T) ∧
        (∀ m₂ : oddIntervalSet n, (m₂ : ℕ) ∈ classC n T → A.φ₂ m₂ ≠ some S)) ∧
      (∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n →
        S₁.card < paramK n → S₂.card < paramK n →
          A.β S₁ S₂ = (Finset.univ.filter (fun m₁ : Finset.Icc 1 n ↦
            (m₁ : ℕ) ∈ classB n S₁ ∧ A.φ₁ m₁ = some S₂)).card ∧
          A.β S₁ S₂ = (Finset.univ.filter (fun m₂ : oddIntervalSet n ↦
            (m₂ : ℕ) ∈ classC n S₂ ∧ A.φ₂ m₂ = some S₁)).card ∧
          (¬ Disjoint S₁ S₂ → A.β S₁ S₂ = 0)) ∧
      (∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n →
        S₁.card < paramK n → S₂.card < paramK n → Disjoint S₁ S₂ →
          |(A.β S₁ S₂ : ℝ) - (n : ℝ) * jointOddWeight n S₁ S₂| ≤
            2 * (paramAlpha n) ^ 2 * ((n : ℝ) * jointOddWeight n S₁ S₂)) ∧
      ((A.betaStar₁ : ℝ) ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ)) ∧
      ((A.betaStar₂ : ℝ) ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ)) := by
  filter_upwards [eventually_card_classB_approx, eventually_card_classC_approx,
    eventually_card_classBGe_le, eventually_card_classCGe_le,
    eventually_transitionPMF_none_le, eventually_chernoff_sum_lt_one_of_bucket,
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ 2)),
    eventually_ge_atTop 1]
    with n hB_approx hC_approx hBGe_le hCGe_le hnone_le hchernoff halpha_half halpha_eighth hn1
  have halpha0 : 0 ≤ paramAlpha n := (paramAlpha_pos n).le
  have halpha_32 : 8 * (paramAlpha n) ^ (3 / 2 : ℝ) ≤ 1 := by
    have h1 : (paramAlpha n) ^ (1 / 2 : ℝ) ≤ 1 / 8 :=
      (Real.rpow_le_rpow halpha0 halpha_eighth (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    have h2 : (paramAlpha n) ^ (3 / 2 : ℝ) = (paramAlpha n) ^ (1 / 2 : ℝ) * paramAlpha n := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add (paramAlpha_pos n),
        Real.rpow_one]
    nlinarith
  obtain ⟨f₁, hf₁_supp, hf₁_lo, hf₁_approx⟩ :=
    exists_bucket_assignment (classB n) hB_approx hchernoff halpha_half hn1
  obtain ⟨f₂, hf₂_supp, hf₂_lo, hf₂_approx⟩ :=
    exists_bucket_assignment (classC n) hC_approx hchernoff halpha_half hn1
  let β := balancedPairCount n f₁ f₂
  let g₁ := fun S₁ hS₁sub hS₁card ↦ trimBucketMap (f₁ S₁ hS₁sub hS₁card) (fun T ↦ β S₁ T)
  let g₂ := fun S₂ hS₂sub hS₂card ↦ trimBucketMap (f₂ S₂ hS₂sub hS₂card) (fun S ↦ β S S₂)
  let φ₁ := glueBucketFn (Finset.Icc 1 n) (classB n) (classB_def n) g₁
  let φ₂ := glueBucketFn (oddIntervalSet n) (classC n) (classC_def n) g₂
  refine ⟨⟨φ₁, φ₂, β⟩,
    fun m₁ hm₁ ↦ by simp [φ₁, glueBucketFn, not_lt_of_ge (mem_classBGe_iff.mp hm₁).2],
    fun m₂ hm₂ ↦ by simp [φ₂, glueBucketFn, not_lt_of_ge (mem_classCGe_iff.mp hm₂).2],
    fun m₁ T hφ₁ ↦ by
      have h := glueBucketFn_trim_eq_some_imp (classB_def n) hf₁_supp β hφ₁
      exact ⟨h.1.trans Finset.sdiff_subset, h.2⟩,
    fun m₂ S hφ₂ ↦ by
      have h := glueBucketFn_trim_eq_some_imp (classC_def n) hf₂_supp (fun S₂ S₁ ↦ β S₁ S₂) hφ₂
      exact ⟨h.1.trans Finset.sdiff_subset, h.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro S T hnotdisj
    refine ⟨fun m₁ hm₁ hφ₁ ↦ ?_, fun m₂ hm₂ hφ₂ ↦ ?_⟩
    · have hTsub := (glueBucketFn_trim_eq_some_imp (classB_def n) hf₁_supp β hφ₁).1
      rcases Finset.not_disjoint_iff.mp hnotdisj with ⟨q, hqS, hqT⟩
      exact (Finset.mem_sdiff.mp (hTsub hqT)).2 (mem_smallOddPrimeDivisors.mpr
        ⟨(Finset.mem_sdiff.mp (hTsub hqT)).1, (mem_classB_iff.mp hm₁).2.1 q hqS⟩)
    · have hSsub :=
        (glueBucketFn_trim_eq_some_imp (classC_def n) hf₂_supp (fun S₂ S₁ ↦ β S₁ S₂) hφ₂).1
      rcases Finset.not_disjoint_iff.mp hnotdisj with ⟨q, hqS, hqT⟩
      exact (Finset.mem_sdiff.mp (hSsub hqS)).2 (mem_smallOddPrimeDivisors.mpr
        ⟨(Finset.mem_sdiff.mp (hSsub hqS)).1, (mem_classC_iff.mp hm₂).2.1 q hqT⟩)
  · intro S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card
    have hb1 : β S₁ S₂ ≤ countLabel (some S₂) (f₁ S₁ hS₁sub hS₁card) := by
      simp only [β, balancedPairCount]; split_ifs
      · exact Nat.min_le_left _ _
      · exact Nat.zero_le _
    have hb2 : β S₁ S₂ ≤ countLabel (some S₁) (f₂ S₂ hS₂sub hS₂card) := by
      simp only [β, balancedPairCount]; split_ifs
      · exact Nat.min_le_right _ _
      · exact Nat.zero_le _
    dsimp only
    refine ⟨?_, ?_, fun hnd ↦ by simp [β, balancedPairCount, hnd]⟩
    · rw [← card_filter_trimBucketMap_eq_some (f₁ S₁ hS₁sub hS₁card) (b := fun T ↦ β S₁ T) hb1]
      exact card_filter_glued_eq_some (Finset.Icc 1 n) (classB n) (classB_def n) g₁
        hS₁sub hS₁card
    · rw [← card_filter_trimBucketMap_eq_some (f₂ S₂ hS₂sub hS₂card) (b := fun S ↦ β S S₂) hb2]
      exact card_filter_glued_eq_some (oddIntervalSet n) (classC n) (classC_def n) g₂
        hS₂sub hS₂card
  · intro S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card hdisj
    dsimp only
    obtain ⟨hb_lo, hb_hi⟩ := hf₁_approx S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card hdisj
    obtain ⟨hc_lo, _⟩ := hf₂_approx S₂ S₁ hS₂sub hS₁sub hS₂card hS₁card hdisj.symm
    rw [jointOddWeight_comm] at hc_lo
    obtain ⟨hβ_le, _, hβ_lo⟩ :=
      balancedPairCount_le_and_lo hS₁sub hS₂sub hS₁card hS₂card hdisj hb_lo hc_lo
    have hβ_hi : (β S₁ S₂ : ℝ) ≤
        (1 + 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n S₁ S₂) :=
      (Nat.cast_le.mpr hβ_le).trans hb_hi
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · dsimp only [BalancedAssignment.betaStar₁]
    refine card_glue_none_le_of_bucket_bounds (Finset.Icc 1 n) (classB n) (classBGe n)
      (classB_def n) (classBGe_def n) (sum_card_classB_lt_add_card_classBGe n)
      hBGe_le f₁ β hf₁_supp
      (fun S₁ hS₁sub hS₁card S₂ hS₂ ↦ ⟨hf₁_lo S₁ hS₁sub hS₁card S₂ hS₂,
        (hf₁_approx S₁ S₂ hS₁sub ((mem_smallDisjOddSubsets_iff.mp hS₂).1.trans Finset.sdiff_subset)
          hS₁card (mem_smallDisjOddSubsets_iff.mp hS₂).2
          (Finset.disjoint_of_subset_right (mem_smallDisjOddSubsets_iff.mp hS₂).1
            Finset.disjoint_sdiff)).2⟩)
      (fun S₁ hS₁sub hS₁card S₂ hS₂ ↦ by
        obtain ⟨hS₂sub, hS₂card⟩ := mem_smallDisjOddSubsets_iff.mp hS₂
        have hS₂odd := hS₂sub.trans Finset.sdiff_subset
        have hd := Finset.disjoint_of_subset_right hS₂sub Finset.disjoint_sdiff
        have hc := (hf₂_approx S₂ S₁ hS₂odd hS₁sub hS₂card hS₁card hd.symm).1
        rw [jointOddWeight_comm] at hc
        have h := balancedPairCount_le_and_lo hS₁sub hS₂odd hS₁card hS₂card hd
          (hf₁_approx S₁ S₂ hS₁sub hS₂odd hS₁card hS₂card hd).1 hc
        exact ⟨h.1, h.2.2⟩)
      hnone_le halpha_half halpha_32 hn1
  · dsimp only [BalancedAssignment.betaStar₂]
    refine card_glue_none_le_of_bucket_bounds (oddIntervalSet n) (classC n) (classCGe n)
      (classC_def n) (classCGe_def n) (sum_card_classC_lt_add_card_classCGe n)
      hCGe_le f₂ (fun S₂ S₁ ↦ β S₁ S₂) hf₂_supp
      (fun S₂ hS₂sub hS₂card S₁ hS₁ ↦ ⟨hf₂_lo S₂ hS₂sub hS₂card S₁ hS₁,
        (hf₂_approx S₂ S₁ hS₂sub ((mem_smallDisjOddSubsets_iff.mp hS₁).1.trans Finset.sdiff_subset)
          hS₂card (mem_smallDisjOddSubsets_iff.mp hS₁).2
          (Finset.disjoint_of_subset_right (mem_smallDisjOddSubsets_iff.mp hS₁).1
            Finset.disjoint_sdiff)).2⟩)
      (fun S₂ hS₂sub hS₂card S₁ hS₁ ↦ by
        obtain ⟨hS₁sub, hS₁card⟩ := mem_smallDisjOddSubsets_iff.mp hS₁
        have hS₁odd := hS₁sub.trans Finset.sdiff_subset
        have hd := Finset.disjoint_of_subset_right hS₁sub Finset.disjoint_sdiff
        have hc := (hf₂_approx S₂ S₁ hS₂sub hS₁odd hS₂card hS₁card hd).1
        rw [jointOddWeight_comm] at hc
        have h := balancedPairCount_le_and_lo hS₁odd hS₂sub hS₁card hS₂card hd.symm
          (hf₁_approx S₁ S₂ hS₁odd hS₂sub hS₁card hS₂card hd.symm).1 hc
        exact ⟨h.2.1, by rw [jointOddWeight_comm]; exact h.2.2⟩)
      hnone_le halpha_half halpha_32 hn1

end

end Papers.arxiv_2203_06268
