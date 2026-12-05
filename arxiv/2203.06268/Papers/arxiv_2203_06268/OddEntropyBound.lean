module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_06268.Assignment
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.LowerBoundProcedure
public import Papers.arxiv_2203_06268.PrimeConstant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_06268.EntropyBound
import Papers.arxiv_2203_06268.UpperBound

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
# Odd-Prime Joint Entropy Identities and Bucket Factorial Bounds

This module proves the exact product identity for the joint odd-prime bucket weights
`Papers.arxiv_2203_06268.jointOddWeight` and the asymptotic Stirling/tail estimates for
small odd-prime buckets `classB` and `classC` in Section 3.2 (lines 458–460) of Ashwin Sah and
Mehtaab Sawhney, *Enumerating coprime permutations* (arXiv:2203.06268):

- **Odd-prime joint entropy product identity**:
  `Papers.arxiv_2203_06268.prod_jointOddWeight_rpow_neg_self`,
  `Papers.arxiv_2203_06268.prod_jointOddWeight_disjPairs_rpow_neg_self`, and
  `Papers.arxiv_2203_06268.prod_expectedWeightOdd_sq_mul_jointOddWeight`.
- **Stirling and tail bounds for odd-prime bucket factorials**:
  `Papers.arxiv_2203_06268.eventually_odd_weight_and_pair_budgets`,
  `Papers.arxiv_2203_06268.eventually_prod_card_classB_factorial_ge`, and
  `Papers.arxiv_2203_06268.eventually_prod_card_classC_factorial_ge`.

## Source correspondence

Formalizes the entropy and bucket factorial estimates in Section 3.2 (lines 458–460) of
`main.tex` (arXiv:2203.06268).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha

@[expose] public section

/-! ### Odd-Prime Joint Entropy Product Identity -/

/-- Local odd-prime joint entropy factor
$(1 - 2/p)^{-(1 - 2/p)} (1/p)^{-2/p}$ at an odd prime $p \ge 3$. -/
noncomputable def oddPrimeJointTerm (p : ℕ) : ℝ :=
  (1 - 2 / (p : ℝ)) ^ (-(1 - 2 / (p : ℝ))) * ((1 : ℝ) / p) ^ (-(2 / (p : ℝ)))

lemma oddPrimeJointTerm_def (p : ℕ) :
    oddPrimeJointTerm p =
      (1 - 2 / (p : ℝ)) ^ (-(1 - 2 / (p : ℝ))) * ((1 : ℝ) / p) ^ (-(2 / (p : ℝ))) := rfl

/-- The finset of disjoint pairs $(S_1, S_2)$ of subsets of $\mathcal{P}_W'(n)$. -/
noncomputable def disjPairs (n : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((oddPrimesW n).powerset ×ˢ (oddPrimesW n).powerset).filter (fun p ↦ Disjoint p.1 p.2)

lemma disjPairs_def (n : ℕ) :
    disjPairs n =
      ((oddPrimesW n).powerset ×ˢ (oddPrimesW n).powerset).filter (fun p ↦ Disjoint p.1 p.2) :=
  rfl

lemma mem_disjPairs {n : ℕ} {p : Finset ℕ × Finset ℕ} :
    p ∈ disjPairs n ↔ p.1 ⊆ oddPrimesW n ∧ p.2 ⊆ oddPrimesW n ∧ Disjoint p.1 p.2 := by
  simp [disjPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]

end

section OddEntropyAlgebra

private noncomputable def jointWeightOn (P S₁ S₂ : Finset ℕ) : ℝ :=
  (∏ p ∈ S₁, (1 : ℝ) / p) * (∏ p ∈ S₂, (1 : ℝ) / p) *
    (∏ p ∈ P \ (S₁ ∪ S₂), (1 - 2 / (p : ℝ)))

private lemma jointOddWeight_eq_jointWeightOn (n : ℕ) (S₁ S₂ : Finset ℕ) :
    jointOddWeight n S₁ S₂ = jointWeightOn (oddPrimesW n) S₁ S₂ := rfl

private lemma jointWeightOn_pos {P S₁ S₂ : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) : 0 < jointWeightOn P S₁ S₂ := by
  rw [jointWeightOn]
  refine mul_pos (mul_pos
    (Finset.prod_pos fun p hp ↦ one_div_pos.mpr (by have := hP p (hS₁ hp); positivity))
    (Finset.prod_pos fun p hp ↦ one_div_pos.mpr (by have := hP p (hS₂ hp); positivity)))
    (Finset.prod_pos fun p hp ↦ ?_)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p (Finset.mem_sdiff.mp hp).1
  linarith [(div_lt_one (by linarith)).mpr (by linarith : (2 : ℝ) < p)]

private lemma jointWeightOn_insert_ff {P S₁ S₂ : Finset ℕ} {q : ℕ}
    (hq : q ∉ P) (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) :
    jointWeightOn (insert q P) S₁ S₂ = (1 - 2 / (q : ℝ)) * jointWeightOn P S₁ S₂ := by
  have hq_not_u : ¬(q ∈ S₁ ∨ q ∈ S₂) := fun h ↦
    h.elim (fun h1 ↦ hq (hS₁ h1)) (fun h2 ↦ hq (hS₂ h2))
  have hsdiff : insert q P \ (S₁ ∪ S₂) = insert q (P \ (S₁ ∪ S₂)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    exact ⟨fun ⟨hx, hnx⟩ ↦ hx.elim Or.inl (fun hxP ↦ Or.inr ⟨hxP, hnx⟩),
      fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun hu ↦ hq_not_u (h ▸ hu)⟩)
        (fun ⟨hxP, hnx⟩ ↦ ⟨Or.inr hxP, hnx⟩)⟩
  have hq_not_sd : q ∉ P \ (S₁ ∪ S₂) := fun h ↦ hq (Finset.mem_sdiff.mp h).1
  rw [jointWeightOn, jointWeightOn, hsdiff, Finset.prod_insert hq_not_sd]; ring

private lemma jointWeightOn_insert_tf {P S₁ S₂ : Finset ℕ} {q : ℕ}
    (hq : q ∉ P) (hS₁ : S₁ ⊆ P) (_hS₂ : S₂ ⊆ P) :
    jointWeightOn (insert q P) (insert q S₁) S₂ = ((1 : ℝ) / q) * jointWeightOn P S₁ S₂ := by
  have hq1 : q ∉ S₁ := fun h ↦ hq (hS₁ h)
  have hsdiff : insert q P \ (insert q S₁ ∪ S₂) = P \ (S₁ ∪ S₂) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_left (fun h ↦ hnot (Or.inl (Or.inl h))),
        fun h ↦ hnot (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)⟩,
      fun ⟨hx, hnot⟩ ↦ ⟨Or.inr hx, fun h ↦ by
        rcases h with (rfl | h1) | h2
        · exact hq hx
        · exact hnot (Or.inl h1)
        · exact hnot (Or.inr h2)⟩⟩
  rw [jointWeightOn, jointWeightOn, Finset.prod_insert hq1, hsdiff]; ring

private lemma jointWeightOn_insert_ft {P S₁ S₂ : Finset ℕ} {q : ℕ}
    (hq : q ∉ P) (_hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) :
    jointWeightOn (insert q P) S₁ (insert q S₂) = ((1 : ℝ) / q) * jointWeightOn P S₁ S₂ := by
  have hq2 : q ∉ S₂ := fun h ↦ hq (hS₂ h)
  have hsdiff : insert q P \ (S₁ ∪ insert q S₂) = P \ (S₁ ∪ S₂) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_left (fun h ↦ hnot (Or.inr (Or.inl h))),
        fun h ↦ hnot (h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2)))⟩,
      fun ⟨hx, hnot⟩ ↦ ⟨Or.inr hx, fun h ↦ by
        rcases h with h1 | (rfl | h2)
        · exact hnot (Or.inl h1)
        · exact hq hx
        · exact hnot (Or.inr h2)⟩⟩
  rw [jointWeightOn, jointWeightOn, Finset.prod_insert hq2, hsdiff]; ring

private lemma sum_disjoint_pairs_insert {P : Finset ℕ} {q : ℕ} (hq : q ∉ P)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    ∑ S₁ ∈ (insert q P).powerset, ∑ S₂ ∈ (insert q P \ S₁).powerset, f S₁ S₂ =
      ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (P \ S₁).powerset,
        (f S₁ S₂ + f S₁ (insert q S₂) + f (insert q S₁) S₂) := by
  rw [Finset.sum_powerset_insert hq]
  have h1 : ∀ S₁ ∈ P.powerset,
      ∑ S₂ ∈ (insert q P \ S₁).powerset, f S₁ S₂ =
        ∑ S₂ ∈ (P \ S₁).powerset, (f S₁ S₂ + f S₁ (insert q S₂)) := fun S₁ hS₁ ↦ by
    have hq_not_s : q ∉ P \ S₁ := fun h ↦ hq (Finset.mem_sdiff.mp h).1
    have hsdiff : insert q P \ S₁ = insert q (P \ S₁) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hx, hnx⟩ ↦ hx.elim Or.inl (fun hxP ↦ Or.inr ⟨hxP, hnx⟩),
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun hS ↦ hq (h ▸ Finset.mem_powerset.mp hS₁ hS)⟩)
          (fun ⟨hxP, hnx⟩ ↦ ⟨Or.inr hxP, hnx⟩)⟩
    rw [hsdiff, Finset.sum_powerset_insert hq_not_s, ← Finset.sum_add_distrib]
  have h2 : ∀ S₁ ∈ P.powerset,
      ∑ S₂ ∈ (insert q P \ insert q S₁).powerset, f (insert q S₁) S₂ =
        ∑ S₂ ∈ (P \ S₁).powerset, f (insert q S₁) S₂ := fun S₁ _ ↦ by
    have hsdiff : insert q P \ insert q S₁ = P \ S₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hx, hnx⟩ ↦ ⟨hx.resolve_left (fun h ↦ hnx (Or.inl h)), fun h ↦ hnx (Or.inr h)⟩,
        fun ⟨hxP, hnx⟩ ↦ ⟨Or.inr hxP, fun h ↦ h.elim (fun hxq ↦ hq (hxq ▸ hxP)) hnx⟩⟩
    rw [hsdiff]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]

private lemma sum_jointWeightOn (P : Finset ℕ) :
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (P \ S₁).powerset, jointWeightOn P S₁ S₂ = 1 := by
  induction P using Finset.induction_on with
  | empty => simp [jointWeightOn]
  | insert q P hq ih =>
    rw [sum_disjoint_pairs_insert hq]
    have hterm : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ (P \ S₁).powerset,
        jointWeightOn (insert q P) S₁ S₂ + jointWeightOn (insert q P) S₁ (insert q S₂) +
          jointWeightOn (insert q P) (insert q S₁) S₂ = jointWeightOn P S₁ S₂ :=
      fun S₁ hS₁ S₂ hS₂ ↦ by
        have hS₁' := Finset.mem_powerset.mp hS₁
        have hS₂' := (Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset
        rw [jointWeightOn_insert_ff hq hS₁' hS₂', jointWeightOn_insert_ft hq hS₁' hS₂',
          jointWeightOn_insert_tf hq hS₁' hS₂']
        ring
    rw [Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ hterm S₁ hS₁ S₂ hS₂,
      ih]

private lemma sum_jointWeightOn_mul_log {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) :
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ (P \ S₁).powerset,
        jointWeightOn P S₁ S₂ * Real.log (jointWeightOn P S₁ S₂) =
      ∑ p ∈ P,
        ((1 - 2 / (p : ℝ)) * Real.log (1 - 2 / (p : ℝ)) +
          2 * ((1 / (p : ℝ)) * Real.log (1 / (p : ℝ)))) := by
  induction P using Finset.induction_on with
  | empty => simp [jointWeightOn]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, 3 ≤ p := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hP q (Finset.mem_insert_self q P)
    have hq_inv_pos : (0 : ℝ) < (1 : ℝ) / q := by positivity
    have hq_sub_pos : (0 : ℝ) < 1 - 2 / (q : ℝ) := by
      linarith [(div_lt_one (by linarith)).mpr (by linarith : (2 : ℝ) < q)]
    rw [sum_disjoint_pairs_insert hq, Finset.sum_insert hq]
    have hstep : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ (P \ S₁).powerset,
        jointWeightOn (insert q P) S₁ S₂ * Real.log (jointWeightOn (insert q P) S₁ S₂) +
          jointWeightOn (insert q P) S₁ (insert q S₂) *
            Real.log (jointWeightOn (insert q P) S₁ (insert q S₂)) +
          jointWeightOn (insert q P) (insert q S₁) S₂ *
            Real.log (jointWeightOn (insert q P) (insert q S₁) S₂) =
        ((1 - 2 / (q : ℝ)) * Real.log (1 - 2 / (q : ℝ)) +
            2 * ((1 / (q : ℝ)) * Real.log (1 / (q : ℝ)))) * jointWeightOn P S₁ S₂ +
          jointWeightOn P S₁ S₂ * Real.log (jointWeightOn P S₁ S₂) :=
      fun S₁ hS₁ S₂ hS₂ ↦ by
        have hS₁' := Finset.mem_powerset.mp hS₁
        have hS₂' := (Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset
        have hw_pos := jointWeightOn_pos hP' hS₁' hS₂'
        rw [jointWeightOn_insert_ff hq hS₁' hS₂', jointWeightOn_insert_ft hq hS₁' hS₂',
          jointWeightOn_insert_tf hq hS₁' hS₂',
          Real.log_mul hq_sub_pos.ne' hw_pos.ne', Real.log_mul hq_inv_pos.ne' hw_pos.ne']
        ring
    rw [Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ hstep S₁ hS₁ S₂ hS₂]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_jointWeightOn P, ih hP']
    ring

private lemma prod_disjPairs_eq (n : ℕ) (f : Finset ℕ → Finset ℕ → ℝ) :
    ∏ p ∈ disjPairs n, f p.1 p.2 =
      ∏ S₁ ∈ (oddPrimesW n).powerset, ∏ S₂ ∈ (oddPrimesW n \ S₁).powerset, f S₁ S₂ := by
  rw [disjPairs, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun S₁ _ ↦ ?_
  rw [← Finset.prod_filter]
  congr 1
  ext S₂
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  exact ⟨fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩, fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩⟩

private lemma prod_rpow_const {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end OddEntropyAlgebra

public section

/-- Exact product identity for `jointOddWeight` over all disjoint pairs
$S_1, S_2 \subseteq \mathcal{P}_W'(n)$:
$$\prod_{\substack{S_1, S_2 \subseteq \mathcal{P}_W'(n) \\ S_1 \cap S_2 = \emptyset}}
    \mathrm{jointOddWeight}(n, S_1, S_2)^{-\mathrm{jointOddWeight}(n, S_1, S_2)}
  = \prod_{p \in \mathcal{P}_W'(n)} (1 - 2/p)^{-(1 - 2/p)} (1/p)^{-2/p}.$$ -/
theorem prod_jointOddWeight_rpow_neg_self (n : ℕ) :
    ∏ S₁ ∈ (oddPrimesW n).powerset, ∏ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        (jointOddWeight n S₁ S₂) ^ (-jointOddWeight n S₁ S₂) =
      ∏ p ∈ oddPrimesW n, oddPrimeJointTerm p := by
  have hP : ∀ p ∈ oddPrimesW n, 3 ≤ p := fun p hp ↦ by
    have := (mem_oddPrimesW.mp hp).2.1; omega
  have hp_pos : ∀ p ∈ oddPrimesW n, (0 : ℝ) < 1 - 2 / (p : ℝ) ∧ (0 : ℝ) < (1 : ℝ) / p :=
    fun p hp ↦ by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
      exact ⟨by linarith [(div_lt_one (by linarith)).mpr (by linarith : (2 : ℝ) < p)],
        by positivity⟩
  simp_rw [jointOddWeight_eq_jointWeightOn]
  have hlhs_pos :
      0 < ∏ S₁ ∈ (oddPrimesW n).powerset, ∏ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        (jointWeightOn (oddPrimesW n) S₁ S₂) ^ (-jointWeightOn (oddPrimesW n) S₁ S₂) :=
    Finset.prod_pos fun S₁ hS₁ ↦ Finset.prod_pos fun S₂ hS₂ ↦
      Real.rpow_pos_of_pos (jointWeightOn_pos hP (Finset.mem_powerset.mp hS₁)
        ((Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset)) _
  have hrhs_pos : 0 < ∏ p ∈ oddPrimesW n, oddPrimeJointTerm p :=
    Finset.prod_pos fun p hp ↦ mul_pos
      (Real.rpow_pos_of_pos (hp_pos p hp).1 _) (Real.rpow_pos_of_pos (hp_pos p hp).2 _)
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
  congr 1
  simp only [oddPrimeJointTerm_def]
  rw [Real.log_prod fun S₁ hS₁ ↦ (Finset.prod_pos fun S₂ hS₂ ↦
        Real.rpow_pos_of_pos (jointWeightOn_pos hP (Finset.mem_powerset.mp hS₁)
          ((Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset)) _).ne',
      Real.log_prod fun p hp ↦ (mul_pos (Real.rpow_pos_of_pos (hp_pos p hp).1 _)
        (Real.rpow_pos_of_pos (hp_pos p hp).2 _)).ne']
  have hl : ∑ S₁ ∈ (oddPrimesW n).powerset,
      Real.log (∏ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        (jointWeightOn (oddPrimesW n) S₁ S₂) ^ (-jointWeightOn (oddPrimesW n) S₁ S₂)) =
      -(∑ S₁ ∈ (oddPrimesW n).powerset, ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        jointWeightOn (oddPrimesW n) S₁ S₂ * Real.log (jointWeightOn (oddPrimesW n) S₁ S₂)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
    rw [Real.log_prod fun S₂ hS₂ ↦ (Real.rpow_pos_of_pos (jointWeightOn_pos hP
          (Finset.mem_powerset.mp hS₁)
          ((Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset)) _).ne',
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
    rw [Real.log_rpow (jointWeightOn_pos hP (Finset.mem_powerset.mp hS₁)
      ((Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset))]
    ring
  have hr : ∑ p ∈ oddPrimesW n, Real.log (oddPrimeJointTerm p) =
      -(∑ p ∈ oddPrimesW n, ((1 - 2 / (p : ℝ)) * Real.log (1 - 2 / (p : ℝ)) +
        2 * ((1 / (p : ℝ)) * Real.log (1 / (p : ℝ))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [oddPrimeJointTerm_def,
      Real.log_mul (Real.rpow_pos_of_pos (hp_pos p hp).1 _).ne'
        (Real.rpow_pos_of_pos (hp_pos p hp).2 _).ne',
      Real.log_rpow (hp_pos p hp).1, Real.log_rpow (hp_pos p hp).2]
    ring
  simp only [oddPrimeJointTerm_def] at hr
  rw [hl, hr, sum_jointWeightOn_mul_log hP]

/-- Product identity for `jointOddWeight` over `disjPairs n`. -/
theorem prod_jointOddWeight_disjPairs_rpow_neg_self (n : ℕ) :
    ∏ p ∈ disjPairs n, (jointOddWeight n p.1 p.2) ^ (-jointOddWeight n p.1 p.2) =
      ∏ p ∈ oddPrimesW n, oddPrimeJointTerm p := by
  rw [prod_disjPairs_eq n (fun S₁ S₂ ↦ (jointOddWeight n S₁ S₂) ^ (-jointOddWeight n S₁ S₂)),
    prod_jointOddWeight_rpow_neg_self]

/-- Combining the squared odd-prime marginal product and the joint odd-prime entropy product
yields the truncated Euler product $\prod_{p \in \mathcal{P}_W'(n)} f(p)$. -/
theorem prod_expectedWeightOdd_sq_mul_jointOddWeight (n : ℕ) :
    (∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ 2 *
      (∏ S₁ ∈ (oddPrimesW n).powerset, ∏ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        (jointOddWeight n S₁ S₂) ^ (-jointOddWeight n S₁ S₂)) =
      ∏ p ∈ oddPrimesW n, coprimeConstFactor p := by
  rw [prod_expectedWeightOdd_rpow_self, prod_jointOddWeight_rpow_neg_self,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hmem := mem_oddPrimesW.mp hp
  exact coprimeConstFactor_eq_entropy_ratio hmem.1 (by have := hmem.2.1; omega)

end

/-! ### Stirling and Tail Bounds for Odd-Prime Buckets -/

section BucketStirlingHelpers

private lemma pow_div_exp_rpow_le_of_one_le_local {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a / Real.exp 1) ^ a ≤ (b / Real.exp 1) ^ b := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - x
  have hcont : ContinuousOn g (Set.Ici 1) := fun x hx ↦ by
    have hx_ne : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact (((continuousAt_id.mul (Real.continuousAt_log hx_ne)).sub
      continuousAt_id)).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivWithinAt g (Real.log x) (interior (Set.Ici (1 : ℝ))) x := fun x hx ↦ by
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt g (1 * Real.log x + x * x⁻¹ - 1) x := h1.sub (hasDerivAt_id x)
    exact (h2.congr_deriv (by field_simp [hx_pos.ne']; ring)).hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ Real.log x := fun x hx ↦ by
    rw [interior_Ici] at hx; exact Real.log_nonneg hx.le
  have hmono : MonotoneOn g (Set.Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hderiv hnonneg
  have hb : 1 ≤ b := ha.trans hab
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hrw : ∀ x : ℝ, 0 < x → (x / Real.exp 1) ^ x = Real.exp (g x) := fun x hx ↦ by
    rw [Real.rpow_def_of_pos (div_pos hx (Real.exp_pos 1)),
      Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
    simp only [g]; ring_nf
  rw [hrw a ha_pos, hrw b hb_pos, Real.exp_le_exp]
  exact hmono ha hb hab

end BucketStirlingHelpers

public section

/-- Tail weight bound for `expectedWeightOdd` on subsets of size at least $k(n)$. -/
theorem eventually_sum_expectedWeightOdd_ge_k_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (oddPrimesW n).powerset with paramK n ≤ S.card, expectedWeightOdd n S ≤
        2 * (paramAlpha n) ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_card_classB_approx, eventually_card_classBGe_le,
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 4]
    with n hB_ap hBGe halpha hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_le : paramAlpha n ≤ 1 / 4 := halpha
  have ha2 : (paramAlpha n) ^ 2 ≤ 1 / 16 := by
    have h1 : (paramAlpha n) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (paramAlpha_pos n).le ha_le 2
    linarith only [h1, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have hsum_part :
      (∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n, ((classB n S).card : ℝ)) +
        ((classBGe n).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_classB_lt_add_card_classBGe n
  have hsmall_le :
      ∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n, ((classB n S).card : ℝ) ≤
        (1 + (paramAlpha n) ^ 2) *
          ((n : ℝ) *
            ∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n, expectedWeightOdd n S) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    obtain ⟨hSpow, hScard⟩ := Finset.mem_filter.mp hS
    have habs := (abs_le.mp (hB_ap S hSpow hScard)).2
    linarith only [habs]
  have hsplit_w :
      (∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n, expectedWeightOdd n S) +
        (∑ S ∈ (oddPrimesW n).powerset with paramK n ≤ S.card, expectedWeightOdd n S) = 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (oddPrimesW n).powerset
      (fun S ↦ S.card < paramK n) (expectedWeightOdd n)
    simpa [not_lt, sum_expectedWeightOdd n] using h1
  set T := ∑ S ∈ (oddPrimesW n).powerset with paramK n ≤ S.card, expectedWeightOdd n S
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun S hS ↦
    expectedWeightOdd_nonneg (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hcomb : 1 ≤ (1 + (paramAlpha n) ^ 2) * (1 - T) + (paramAlpha n) ^ (1 / 2 : ℝ) := by
    have hmul : (n : ℝ) ≤ (1 + (paramAlpha n) ^ 2) * ((n : ℝ) * (1 - T)) +
        (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
      have heq : ∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n, expectedWeightOdd n S =
          1 - T := by linarith only [hsplit_w]
      rw [heq] at hsmall_le
      calc (n : ℝ) = (∑ S ∈ (oddPrimesW n).powerset with S.card < paramK n,
              ((classB n S).card : ℝ)) + ((classBGe n).card : ℝ) := hsum_part.symm
        _ ≤ (1 + (paramAlpha n) ^ 2) * ((n : ℝ) * (1 - T)) + ((classBGe n).card : ℝ) :=
            add_le_add_left hsmall_le _
        _ ≤ (1 + (paramAlpha n) ^ 2) * ((n : ℝ) * (1 - T)) +
              (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) :=
            add_le_add_right hBGe _
    have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
    have hrw1 : ((1 + (paramAlpha n) ^ 2) * ((n : ℝ) * (1 - T)) +
        (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ)) / (n : ℝ) =
        (1 + (paramAlpha n) ^ 2) * (1 - T) + (paramAlpha n) ^ (1 / 2 : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hrw1, div_self hn_pos.ne'] at hdiv
    exact hdiv
  have hT_le : (1 + (paramAlpha n) ^ 2) * T ≤
      (paramAlpha n) ^ (1 / 2 : ℝ) + (paramAlpha n) ^ 2 := by
    have hmul : (1 + (paramAlpha n) ^ 2) * (1 - T) =
        (1 + (paramAlpha n) ^ 2) - (1 + (paramAlpha n) ^ 2) * T := by ring
    linarith only [hcomb, hmul]
  have ha2_le_a12 : (paramAlpha n) ^ 2 ≤ (paramAlpha n) ^ (1 / 2 : ℝ) := by
    have h32_le : (paramAlpha n) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (paramAlpha_pos n).le (by linarith only [ha_le]) (by norm_num)
    calc (paramAlpha n) ^ 2
        = (paramAlpha n) ^ (3 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
      _ ≤ 1 * (paramAlpha n) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h32_le (Real.rpow_nonneg (paramAlpha_pos n).le _)
      _ = (paramAlpha n) ^ (1 / 2 : ℝ) := one_mul _
  have h1a2_pos : 0 < 1 + (paramAlpha n) ^ 2 := by positivity
  have hrhs_le : (paramAlpha n) ^ (1 / 2 : ℝ) + (paramAlpha n) ^ 2 ≤
      (1 + (paramAlpha n) ^ 2) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) := by
    have hnn : 0 ≤ (paramAlpha n) ^ 2 * (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) :=
      mul_nonneg (sq_nonneg _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (paramAlpha_pos n).le _))
    have hring : (1 + (paramAlpha n) ^ 2) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) =
        2 * (paramAlpha n) ^ (1 / 2 : ℝ) +
          (paramAlpha n) ^ 2 * (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) := by ring
    linarith only [ha2_le_a12, hnn, hring]
  exact le_of_mul_le_mul_left (hT_le.trans hrhs_le) h1a2_pos

/-- Quantitative lower bounds on single- and pair-bucket weights and parameter budgets. -/
theorem eventually_odd_weight_and_pair_budgets :
    ∀ᶠ n : ℕ in atTop,
      (∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        (1 : ℝ) ≤ (1 - (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightOdd n S)) ∧
      (∀ p ∈ disjSmallOddPairs n,
        (1 : ℝ) ≤ (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n p.1 p.2)) ∧
      (((disjSmallOddPairs n).card : ℝ) * Real.log (3 * ((n : ℝ) + 1)) ≤
        (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      (14 * (paramAlpha n) ^ (1 / 3 : ℝ) ≤ (paramW n) ^ (-(1 / 4 : ℝ))) ∧
      (16 * (paramW n) ^ (-(1 / 2 : ℝ)) ≤ (paramW n) ^ (-(1 / 4 : ℝ))) ∧
      (1 ≤ (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨c₁, hc₁, hW_c₁⟩ := eventually_prod_one_sub_inv_oddPrime_ge
  obtain ⟨c₂, hc₂, hW_c₂⟩ := eventually_prod_one_sub_two_inv_oddPrime_ge
  have hn116_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  have hn148_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 48 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 48)).comp tendsto_natCast_atTop_atTop
  have hn18_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_paramW_pow_paramK_le, eventually_paramAlpha_le_inv_paramW_pow,
    eventually_alpha_one_sixth_budgets, eventually_rpow_le_alpha_one_third,
    tendsto_paramW.eventually hW_c₁, tendsto_paramW.eventually hW_c₂,
    tendsto_paramW.eventually (eventually_ge_atTop (65536 : ℝ)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hn18_tend.eventually (eventually_ge_atTop (16 : ℝ)),
    hn116_tend.eventually (eventually_ge_atTop (max (1 / c₁) (1 / c₂))),
    hn148_tend.eventually (eventually_ge_atTop (16 : ℝ)),
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 16]
    with n hWk haW haBud haLb hprod1 hprod2 hW256 halpha hn18 hc12 hn148 hk1 hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hW_pos : 0 < paramW n := paramW_pos n
  have hW1 : (1 : ℝ) ≤ paramW n := one_le_paramW n
  have hW18 : paramW n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    (((by linarith only [hW1] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
      (pow_le_pow_right₀ (by linarith only [hW1]) (by omega))).trans hWk
  have hWk_inv : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := by
    have hpow : (paramW n) ^ paramK n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      ((pow_le_pow_left₀ hW_pos.le (by linarith only [hW1] : paramW n ≤ 2 * paramW n)
          (paramK n)).trans
        (pow_le_pow_right₀ (by linarith only [hW1]) (by omega))).trans hWk
    rw [inv_pow, Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (pow_pos hW_pos _) hpow
  have hlogW_le : Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h14 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hW_pos] at h14
    have hW14 : (paramW n) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
      calc (paramW n) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hW_pos.le hW18 (by norm_num)
        _ = (n : ℝ) ^ (1 / 32 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    calc Real.log (paramW n) ≤ 4 * (paramW n) ^ (1 / 4 : ℝ) := by linarith only [h14]
      _ ≤ (n : ℝ) ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 32 : ℝ) :=
          mul_le_mul (by linarith only [hn148]) hW14 (Real.rpow_nonneg hW_pos.le _) (by positivity)
      _ = (n : ℝ) ^ (5 / 96 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn1]) (by norm_num)
  have hc₁_lb : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c₁ / Real.log (paramW n) := by
    have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith only [hW256])
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hlogW_pos, one_mul]
    have h1 : 1 / c₁ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := (le_max_left _ _).trans hc12
    have h2 : 1 ≤ c₁ * (n : ℝ) ^ (1 / 16 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        ((one_div_le hc₁ (Real.rpow_pos_of_pos hn_pos _)).mp h1)
    calc Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := hlogW_le
      _ = 1 * (n : ℝ) ^ (1 / 16 : ℝ) := (one_mul _).symm
      _ ≤ (c₁ * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hn_pos _).le
      _ = c₁ * (((n : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ)) := by ring
      _ = c₁ * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hc₂_lb : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ c₂ / (Real.log (paramW n)) ^ 2 := by
    have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith only [hW256])
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (sq_pos_of_pos hlogW_pos), one_mul]
    have h1 : 1 / c₂ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := (le_max_right _ _).trans hc12
    have h2 : 1 ≤ c₂ * (n : ℝ) ^ (1 / 16 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        ((one_div_le hc₂ (Real.rpow_pos_of_pos hn_pos _)).mp h1)
    have hsq : (Real.log (paramW n)) ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Real.log (paramW n)) ^ 2 ≤ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hlogW_pos.le hlogW_le 2
        _ = (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h316 : (n : ℝ) ^ (3 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn1]) (by norm_num)
    calc (Real.log (paramW n)) ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hsq
      _ = 1 * (n : ℝ) ^ (1 / 8 : ℝ) := (one_mul _).symm
      _ ≤ (c₂ * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hn_pos _).le
      _ = c₂ * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = c₂ * (n : ℝ) ^ (3 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ c₂ * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h316 hc₂.le
  have hprod1_odd : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ oddPrimesW n, (1 - (1 : ℝ) / p) :=
    hc₁_lb.trans (by rw [oddPrimesW_def, primesW_def]; exact hprod1)
  have hprod2_odd : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∏ p ∈ oddPrimesW n, (1 - 2 / (p : ℝ)) :=
    hc₂_lb.trans (by rw [oddPrimesW_def, primesW_def]; exact hprod2)
  have ha2 : (paramAlpha n) ^ 2 ≤ 1 / 4 := by
    calc (paramAlpha n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (paramAlpha_pos n).le halpha 2
      _ = 1 / 4 := by norm_num
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS hScard
    rw [expectedWeightOdd_def]
    have h1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ S, (1 : ℝ) / p := by
      calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
        _ ≤ (paramW n)⁻¹ ^ S.card :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hScard.le
        _ = ∏ _p ∈ S, (paramW n)⁻¹ := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S, (1 : ℝ) / p :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
              rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                (mem_powerset.mp hS hp)).1.pos) (mem_oddPrimesW.mp (mem_powerset.mp hS hp)).2.2
    have h2 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p) := by
      refine hprod1_odd.trans ?_
      rw [← Finset.prod_sdiff (Finset.sdiff_subset : oddPrimesW n \ S ⊆ oddPrimesW n)]
      have h01 : ∀ p ∈ oddPrimesW n, 0 ≤ 1 - (1 : ℝ) / p := fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (mem_oddPrimesW.mp hp).1.one_le
        have hle1 : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith only [hp1])).mpr hp1
        linarith only [hle1]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ h01 p (Finset.sdiff_subset hp))
        ((Finset.prod_le_prod₀ (fun p hp ↦ h01 p (Finset.sdiff_subset hp))
          (fun p _ ↦ sub_le_self _ (by positivity))).trans_eq Finset.prod_const_one)
    have hw : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p)) := by
      calc (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hn34_ge : (4 / 3 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h4 : (4 / 3 : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
        calc (256 / 81 : ℝ) ≤ (16 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn16R 3
      by_contra hlt; push Not at hlt
      linarith only [h4, pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)]
    calc (1 : ℝ) = (3 / 4 : ℝ) * (4 / 3 : ℝ) := by norm_num
      _ ≤ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hn34_ge (by norm_num)
      _ = (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (1 - (paramAlpha n) ^ 2) * ((n : ℝ) *
            ((∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p)))) :=
          mul_le_mul (by linarith only [ha2]) (mul_le_mul_of_nonneg_left hw hn_pos.le)
            (mul_nonneg hn_pos.le (Real.rpow_pos_of_pos hn_pos _).le) (by linarith only [ha2])
  · intro p hp
    obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, _⟩ := mem_disjSmallOddPairs.mp hp
    rw [jointOddWeight_def]
    have h1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ q ∈ p.1, (1 : ℝ) / q := by
      calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
        _ ≤ (paramW n)⁻¹ ^ p.1.card :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hS₁card.le
        _ = ∏ _q ∈ p.1, (paramW n)⁻¹ := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ p.1, (1 : ℝ) / q :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ by
              rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                (hS₁sub hq)).1.pos) (mem_oddPrimesW.mp (hS₁sub hq)).2.2
    have h2 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ q ∈ p.2, (1 : ℝ) / q := by
      calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
        _ ≤ (paramW n)⁻¹ ^ p.2.card :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hS₂card.le
        _ = ∏ _q ∈ p.2, (paramW n)⁻¹ := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ p.2, (1 : ℝ) / q :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ by
              rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                (hS₂sub hq)).1.pos) (mem_oddPrimesW.mp (hS₂sub hq)).2.2
    have h3 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∏ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (1 - 2 / (q : ℝ)) := by
      refine hprod2_odd.trans ?_
      rw [← Finset.prod_sdiff (Finset.sdiff_subset : oddPrimesW n \ (p.1 ∪ p.2) ⊆ oddPrimesW n)]
      have h01 : ∀ q ∈ oddPrimesW n, 0 ≤ 1 - 2 / (q : ℝ) := fun q hq ↦ by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (by have := (mem_oddPrimesW.mp hq).2.1; omega : 3 ≤ q)
        have hlt1 : 2 / (q : ℝ) < 1 :=
          (div_lt_one (by linarith only [hq3])).mpr (by linarith only [hq3])
        linarith only [hlt1]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun q hq ↦ h01 q (Finset.sdiff_subset hq))
        ((Finset.prod_le_prod₀ (fun q hq ↦ h01 q (Finset.sdiff_subset hq))
          (fun q _ ↦ sub_le_self _ (by positivity))).trans_eq Finset.prod_const_one)
    have hjw : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (∏ q ∈ p.1, (1 : ℝ) / q) * (∏ q ∈ p.2, (1 : ℝ) / q) *
          (∏ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (1 - 2 / (q : ℝ))) := by
      calc (n : ℝ) ^ (-(1 / 2 : ℝ))
          = ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
    have hn12_ge : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (2 : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
        omega
      by_contra hlt; push Not at hlt
      linarith only [hsq, pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)]
    calc (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hn12_ge (by norm_num)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * _) :=
          mul_le_mul (by linarith only [ha2]) (mul_le_mul_of_nonneg_left hjw hn_pos.le)
            (mul_nonneg hn_pos.le (Real.rpow_pos_of_pos hn_pos _).le) (by linarith only [ha2])
  · have hd_card : ((disjSmallOddPairs n).card : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hnat : (disjSmallOddPairs n).card ≤ (smallOddSubsets n).card ^ 2 := by
        rw [sq, ← Finset.card_product]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have h1 : ((disjSmallOddPairs n).card : ℝ) ≤ ((smallOddSubsets n).card : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have h2_le_5 : (2 * paramW n) ^ (2 * paramK n) ≤ (2 * paramW n) ^ (5 * paramK n) :=
        pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 * paramW n by linarith only [hW1])
          (Nat.mul_le_mul_right (paramK n) (by omega : 2 ≤ 5))
      calc ((disjSmallOddPairs n).card : ℝ)
          ≤ ((smallOddSubsets n).card : ℝ) ^ 2 := h1
        _ ≤ ((2 * paramW n) ^ paramK n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (card_oddPrimesW_powerset_lt_k_le n) 2
        _ = (2 * paramW n) ^ (2 * paramK n) := by ring
        _ ≤ (2 * paramW n) ^ (5 * paramK n) := h2_le_5
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hWk
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hn1]) (by norm_num)
    have hlog3n1 : Real.log (3 * ((n : ℝ) + 1)) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hle := Real.log_le_log (by positivity)
        (by linarith only [hn16R] : 3 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ))
      have hsub1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (4 * (n : ℝ)) ^ (1 / 2 : ℝ))
      have hlog4n : Real.log (4 * (n : ℝ)) = 2 * Real.log ((4 * (n : ℝ)) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]; ring
      have h4_eq : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hn_pos.le,
          show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num]
      linarith only [hle, hsub1, hlog4n, h4_eq]
    have hmul34 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hsplit78 : (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hn_alpha_lb : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
      calc (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left haLb hn_pos.le
    have h34_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    calc ((disjSmallOddPairs n).card : ℝ) * Real.log (3 * ((n : ℝ) + 1))
        ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hd_card hlog3n1 (Real.log_nonneg (by linarith only [hn16R])) (by positivity)
      _ = 4 * (n : ℝ) ^ (3 / 4 : ℝ) := by
          calc (n : ℝ) ^ (1 / 4 : ℝ) * (4 * (n : ℝ) ^ (1 / 2 : ℝ))
              = 4 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = 4 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hmul34]
      _ ≤ ((1 / 4 : ℝ) * 16) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith only [h34_pos]
      _ ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn18 (by norm_num)) h34_pos.le
      _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := by rw [← hsplit78]
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_alpha_lb (by norm_num)
  · have h6_le_8 : (paramW n)⁻¹ ^ 8 ≤ (paramW n)⁻¹ ^ 6 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) (by omega)
    have ha13_le : (paramAlpha n) ^ (1 / 3 : ℝ) ≤ (paramW n)⁻¹ ^ 2 := by
      have hcubed : ((paramAlpha n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((paramW n)⁻¹ ^ 2) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((paramAlpha n) ^ (1 / 3 : ℝ)),
          ← Real.rpow_mul (paramAlpha_pos n).le]
        norm_num; calc paramAlpha n ≤ (paramW n)⁻¹ ^ 8 := haW
          _ ≤ (paramW n)⁻¹ ^ 6 := h6_le_8
          _ = ((paramW n ^ 2) ^ 3)⁻¹ := by rw [← inv_pow, ← inv_pow]; ring
      by_contra hlt; push Not at hlt
      linarith only [hcubed, pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)]
    have hW14_ge : (4 : ℝ) ≤ (paramW n) ^ (1 / 4 : ℝ) := by
      have h4 : (4 : ℝ) ^ (4 : ℕ) ≤ ((paramW n) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((paramW n) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hW_pos.le]; norm_num
        linarith only [hW256]
      by_contra hlt; push Not at hlt
      linarith only [h4, pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)]
    have hW74_ge : (14 : ℝ) ≤ (paramW n) ^ (7 / 4 : ℝ) := by
      calc (14 : ℝ) ≤ (4 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ ((paramW n) ^ (1 / 4 : ℝ)) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hW14_ge 7
        _ = (paramW n) ^ (7 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((paramW n) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hW_pos.le]; norm_num
    rw [Real.rpow_neg hW_pos.le]
    calc 14 * (paramAlpha n) ^ (1 / 3 : ℝ)
        ≤ 14 * (paramW n)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left ha13_le (by norm_num)
      _ ≤ (paramW n) ^ (7 / 4 : ℝ) * ((paramW n) ^ 2)⁻¹ := by
          rw [inv_pow]; exact mul_le_mul_of_nonneg_right hW74_ge (by positivity)
      _ = ((paramW n) ^ (1 / 4 : ℝ))⁻¹ := by
          rw [← div_eq_mul_inv, ← one_div,
            div_eq_div_iff (pow_pos hW_pos 2).ne' (Real.rpow_pos_of_pos hW_pos _).ne', one_mul]
          rw [← Real.rpow_add hW_pos]; norm_num
  · have hW14_ge : (16 : ℝ) ≤ (paramW n) ^ (1 / 4 : ℝ) := by
      have h4 : (16 : ℝ) ^ (4 : ℕ) ≤ ((paramW n) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((paramW n) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hW_pos.le]; norm_num
        linarith only [hW256]
      by_contra hlt; push Not at hlt
      linarith only [h4, pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)]
    have hposW12 : 0 < (paramW n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hW_pos _
    have hposW14 : 0 < (paramW n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hW_pos _
    rw [Real.rpow_neg hW_pos.le, Real.rpow_neg hW_pos.le,
      show 16 * ((paramW n) ^ (1 / 2 : ℝ))⁻¹ = 16 / (paramW n) ^ (1 / 2 : ℝ) by ring,
      div_le_iff₀ hposW12, inv_mul_eq_div, le_div_iff₀ hposW14]
    calc 16 * (paramW n) ^ (1 / 4 : ℝ)
        ≤ (paramW n) ^ (1 / 4 : ℝ) * (paramW n) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hW14_ge hposW14.le
      _ = (paramW n) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
  · have hW14_le : (paramW n) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
      have h132 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (n : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 32 : ℝ) ≤ 1)
        simpa [Real.rpow_one] using h
      calc (paramW n) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hW_pos.le hW18 (by norm_num)
        _ = (n : ℝ) ^ (1 / 32 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) := h132
    have hposW14 : 0 < (paramW n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hW_pos _
    rw [Real.rpow_neg hW_pos.le, ← div_eq_mul_inv, one_le_div hposW14]
    exact hW14_le

end

section SharedBucketFactorial

attribute [local irreducible] smallOddSubsets

private lemma eventually_prod_card_bucket_factorial_ge
    (bucket : ℕ → Finset ℕ → Finset ℕ)
    (happrox : ∀ᶠ n : ℕ in atTop, ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
      |((bucket n S).card : ℝ) - (n : ℝ) * expectedWeightOdd n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightOdd n S)) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n *
          (∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ n ≤
        ((∏ S ∈ smallOddSubsets n, (bucket n S).card.factorial : ℕ) : ℝ) := by
  filter_upwards [happrox, eventually_sum_expectedWeightOdd_ge_k_le,
    eventually_alpha_one_sixth_budgets, eventually_odd_weight_and_pair_budgets,
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 4]
    with n hB_ap htail haBud hoddBud halpha hn4
  obtain ⟨hbud1, hbud2, _, _, hbud5, _⟩ := haBud
  obtain ⟨hw1, _, _, _, _, _⟩ := hoddBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set a2 : ℝ := (paramAlpha n) ^ 2
  have ha2_nn : 0 ≤ a2 := sq_nonneg _
  have ha2_le : a2 ≤ 1 / 4 := by
    dsimp only [a2]
    calc (paramAlpha n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (paramAlpha_pos n).le halpha 2
      _ = 1 / 4 := by norm_num
  have hterm : ∀ S ∈ smallOddSubsets n,
      Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) * ((n : ℝ) * expectedWeightOdd n S))) *
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) ≤
      ((bucket n S).card.factorial : ℝ) := fun S hS ↦ by
    obtain ⟨hSsub, hScard⟩ := mem_smallOddSubsets.mp hS
    have hw_pos : 0 < expectedWeightOdd n S := expectedWeightOdd_pos hSsub
    have hw_le1 : expectedWeightOdd n S ≤ 1 :=
      (expectedWeightOdd_eq_primeClassWeight n S).trans_le
        (primeClassWeight_le_one (fun _ hp ↦ (mem_oddPrimesW.mp hp).1.one_lt) hSsub)
    set x : ℝ := (n : ℝ) * expectedWeightOdd n S
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_le_n : x ≤ (n : ℝ) := by
      dsimp only [x]
      calc (n : ℝ) * expectedWeightOdd n S ≤ (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hw_le1 hn_pos.le
        _ = (n : ℝ) := mul_one _
    have hcard_ge : (1 - a2) * x ≤ ((bucket n S).card : ℝ) := by
      have habs := (abs_le.mp (hB_ap S (mem_powerset.mpr hSsub) hScard)).1
      dsimp only [a2, x]; linarith only [habs]
    have h1_le : (1 : ℝ) ≤ (1 - a2) * x := hw1 S (mem_powerset.mpr hSsub) hScard
    have hfac : (((1 - a2) * x) / Real.exp 1) ^ ((1 - a2) * x) ≤
        ((bucket n S).card.factorial : ℝ) := by
      refine (pow_div_exp_rpow_le_of_one_le_local h1_le hcard_ge).trans ?_
      rw [Real.rpow_natCast]; exact pow_div_exp_le_factorial (bucket n S).card
    have h1a2_pos : 0 < 1 - a2 := by linarith only [ha2_le]
    have hexpand : (((1 - a2) * x) / Real.exp 1) ^ ((1 - a2) * x) =
        (1 - a2) ^ ((1 - a2) * x) * ((x / Real.exp 1) ^ (-a2 * x)) *
          ((x / Real.exp 1) ^ x) := by
      rw [show ((1 - a2) * x) / Real.exp 1 = (1 - a2) * (x / Real.exp 1) by ring,
        Real.mul_rpow h1a2_pos.le (by positivity),
        show (1 - a2) * x = (-a2 * x) + x by ring,
        Real.rpow_add (by positivity : 0 < x / Real.exp 1)]
      ring
    have hf1 : Real.exp (-2 * a2 * x) ≤ (1 - a2) ^ ((1 - a2) * x) := by
      have h1 : (1 - a2) ^ x ≤ (1 - a2) ^ ((1 - a2) * x) := by
        refine Real.rpow_le_rpow_of_exponent_ge h1a2_pos (by linarith only [ha2_nn]) ?_
        calc (1 - a2) * x ≤ 1 * x :=
              mul_le_mul_of_nonneg_right (by linarith only [ha2_nn]) hx_pos.le
          _ = x := one_mul _
      have h2 : Real.exp (-2 * a2) ≤ 1 - a2 := by
        have hlog : Real.log ((1 - a2)⁻¹) ≤ (1 - a2)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1a2_pos)
        rw [Real.log_inv] at hlog
        have h2a2 : 2 * a2 ^ 2 ≤ a2 := by
          calc 2 * a2 ^ 2 = (2 * a2) * a2 := by ring
            _ ≤ 1 * a2 := mul_le_mul_of_nonneg_right (by linarith only [ha2_le]) ha2_nn
            _ = a2 := one_mul _
        have hinv : (1 - a2)⁻¹ - 1 ≤ 2 * a2 := by
          rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ h1a2_pos]
          have hring : (1 + 2 * a2) * (1 - a2) = 1 + a2 - 2 * a2 ^ 2 := by ring
          linarith only [h2a2, hring]
        simpa [Real.exp_log h1a2_pos] using
          Real.exp_le_exp.mpr (by linarith only [hlog, hinv] : -2 * a2 ≤ Real.log (1 - a2))
      calc Real.exp (-2 * a2 * x) = (Real.exp (-2 * a2)) ^ x := by rw [← Real.exp_mul]
        _ ≤ (1 - a2) ^ x := Real.rpow_le_rpow (Real.exp_pos _).le h2 hx_pos.le
        _ ≤ (1 - a2) ^ ((1 - a2) * x) := h1
    have hf2 : Real.exp (-(a2 * Real.log (n : ℝ)) * x) ≤ (x / Real.exp 1) ^ (-a2 * x) := by
      have hx_div_le : x / Real.exp 1 ≤ (n : ℝ) :=
        (div_le_self hx_pos.le (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans hx_le_n
      have hnonpos : -a2 * x ≤ 0 := by
        have : 0 ≤ a2 * x := mul_nonneg ha2_nn hx_pos.le
        linarith only [this]
      calc Real.exp (-(a2 * Real.log (n : ℝ)) * x) = (n : ℝ) ^ (-a2 * x) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
        _ ≤ (x / Real.exp 1) ^ (-a2 * x) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx_div_le hnonpos
    calc Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) * x)) * (x / Real.exp 1) ^ x
        = (Real.exp (-2 * a2 * x) * Real.exp (-(a2 * Real.log (n : ℝ)) * x)) *
            (x / Real.exp 1) ^ x := by
          rw [← Real.exp_add]; congr 1; ring_nf
      _ ≤ ((1 - a2) ^ ((1 - a2) * x) * (x / Real.exp 1) ^ (-a2 * x)) *
            (x / Real.exp 1) ^ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hf1 hf2 (Real.exp_pos _).le (Real.rpow_nonneg h1a2_pos.le _))
            (Real.rpow_nonneg (by positivity) _)
      _ = (((1 - a2) * x) / Real.exp 1) ^ ((1 - a2) * x) := hexpand.symm
      _ ≤ ((bucket n S).card.factorial : ℝ) := hfac
  have hprod_sub :
      Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) *
          ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S)) *
        ∏ S ∈ smallOddSubsets n,
          (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) ≤
      ((∏ S ∈ smallOddSubsets n, (bucket n S).card.factorial : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun S hS ↦ mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (div_nonneg (mul_nonneg hn_pos.le
        (expectedWeightOdd_nonneg (mem_smallOddSubsets.mp hS).1)) (Real.exp_pos 1).le) _)) hterm
  have hsum_x_le : ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S ≤ (n : ℝ) := by
    rw [← Finset.mul_sum]
    have hsub : ∑ S ∈ smallOddSubsets n, expectedWeightOdd n S ≤ 1 := by
      have hsub_small : smallOddSubsets n ⊆ (oddPrimesW n).powerset := by
        rw [smallOddSubsets_def]; exact Finset.filter_subset _ _
      calc ∑ S ∈ smallOddSubsets n, expectedWeightOdd n S
          ≤ ∑ S ∈ (oddPrimesW n).powerset, expectedWeightOdd n S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_small
              fun S hS _ ↦ expectedWeightOdd_nonneg (mem_powerset.mp hS)
        _ = 1 := sum_expectedWeightOdd n
    calc (n : ℝ) * ∑ S ∈ smallOddSubsets n, expectedWeightOdd n S
        ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hfull_eq :
      ∏ S ∈ (oddPrimesW n).powerset,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) =
      ((n : ℝ) / Real.exp 1) ^ n *
        (∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ n := by
    have hsplit_term : ∀ S ∈ (oddPrimesW n).powerset,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) =
          ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) *
            ((expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ (n : ℝ) := fun S hS ↦ by
      have hw := expectedWeightOdd_pos (mem_powerset.mp hS)
      rw [show ((n : ℝ) * expectedWeightOdd n S) / Real.exp 1 =
            ((n : ℝ) / Real.exp 1) * expectedWeightOdd n S by ring,
        Real.mul_rpow (by positivity) hw.le, ← Real.rpow_mul hw.le,
        mul_comm (expectedWeightOdd n S) (n : ℝ)]
    rw [Finset.prod_congr rfl hsplit_term, Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_pos (by positivity : 0 < (n : ℝ) / Real.exp 1),
      ← Finset.mul_sum, sum_expectedWeightOdd n, mul_one, Real.rpow_natCast,
      ← Real.rpow_natCast (∏ S ∈ (oddPrimesW n).powerset,
        (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) n,
      prod_rpow_const _ _ (fun S hS ↦ Real.rpow_nonneg
        (expectedWeightOdd_nonneg (mem_powerset.mp hS)) _) _]
  have htail_prod :
      ∏ S ∈ (oddPrimesW n).powerset with ¬ S.card < paramK n,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) ≤
      Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
    have hle_n : ∀ S ∈ (oddPrimesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n),
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) ≤
          Real.exp ((n : ℝ) * expectedWeightOdd n S * Real.log (n : ℝ)) := fun S hS ↦ by
      have hSsub := mem_powerset.mp (mem_filter.mp hS).1
      have hw_pos := expectedWeightOdd_pos hSsub
      have hw_le1 : expectedWeightOdd n S ≤ 1 :=
        (expectedWeightOdd_eq_primeClassWeight n S).trans_le
          (primeClassWeight_le_one (fun _ hp ↦ (mem_oddPrimesW.mp hp).1.one_lt) hSsub)
      have hbase_le : ((n : ℝ) * expectedWeightOdd n S) / Real.exp 1 ≤ (n : ℝ) := by
        have h1 : (n : ℝ) * expectedWeightOdd n S ≤ (n : ℝ) := by
          calc (n : ℝ) * expectedWeightOdd n S ≤ (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hw_le1 hn_pos.le
            _ = (n : ℝ) := mul_one _
        exact (div_le_self (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans h1
      calc (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S)
          ≤ (n : ℝ) ^ ((n : ℝ) * expectedWeightOdd n S) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
        _ = Real.exp ((n : ℝ) * expectedWeightOdd n S * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have hnonneg_term : ∀ S ∈ (oddPrimesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n),
        0 ≤ (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^
          ((n : ℝ) * expectedWeightOdd n S) := fun S hS ↦
      Real.rpow_nonneg (div_nonneg (mul_nonneg hn_pos.le
        (expectedWeightOdd_nonneg (mem_powerset.mp (mem_filter.mp hS).1)))
        (Real.exp_pos 1).le) _
    refine (Finset.prod_le_prod₀ hnonneg_term hle_n).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_eq :
        ∑ S ∈ (oddPrimesW n).powerset with ¬ S.card < paramK n,
          (n : ℝ) * expectedWeightOdd n S * Real.log (n : ℝ) =
        ((n : ℝ) * Real.log (n : ℝ)) *
          ∑ S ∈ (oddPrimesW n).powerset with paramK n ≤ S.card, expectedWeightOdd n S := by
      have hfilt : (oddPrimesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n) =
          (oddPrimesW n).powerset.filter (fun S ↦ paramK n ≤ S.card) := by
        ext S; simp only [Finset.mem_filter, not_lt]
      rw [hfilt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    calc ((n : ℝ) * Real.log (n : ℝ)) *
          ∑ S ∈ (oddPrimesW n).powerset with paramK n ≤ S.card, expectedWeightOdd n S
        ≤ ((n : ℝ) * Real.log (n : ℝ)) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (mul_nonneg hn_pos.le (Real.log_nonneg hn1))
      _ = 2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by ring
  have hsplit_full :
      (∏ S ∈ smallOddSubsets n,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S)) *
      (∏ S ∈ (oddPrimesW n).powerset with ¬ S.card < paramK n,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S)) =
      ∏ S ∈ (oddPrimesW n).powerset,
        (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) := by
    rw [smallOddSubsets_def]
    exact Finset.prod_filter_mul_prod_filter_not _ _ _
  have hbud_sum :
      (2 * a2 + a2 * Real.log (n : ℝ)) * (n : ℝ) +
        2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have h1 : (2 * a2) * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
      calc (2 * a2) * (n : ℝ) = (2 * (paramAlpha n) ^ 2) * (n : ℝ) := rfl
        _ ≤ ((1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hbud1 hn_pos.le
        _ = (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring
    have h2 : (a2 * Real.log (n : ℝ)) * (n : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
      calc (a2 * Real.log (n : ℝ)) * (n : ℝ) =
            ((paramAlpha n) ^ 2 * Real.log (n : ℝ)) * (n : ℝ) := rfl
        _ ≤ ((1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hbud2 hn_pos.le
        _ = (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring
    have h3 : 2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
      calc 2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) =
            (n : ℝ) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hbud5 hn_pos.le
    have hnn : 0 ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
      mul_nonneg hn_pos.le (Real.rpow_nonneg (paramAlpha_pos n).le _)
    calc (2 * a2 + a2 * Real.log (n : ℝ)) * (n : ℝ) +
            2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)
        = ((2 * a2) * (n : ℝ) + (a2 * Real.log (n : ℝ)) * (n : ℝ)) +
            2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) +
            (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) +
            (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ 2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by linarith only [hnn]
  have hsmall_ge :
      Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
        (((n : ℝ) / Real.exp 1) ^ n *
          (∏ S ∈ (oddPrimesW n).powerset,
            (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ n) ≤
      Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) *
          ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S)) *
        ∏ S ∈ smallOddSubsets n,
          (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^ ((n : ℝ) * expectedWeightOdd n S) := by
    rw [← hfull_eq, ← hsplit_full]
    have h1 : Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) *
          ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S)) *
        (Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
      have hmul : (2 * a2 + a2 * Real.log (n : ℝ)) *
          ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S ≤
          (2 * a2 + a2 * Real.log (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_x_le
          (add_nonneg (by positivity) (mul_nonneg ha2_nn (Real.log_nonneg hn1)))
      linarith only [hmul, hbud_sum]
    have hsmall_prod_nn :
        0 ≤ ∏ S ∈ smallOddSubsets n,
          (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^
            ((n : ℝ) * expectedWeightOdd n S) :=
      Finset.prod_nonneg fun S hS ↦ Real.rpow_nonneg
        (div_nonneg (mul_nonneg hn_pos.le
          (expectedWeightOdd_nonneg (mem_smallOddSubsets.mp hS).1))
          (Real.exp_pos 1).le) _
    have htail_prod_nn :
        0 ≤ ∏ S ∈ (oddPrimesW n).powerset with ¬ S.card < paramK n,
          (((n : ℝ) * expectedWeightOdd n S) / Real.exp 1) ^
            ((n : ℝ) * expectedWeightOdd n S) :=
      Finset.prod_nonneg fun S hS ↦ Real.rpow_nonneg
        (div_nonneg (mul_nonneg hn_pos.le
          (expectedWeightOdd_nonneg (mem_powerset.mp (mem_filter.mp hS).1)))
          (Real.exp_pos 1).le) _
    calc Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((∏ S ∈ smallOddSubsets n, _) *
            (∏ S ∈ (oddPrimesW n).powerset with ¬ S.card < paramK n, _))
        ≤ (Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) *
              ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S)) *
            (Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)))⁻¹) *
          ((∏ S ∈ smallOddSubsets n, _) *
            Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left htail_prod hsmall_prod_nn)
            (mul_nonneg hsmall_prod_nn htail_prod_nn) (by positivity)
      _ = Real.exp (-((2 * a2 + a2 * Real.log (n : ℝ)) *
              ∑ S ∈ smallOddSubsets n, (n : ℝ) * expectedWeightOdd n S)) *
            ∏ S ∈ smallOddSubsets n, _ := by
          rw [mul_assoc, ← mul_assoc (Real.exp _)⁻¹ (∏ S ∈ smallOddSubsets n, _) _,
            mul_comm (Real.exp _)⁻¹ (∏ S ∈ smallOddSubsets n, _),
            mul_assoc (∏ S ∈ smallOddSubsets n, _) _ _,
            inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  simpa only [mul_assoc] using hsmall_ge.trans hprod_sub

end SharedBucketFactorial

public section

/-- Stirling lower bound for the product of factorials of small `classB` buckets. -/
theorem eventually_prod_card_classB_factorial_ge :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n *
          (∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ n ≤
        ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) :=
  eventually_prod_card_bucket_factorial_ge classB eventually_card_classB_approx

/-- Stirling lower bound for the product of factorials of small `classC` buckets. -/
theorem eventually_prod_card_classC_factorial_ge :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n *
          (∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)) ^ n ≤
        ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) :=
  eventually_prod_card_bucket_factorial_ge classC eventually_card_classC_approx

end

end Papers.arxiv_2203_06268
