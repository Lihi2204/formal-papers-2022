module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sample Rank Ordering and Spearman's Rank Correlation Coefficient

This module develops finite-sample descending ranks, tie-averaged midranks, sample Pearson
correlation, and Spearman's rank correlation coefficient $\rho = 1 - \frac{6\sum d_i^2}{n(n^2-1)}$
used in Section 3 (`Network_DEA_Crisp.tex:448, 503`) to compare the two-stage relational network
DEA rankings ($E_k$) and conventional CCR DEA rankings ($E_k^{\mathrm{CCR}}$).

## Main declarations

- `Papers.«arxiv-2206.01561».rankDesc`, `Papers.«arxiv-2206.01561».midrankDesc`: descending rank
  (`1` for the largest score) and tie-averaged descending midrank on `Fin n → ℝ`.
- `Papers.«arxiv-2206.01561».spearmanRhoFromRanks`, `Papers.«arxiv-2206.01561».spearmanRankCorr`:
  Spearman's rank correlation formula $\rho = 1 - \frac{6 \sum (r_1(j) - r_2(j))^2}{n(n^2 - 1)}$.
- `Papers.«arxiv-2206.01561».pearsonCorrVec`: sample Pearson correlation of two vectors on `Fin n`.
- `Papers.«arxiv-2206.01561».pearsonCorrVec_eq_pearsonCorr_uniformOfFinset`,
  `Papers.«arxiv-2206.01561».spearmanRhoFromRanks_eq_pearsonCorr_uniformOfFinset_of_perm`,
  `Papers.«arxiv-2206.01561».spearmanRankCorr_eq_pearsonCorr_uniformOfFinset_of_injective`:
  bridge to `ProbabilityTheory.pearsonCorr` under the uniform probability measure on `Fin n`.
- `Papers.«arxiv-2206.01561».midrankDesc_eq_rankDesc_of_injective`,
  `Papers.«arxiv-2206.01561».spearmanRhoFromRanks_eq_pearsonCorrVec_of_perm`,
  `Papers.«arxiv-2206.01561».abs_spearmanRhoFromRanks_le_one_of_perm`,
  `Papers.«arxiv-2206.01561».abs_spearmanRankCorr_le_one_of_injective`,
  `Papers.«arxiv-2206.01561».spearmanRhoFromRanks_eq_one_iff`: equivalence with Pearson correlation
  on untied rankings, $[-1, 1]$ range bounds, and rank-identity characterization.

## Source correspondence

- Section 3 (`Network_DEA_Crisp.tex:393, 448, 453`) and Section 4 (`Network_DEA_Crisp.tex:503`):
  ranking by efficiency scores and Spearman's rank correlation $\rho$ between $E_k$ and
  $E_k^{\mathrm{CCR}}$.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

section Ranks

/-- Descending strict rank on `Fin n → ℝ`: `1` plus the number of strictly larger entries. -/
noncomputable def rankDesc {n : ℕ} (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  1 + ((Finset.univ.filter fun j ↦ f k < f j).card : ℝ)

lemma rankDesc_def {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    rankDesc f k = 1 + ((Finset.univ.filter fun j ↦ f k < f j).card : ℝ) := rfl

/-- Tie-averaged descending midrank on `Fin n → ℝ`. -/
noncomputable def midrankDesc {n : ℕ} (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 + ((Finset.univ.filter fun j ↦ f k < f j).card : ℝ) +
    ((Finset.univ.filter fun j ↦ f k ≤ f j).card : ℝ)) / 2

lemma midrankDesc_def {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    midrankDesc f k = (1 + ((Finset.univ.filter fun j ↦ f k < f j).card : ℝ) +
      ((Finset.univ.filter fun j ↦ f k ≤ f j).card : ℝ)) / 2 := rfl

/-- When `f` is injective (no ties), `midrankDesc` coincides with `rankDesc`. -/
theorem midrankDesc_eq_rankDesc_of_injective {n : ℕ} {f : Fin n → ℝ}
    (hf : Function.Injective f) (k : Fin n) : midrankDesc f k = rankDesc f k := by
  classical
  have hsplit : (Finset.univ.filter fun j ↦ f k ≤ f j) =
      insert k (Finset.univ.filter fun j ↦ f k < f j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (hf heq.symm)
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
  have hnotmem : k ∉ Finset.univ.filter (fun j ↦ f k < f j) := by
    simp
  rw [midrankDesc_def, rankDesc_def, hsplit, Finset.card_insert_of_notMem hnotmem]
  push_cast
  ring

private lemma rankCount_injective_of_injective {n : ℕ} {f : Fin n → ℝ}
    (hf : Function.Injective f) :
    Function.Injective (fun k ↦ (Finset.univ.filter fun j ↦ f k < f j).card) := by
  classical
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
  · have hsub : (Finset.univ.filter fun j ↦ f b < f j) ⊂
        (Finset.univ.filter fun j ↦ f a < f j) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heqset ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_trans hlt hj
      · have hbmem : b ∈ Finset.univ.filter (fun j ↦ f a < f j) := by
          simp [hlt]
        rw [← heqset] at hbmem
        simp at hbmem
    have hlt_card := Finset.card_lt_card hsub
    omega
  · exact hf heq
  · have hsub : (Finset.univ.filter fun j ↦ f a < f j) ⊂
        (Finset.univ.filter fun j ↦ f b < f j) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heqset ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_trans hgt hj
      · have hamem : a ∈ Finset.univ.filter (fun j ↦ f b < f j) := by
          simp [hgt]
        rw [← heqset] at hamem
        simp at hamem
    have hlt_card := Finset.card_lt_card hsub
    omega

/-- When `f : Fin n → ℝ` is injective, there exists a permutation `σ : Equiv.Perm (Fin n)` such
that `rankDesc f k = (σ k : ℝ) + 1` for all `k`. -/
theorem exists_perm_rankDesc_of_injective {n : ℕ} {f : Fin n → ℝ}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, rankDesc f k = ((σ k : ℕ) : ℝ) + 1 := by
  classical
  let c : Fin n → Fin n := fun k ↦
    ⟨(Finset.univ.filter fun j ↦ f k < f j).card, by
      have hlt :
          (Finset.univ.filter fun j ↦ f k < f j).card < (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro heq
        have hk : k ∈ Finset.univ.filter (fun j ↦ f k < f j) := heq.symm ▸ Finset.mem_univ k
        simp at hk
      simpa using hlt⟩
  have hc_inj : Function.Injective c := fun a b hab ↦
    rankCount_injective_of_injective hf (congrArg Fin.val hab)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc_inj)
  refine ⟨σ, fun k ↦ ?_⟩
  have hval : (σ k : ℕ) = (Finset.univ.filter fun j ↦ f k < f j).card := rfl
  rw [rankDesc_def, hval, add_comm]

end Ranks

section Spearman

/-- Spearman's rank correlation coefficient from rank vectors `r₁, r₂ : Fin n → ℝ`. -/
noncomputable def spearmanRhoFromRanks {n : ℕ} (r₁ r₂ : Fin n → ℝ) : ℝ :=
  1 - 6 * (∑ j : Fin n, (r₁ j - r₂ j) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

lemma spearmanRhoFromRanks_def {n : ℕ} (r₁ r₂ : Fin n → ℝ) :
    spearmanRhoFromRanks r₁ r₂ =
      1 - 6 * (∑ j : Fin n, (r₁ j - r₂ j) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := rfl

/-- Spearman's rank correlation coefficient of two score vectors via descending midranks. -/
noncomputable def spearmanRankCorr {n : ℕ} (f₁ f₂ : Fin n → ℝ) : ℝ :=
  spearmanRhoFromRanks (midrankDesc f₁) (midrankDesc f₂)

lemma spearmanRankCorr_def {n : ℕ} (f₁ f₂ : Fin n → ℝ) :
    spearmanRankCorr f₁ f₂ = spearmanRhoFromRanks (midrankDesc f₁) (midrankDesc f₂) := rfl

/-- Symmetry of `spearmanRhoFromRanks`. -/
theorem spearmanRhoFromRanks_comm {n : ℕ} (r₁ r₂ : Fin n → ℝ) :
    spearmanRhoFromRanks r₁ r₂ = spearmanRhoFromRanks r₂ r₁ := by
  simp only [spearmanRhoFromRanks_def]
  have hsum : (∑ j : Fin n, (r₁ j - r₂ j) ^ 2) = ∑ j : Fin n, (r₂ j - r₁ j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]

/-- `spearmanRhoFromRanks r r = 1`. -/
@[simp]
theorem spearmanRhoFromRanks_self {n : ℕ} (r : Fin n → ℝ) :
    spearmanRhoFromRanks r r = 1 := by
  simp [spearmanRhoFromRanks_def]

/-- When `2 ≤ n`, `spearmanRhoFromRanks r₁ r₂ = 1 ↔ r₁ = r₂`. -/
theorem spearmanRhoFromRanks_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (r₁ r₂ : Fin n → ℝ) :
    spearmanRhoFromRanks r₁ r₂ = 1 ↔ r₁ = r₂ := by
  have hden : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [spearmanRhoFromRanks_def, sub_eq_self, div_eq_zero_iff]
  constructor
  · rintro (hnum | hzero)
    · have hsum : ∑ j : Fin n, (r₁ j - r₂ j) ^ 2 = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (r₁ j - r₂ j)).mp hsum
      ext j
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm j (Finset.mem_univ j)))
    · linarith
  · rintro rfl
    left
    simp

/-- Sample mean of a finite vector `a : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, a j) / n

/-- Sample Pearson correlation of two vectors `a, b : Fin n → ℝ`. -/
noncomputable def pearsonCorrVec {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  let ma := sampleMean a
  let mb := sampleMean b
  (∑ j : Fin n, (a j - ma) * (b j - mb)) /
    Real.sqrt ((∑ j : Fin n, (a j - ma) ^ 2) * (∑ j : Fin n, (b j - mb) ^ 2))

private lemma sum_fin_cast (n : ℕ) :
    ∑ k : Fin n, ((k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_cast_sq (n : ℕ) :
    ∑ k : Fin n, (((k : ℕ) : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Sum of `1..n` permuted ranks equals `n * (n + 1) / 2`. -/
theorem sum_perm_ranks {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, (((σ k : ℕ) : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Equiv.sum_comp σ fun j ↦ ((j : ℕ) : ℝ) + 1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sum_fin_cast]
  ring

/-- Sample mean of `1..n` permuted ranks is `(n + 1) / 2` when `1 ≤ n`. -/
theorem sampleMean_perm_ranks {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    sampleMean (fun k ↦ ((σ k : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) / 2 := by
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  rw [sampleMean, sum_perm_ranks]
  field_simp [hn_pos]

/-- Centered sum of squares of `1..n` permuted ranks is `n * (n^2 - 1) / 12`. -/
theorem sum_sq_sub_mean_perm_ranks {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, ((((σ k : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  rw [Equiv.sum_comp σ fun j ↦ (((j : ℕ) : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2]
  have hexpand : ∀ j : Fin n, (((j : ℕ) : ℝ) + 1 - ((n : ℝ) + 1) / 2) ^ 2 =
      ((j : ℕ) : ℝ) ^ 2 + 2 * (1 - ((n : ℝ) + 1) / 2) * ((j : ℕ) : ℝ) +
        (1 - ((n : ℝ) + 1) / 2) ^ 2 := fun j ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_cast_sq, sum_fin_cast,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For untied rankings induced by permutations `σ₁, σ₂` on `Fin n` (`2 ≤ n`), Spearman's
formula `spearmanRhoFromRanks` equals the sample Pearson correlation of the rank vectors. -/
theorem spearmanRhoFromRanks_eq_pearsonCorrVec_of_perm {n : ℕ} (hn : 2 ≤ n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let r₁ : Fin n → ℝ := fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1
    let r₂ : Fin n → ℝ := fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1
    spearmanRhoFromRanks r₁ r₂ = pearsonCorrVec r₁ r₂ := by
  intro r₁ r₂
  have hn1 : 1 ≤ n := by omega
  have hm₁ : sampleMean r₁ = ((n : ℝ) + 1) / 2 := sampleMean_perm_ranks hn1 σ₁
  have hm₂ : sampleMean r₂ = ((n : ℝ) + 1) / 2 := sampleMean_perm_ranks hn1 σ₂
  have hss₁ : ∑ k : Fin n, (r₁ k - sampleMean r₁) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [hm₁]; exact sum_sq_sub_mean_perm_ranks σ₁
  have hss₂ : ∑ k : Fin n, (r₂ k - sampleMean r₂) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [hm₂]; exact sum_sq_sub_mean_perm_ranks σ₂
  have hV_pos : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hcov : 2 * ∑ k : Fin n, (r₁ k - sampleMean r₁) * (r₂ k - sampleMean r₂) =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 - ∑ k : Fin n, (r₁ k - r₂ k) ^ 2 := by
    have hpt : ∀ k : Fin n,
        2 * ((r₁ k - sampleMean r₁) * (r₂ k - sampleMean r₂)) =
          (r₁ k - sampleMean r₁) ^ 2 + (r₂ k - sampleMean r₂) ^ 2 - (r₁ k - r₂ k) ^ 2 := by
      intro k; rw [hm₁, hm₂]; ring
    rw [Finset.mul_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hss₁, hss₂]
    ring
  rw [pearsonCorrVec]
  rw [hss₁, hss₂, Real.sqrt_mul_self (le_of_lt hV_pos), spearmanRhoFromRanks_def]
  have hV_ne : (n : ℝ) * ((n : ℝ) ^ 2 - 1) ≠ 0 := by linarith
  have hn_sq_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcov' : ∑ k : Fin n, (r₁ k - sampleMean r₁) * (r₂ k - sampleMean r₂) =
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 - ∑ k : Fin n, (r₁ k - r₂ k) ^ 2) / 2 := by linarith
  rw [hcov']
  field_simp [hV_ne, hn_sq_ne, hn_ne]
  ring

/-- For untied rankings on `Fin n` (`2 ≤ n`), Spearman's rank correlation lies in `[-1, 1]`. -/
theorem abs_spearmanRhoFromRanks_le_one_of_perm {n : ℕ} (hn : 2 ≤ n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let r₁ : Fin n → ℝ := fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1
    let r₂ : Fin n → ℝ := fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1
    |spearmanRhoFromRanks r₁ r₂| ≤ 1 := by
  intro r₁ r₂
  have hn1 : 1 ≤ n := by omega
  have hm₁ : sampleMean r₁ = ((n : ℝ) + 1) / 2 := sampleMean_perm_ranks hn1 σ₁
  have hm₂ : sampleMean r₂ = ((n : ℝ) + 1) / 2 := sampleMean_perm_ranks hn1 σ₂
  have hss₁ : ∑ k : Fin n, (r₁ k - sampleMean r₁) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [hm₁]; exact sum_sq_sub_mean_perm_ranks σ₁
  have hss₂ : ∑ k : Fin n, (r₂ k - sampleMean r₂) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [hm₂]; exact sum_sq_sub_mean_perm_ranks σ₂
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun k ↦ r₁ k - sampleMean r₁) (fun k ↦ r₂ k - sampleMean r₂)
  rw [hss₁, hss₂] at hcs
  have hV_pos : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [spearmanRhoFromRanks_eq_pearsonCorrVec_of_perm hn σ₁ σ₂, pearsonCorrVec]
  rw [hss₁, hss₂, Real.sqrt_mul_self (le_of_lt hV_pos), abs_div, abs_of_pos hV_pos,
    div_le_one hV_pos]
  nlinarith [sq_abs (∑ k : Fin n, (r₁ k - sampleMean r₁) * (r₂ k - sampleMean r₂))]

/-- Sample Pearson correlation `pearsonCorrVec a b` on `Fin n` (`1 ≤ n`) coincides with the
canonical measure-theoretic Pearson correlation `ProbabilityTheory.pearsonCorr a b μ` under the
uniform probability measure `μ = MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem pearsonCorrVec_eq_pearsonCorr_uniformOfFinset {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    pearsonCorrVec a b =
      ProbabilityTheory.pearsonCorr a b (MeasureTheory.Measure.uniformOfFinset Finset.univ) := by
  let μ : MeasureTheory.Measure (Fin n) := MeasureTheory.Measure.uniformOfFinset Finset.univ
  have hn_ne : n ≠ 0 := by omega
  have hμ_univ : μ Set.univ = 1 := by
    rw [MeasureTheory.Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn_ne) (ENNReal.natCast_ne_top n)
  have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_sing : ∀ k : Fin n, μ.real {k} = (n : ℝ)⁻¹ := by
    intro k
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply_singleton]
    simp [ENNReal.toReal_inv]
  have hf_meas : ∀ f : Fin n → ℝ, Measurable f := fun _ _ _ ↦ trivial
  have hf_memLp : ∀ f : Fin n → ℝ, MeasureTheory.MemLp f 2 μ := fun f ↦ by
    refine MeasureTheory.MemLp.of_bound
      (hf_meas f).aestronglyMeasurable (∑ j : Fin n, |f j|) (.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ k)
  have hint_eq : ∀ f : Fin n → ℝ, ∫ k, f k ∂μ = (n : ℝ)⁻¹ * ∑ k : Fin n, f k := by
    intro f
    rw [MeasureTheory.integral_fintype ((hf_memLp f).integrable one_le_two)]
    simp_rw [hμ_sing, smul_eq_mul, ← Finset.mul_sum]
  have ha_mean : ∫ k, a k ∂μ = sampleMean a := by
    rw [hint_eq a, sampleMean, inv_mul_eq_div]
  have hb_mean : ∫ k, b k ∂μ = sampleMean b := by
    rw [hint_eq b, sampleMean, inv_mul_eq_div]
  have hcov_ab :
      ProbabilityTheory.covariance a b μ =
        (n : ℝ)⁻¹ * ∑ k : Fin n, (a k - sampleMean a) * (b k - sampleMean b) := by
    rw [ProbabilityTheory.covariance, ha_mean, hb_mean]
    exact hint_eq (fun k ↦ (a k - sampleMean a) * (b k - sampleMean b))
  have hvar_a :
      ProbabilityTheory.variance a μ = (n : ℝ)⁻¹ * ∑ k : Fin n, (a k - sampleMean a) ^ 2 := by
    rw [← ProbabilityTheory.covariance_self (hf_meas a).aemeasurable,
      ProbabilityTheory.covariance, ha_mean]
    simp_rw [← sq]
    exact hint_eq (fun k ↦ (a k - sampleMean a) ^ 2)
  have hvar_b :
      ProbabilityTheory.variance b μ = (n : ℝ)⁻¹ * ∑ k : Fin n, (b k - sampleMean b) ^ 2 := by
    rw [← ProbabilityTheory.covariance_self (hf_meas b).aemeasurable,
      ProbabilityTheory.covariance, hb_mean]
    simp_rw [← sq]
    exact hint_eq (fun k ↦ (b k - sampleMean b) ^ 2)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_inv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hden :
      √(ProbabilityTheory.variance a μ) * √(ProbabilityTheory.variance b μ) =
        (n : ℝ)⁻¹ *
          Real.sqrt ((∑ k : Fin n, (a k - sampleMean a) ^ 2) *
            (∑ k : Fin n, (b k - sampleMean b) ^ 2)) := by
    rw [hvar_a, hvar_b, Real.sqrt_mul hn_inv_pos.le, Real.sqrt_mul hn_inv_pos.le]
    calc
      (√((n : ℝ)⁻¹) * √(∑ k : Fin n, (a k - sampleMean a) ^ 2)) *
          (√((n : ℝ)⁻¹) * √(∑ k : Fin n, (b k - sampleMean b) ^ 2))
        = (√((n : ℝ)⁻¹) * √((n : ℝ)⁻¹)) *
            (√(∑ k : Fin n, (a k - sampleMean a) ^ 2) *
              √(∑ k : Fin n, (b k - sampleMean b) ^ 2)) := by ring
      _ = (n : ℝ)⁻¹ *
            Real.sqrt ((∑ k : Fin n, (a k - sampleMean a) ^ 2) *
              (∑ k : Fin n, (b k - sampleMean b) ^ 2)) := by
          rw [Real.mul_self_sqrt hn_inv_pos.le,
            ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [ProbabilityTheory.pearsonCorr_def, hcov_ab, hden, mul_div_mul_left _ _ hn_inv_pos.ne',
    pearsonCorrVec]

/-- For untied rankings induced by permutations `σ₁, σ₂` on `Fin n` (`2 ≤ n`), Spearman's
`spearmanRhoFromRanks` coincides with `ProbabilityTheory.pearsonCorr` under the uniform
probability measure on `Fin n`. -/
theorem spearmanRhoFromRanks_eq_pearsonCorr_uniformOfFinset_of_perm {n : ℕ} (hn : 2 ≤ n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    spearmanRhoFromRanks (fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1) (fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1) =
      ProbabilityTheory.pearsonCorr (fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1)
        (fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1) (MeasureTheory.Measure.uniformOfFinset Finset.univ) := by
  rw [spearmanRhoFromRanks_eq_pearsonCorrVec_of_perm hn σ₁ σ₂,
    pearsonCorrVec_eq_pearsonCorr_uniformOfFinset (by omega)]

/-- For injective score vectors `f₁, f₂ : Fin n → ℝ` (`2 ≤ n`), `spearmanRankCorr f₁ f₂` equals
the canonical `ProbabilityTheory.pearsonCorr` of their midrank vectors under the uniform
probability measure on `Fin n`. -/
theorem spearmanRankCorr_eq_pearsonCorr_uniformOfFinset_of_injective {n : ℕ} (hn : 2 ≤ n)
    {f₁ f₂ : Fin n → ℝ} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    spearmanRankCorr f₁ f₂ =
      ProbabilityTheory.pearsonCorr (midrankDesc f₁) (midrankDesc f₂)
        (MeasureTheory.Measure.uniformOfFinset Finset.univ) := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_rankDesc_of_injective hf₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_rankDesc_of_injective hf₂
  have hr₁ : midrankDesc f₁ = fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1 := by
    ext k; rw [midrankDesc_eq_rankDesc_of_injective hf₁ k, hσ₁ k]
  have hr₂ : midrankDesc f₂ = fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1 := by
    ext k; rw [midrankDesc_eq_rankDesc_of_injective hf₂ k, hσ₂ k]
  rw [spearmanRankCorr_def, hr₁, hr₂]
  exact spearmanRhoFromRanks_eq_pearsonCorr_uniformOfFinset_of_perm hn σ₁ σ₂

/-- For injective score vectors `f₁, f₂ : Fin n → ℝ` (`2 ≤ n`), Spearman's rank correlation
lies in `[-1, 1]`. -/
theorem abs_spearmanRankCorr_le_one_of_injective {n : ℕ} (hn : 2 ≤ n) {f₁ f₂ : Fin n → ℝ}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    |spearmanRankCorr f₁ f₂| ≤ 1 := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_rankDesc_of_injective hf₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_rankDesc_of_injective hf₂
  have hr₁ : midrankDesc f₁ = fun k ↦ ((σ₁ k : ℕ) : ℝ) + 1 := by
    ext k; rw [midrankDesc_eq_rankDesc_of_injective hf₁ k, hσ₁ k]
  have hr₂ : midrankDesc f₂ = fun k ↦ ((σ₂ k : ℕ) : ℝ) + 1 := by
    ext k; rw [midrankDesc_eq_rankDesc_of_injective hf₂ k, hσ₂ k]
  rw [spearmanRankCorr_def, hr₁, hr₂]
  exact abs_spearmanRhoFromRanks_le_one_of_perm hn σ₁ σ₂

end Spearman

end Papers.arxiv_2206_01561
