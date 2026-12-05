module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_04440.DyadicTriadic.Basic
public import Papers.arxiv_2205_04440.MobiusEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dyadic and Triadic Distributions and Categorical 3-Point Interactions

This module formalizes Section 4.3 (Table 4) and Appendix A of `infoPaper_for_arxiv.tex` (Abel
Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence beyond
Shannon-Information"*, `arXiv:2205.04440v2`, *Entropy* 2023):

- **Information-theoretic indistinguishability**: equality of all 1-variable and 2-variable
  marginals, subset Shannon entropies, and higher-order mutual informations for both noiseless and
  `ε`-regularized dyadic and triadic distributions (`dyadicPMF_marginal1`,
  `triadicPMF_marginal1`, `subsetEntropyReal_dyadic_eq_triadic`,
  `higherMutualInfo_dyadic_eq_triadic`, `subsetEntropyReal_noisyDyadic_eq_noisyTriadic`,
  `higherMutualInfo_noisyDyadic_eq_noisyTriadic`).
- **Categorical 3-point MFI separation**: explicit closed forms at `(0, 3)` (`log 1 = 0` vs
  `log(ε / p)`) and across all `216` ordered triples (`symCatInteraction3_noisyDyadic = 0` vs
  `symCatInteraction3_noisyTriadic = 64 * log(ε / p) < 0` for `0 < ε < 1 / 64`), plus a
  domain-authentic non-vacuity witness at `ε = 1 / 128`.

## Main declarations

- `Papers.«arxiv-2205.04440».dyadicPMF_marginal1`,
  `Papers.«arxiv-2205.04440».triadicPMF_marginal1`,
  `Papers.«arxiv-2205.04440».subsetEntropyReal_dyadic_eq_triadic`,
  `Papers.«arxiv-2205.04440».higherMutualInfo_dyadic_eq_triadic`,
  `Papers.«arxiv-2205.04440».subsetEntropyReal_noisyDyadic_eq_noisyTriadic`,
  `Papers.«arxiv-2205.04440».higherMutualInfo_noisyDyadic_eq_noisyTriadic`.
- `Papers.«arxiv-2205.04440».catInteraction3_noisyDyadic_03`,
  `Papers.«arxiv-2205.04440».catInteraction3_noisyTriadic_03`,
  `Papers.«arxiv-2205.04440».symCatInteraction3_noisyDyadic`,
  `Papers.«arxiv-2205.04440».symCatInteraction3_noisyTriadic`,
  `Papers.«arxiv-2205.04440».dyadic_triadic_separated`,
  `Papers.«arxiv-2205.04440».dyadic_triadic_witness`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 4.3 opening: `dyadicPMF_marginal1`, `triadicPMF_marginal1`,
  `dyadicPMF_marginal2`, `triadicPMF_marginal2`, `subsetEntropyReal_dyadic_eq_triadic`,
  `higherMutualInfo_dyadic_eq_triadic`, `subsetEntropyReal_noisyDyadic_eq_noisyTriadic`,
  `higherMutualInfo_noisyDyadic_eq_noisyTriadic`.
- Section 4.3 and Appendix A: `catInteraction3_noisyDyadic_03`, `catInteraction3_noisyTriadic_03`,
  `symCatInteraction3_noisyDyadic`, `symCatInteraction3_noisyTriadic`, `dyadic_triadic_separated`,
  `dyadic_triadic_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### 1. Information-theoretic indistinguishability of dyadic and triadic distributions -/

section InformationIndistinguishability

private lemma uniformEight_marginal1 (p : PMF (Fin 3 → Fin 4))
    (legal : (Fin 3 → Fin 4) → Bool)
    (hp : ∀ x, p x = if legal x then (1 / 8 : ℝ≥0∞) else 0)
    (hfiber : ∀ (i : Fin 3) (a : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ legal x && (x i == a)).card = 2)
    (i : Fin 3) :
    p.map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) := by
  ext a
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  refine (Eq.trans ?_ (show ((2 : ℕ) : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ by
    rw [Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 * 4 by norm_num, one_div,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]))
  rw [← hfiber i a, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp x]
  by_cases hxa : a = x i
  · rw [ite_eq_left hxa, beq_iff_eq.mpr hxa.symm, Bool.and_true]
  · rw [ite_eq_right hxa, beq_false_of_ne (Ne.symm hxa), Bool.and_false]
    rfl

private lemma dyadic_fiber1_card :
    ∀ (i : Fin 3) (a : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ isDyadicState x && (x i == a)).card = 2 := by
  decide

private lemma triadic_fiber1_card :
    ∀ (i : Fin 3) (a : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ isTriadicState x && (x i == a)).card = 2 := by
  decide

/-- Every 1-variable marginal of `dyadicPMF` is uniform (`1 / 4`) on `Fin 4`. -/
theorem dyadicPMF_marginal1 (i : Fin 3) :
    dyadicPMF.map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) :=
  uniformEight_marginal1 dyadicPMF isDyadicState dyadicPMF_apply dyadic_fiber1_card i

/-- Every 1-variable marginal of `triadicPMF` is uniform (`1 / 4`) on `Fin 4`. -/
theorem triadicPMF_marginal1 (i : Fin 3) :
    triadicPMF.map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) :=
  uniformEight_marginal1 triadicPMF isTriadicState triadicPMF_apply triadic_fiber1_card i

/-- `dyadicPMF` and `triadicPMF` have identical 1-variable marginals on every coordinate. -/
theorem dyadicPMF_marginal1_eq_triadic (i : Fin 3) :
    dyadicPMF.map (fun x ↦ x i) = triadicPMF.map (fun x ↦ x i) := by
  rw [dyadicPMF_marginal1, triadicPMF_marginal1]

/-- 2-variable support finset of `dyadicPMF` on coordinates `(i, j)`. -/
def dyadicPairSupport (i j : Fin 3) : Finset (Fin 4 × Fin 4) :=
  dyadicSupportFinset.image fun x ↦ (x i, x j)

/-- 2-variable support finset of `triadicPMF` on coordinates `(i, j)`. -/
def triadicPairSupport (i j : Fin 3) : Finset (Fin 4 × Fin 4) :=
  triadicSupportFinset.image fun x ↦ (x i, x j)

private lemma dyadic_fiber2_card :
    ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦
        isDyadicState x && (x i == a) && (x j == b)).card ≤ 1 := by
  decide

private lemma triadic_fiber2_card :
    ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦
        isTriadicState x && (x i == a) && (x j == b)).card ≤ 1 := by
  decide

/-- Every distinct pair `(i, j)` of coordinates has 8 support pairs in `dyadicPairSupport i j`. -/
theorem dyadicPairSupport_card {i j : Fin 3} (hij : i ≠ j) :
    (dyadicPairSupport i j).card = 8 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Every distinct pair `(i, j)` of coordinates has 8 support pairs in `triadicPairSupport i j`. -/
theorem triadicPairSupport_card {i j : Fin 3} (hij : i ≠ j) :
    (triadicPairSupport i j).card = 8 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma uniformEight_marginal2_apply (p : PMF (Fin 3 → Fin 4))
    (legal : (Fin 3 → Fin 4) → Bool)
    (hp : ∀ x, p x = if legal x then (1 / 8 : ℝ≥0∞) else 0)
    (hfiber : ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦
        legal x && (x i == a) && (x j == b)).card ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (ab : Fin 4 × Fin 4) :
    p.map (fun x ↦ (x i, x j)) ab =
      if ab ∈ (Finset.univ.filter fun x ↦ legal x = true).image (fun x ↦ (x i, x j))
      then 1 / 8 else 0 := by
  rcases ab with ⟨a, b⟩
  rw [PMF.map_apply, tsum_fintype]
  let F : Finset (Fin 3 → Fin 4) :=
    Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ legal x && (x i == a) && (x j == b)
  have hsum :
      (∑ x : Fin 3 → Fin 4, if (a, b) = (x i, x j) then p x else 0) =
        (F.card : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp x]
    by_cases hab : (a, b) = (x i, x j)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
      rw [ite_eq_left hab, beq_iff_eq.mpr h1.symm, beq_iff_eq.mpr h2.symm,
        Bool.and_true, Bool.and_true]
    · rw [ite_eq_right hab]
      by_cases h1 : x i = a
      · have h2 : x j ≠ b := fun h2 ↦ hab (Prod.ext h1.symm h2.symm)
        rw [beq_false_of_ne h2, Bool.and_false]
        rfl
      · rw [beq_false_of_ne h1, Bool.and_false, Bool.false_and]
        rfl
  trans (F.card : ℝ≥0∞) * (1 / 8 : ℝ≥0∞)
  · convert hsum
  have hmem :
      ((a, b) ∈ (Finset.univ.filter fun x ↦ legal x = true).image (fun x ↦ (x i, x j))) ↔
        F.Nonempty := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff,
      Finset.Nonempty, F, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨x, hx, h1, h2⟩ ↦ ⟨x, ⟨hx, h1⟩, h2⟩, fun ⟨x, ⟨hx, h1⟩, h2⟩ ↦ ⟨x, hx, h1, h2⟩⟩
  by_cases hab :
      (a, b) ∈ (Finset.univ.filter fun x ↦ legal x = true).image (fun x ↦ (x i, x j))
  · rw [ite_eq_left hab]
    have hpos : 0 < F.card := (hmem.mp hab).card_pos
    have hle : F.card ≤ 1 := hfiber i j hij a b
    have h1 : F.card = 1 := by omega
    rw [h1]
    norm_num
  · rw [ite_eq_right hab]
    have hnot : ¬ F.Nonempty := mt hmem.mpr hab
    rw [Finset.not_nonempty_iff_eq_empty.mp hnot]
    simp

/-- Every 2-variable marginal of `dyadicPMF` is uniform (`1 / 8`) on its 8-element support
`dyadicPairSupport i j` and `0` elsewhere. -/
theorem dyadicPMF_marginal2 {i j : Fin 3} (hij : i ≠ j) (ab : Fin 4 × Fin 4) :
    dyadicPMF.map (fun x ↦ (x i, x j)) ab =
      if ab ∈ dyadicPairSupport i j then 1 / 8 else 0 :=
  uniformEight_marginal2_apply dyadicPMF isDyadicState dyadicPMF_apply dyadic_fiber2_card hij ab

/-- Every 2-variable marginal of `triadicPMF` is uniform (`1 / 8`) on its 8-element support
`triadicPairSupport i j` and `0` elsewhere. -/
theorem triadicPMF_marginal2 {i j : Fin 3} (hij : i ≠ j) (ab : Fin 4 × Fin 4) :
    triadicPMF.map (fun x ↦ (x i, x j)) ab =
      if ab ∈ triadicPairSupport i j then 1 / 8 else 0 :=
  uniformEight_marginal2_apply triadicPMF isTriadicState triadicPMF_apply triadic_fiber2_card hij ab

private lemma subsetEntropyReal_eq_pmfShannonEntropyReal_map {ι α : Type*}
    [DecidableEq ι] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF (ι → α)) (τ : Finset ι) :
    InformationTheory.subsetEntropyReal p.toMeasure τ =
      InformationTheory.pmfShannonEntropyReal (p.map τ.restrict) := by
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map τ.restrict p
      (measurable_pi_iff.mpr fun (k : τ) ↦ measurable_pi_apply k.1),
    InformationTheory.shannonEntropyReal_toMeasure]

private lemma subsetEntropyReal_singleton_eq_pmf (p : PMF (Fin 3 → Fin 4)) (i : Fin 3) :
    InformationTheory.subsetEntropyReal p.toMeasure {i} =
      InformationTheory.pmfShannonEntropyReal (p.map fun x ↦ x i) := by
  let e : (∀ _ : ({i} : Finset (Fin 3)), Fin 4) ≃ Fin 4 :=
    { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun a _ ↦ a
      left_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        obtain rfl := Finset.mem_singleton.mp hk
        rfl
      right_inv := fun _ ↦ rfl }
  rw [subsetEntropyReal_eq_pmfShannonEntropyReal_map,
    ← InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective, PMF.map_comp]
  rfl

private lemma subsetEntropyReal_pair_eq_pmf (p : PMF (Fin 3 → Fin 4)) {i j : Fin 3}
    (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal p.toMeasure {i, j} =
      InformationTheory.pmfShannonEntropyReal (p.map fun x ↦ (x i, x j)) := by
  let e : (∀ _ : ({i, j} : Finset (Fin 3)), Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun f ↦
        (f ⟨i, Finset.mem_insert_self i {j}⟩,
          f ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
      invFun := fun ab k ↦ if k.1 = i then ab.1 else ab.2
      left_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp
        · obtain rfl := Finset.mem_singleton.mp hk
          simp [hij.symm]
      right_inv := fun ⟨_, _⟩ ↦ by simp [hij.symm] }
  rw [subsetEntropyReal_eq_pmfShannonEntropyReal_map,
    ← InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective, PMF.map_comp]
  rfl

private lemma pmfShannonEntropyReal_eq_log_eight {Y : Type*} [Fintype Y] (q : PMF Y)
    (hval : ∀ y : Y, q y = 1 / 8 ∨ q y = 0) :
    InformationTheory.pmfShannonEntropyReal q = 3 * Real.log 2 := by
  classical
  let S : Finset Y := Finset.univ.filter fun y ↦ q y = 1 / 8
  have h18_toReal : ((1 / 8 : ℝ≥0∞)).toReal = (1 / 8 : ℝ) := by norm_num
  have hsum1 : ∑ y : Y, (q y).toReal = 1 := q.sum_toReal_eq_one
  have hcard_real : (S.card : ℝ) * (1 / 8 : ℝ) = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ q y = 1 / 8)] at hsum1
    have hS1 : ∑ y ∈ S, (q y).toReal = (S.card : ℝ) * (1 / 8 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [(Finset.mem_filter.mp hy).2, h18_toReal]
    have hS0 : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ q y = 1 / 8), (q y).toReal = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : q y ≠ 1 / 8 := (Finset.mem_filter.mp hy).2
      rw [(hval y).resolve_left hne, ENNReal.toReal_zero]
    change (∑ y ∈ S, (q y).toReal) +
      (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ q y = 1 / 8), (q y).toReal) = 1 at hsum1
    rw [hS1, hS0, add_zero] at hsum1
    exact hsum1
  rw [InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ q y = 1 / 8)]
  have hE1 : ∑ y ∈ S, Real.negMulLog (q y).toReal =
      (S.card : ℝ) * Real.negMulLog (1 / 8 : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [(Finset.mem_filter.mp hy).2, h18_toReal]
  have hE0 : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ q y = 1 / 8),
      Real.negMulLog (q y).toReal = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hne : q y ≠ 1 / 8 := (Finset.mem_filter.mp hy).2
    rw [(hval y).resolve_left hne, ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [hE1, hE0, add_zero, Real.negMulLog]
  have hcard8 : (S.card : ℝ) = 8 := by linarith
  have hlog : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
    have hpow : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
    rw [hpow, Real.log_zpow]
    norm_num
  rw [hcard8, hlog]
  ring

private lemma pmfShannonEntropyReal_uniform_fin4 :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 4)) = 2 * Real.log 2 := by
  rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fin]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num

/-- Singleton Shannon entropy of `dyadicPMF` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_dyadic_singleton (i : Fin 3) :
    InformationTheory.subsetEntropyReal dyadicPMF.toMeasure {i} = 2 * Real.log 2 := by
  rw [subsetEntropyReal_singleton_eq_pmf, dyadicPMF_marginal1, pmfShannonEntropyReal_uniform_fin4]

/-- Singleton Shannon entropy of `triadicPMF` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_triadic_singleton (i : Fin 3) :
    InformationTheory.subsetEntropyReal triadicPMF.toMeasure {i} = 2 * Real.log 2 := by
  rw [subsetEntropyReal_singleton_eq_pmf, triadicPMF_marginal1, pmfShannonEntropyReal_uniform_fin4]

/-- Two-variable Shannon entropy of `dyadicPMF` on any distinct pair `{i, j}` equals
`3 * Real.log 2`. -/
theorem subsetEntropyReal_dyadic_pair {i j : Fin 3} (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal dyadicPMF.toMeasure {i, j} = 3 * Real.log 2 := by
  rw [subsetEntropyReal_pair_eq_pmf dyadicPMF hij]
  refine pmfShannonEntropyReal_eq_log_eight _ fun ab ↦ ?_
  rw [dyadicPMF_marginal2 hij ab]
  split_ifs <;> simp

/-- Two-variable Shannon entropy of `triadicPMF` on any distinct pair `{i, j}` equals
`3 * Real.log 2`. -/
theorem subsetEntropyReal_triadic_pair {i j : Fin 3} (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal triadicPMF.toMeasure {i, j} = 3 * Real.log 2 := by
  rw [subsetEntropyReal_pair_eq_pmf triadicPMF hij]
  refine pmfShannonEntropyReal_eq_log_eight _ fun ab ↦ ?_
  rw [triadicPMF_marginal2 hij ab]
  split_ifs <;> simp

/-- Joint Shannon entropy of `dyadicPMF` on `Finset.univ` equals `3 * Real.log 2`. -/
theorem subsetEntropyReal_dyadic_univ :
    InformationTheory.subsetEntropyReal dyadicPMF.toMeasure Finset.univ = 3 * Real.log 2 := by
  rw [InformationTheory.subsetEntropyReal_univ, InformationTheory.shannonEntropyReal_toMeasure]
  refine pmfShannonEntropyReal_eq_log_eight dyadicPMF fun x ↦ ?_
  rw [dyadicPMF_apply]
  split_ifs <;> simp

/-- Joint Shannon entropy of `triadicPMF` on `Finset.univ` equals `3 * Real.log 2`. -/
theorem subsetEntropyReal_triadic_univ :
    InformationTheory.subsetEntropyReal triadicPMF.toMeasure Finset.univ = 3 * Real.log 2 := by
  rw [InformationTheory.subsetEntropyReal_univ, InformationTheory.shannonEntropyReal_toMeasure]
  refine pmfShannonEntropyReal_eq_log_eight triadicPMF fun x ↦ ?_
  rw [triadicPMF_apply]
  split_ifs <;> simp

private lemma finset_fin3_cases (τ : Finset (Fin 3)) :
    τ = ∅ ∨
      (∃ i : Fin 3, τ = {i}) ∨
      (∃ i j : Fin 3, i ≠ j ∧ τ = {i, j}) ∨
      τ = Finset.univ := by
  have hle : τ.card ≤ 3 := by simpa using Finset.card_le_univ τ
  rcases Nat.lt_or_eq_of_le hle with hlt | h3
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt2 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | h1
      · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1)
      · right; left; exact Finset.card_eq_one.mp h1
    · right; right; left; exact Finset.card_eq_two.mp h2
  · right; right; right; exact Finset.eq_univ_of_card τ (by simpa using h3)

/-- **Subset Shannon entropy indistinguishability**: `dyadicPMF` and `triadicPMF` have identical
subset Shannon entropy `InformationTheory.subsetEntropyReal` for every `τ : Finset (Fin 3)`. -/
theorem subsetEntropyReal_dyadic_eq_triadic (τ : Finset (Fin 3)) :
    InformationTheory.subsetEntropyReal dyadicPMF.toMeasure τ =
      InformationTheory.subsetEntropyReal triadicPMF.toMeasure τ := by
  rcases finset_fin3_cases τ with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | rfl
  · simp
  · rw [subsetEntropyReal_dyadic_singleton, subsetEntropyReal_triadic_singleton]
  · rw [subsetEntropyReal_dyadic_pair hij, subsetEntropyReal_triadic_pair hij]
  · rw [subsetEntropyReal_dyadic_univ, subsetEntropyReal_triadic_univ]

/-- Singleton higher-order mutual information of `dyadicPMF` equals `2 * Real.log 2`. -/
theorem higherMutualInfo_dyadic_singleton (i : Fin 3) :
    higherMutualInfo dyadicPMF.toMeasure {i} = 2 * Real.log 2 := by
  rw [higherMutualInfo_singleton, subsetEntropyReal_dyadic_singleton]

/-- Singleton higher-order mutual information of `triadicPMF` equals `2 * Real.log 2`. -/
theorem higherMutualInfo_triadic_singleton (i : Fin 3) :
    higherMutualInfo triadicPMF.toMeasure {i} = 2 * Real.log 2 := by
  rw [higherMutualInfo_singleton, subsetEntropyReal_triadic_singleton]

/-- Pairwise mutual information of `dyadicPMF` on any distinct pair `{i, j}` equals
`Real.log 2`. -/
theorem higherMutualInfo_dyadic_pair {i j : Fin 3} (hij : i ≠ j) :
    higherMutualInfo dyadicPMF.toMeasure {i, j} = Real.log 2 := by
  rw [higherMutualInfo_pair _ hij, subsetEntropyReal_dyadic_singleton,
    subsetEntropyReal_dyadic_singleton, subsetEntropyReal_dyadic_pair hij]
  ring

/-- Pairwise mutual information of `triadicPMF` on any distinct pair `{i, j}` equals
`Real.log 2`. -/
theorem higherMutualInfo_triadic_pair {i j : Fin 3} (hij : i ≠ j) :
    higherMutualInfo triadicPMF.toMeasure {i, j} = Real.log 2 := by
  rw [higherMutualInfo_pair _ hij, subsetEntropyReal_triadic_singleton,
    subsetEntropyReal_triadic_singleton, subsetEntropyReal_triadic_pair hij]
  ring

private lemma univ_fin3_eq_triple : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

/-- Three-variable higher-order mutual information (co-information) of `dyadicPMF` on
`{0, 1, 2}` vanishes (`0`). -/
theorem higherMutualInfo_dyadic_univ :
    higherMutualInfo dyadicPMF.toMeasure Finset.univ = 0 := by
  rw [univ_fin3_eq_triple,
    higherMutualInfo_triple _ (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2),
    subsetEntropyReal_dyadic_singleton 0, subsetEntropyReal_dyadic_singleton 1,
    subsetEntropyReal_dyadic_singleton 2,
    subsetEntropyReal_dyadic_pair (by decide : (0 : Fin 3) ≠ 1),
    subsetEntropyReal_dyadic_pair (by decide : (0 : Fin 3) ≠ 2),
    subsetEntropyReal_dyadic_pair (by decide : (1 : Fin 3) ≠ 2),
    ← univ_fin3_eq_triple, subsetEntropyReal_dyadic_univ]
  ring

/-- Three-variable higher-order mutual information (co-information) of `triadicPMF` on
`{0, 1, 2}` vanishes (`0`). -/
theorem higherMutualInfo_triadic_univ :
    higherMutualInfo triadicPMF.toMeasure Finset.univ = 0 := by
  rw [univ_fin3_eq_triple,
    higherMutualInfo_triple _ (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2),
    subsetEntropyReal_triadic_singleton 0, subsetEntropyReal_triadic_singleton 1,
    subsetEntropyReal_triadic_singleton 2,
    subsetEntropyReal_triadic_pair (by decide : (0 : Fin 3) ≠ 1),
    subsetEntropyReal_triadic_pair (by decide : (0 : Fin 3) ≠ 2),
    subsetEntropyReal_triadic_pair (by decide : (1 : Fin 3) ≠ 2),
    ← univ_fin3_eq_triple, subsetEntropyReal_triadic_univ]
  ring

/-- **Higher-order mutual information indistinguishability**: `dyadicPMF` and `triadicPMF` have
identical `higherMutualInfo` for every subset `τ : Finset (Fin 3)`. -/
theorem higherMutualInfo_dyadic_eq_triadic (τ : Finset (Fin 3)) :
    higherMutualInfo dyadicPMF.toMeasure τ = higherMutualInfo triadicPMF.toMeasure τ := by
  rw [higherMutualInfo_def, higherMutualInfo_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [subsetEntropyReal_dyadic_eq_triadic η]

private def swapBits (a : Fin 4) : Fin 4 :=
  bitsToFin4 ((fin4ToBits a).2, (fin4ToBits a).1)

private def dyadicToTriadicFun (x : Fin 3 → Fin 4) : Fin 3 → Fin 4 :=
  let bx := fin4ToBits (x 0)
  let by_ := fin4ToBits (x 1)
  let bz := fin4ToBits (x 2)
  ![bitsToFin4 (bx.1 != bz.2, bx.2), bitsToFin4 (by_.2, bz.1),
    bitsToFin4 (bz.2, bx.2 != (by_.1 != bz.2))]

private def triadicToDyadicFun (x : Fin 3 → Fin 4) : Fin 3 → Fin 4 :=
  let bx := fin4ToBits (x 0)
  let by_ := fin4ToBits (x 1)
  let bz := fin4ToBits (x 2)
  ![bitsToFin4 (bx.1 != bz.1, bx.2), bitsToFin4 (bz.2 != (bx.2 != bz.1), by_.1),
    bitsToFin4 (by_.2, bz.1)]

private def dyadicToTriadicEquiv : (Fin 3 → Fin 4) ≃ (Fin 3 → Fin 4) where
  toFun := dyadicToTriadicFun
  invFun := triadicToDyadicFun
  left_inv := by decide
  right_inv := by decide

private lemma isTriadicState_dyadicToTriadicEquiv :
    ∀ x : Fin 3 → Fin 4, isTriadicState (dyadicToTriadicEquiv x) = isDyadicState x := by
  decide

private lemma noisyEight_marginal1 (p : PMF (Fin 3 → Fin 4)) (legal : (Fin 3 → Fin 4) → Bool)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (hp : ∀ x, p x = ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε))
    (hfiber : ∀ (i : Fin 3) (a : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ legal x && (x i == a)).card = 2)
    (i : Fin 3) :
    p.map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) := by
  ext a
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  let F : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun x ↦ x i == a
  have hF_card : F.card = 16 := by
    have hall : ∀ (i : Fin 3) (a : Fin 4),
        (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ x i == a).card = 16 := by decide
    exact hall i a
  have hF1_card : (F.filter fun x ↦ legal x = true).card = 2 := by
    have hfilt : (F.filter fun x ↦ legal x = true) =
        Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ legal x && (x i == a) := by
      ext x; simp [F, and_comm]
    rw [hfilt, hfiber i a]
  have hF0_card : (F.filter fun x ↦ ¬ legal x = true).card = 14 := by
    have htot := Finset.card_filter_add_card_filter_not (s := F) (p := fun x ↦ legal x = true)
    omega
  have hp_nn : 0 ≤ (1 - 56 * ε) / 8 := by linarith
  have hsum :
      (∑ x : Fin 3 → Fin 4, if a = x i then p x else 0) =
        ∑ x ∈ F, ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp x]
    by_cases hxa : a = x i
    · rw [ite_eq_left hxa, ite_eq_left (beq_iff_eq.mpr hxa.symm)]
    · rw [ite_eq_right hxa, ite_eq_right (by simp [Ne.symm hxa])]
  trans ∑ x ∈ F, ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε)
  · convert hsum
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x ↦ legal x = true)]
  have h1 :
      ∑ x ∈ F.filter (fun x ↦ legal x = true),
        ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
      2 * ENNReal.ofReal ((1 - 56 * ε) / 8) := by
    have hcongr :
        ∑ x ∈ F.filter (fun x ↦ legal x = true),
          ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
        ∑ _x ∈ F.filter (fun x ↦ legal x = true), ENNReal.ofReal ((1 - 56 * ε) / 8) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left (Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, hF1_card, nsmul_eq_mul]
    norm_num
  have h0 :
      ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
        ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
      14 * ENNReal.ofReal ε := by
    have hcongr :
        ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
          ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
        ∑ _x ∈ F.filter (fun x ↦ ¬ legal x = true), ENNReal.ofReal ε :=
      Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, hF0_card, nsmul_eq_mul]
    norm_num
  rw [h1, h0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hp_nn) (mul_nonneg (by norm_num) hε0)]
  have hval : (2 : ℝ) * ((1 - 56 * ε) / 8) + 14 * ε = 1 / 4 := by ring
  rw [hval, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma swapBits_involutive : ∀ a : Fin 4, swapBits (swapBits a) = a := by decide

private lemma dyadic_pair01_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 0 == a) && (x 1 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 0 == swapBits a) && (x 1 == b)) := by
  decide

private lemma dyadic_pair10_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 1 == a) && (x 0 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 1 == a) && (x 0 == swapBits b)) := by
  decide

private lemma dyadic_pair12_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 1 == a) && (x 2 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 1 == swapBits a) && (x 2 == b)) := by
  decide

private lemma dyadic_pair21_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 2 == a) && (x 1 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 2 == a) && (x 1 == swapBits b)) := by
  decide

private lemma dyadic_pair02_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 0 == a) && (x 2 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 0 == a) && (x 2 == swapBits b)) := by
  decide

private lemma dyadic_pair20_swap_iff :
    ∀ a b : Fin 4,
      (∃ x : Fin 3 → Fin 4, isDyadicState x && (x 2 == a) && (x 0 == b)) ↔
      (∃ x : Fin 3 → Fin 4, isTriadicState x && (x 2 == swapBits a) && (x 0 == b)) := by
  decide

private lemma noisyEight_marginal2_eval (p : PMF (Fin 3 → Fin 4)) (legal : (Fin 3 → Fin 4) → Bool)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (hp : ∀ x, p x = ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε))
    (hfiber : ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 4),
      (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦
        legal x && (x i == a) && (x j == b)).card ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (a b : Fin 4) :
    p.map (fun x ↦ (x i, x j)) (a, b) =
      if (∃ x : Fin 3 → Fin 4, legal x && (x i == a) && (x j == b))
      then ENNReal.ofReal ((1 - 56 * ε) / 8 + 3 * ε)
      else ENNReal.ofReal (4 * ε) := by
  rw [PMF.map_apply, tsum_fintype]
  let F : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun x ↦ (x i == a) && (x j == b)
  have hF_card : F.card = 4 := by
    have hall : ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 4),
        (Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ (x i == a) && (x j == b)).card = 4 := by
      decide
    exact hall i j hij a b
  have hp_nn : 0 ≤ (1 - 56 * ε) / 8 := by linarith
  have hsum :
      (∑ x : Fin 3 → Fin 4, if (a, b) = (x i, x j) then p x else 0) =
        ∑ x ∈ F, ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp x]
    by_cases hab : (a, b) = (x i, x j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      have hcond : ((x i == x i && x j == x j) = true) := by
        simp only [beq_self_eq_true, Bool.and_self]
      rw [ite_eq_left hab, ite_eq_left hcond]
    · rw [ite_eq_right hab]
      have hne : ((x i == a) && (x j == b)) = false := by
        by_cases h1 : x i = a
        · have h2 : x j ≠ b := fun h2 ↦ hab (Prod.ext h1.symm h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [ite_eq_right (by simp [hne])]
  trans ∑ x ∈ F, ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε)
  · convert hsum
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x ↦ legal x = true)]
  have hfilt : (F.filter fun x ↦ legal x = true) =
      Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ legal x && (x i == a) && (x j == b) := by
    ext x
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    tauto
  by_cases hex : ∃ x : Fin 3 → Fin 4, legal x && (x i == a) && (x j == b)
  · rw [ite_eq_left hex]
    have hne : (F.filter fun x ↦ legal x = true).Nonempty := by
      rw [hfilt]
      obtain ⟨x, hx⟩ := hex
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hle : (F.filter fun x ↦ legal x = true).card ≤ 1 := by
      rw [hfilt]; exact hfiber i j hij a b
    have h1_card : (F.filter fun x ↦ legal x = true).card = 1 := by
      have := hne.card_pos; omega
    have h0_card : (F.filter fun x ↦ ¬ legal x = true).card = 3 := by
      have := Finset.card_filter_add_card_filter_not (s := F) (p := fun x ↦ legal x = true)
      omega
    have h1 :
        ∑ x ∈ F.filter (fun x ↦ legal x = true),
          ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
        ENNReal.ofReal ((1 - 56 * ε) / 8) := by
      have hcongr :
          ∑ x ∈ F.filter (fun x ↦ legal x = true),
            ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
          ∑ _x ∈ F.filter (fun x ↦ legal x = true), ENNReal.ofReal ((1 - 56 * ε) / 8) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left (Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, h1_card, one_nsmul]
    have h0 :
        ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
          ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
        3 * ENNReal.ofReal ε := by
      have hcongr :
          ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
            ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
          ∑ _x ∈ F.filter (fun x ↦ ¬ legal x = true), ENNReal.ofReal ε :=
        Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, h0_card, nsmul_eq_mul]
      norm_num
    rw [h1, h0, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add hp_nn (mul_nonneg (by norm_num) hε0)]
  · rw [ite_eq_right hex]
    have h0_eq : (F.filter fun x ↦ legal x = true) = ∅ := by
      rw [hfilt, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hex ⟨x, hx⟩
    have h0_card : (F.filter fun x ↦ ¬ legal x = true).card = 4 := by
      have := Finset.card_filter_add_card_filter_not (s := F) (p := fun x ↦ legal x = true)
      rw [h0_eq, Finset.card_empty, zero_add] at this
      exact this.trans hF_card
    have h0 :
        ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
          ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
        4 * ENNReal.ofReal ε := by
      have hcongr :
          ∑ x ∈ F.filter (fun x ↦ ¬ legal x = true),
            ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε) =
          ∑ _x ∈ F.filter (fun x ↦ ¬ legal x = true), ENNReal.ofReal ε :=
        Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, h0_card, nsmul_eq_mul]
      norm_num
    rw [h0_eq, Finset.sum_empty, zero_add, h0, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]

/-- Every 1-variable marginal of `noisyDyadicPMF ε` is uniform (`1 / 4`) on `Fin 4`. -/
theorem noisyDyadicPMF_marginal1 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) (i : Fin 3) :
    (noisyDyadicPMF ε hε0 hε1).map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) :=
  noisyEight_marginal1 (noisyDyadicPMF ε hε0 hε1) isDyadicState ε hε0 hε1
    (noisyDyadicPMF_apply ε hε0 hε1) dyadic_fiber1_card i

/-- Every 1-variable marginal of `noisyTriadicPMF ε` is uniform (`1 / 4`) on `Fin 4`. -/
theorem noisyTriadicPMF_marginal1 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) (i : Fin 3) :
    (noisyTriadicPMF ε hε0 hε1).map (fun x ↦ x i) = PMF.uniformFintype (Fin 4) :=
  noisyEight_marginal1 (noisyTriadicPMF ε hε0 hε1) isTriadicState ε hε0 hε1
    (noisyTriadicPMF_apply ε hε0 hε1) triadic_fiber1_card i

private lemma noisyDyadic_marginal2_equiv (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ e : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4,
      ((noisyDyadicPMF ε hε0 hε1).map (fun x ↦ (x i, x j))).map e =
        (noisyTriadicPMF ε hε0 hε1).map (fun x ↦ (x i, x j)) := by
  have hmap_equiv : ∀ (e : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4)
      (hiff : ∀ a b : Fin 4,
        (∃ x : Fin 3 → Fin 4, isDyadicState x && (x i == a) && (x j == b)) ↔
        (∃ x : Fin 3 → Fin 4,
          isTriadicState x && (x i == (e (a, b)).1) && (x j == (e (a, b)).2))),
      ((noisyDyadicPMF ε hε0 hε1).map (fun x ↦ (x i, x j))).map e =
        (noisyTriadicPMF ε hε0 hε1).map (fun x ↦ (x i, x j)) := by
    intro e hiff
    ext ⟨a', b'⟩
    rw [PMF.map_apply, tsum_eq_single (e.symm (a', b'))]
    · rcases hsymm : e.symm (a', b') with ⟨a, b⟩
      have hab : e (a, b) = (a', b') := by rw [← hsymm, e.apply_symm_apply]
      simp only [hab, ↓reduceIte]
      rw [noisyEight_marginal2_eval (noisyDyadicPMF ε hε0 hε1) isDyadicState ε hε0 hε1
          (noisyDyadicPMF_apply ε hε0 hε1) dyadic_fiber2_card hij a b,
        noisyEight_marginal2_eval (noisyTriadicPMF ε hε0 hε1) isTriadicState ε hε0 hε1
          (noisyTriadicPMF_apply ε hε0 hε1) triadic_fiber2_card hij a' b']
      have hiff' := hiff a b
      rw [hab] at hiff'
      by_cases hex : ∃ x : Fin 3 → Fin 4, isDyadicState x && (x i == a) && (x j == b)
      · rw [ite_eq_left hex, ite_eq_left (hiff'.mp hex)]
      · rw [ite_eq_right hex, ite_eq_right (mt hiff'.mpr hex)]
    · intro ab hab
      exact ite_eq_right fun h ↦ hab (e.injective (h.symm.trans (e.apply_symm_apply _).symm))
  let swFst : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    ⟨fun ab ↦ (swapBits ab.1, ab.2), fun ab ↦ (swapBits ab.1, ab.2),
      fun ⟨a, b⟩ ↦ by simp [swapBits_involutive], fun ⟨a, b⟩ ↦ by simp [swapBits_involutive]⟩
  let swSnd : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    ⟨fun ab ↦ (ab.1, swapBits ab.2), fun ab ↦ (ab.1, swapBits ab.2),
      fun ⟨a, b⟩ ↦ by simp [swapBits_involutive], fun ⟨a, b⟩ ↦ by simp [swapBits_involutive]⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨swFst, hmap_equiv swFst dyadic_pair01_swap_iff⟩
  · exact ⟨swSnd, hmap_equiv swSnd dyadic_pair02_swap_iff⟩
  · exact ⟨swSnd, hmap_equiv swSnd dyadic_pair10_swap_iff⟩
  · exact absurd rfl hij
  · exact ⟨swFst, hmap_equiv swFst dyadic_pair12_swap_iff⟩
  · exact ⟨swFst, hmap_equiv swFst dyadic_pair20_swap_iff⟩
  · exact ⟨swSnd, hmap_equiv swSnd dyadic_pair21_swap_iff⟩
  · exact absurd rfl hij

/-- `noisyDyadicPMF ε` and `noisyTriadicPMF ε` have identical subset Shannon entropies for every
subset `τ : Finset (Fin 3)`. -/
theorem subsetEntropyReal_noisyDyadic_eq_noisyTriadic (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (τ : Finset (Fin 3)) :
    InformationTheory.subsetEntropyReal (noisyDyadicPMF ε hε0 hε1).toMeasure τ =
      InformationTheory.subsetEntropyReal (noisyTriadicPMF ε hε0 hε1).toMeasure τ := by
  rcases finset_fin3_cases τ with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | rfl
  · simp
  · rw [subsetEntropyReal_singleton_eq_pmf, subsetEntropyReal_singleton_eq_pmf,
      noisyDyadicPMF_marginal1, noisyTriadicPMF_marginal1]
  · obtain ⟨e, he⟩ := noisyDyadic_marginal2_equiv ε hε0 hε1 hij
    rw [subsetEntropyReal_pair_eq_pmf _ hij, subsetEntropyReal_pair_eq_pmf _ hij, ← he,
      InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective]
  · have hmap : (noisyDyadicPMF ε hε0 hε1).map dyadicToTriadicEquiv =
        noisyTriadicPMF ε hε0 hε1 := by
      ext y
      rw [PMF.map_apply, tsum_eq_single (dyadicToTriadicEquiv.symm y)]
      · simp only [dyadicToTriadicEquiv.apply_symm_apply, ite_true,
          noisyDyadicPMF_apply, noisyTriadicPMF_apply]
        have htri : isTriadicState y = isDyadicState (dyadicToTriadicEquiv.symm y) := by
          have h := isTriadicState_dyadicToTriadicEquiv (dyadicToTriadicEquiv.symm y)
          rw [dyadicToTriadicEquiv.apply_symm_apply] at h
          exact h
        rw [htri]
      · intro x hx
        exact ite_eq_right fun h ↦
          hx (dyadicToTriadicEquiv.injective
            (h.symm.trans (dyadicToTriadicEquiv.apply_symm_apply y).symm))
    rw [InformationTheory.subsetEntropyReal_univ, InformationTheory.subsetEntropyReal_univ,
      InformationTheory.shannonEntropyReal_toMeasure,
      InformationTheory.shannonEntropyReal_toMeasure,
      ← hmap, InformationTheory.pmfShannonEntropyReal_map_of_injective _
        dyadicToTriadicEquiv.injective]

/-- `noisyDyadicPMF ε` and `noisyTriadicPMF ε` have identical `higherMutualInfo` for every
subset `τ : Finset (Fin 3)`. -/
theorem higherMutualInfo_noisyDyadic_eq_noisyTriadic (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (τ : Finset (Fin 3)) :
    higherMutualInfo (noisyDyadicPMF ε hε0 hε1).toMeasure τ =
      higherMutualInfo (noisyTriadicPMF ε hε0 hε1).toMeasure τ := by
  rw [higherMutualInfo_def, higherMutualInfo_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [subsetEntropyReal_noisyDyadic_eq_noisyTriadic ε hε0 hε1 η]

end InformationIndistinguishability

/-! ### 4. Categorical MFI separation and non-vacuity witness -/

section SeparationAndWitness

private lemma update3_fin3 {α : Type*} [Zero α] (a b c : α) :
    Function.update (Function.update (Function.update (fun _ : Fin 3 ↦ (0 : α)) 2 c) 1 b) 0 a =
      ![a, b, c] := by
  ext m
  fin_cases m <;> rfl

/-- Evaluation of `catInteraction3` on `noisyDyadicPMF ε` at `(0 → 3, 0 → 3, 0 → 3)`, yielding
`0`. -/
theorem catInteraction3_noisyDyadic_03 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) :
    catInteraction3 (noisyDyadicPMF ε hε0 hε1) 0 1 2 0 3 0 3 0 3 = 0 := by
  rw [catInteraction3_def, update3_fin3, update3_fin3, update3_fin3, update3_fin3,
    update3_fin3, update3_fin3, update3_fin3, update3_fin3]
  simp only [noisyDyadicPMF_toReal]
  have h111 : isDyadicState ![3, 3, 3] = true := by decide
  have h100 : isDyadicState ![3, 0, 0] = false := by decide
  have h010 : isDyadicState ![0, 3, 0] = false := by decide
  have h001 : isDyadicState ![0, 0, 3] = false := by decide
  have h000 : isDyadicState ![0, 0, 0] = true := by decide
  have h011 : isDyadicState ![0, 3, 3] = false := by decide
  have h101 : isDyadicState ![3, 0, 3] = false := by decide
  have h110 : isDyadicState ![3, 3, 0] = false := by decide
  rw [h111, h100, h010, h001, h000, h011, h101, h110]
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h : (1 - 56 * ε) / 8 * ε * ε * ε = 0
  · simp [h]
  · rw [div_self h, Real.log_one]

/-- Evaluation of `catInteraction3` on `noisyTriadicPMF ε` at `(0 → 3, 0 → 3, 0 → 3)`, yielding
`Real.log (ε / ((1 - 56 * ε) / 8))`. -/
theorem catInteraction3_noisyTriadic_03 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) :
    catInteraction3 (noisyTriadicPMF ε hε0 hε1) 0 1 2 0 3 0 3 0 3 =
      Real.log (ε / ((1 - 56 * ε) / 8)) := by
  rw [catInteraction3_def, update3_fin3, update3_fin3, update3_fin3, update3_fin3,
    update3_fin3, update3_fin3, update3_fin3, update3_fin3]
  simp only [noisyTriadicPMF_toReal]
  have h111 : isTriadicState ![3, 3, 3] = false := by decide
  have h100 : isTriadicState ![3, 0, 0] = false := by decide
  have h010 : isTriadicState ![0, 3, 0] = false := by decide
  have h001 : isTriadicState ![0, 0, 3] = false := by decide
  have h000 : isTriadicState ![0, 0, 0] = true := by decide
  have h011 : isTriadicState ![0, 3, 3] = false := by decide
  have h101 : isTriadicState ![3, 0, 3] = false := by decide
  have h110 : isTriadicState ![3, 3, 0] = false := by decide
  rw [h111, h100, h010, h001, h000, h011, h101, h110]
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases hε : ε = 0
  · simp [hε]
  · congr 1
    field_simp

private def ordPairFin4 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

private lemma sum_Ioi_fin4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M) :
    (∑ x₀ : Fin 4, ∑ x₁ ∈ Finset.Ioi x₀, f x₀ x₁) =
      ∑ k : Fin 6, f (ordPairFin4 k).1 (ordPairFin4 k).2 := by
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.sum_univ_four, Fin.sum_univ_six, h0, h1, h2, h3]
  simp [ordPairFin4, add_assoc]

private def numLegalCount (legal : Fin 4 → Fin 4 → Fin 4 → Bool)
    (x₀ x₁ y₀ y₁ z₀ z₁ : Fin 4) : ℕ :=
  (if legal x₁ y₁ z₁ then 1 else 0) +
    (if legal x₁ y₀ z₀ then 1 else 0) +
    (if legal x₀ y₁ z₀ then 1 else 0) +
    (if legal x₀ y₀ z₁ then 1 else 0)

private def denLegalCount (legal : Fin 4 → Fin 4 → Fin 4 → Bool)
    (x₀ x₁ y₀ y₁ z₀ z₁ : Fin 4) : ℕ :=
  (if legal x₀ y₀ z₀ then 1 else 0) +
    (if legal x₀ y₁ z₁ then 1 else 0) +
    (if legal x₁ y₀ z₁ then 1 else 0) +
    (if legal x₁ y₁ z₀ then 1 else 0)

private lemma prod_four_legal_eq (legal : (Fin 3 → Fin 4) → Bool)
    (legal3 : Fin 4 → Fin 4 → Fin 4 → Bool)
    (hleg : ∀ a b c : Fin 4, legal ![a, b, c] = legal3 a b c)
    (p ε : ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : Fin 4) :
    (if legal ![a₁, b₁, c₁] then p else ε) * (if legal ![a₂, b₂, c₂] then p else ε) *
        (if legal ![a₃, b₃, c₃] then p else ε) * (if legal ![a₄, b₄, c₄] then p else ε) =
      p ^ ((if legal3 a₁ b₁ c₁ then 1 else 0) + (if legal3 a₂ b₂ c₂ then 1 else 0) +
          (if legal3 a₃ b₃ c₃ then 1 else 0) + (if legal3 a₄ b₄ c₄ then 1 else 0)) *
        ε ^ (4 - ((if legal3 a₁ b₁ c₁ then 1 else 0) + (if legal3 a₂ b₂ c₂ then 1 else 0) +
          (if legal3 a₃ b₃ c₃ then 1 else 0) + (if legal3 a₄ b₄ c₄ then 1 else 0))) := by
  rw [hleg, hleg, hleg, hleg]
  cases legal3 a₁ b₁ c₁ <;> cases legal3 a₂ b₂ c₂ <;>
    cases legal3 a₃ b₃ c₃ <;> cases legal3 a₄ b₄ c₄ <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ring

private lemma symCatInteraction3_noisyEight (q : PMF (Fin 3 → Fin 4))
    (legal : (Fin 3 → Fin 4) → Bool) (legal3 : Fin 4 → Fin 4 → Fin 4 → Bool)
    (hleg : ∀ a b c : Fin 4, legal ![a, b, c] = legal3 a b c)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (hq : ∀ s : Fin 3 → Fin 4, (q s).toReal = if legal s then (1 - 56 * ε) / 8 else ε)
    (ha4 : ∀ kx ky kz : Fin 6,
      numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
        (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 < 4)
    (netCount : ℤ)
    (hsum :
      (∑ kx : Fin 6, ∑ ky : Fin 6, ∑ kz : Fin 6,
        ((denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
            (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ) -
          (numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
            (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ))) =
      netCount) :
    symCatInteraction3 q = (netCount : ℝ) * Real.log (ε / ((1 - 56 * ε) / 8)) := by
  set p : ℝ := (1 - 56 * ε) / 8
  have hp_nn : 0 ≤ p := by dsimp [p]; linarith
  have hterm : ∀ x₀ x₁ y₀ y₁ z₀ z₁ : Fin 4,
      catInteraction3 q 0 1 2 x₀ x₁ y₀ y₁ z₀ z₁ =
        Real.log
          ((p ^ numLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁ *
              ε ^ (4 - numLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁)) /
            (p ^ denLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁ *
              ε ^ (4 - denLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁))) := by
    intro x₀ x₁ y₀ y₁ z₀ z₁
    rw [catInteraction3_def, update3_fin3, update3_fin3, update3_fin3, update3_fin3,
      update3_fin3, update3_fin3, update3_fin3, update3_fin3]
    simp_rw [hq]
    rw [prod_four_legal_eq legal legal3 hleg p ε x₁ y₁ z₁ x₁ y₀ z₀ x₀ y₁ z₀ x₀ y₀ z₁,
      prod_four_legal_eq legal legal3 hleg p ε x₀ y₀ z₀ x₀ y₁ z₁ x₁ y₀ z₁ x₁ y₁ z₀]
    rfl
  rw [symCatInteraction3_def]
  simp_rw [hterm, sum_Ioi_fin4]
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · have hzero : ∀ kx ky kz : Fin 6,
        Real.log
          ((p ^ numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
              (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 *
            (0 : ℝ) ^ (4 - numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
              (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2)) /
           (p ^ denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
              (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 *
            (0 : ℝ) ^ (4 - denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
              (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2))) =
        0 := by
      intro kx ky kz
      have hlt := ha4 kx ky kz
      have hne : 4 - numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
          (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 ≠ 0 := by
        omega
      rw [zero_pow hne, mul_zero, zero_div, Real.log_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    simp
  · rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · have hzero : ∀ a b : ℕ,
          Real.log (((0 : ℝ) ^ a * ε ^ (4 - a)) / ((0 : ℝ) ^ b * ε ^ (4 - b))) = 0 := by
        intro a b
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
          · simp [div_self (pow_pos hε_pos 4).ne']
          · rw [zero_pow hb_pos.ne', zero_mul, div_zero, Real.log_zero]
        · rw [zero_pow ha_pos.ne', zero_mul, zero_div, Real.log_zero]
      rw [← hp0]
      simp_rw [hzero, Finset.sum_const_zero]
      simp [Real.log_zero]
    · have hlog_term : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
          Real.log ((p ^ a * ε ^ (4 - a)) / (p ^ b * ε ^ (4 - b))) =
            (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.log (ε / p) := by
        intro a b ha hb
        have hnum_pos : 0 < p ^ a * ε ^ (4 - a) :=
          mul_pos (pow_pos hp_pos a) (pow_pos hε_pos (4 - a))
        have hden_pos : 0 < p ^ b * ε ^ (4 - b) :=
          mul_pos (pow_pos hp_pos b) (pow_pos hε_pos (4 - b))
        rw [Real.log_div hnum_pos.ne' hden_pos.ne',
          Real.log_mul (pow_pos hp_pos a).ne' (pow_pos hε_pos (4 - a)).ne',
          Real.log_mul (pow_pos hp_pos b).ne' (pow_pos hε_pos (4 - b)).ne',
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_div hε_pos.ne' hp_pos.ne']
        have hca : ((4 - a : ℕ) : ℝ) = 4 - (a : ℝ) := by
          rw [Nat.cast_sub ha]; norm_num
        have hcb : ((4 - b : ℕ) : ℝ) = 4 - (b : ℝ) := by
          rw [Nat.cast_sub hb]; norm_num
        rw [hca, hcb]
        push_cast
        ring
      have ha_le : ∀ x₀ x₁ y₀ y₁ z₀ z₁ : Fin 4, numLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁ ≤ 4 := by
        intro x₀ x₁ y₀ y₁ z₀ z₁
        dsimp [numLegalCount]
        split_ifs <;> omega
      have hb_le : ∀ x₀ x₁ y₀ y₁ z₀ z₁ : Fin 4, denLegalCount legal3 x₀ x₁ y₀ y₁ z₀ z₁ ≤ 4 := by
        intro x₀ x₁ y₀ y₁ z₀ z₁
        dsimp [denLegalCount]
        split_ifs <;> omega
      have hcongr :
          (∑ kx : Fin 6, ∑ ky : Fin 6, ∑ kz : Fin 6,
            Real.log
              ((p ^ numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                  (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 *
                ε ^ (4 - numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                  (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2)) /
               (p ^ denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                  (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 *
                ε ^ (4 - denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                  (ordPairFin4 ky).1 (ordPairFin4 ky).2
                  (ordPairFin4 kz).1 (ordPairFin4 kz).2)))) =
          ∑ kx : Fin 6, ∑ ky : Fin 6, ∑ kz : Fin 6,
            (((denLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ) -
              (numLegalCount legal3 (ordPairFin4 kx).1 (ordPairFin4 kx).2
                (ordPairFin4 ky).1 (ordPairFin4 ky).2
                (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ) : ℤ) : ℝ) *
              Real.log (ε / p) := by
        refine Finset.sum_congr rfl fun kx _ ↦ Finset.sum_congr rfl fun ky _ ↦
          Finset.sum_congr rfl fun kz _ ↦ hlog_term _ _ (ha_le _ _ _ _ _ _) (hb_le _ _ _ _ _ _)
      rw [hcongr]
      simp_rw [← Finset.sum_mul, ← Int.cast_sum]
      rw [hsum]

private def isDyadicTriple (x y z : Fin 4) : Bool :=
  let bx := fin4ToBits x
  let by_ := fin4ToBits y
  let bz := fin4ToBits z
  (bx.1 == by_.2) && (by_.1 == bz.2) && (bz.1 == bx.2)

private def isTriadicTriple (x y z : Fin 4) : Bool :=
  let bx := fin4ToBits x
  let by_ := fin4ToBits y
  let bz := fin4ToBits z
  ((bx.1 != (by_.1 != bz.1)) == false) && (bx.2 == by_.2) && (by_.2 == bz.2)

private lemma dyadic_numLegalCount_lt_four :
    ∀ kx ky kz : Fin 6,
      numLegalCount isDyadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
        (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 < 4 := by
  decide

private lemma triadic_numLegalCount_lt_four :
    ∀ kx ky kz : Fin 6,
      numLegalCount isTriadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
        (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 < 4 := by
  decide

private lemma dyadic_netLegalCount :
    (∑ kx : Fin 6, ∑ ky : Fin 6, ∑ kz : Fin 6,
      ((denLegalCount isDyadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
          (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ) -
        (numLegalCount isDyadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
          (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ))) =
    0 := by
  decide

private lemma triadic_netLegalCount :
    (∑ kx : Fin 6, ∑ ky : Fin 6, ∑ kz : Fin 6,
      ((denLegalCount isTriadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
          (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ) -
        (numLegalCount isTriadicTriple (ordPairFin4 kx).1 (ordPairFin4 kx).2
          (ordPairFin4 ky).1 (ordPairFin4 ky).2 (ordPairFin4 kz).1 (ordPairFin4 kz).2 : ℤ))) =
    64 := by
  decide

/-- Symmetrized categorical 3-point interaction `symCatInteraction3` of `noisyDyadicPMF ε`
vanishes (`0`) across all 216 ordered triples. -/
theorem symCatInteraction3_noisyDyadic (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) :
    symCatInteraction3 (noisyDyadicPMF ε hε0 hε1) = 0 := by
  have h := symCatInteraction3_noisyEight (noisyDyadicPMF ε hε0 hε1) isDyadicState isDyadicTriple
    (fun _ _ _ ↦ rfl) ε hε0 hε1 (noisyDyadicPMF_toReal ε hε0 hε1)
    dyadic_numLegalCount_lt_four 0 dyadic_netLegalCount
  simpa using h

/-- Symmetrized categorical 3-point interaction `symCatInteraction3` of `noisyTriadicPMF ε`
equals `64 * Real.log (ε / ((1 - 56 * ε) / 8))` across all 216 ordered triples. -/
theorem symCatInteraction3_noisyTriadic (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) :
    symCatInteraction3 (noisyTriadicPMF ε hε0 hε1) =
      64 * Real.log (ε / ((1 - 56 * ε) / 8)) := by
  have h := symCatInteraction3_noisyEight (noisyTriadicPMF ε hε0 hε1) isTriadicState
    isTriadicTriple (fun _ _ _ ↦ rfl) ε hε0 hε1 (noisyTriadicPMF_toReal ε hε0 hε1)
    triadic_numLegalCount_lt_four 64 triadic_netLegalCount
  simpa using h

/-- **Categorical MFI separation of dyadic and triadic distributions**: for `0 < ε < 1 / 64`,
`symCatInteraction3 (noisyTriadicPMF ε) < 0` while `symCatInteraction3 (noisyDyadicPMF ε) = 0`,
even though `dyadicPMF` and `triadicPMF` (as well as `noisyDyadicPMF ε` and `noisyTriadicPMF ε`)
have identical subset Shannon entropies and higher-order mutual informations on every
`τ : Finset (Fin 3)`. -/
theorem dyadic_triadic_separated (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 64) :
    symCatInteraction3 (noisyTriadicPMF ε hε0.le (by linarith)) < 0 ∧
      symCatInteraction3 (noisyDyadicPMF ε hε0.le (by linarith)) = 0 ∧
      (∀ τ : Finset (Fin 3),
        InformationTheory.subsetEntropyReal dyadicPMF.toMeasure τ =
          InformationTheory.subsetEntropyReal triadicPMF.toMeasure τ) ∧
      (∀ τ : Finset (Fin 3),
        higherMutualInfo dyadicPMF.toMeasure τ =
          higherMutualInfo triadicPMF.toMeasure τ) ∧
      (∀ τ : Finset (Fin 3),
        InformationTheory.subsetEntropyReal
            (noisyDyadicPMF ε hε0.le (by linarith)).toMeasure τ =
          InformationTheory.subsetEntropyReal
            (noisyTriadicPMF ε hε0.le (by linarith)).toMeasure τ) ∧
      (∀ τ : Finset (Fin 3),
        higherMutualInfo (noisyDyadicPMF ε hε0.le (by linarith)).toMeasure τ =
          higherMutualInfo (noisyTriadicPMF ε hε0.le (by linarith)).toMeasure τ) := by
  have h56 : 56 * ε ≤ 1 := by linarith
  have hp_pos : 0 < (1 - 56 * ε) / 8 := by linarith
  have hlt_one : ε / ((1 - 56 * ε) / 8) < 1 := by
    rw [div_lt_one hp_pos]
    linarith
  have hratio_pos : 0 < ε / ((1 - 56 * ε) / 8) := div_pos hε0 hp_pos
  have hlog_neg : Real.log (ε / ((1 - 56 * ε) / 8)) < 0 :=
    Real.log_neg hratio_pos hlt_one
  refine ⟨?_, symCatInteraction3_noisyDyadic ε hε0.le h56,
    subsetEntropyReal_dyadic_eq_triadic, higherMutualInfo_dyadic_eq_triadic,
    subsetEntropyReal_noisyDyadic_eq_noisyTriadic ε hε0.le h56,
    higherMutualInfo_noisyDyadic_eq_noisyTriadic ε hε0.le h56⟩
  rw [symCatInteraction3_noisyTriadic ε hε0.le h56]
  linarith

/-- Domain-authentic non-vacuity witness at `ε = 1 / 128` (`p = 9 / 128`), verifying strict
positivity of all 64 state probabilities, exact log-ratio values `0` (dyadic) and
`Real.log (1 / 9)` (triadic) at `(0 → 3, 0 → 3, 0 → 3)`, and symmetrized separation
`64 * Real.log (1 / 9) < 0` vs `0`. -/
theorem dyadic_triadic_witness :
    let ε : ℝ := 1 / 128
    have h0 : 0 ≤ ε := by norm_num
    have h1 : 56 * ε ≤ 1 := by norm_num
    let dy := noisyDyadicPMF ε h0 h1
    let tri := noisyTriadicPMF ε h0 h1
    (1 - 56 * ε) / 8 = 9 / 128 ∧
      (∀ s : Fin 3 → Fin 4, 0 < (dy s).toReal ∧ 0 < (tri s).toReal) ∧
      catInteraction3 dy 0 1 2 0 3 0 3 0 3 = 0 ∧
      catInteraction3 tri 0 1 2 0 3 0 3 0 3 = Real.log (1 / 9) ∧
      symCatInteraction3 dy = 0 ∧
      symCatInteraction3 tri = 64 * Real.log (1 / 9) ∧
      symCatInteraction3 tri < 0 := by
  intro ε h0 h1 dy tri
  have hp_eq : (1 - 56 * ε) / 8 = 9 / 128 := by norm_num [ε]
  have hratio_eq : ε / ((1 - 56 * ε) / 8) = 1 / 9 := by norm_num [ε]
  have hpos_all : ∀ s : Fin 3 → Fin 4, 0 < (dy s).toReal ∧ 0 < (tri s).toReal := fun s ↦ by
    simp only [dy, tri, noisyDyadicPMF_toReal, noisyTriadicPMF_toReal]
    constructor <;> split_ifs <;> norm_num [ε]
  have hsep := dyadic_triadic_separated ε (by norm_num) (by norm_num)
  refine ⟨hp_eq, hpos_all, catInteraction3_noisyDyadic_03 ε h0 h1, ?_,
    symCatInteraction3_noisyDyadic ε h0 h1, ?_, hsep.1⟩
  · rw [catInteraction3_noisyTriadic_03 ε h0 h1, hratio_eq]
  · rw [symCatInteraction3_noisyTriadic ε h0 h1, hratio_eq]

end SeparationAndWitness

end Papers.arxiv_2205_04440

end
