module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LevyConcentration
public import Papers.arxiv_2201_09861.ExtremalCharFun
public import Papers.arxiv_2201_09861.KanterSkellam

import Mathlib.Analysis.MeanInequalities

/-!
# Variance-Matching Conjecture for Extremal Sums

This module formalizes the heterogeneous variance-matching comparison conjecture from Section 6 of
Juškevičius (`ExtremalVarianceConjecture`), proves existence and uniqueness of the variance-matched
parameter `α_bar ∈ (0, 1]`, establishes the `[1 / 2, 1]` symmetric-trinomial bridge and the
centered `(-1, 1]` comparison when `α_i ∈ [3 / 4, 1]` via positivity of characteristic functions
and weighted AM-GM, and refutes the unrestricted conjecture at `n = 3` (`α = (1 / 2, 1 / 2, 1 / 3)`
versus `α_bar = 4 / 9`, where `243 / 729 > 241 / 729`). All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2201_09861.ExtremalVarianceConjecture`,
  `Papers.arxiv_2201_09861.extremalVarianceConjecture_def`,
  `Papers.arxiv_2201_09861.extremalVarianceConjecture_iff`: statement of the variance-matching
  comparison conjecture for sums of independent Juškevičius extremal laws.
* `Papers.arxiv_2201_09861.existsUnique_matchingVarianceAlpha`: existence and uniqueness of the
  variance-matched parameter `α_bar ∈ (0, 1]`.
* `Papers.arxiv_2201_09861.juskeviciusIntMeasure_eq_symTrinomialMeasure`,
  `juskeviciusMeasure_pi_sum_Ioc_neg_one_one_le_of_mem_Icc_three_fourths_one`:
  symmetric-trinomial identification on `[1 / 2, 1]` and centered `(-1, 1]` variance-matching
  inequality on `[3 / 4, 1]^n`.
* `Papers.arxiv_2201_09861.one_third_le_levyConc_juskeviciusMeasure_pi_three`,
  `Papers.arxiv_2201_09861.levyConc_juskeviciusMeasure_pi_three_four_ninths`,
  `Papers.arxiv_2201_09861.not_extremalVarianceConjecture`: explicit `n = 3` evaluation and
  refutation of `ExtremalVarianceConjecture`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`),
lines 331–338 (Section 6 conjecture and `[3 / 4, 1]` discussion).

## Formalization Notes

The unrestricted conjecture in Section 6 (`KolmRogArxiv.tex`, `arXiv:2201.09861v1`, lines 333–338)
does not hold across `(0, 1]^n`: at `n = 3`, `α = (1 / 2, 1 / 2, 1 / 3)`, and the unique
variance-matched parameter `α_bar = 4 / 9`, `Q_2(T_1(1 / 2) + T_2(1 / 2) + T_3(1 / 3)) ≥ 1 / 3 =
243 / 729 > 241 / 729 = Q_2(T_1(4 / 9) + T_2(4 / 9) + T_3(4 / 9))`
(`not_extremalVarianceConjecture`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2201_09861

/-- The variance-matching extremal comparison statement for independent Juškevičius distributions:
for every `n ≥ 1`, `α : Fin n → ℝ` with `α i ∈ (0, 1]`, and `α_bar ∈ (0, 1]` matching the total
variance `∑ i, Var(T(α_i)) = n · Var(T(α_bar))`, the length-`2` Lévy concentration of
`T_1(α_1) + ⋯ + T_n(α_n)` is bounded above by that of `T_1(α_bar) + ⋯ + T_n(α_bar)`. -/
@[expose] def ExtremalVarianceConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (α : Fin n → ℝ), (∀ i, α i ∈ Set.Ioc 0 1) →
    ∀ α_bar ∈ Set.Ioc 0 1,
      (∑ i, variance id (juskeviciusMeasure (α i)) =
        (n : ℝ) * variance id (juskeviciusMeasure α_bar)) →
      levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
          (Measure.pi fun i ↦ juskeviciusMeasure (α i)) 2 ≤
        levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
          (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α_bar) 2

/-- Definitional expansion of `ExtremalVarianceConjecture`. -/
theorem extremalVarianceConjecture_def :
    ExtremalVarianceConjecture =
      (∀ (n : ℕ) [NeZero n] (α : Fin n → ℝ), (∀ i, α i ∈ Set.Ioc 0 1) →
        ∀ α_bar ∈ Set.Ioc 0 1,
          (∑ i, variance id (juskeviciusMeasure (α i)) =
            (n : ℝ) * variance id (juskeviciusMeasure α_bar)) →
          levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
              (Measure.pi fun i ↦ juskeviciusMeasure (α i)) 2 ≤
            levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
              (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α_bar) 2) :=
  rfl

/-- Logical equivalence characterization of `ExtremalVarianceConjecture`. -/
@[simp, grind =]
theorem extremalVarianceConjecture_iff :
    ExtremalVarianceConjecture ↔
      ∀ (n : ℕ) [NeZero n] (α : Fin n → ℝ), (∀ i, α i ∈ Set.Ioc 0 1) →
        ∀ α_bar ∈ Set.Ioc 0 1,
          (∑ i, variance id (juskeviciusMeasure (α i)) =
            (n : ℝ) * variance id (juskeviciusMeasure α_bar)) →
          levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
              (Measure.pi fun i ↦ juskeviciusMeasure (α i)) 2 ≤
            levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
              (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α_bar) 2 :=
  Iff.rfl

/-- For every `n ≥ 1` and every `α : Fin n → ℝ`, there exists a unique `α_bar ∈ (0, 1]` satisfying
the variance-matching equation `∑ i, Var(T(α_i)) = n · Var(T(α_bar))`. -/
theorem existsUnique_matchingVarianceAlpha (n : ℕ) [NeZero n] (α : Fin n → ℝ) :
    ∃! α_bar : ℝ, α_bar ∈ Set.Ioc 0 1 ∧
      ∑ i, variance id (juskeviciusMeasure (α i)) =
        (n : ℝ) * variance id (juskeviciusMeasure α_bar) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have havg_nonneg :
      (∑ i, variance id (juskeviciusMeasure (α i))) / (n : ℝ) ∈ Set.Ici (0 : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _) hn_pos.le
  obtain ⟨α_bar, hmem, heq⟩ := bijOn_variance_juskeviciusMeasure.surjOn havg_nonneg
  refine ⟨α_bar, ⟨hmem, ?_⟩, fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
  · dsimp only at heq
    rw [heq]; field_simp [hn_pos.ne']
  · refine bijOn_variance_juskeviciusMeasure.injOn hβ_mem hmem ?_
    dsimp only at heq ⊢
    rw [heq]
    field_simp [hn_pos.ne']
    linarith [hβ_eq]

/-- On `[1 / 2, 1]`, `juskeviciusIntMeasure α` coincides with the symmetric trinomial distribution
`symTrinomialMeasure (1 - α)` placing mass `1 - α` at `±1` and `2 α - 1` at `0`. -/
theorem juskeviciusIntMeasure_eq_symTrinomialMeasure {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    juskeviciusIntMeasure α = symTrinomialMeasure (1 - α) := by
  apply Measure.ext_of_singleton
  intro z
  by_cases hz : z ∈ ({-1, 0, 1} : Set ℤ)
  · rcases hz with rfl | rfl | rfl
    · rw [symTrinomialMeasure_singleton_neg_one, ← ENNReal.ofReal_toReal
        (measure_ne_top (juskeviciusIntMeasure α) {-1}), ← measureReal_def,
        juskeviciusIntMeasure_real_singleton_neg_one_of_mem_Icc hα]
    · rw [symTrinomialMeasure_singleton_zero, ← ENNReal.ofReal_toReal
        (measure_ne_top (juskeviciusIntMeasure α) {0}), ← measureReal_def,
        juskeviciusIntMeasure_real_singleton_zero_of_mem_Icc hα]
      congr 1; ring
    · rw [symTrinomialMeasure_singleton_one, ← ENNReal.ofReal_toReal
        (measure_ne_top (juskeviciusIntMeasure α) {1}), ← measureReal_def,
        juskeviciusIntMeasure_real_singleton_one_of_mem_Icc hα]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have h0 : juskeviciusIntMeasure α {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (by simp [hz.1, hz.2.1, hz.2.2]))
        (juskeviciusIntMeasure_compl_three_point_of_mem_Icc hα)
    rw [h0, symTrinomialMeasure_singleton_of_ne (1 - α) hz.1 hz.2.1 hz.2.2]

/-- **Centered variance-matching bound in the `[3 / 4, 1]` regime**: when `α i ∈ [3 / 4, 1]` for
all `i : Fin n`, `α_bar ∈ (0, 1]`, and `∑ i, Var(T(α_i)) = n · Var(T(α_bar))`, the `(-1, 1]`
probability of `T_1(α_1) + ⋯ + T_n(α_n)` is at most that of `T_1(α_bar) + ⋯ + T_n(α_bar)`. -/
theorem juskeviciusMeasure_pi_sum_Ioc_neg_one_one_le_of_mem_Icc_three_fourths_one
    {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc (3 / 4 : ℝ) 1)
    {α_bar : ℝ} (hα_bar : α_bar ∈ Set.Ioc 0 1)
    (hvar : ∑ i, variance id (juskeviciusMeasure (α i)) =
      (n : ℝ) * variance id (juskeviciusMeasure α_bar)) :
    (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} ≤
      (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α_bar).real
        {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsProbabilityMeasure (Measure.pi fun i : Fin 0 ↦ juskeviciusMeasure (α i)) := by
      have : ∀ i : Fin 0, IsProbabilityMeasure (juskeviciusMeasure (α i)) := fun i ↦ i.elim0
      infer_instance
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ juskeviciusMeasure α_bar) := by
      have : ∀ _ : Fin 0, IsProbabilityMeasure (juskeviciusMeasure α_bar) := fun i ↦ i.elim0
      infer_instance
    have huniv : {z : Fin 0 → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} = Set.univ := by
      ext z; simp
    rw [huniv, probReal_univ, probReal_univ]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    -- Identify `α_bar = (∑ i, α i) / n ∈ [3 / 4, 1]`
    set m : ℝ := (∑ i, α i) / (n : ℝ)
    have hm_Icc : m ∈ Set.Icc (3 / 4 : ℝ) 1 := by
      refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩
      · calc (3 / 4 : ℝ) * (n : ℝ) = ∑ _ : Fin n, (3 / 4 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i : Fin n, α i := Finset.sum_le_sum fun i _ ↦ (hα i).1
      · calc ∑ i : Fin n, α i ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hα i).2
          _ = 1 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hα_half : ∀ i : Fin n, α i ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      fun i ↦ ⟨by linarith [(hα i).1], (hα i).2⟩
    have hm_half : m ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hm_Icc.1], hm_Icc.2⟩
    have hvar_m : (n : ℝ) * variance id (juskeviciusMeasure m) =
        ∑ i, variance id (juskeviciusMeasure (α i)) := by
      rw [variance_juskeviciusMeasure_of_mem_Icc_half_one hm_half]
      have hterm : ∀ i : Fin n, variance id (juskeviciusMeasure (α i)) = 2 * (1 - α i) :=
        fun i ↦ variance_juskeviciusMeasure_of_mem_Icc_half_one (hα_half i)
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp only [m]
      field_simp [hn_pos.ne']
    have hαbar_eq : α_bar = m := by
      refine bijOn_variance_juskeviciusMeasure.injOn hα_bar ⟨by linarith [hm_Icc.1], hm_Icc.2⟩ ?_
      apply mul_left_cancel₀ hn_pos.ne'
      linarith
    subst hαbar_eq
    -- Express both sides via `symTrinomial_sum_zero_one_eq_setIntegral_Icc`
    have hrep : ∀ {β : Fin n → ℝ}, (∀ i, β i ∈ Set.Icc (1 / 2 : ℝ) 1) →
        (Measure.pi fun i ↦ juskeviciusMeasure (β i)).real
            {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} =
          (1 / Real.pi) * ∫ t in Set.Icc (0 : ℝ) Real.pi,
            (1 + Real.cos t) * ∏ i, (1 - 2 * (1 - β i) * (1 - Real.cos t)) := by
      intro β hβ
      rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure β measurableSet_Ioc]
      have hmeas_eq :
          (Measure.pi fun i ↦ juskeviciusIntMeasure (β i)) =
            Measure.pi fun i ↦ symTrinomialMeasure (1 - β i) := by
        congr 1; ext i : 1
        exact juskeviciusIntMeasure_eq_symTrinomialMeasure (hβ i)
      have hset_eq :
          {z : Fin n → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1} =
            {z : Fin n → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ by
          have : (-1 : ℤ) < ∑ i, z i := by exact_mod_cast h1
          have : ∑ i, z i ≤ (1 : ℤ) := by exact_mod_cast h2
          omega, by rintro (h0 | h1) <;> [rw [h0]; rw [h1]] <;> norm_num⟩
      have hp : ∀ i : Fin n, 1 - β i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        fun i ↦ ⟨by linarith [(hβ i).2], by linarith [(hβ i).1]⟩
      rw [hmeas_eq, hset_eq, symTrinomial_sum_zero_one_eq_setIntegral_Icc hp]
    rw [hrep hα_half, hrep (fun _ ↦ hm_half)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint_lhs : IntegrableOn
        (fun t : ℝ ↦ (1 + Real.cos t) * ∏ i : Fin n, (1 - 2 * (1 - α i) * (1 - Real.cos t)))
        (Set.Icc (0 : ℝ) Real.pi) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ (1 + Real.cos t) * ∏ _ : Fin n, (1 - 2 * (1 - m) * (1 - Real.cos t)))
        (Set.Icc (0 : ℝ) Real.pi) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun t _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.neg_one_le_cos t])
    -- Weighted AM-GM on the nonnegative factors `z i = 1 - 2 * (1 - α i) * (1 - cos t) ≥ 0`
    let w : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
    let z : Fin n → ℝ := fun i ↦ 1 - 2 * (1 - α i) * (1 - Real.cos t)
    have hz_nonneg : ∀ i : Fin n, 0 ≤ z i := fun i ↦ by
      dsimp only [z]
      have hp_le : 1 - α i ≤ 1 / 4 := by linarith [(hα i).1]
      have hp_nn : 0 ≤ 1 - α i := by linarith [(hα i).2]
      have h1cos_nn : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have h1cos_le : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
      nlinarith
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw_sum : ∑ i : Fin n, w i = 1 := by
      dsimp only [w]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum
      (fun i _ ↦ hz_nonneg i)
    have harith : ∑ i : Fin n, w i * z i = 1 - 2 * (1 - m) * (1 - Real.cos t) := by
      dsimp only [w, z, m]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      field_simp [hn_pos.ne']
    rw [harith] at hamgm
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz_nonneg i) _) hamgm n
    rw [← Finset.prod_pow] at hpow
    have hprod_eq : (∏ i : Fin n, (z i ^ w i) ^ n) = ∏ i : Fin n, z i :=
      Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nonneg i),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rw [hprod_eq] at hpow
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hpow

/-! #### Explicit `n = 3` Counterexample to `ExtremalVarianceConjecture` -/

private lemma intCast_mem_Ioc_add_two_iff (x : ℝ) (w : ℤ) :
    (w : ℝ) ∈ Set.Ioc x (x + 2) ↔ w = ⌊x⌋ + 1 ∨ w = ⌊x⌋ + 2 := by
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo : ⌊x⌋ < w := by
      have : (⌊x⌋ : ℝ) < (w : ℝ) := (Int.floor_le x).trans_lt h1
      exact_mod_cast this
    have hhi : w < ⌊x⌋ + 3 := by
      have : (w : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by
        push_cast; linarith [Int.lt_floor_add_one x]
      exact_mod_cast this
    omega
  · rintro (rfl | rfl)
    · exact ⟨by push_cast; linarith [Int.lt_floor_add_one x],
        by push_cast; linarith [Int.floor_le x]⟩
    · exact ⟨by push_cast; linarith [Int.lt_floor_add_one x],
        by push_cast; linarith [Int.floor_le x]⟩

private lemma pi_fin3_measureReal_eq_triple_sum {ν : Fin 3 → Measure ℤ}
    [∀ i, IsProbabilityMeasure (ν i)] (B : Fin 3 → Finset ℤ)
    (hsupp : ∀ i, ν i (B i : Set ℤ)ᶜ = 0) (E : Set (Fin 3 → ℤ)) [DecidablePred (· ∈ E)] :
    (Measure.pi ν).real E =
      ∑ a ∈ B 0, ∑ b ∈ B 1, ∑ c ∈ B 2,
        if ![a, b, c] ∈ E then
          (ν 0).real {a} * (ν 1).real {b} * (ν 2).real {c}
        else 0 := by
  classical
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset B
  have hbox_compl : Measure.pi ν (box : Set (Fin 3 → ℤ))ᶜ = 0 := by
    have hbox_prob : ∀ i : Fin 3, ν i (B i : Set ℤ) = 1 :=
      fun i ↦ (prob_compl_eq_zero_iff (B i).measurableSet).mp (hsupp i)
    refine (prob_compl_eq_zero_iff box.measurableSet).mpr ?_
    rw [show (box : Set (Fin 3 → ℤ)) = Set.univ.pi (fun i ↦ (B i : Set ℤ)) by ext z; simp [box],
      Measure.pi_pi]
    simp [hbox_prob]
  let boxE : Finset (Fin 3 → ℤ) := box.filter (· ∈ E)
  have hmeas_eq : Measure.pi ν E = Measure.pi ν (boxE : Set (Fin 3 → ℤ)) := by
    rw [show (boxE : Set (Fin 3 → ℤ)) = E ∩ (box : Set (Fin 3 → ℤ)) by
      ext z; simp [boxE, and_comm]]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : E ⊆ E ∩ (box : Set (Fin 3 → ℤ)) ∪ (box : Set (Fin 3 → ℤ))ᶜ := fun z hz ↦
      if hzb : z ∈ (box : Set (Fin 3 → ℤ)) then Or.inl ⟨hz, hzb⟩ else Or.inr hzb
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hbox_compl]))
  have hfin_sum : ∀ T : Finset (Fin 3 → ℤ),
      (Measure.pi ν).real (T : Set (Fin 3 → ℤ)) = ∑ z ∈ T, (Measure.pi ν).real {z} := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert z T hz ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using hz)) T.measurableSet,
        Finset.sum_insert hz, ih]
  have hsing : ∀ z : Fin 3 → ℤ,
      (Measure.pi ν).real {z} = (ν 0).real {z 0} * (ν 1).real {z 1} * (ν 2).real {z 2} := by
    intro z
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_three]
    simp only [measureReal_def, mul_assoc]
  rw [show (Measure.pi ν).real E = (Measure.pi ν).real (boxE : Set (Fin 3 → ℤ)) by
      simp only [measureReal_def, hmeas_eq],
    hfin_sum boxE]
  simp_rw [hsing]
  rw [Finset.sum_filter]
  -- Bijection between `box = Fintype.piFinset B` and `(B 0 ×ˢ B 1) ×ˢ B 2`
  symm
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ ![p.1.1, p.1.2, p.2]) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c⟩ hp
    simp only [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp [hp.1.1, hp.1.2, hp.2]
  · rintro ⟨⟨a₁, b₁⟩, c₁⟩ _ ⟨⟨a₂, b₂⟩, c₂⟩ _ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp at h0 h1 h2
    ext <;> assumption
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    refine ⟨((z 0, z 1), z 2), by simp [hz 0, hz 1, hz 2], ?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨⟨a, b⟩, c⟩ _
    simp [mul_assoc]

/-- For `α = (1 / 2, 1 / 2, 1 / 3)`, the length-`2` Lévy concentration of
`T_1(1 / 2) + T_2(1 / 2) + T_3(1 / 3)` is at least `1 / 3` (attained on `(-1, 1]`). -/
theorem one_third_le_levyConc_juskeviciusMeasure_pi_three :
    (1 / 3 : ℝ) ≤
      levyConcHalfOpen (fun z : Fin 3 → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (![1 / 2, 1 / 2, 1 / 3] i)) 2 := by
  let α : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 3]
  have hprob_r : ∀ i : Fin 3, IsProbabilityMeasure (juskeviciusMeasure (α i)) := fun i ↦ by
    fin_cases i <;> exact isProbabilityMeasure_juskeviciusMeasure (by norm_num [α])
  have hprob_z : ∀ i : Fin 3, IsProbabilityMeasure (juskeviciusIntMeasure (α i)) := fun i ↦ by
    fin_cases i <;> exact isProbabilityMeasure_juskeviciusIntMeasure (by norm_num [α])
  have hmeas_sum : Measurable (fun z : Fin 3 → ℝ ↦ ∑ i, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hle := probReal_Ioc_le_levyConcHalfOpen (X := fun z : Fin 3 → ℝ ↦ ∑ i, z i)
    (P := Measure.pi fun i ↦ juskeviciusMeasure (α i)) hmeas_sum.aemeasurable 2 (-1)
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hle
  suffices hval :
      (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z : Fin 3 → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} = 1 / 3 by
    linarith
  rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure α measurableSet_Ioc]
  let B : Fin 3 → Finset ℤ := ![arithProgSupport 2, arithProgSupport 2, arithProgSupport 3]
  have h0_eq : juskeviciusIntMeasure (α 0) = arithProgIntMeasure 2 := by
    simpa [α] using juskeviciusIntMeasure_inv_nat (k := 2) (by omega)
  have h1_eq : juskeviciusIntMeasure (α 1) = arithProgIntMeasure 2 := by
    simpa [α] using juskeviciusIntMeasure_inv_nat (k := 2) (by omega)
  have h2_eq : juskeviciusIntMeasure (α 2) = arithProgIntMeasure 3 := by
    simpa [α] using juskeviciusIntMeasure_inv_nat (k := 3) (by omega)
  have hsupp : ∀ i : Fin 3, juskeviciusIntMeasure (α i) (B i : Set ℤ)ᶜ = 0 := fun i ↦ by
    fin_cases i
    · simpa [B, h0_eq] using arithProgIntMeasure_compl_support 2
    · simpa [B, h1_eq] using arithProgIntMeasure_compl_support 2
    · simpa [B, h2_eq] using arithProgIntMeasure_compl_support 3
  classical
  rw [pi_fin3_measureReal_eq_triple_sum B hsupp]
  have hset_mem : ∀ a b c : ℤ,
      (![a, b, c] ∈ {z : Fin 3 → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1}) ↔
        (a + b + c = 0 ∨ a + b + c = 1) := by
    intro a b c
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h := intCast_mem_Ioc_add_two_iff (-1) (a + b + c)
    rw [show (-1 : ℝ) + 2 = 1 by norm_num, show (⌊(-1 : ℝ)⌋ : ℤ) = -1 by norm_num] at h
    simpa [add_assoc] using h
  simp_rw [hset_mem, h0_eq, h1_eq, h2_eq]
  change ∑ a ∈ arithProgSupport 2, ∑ b ∈ arithProgSupport 2, ∑ c ∈ arithProgSupport 3,
      (if a + b + c = 0 ∨ a + b + c = 1 then
        (arithProgIntMeasure 2).real {a} * (arithProgIntMeasure 2).real {b} *
          (arithProgIntMeasure 3).real {c}
      else 0) = 1 / 3
  simp_rw [arithProgIntMeasure_real_singleton, arithProgSupport_two, arithProgSupport_three]
  norm_num

private def weightFourNinths : ℤ → ℕ
  | -2 => 1
  | -1 => 3
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | _ => 0

private lemma juskeviciusIntMeasure_four_ninths_real_eq_weight {z : ℤ}
    (hz : z ∈ Finset.Icc (-2 : ℤ) 2) :
    (juskeviciusIntMeasure (4 / 9 : ℝ)).real {z} = (weightFourNinths z : ℝ) / 9 := by
  obtain ⟨_, hm2, hm1, h0, h1, h2, _⟩ := juskeviciusIntMeasure_four_ninths_real_singletons
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hz
  interval_cases z
  · rw [hm2]; norm_num [weightFourNinths]
  · rw [hm1]; norm_num [weightFourNinths]
  · rw [h0]; norm_num [weightFourNinths]
  · rw [h1]; norm_num [weightFourNinths]
  · rw [h2]; norm_num [weightFourNinths]

private lemma sum_weightFourNinths_zero_one :
    (∑ a ∈ Finset.Icc (-2 : ℤ) 2, ∑ b ∈ Finset.Icc (-2 : ℤ) 2, ∑ c ∈ Finset.Icc (-2 : ℤ) 2,
      if a + b + c = 0 ∨ a + b + c = 1 then
        weightFourNinths a * weightFourNinths b * weightFourNinths c
      else 0) = 241 := by
  decide

private lemma sum_weightFourNinths_pair_le :
    ∀ k ∈ Finset.Icc (-7 : ℤ) 6,
      (∑ a ∈ Finset.Icc (-2 : ℤ) 2, ∑ b ∈ Finset.Icc (-2 : ℤ) 2, ∑ c ∈ Finset.Icc (-2 : ℤ) 2,
        if a + b + c = k ∨ a + b + c = k + 1 then
          weightFourNinths a * weightFourNinths b * weightFourNinths c
        else 0) ≤ 241 := by
  decide

/-- For `α_bar = 4 / 9`, the length-`2` Lévy concentration of
`T_1(4 / 9) + T_2(4 / 9) + T_3(4 / 9)` is `241 / 729`. -/
theorem levyConc_juskeviciusMeasure_pi_three_four_ninths :
    levyConcHalfOpen (fun z : Fin 3 → ℝ ↦ ∑ i, z i)
        (Measure.pi fun _ : Fin 3 ↦ juskeviciusMeasure (4 / 9 : ℝ)) 2 =
      241 / 729 := by
  have : IsProbabilityMeasure (juskeviciusMeasure (4 / 9 : ℝ)) :=
    isProbabilityMeasure_juskeviciusMeasure (by norm_num)
  have : IsProbabilityMeasure (juskeviciusIntMeasure (4 / 9 : ℝ)) :=
    isProbabilityMeasure_juskeviciusIntMeasure (by norm_num)
  have hmeas_sum : Measurable (fun z : Fin 3 → ℝ ↦ ∑ i, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  let box1 : Finset ℤ := Finset.Icc (-2 : ℤ) 2
  have hsupp1 : juskeviciusIntMeasure (4 / 9 : ℝ) (box1 : Set ℤ)ᶜ = 0 := by
    obtain ⟨_, _, _, _, _, _, hcompl⟩ := juskeviciusIntMeasure_four_ninths_real_singletons
    have heq_set : (box1 : Set ℤ) = ({-2, -1, 0, 1, 2} : Set ℤ) := by
      ext z
      simp only [box1, Finset.mem_coe, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rwa [heq_set]
  -- Exact formula for any interval `(x, x + 2]` in terms of `k = ⌊x⌋ + 1`
  have hinterval_eq : ∀ x : ℝ,
      (Measure.pi fun _ : Fin 3 ↦ juskeviciusMeasure (4 / 9 : ℝ)).real
          {z : Fin 3 → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + 2)} =
        ((∑ a ∈ box1, ∑ b ∈ box1, ∑ c ∈ box1,
          if a + b + c = ⌊x⌋ + 1 ∨ a + b + c = ⌊x⌋ + 2 then
            weightFourNinths a * weightFourNinths b * weightFourNinths c
          else 0 : ℕ) : ℝ) / 729 := by
    intro x
    classical
    rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure _ measurableSet_Ioc,
      pi_fin3_measureReal_eq_triple_sum (fun _ ↦ box1) (fun _ ↦ hsupp1)]
    have hmem_iff : ∀ a b c : ℤ,
        (![a, b, c] ∈ {z : Fin 3 → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc x (x + 2)}) ↔
          (a + b + c = ⌊x⌋ + 1 ∨ a + b + c = ⌊x⌋ + 2) := by
      intro a b c
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      simpa [add_assoc] using intCast_mem_Ioc_add_two_iff x (a + b + c)
    simp_rw [hmem_iff]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    split_ifs
    · rw [juskeviciusIntMeasure_four_ninths_real_eq_weight ha,
        juskeviciusIntMeasure_four_ninths_real_eq_weight hb,
        juskeviciusIntMeasure_four_ninths_real_eq_weight hc]
      push_cast; ring
    · simp
  apply le_antisymm
  · rw [levyConcHalfOpen_le_iff hmeas_sum.aemeasurable]
    intro x
    change (Measure.pi fun _ : Fin 3 ↦ juskeviciusMeasure (4 / 9 : ℝ)).real
        {z : Fin 3 → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + 2)} ≤ 241 / 729
    rw [hinterval_eq x]
    set k : ℤ := ⌊x⌋ + 1
    have hnat_le :
        (∑ a ∈ box1, ∑ b ∈ box1, ∑ c ∈ box1,
          if a + b + c = k ∨ a + b + c = k + 1 then
            weightFourNinths a * weightFourNinths b * weightFourNinths c
          else 0) ≤ 241 := by
      by_cases hk : k ∈ Finset.Icc (-7 : ℤ) 6
      · exact sum_weightFourNinths_pair_le k hk
      · have hzero :
            (∑ a ∈ box1, ∑ b ∈ box1, ∑ c ∈ box1,
              if a + b + c = k ∨ a + b + c = k + 1 then
                weightFourNinths a * weightFourNinths b * weightFourNinths c
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
            Finset.sum_eq_zero fun c hc ↦ ?_
          rw [Finset.mem_Icc] at ha hb hc hk
          rw [ite_eq_right_iff]
          intro hcond
          exfalso; omega
        omega
    rw [show ⌊x⌋ + 2 = k + 1 by dsimp [k]; ring]
    have hcast :
        ((∑ a ∈ box1, ∑ b ∈ box1, ∑ c ∈ box1,
          if a + b + c = k ∨ a + b + c = k + 1 then
            weightFourNinths a * weightFourNinths b * weightFourNinths c
          else 0 : ℕ) : ℝ) ≤ 241 := by exact_mod_cast hnat_le
    exact div_le_div_of_nonneg_right hcast (by norm_num)
  · have hle := probReal_Ioc_le_levyConcHalfOpen (X := fun z : Fin 3 → ℝ ↦ ∑ i, z i)
      (P := Measure.pi fun _ : Fin 3 ↦ juskeviciusMeasure (4 / 9 : ℝ))
      hmeas_sum.aemeasurable 2 (-1)
    have hval := hinterval_eq (-1)
    rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hle hval
    rw [show (⌊(-1 : ℝ)⌋ : ℤ) = -1 by norm_num] at hval
    simp only [show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) + 2 = 1 by omega] at hval
    rw [sum_weightFourNinths_zero_one, Nat.cast_ofNat] at hval
    exact (le_of_eq hval.symm).trans hle

/-- **Refutation of `ExtremalVarianceConjecture`**: at `n = 3`, `α = (1 / 2, 1 / 2, 1 / 3)`, and
`α_bar = 4 / 9`, the variances match (`1 + 1 + 8 / 3 = 3 · (14 / 9)`), while
`Q_2(T_1(1 / 2) + T_2(1 / 2) + T_3(1 / 3)) ≥ 1 / 3 = 243 / 729 > 241 / 729 =
Q_2(T_1(4 / 9) + T_2(4 / 9) + T_3(4 / 9))`. -/
theorem not_extremalVarianceConjecture : ¬ ExtremalVarianceConjecture := by
  intro hconj
  let α : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 3]
  have hα : ∀ i : Fin 3, α i ∈ Set.Ioc 0 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα_bar : (4 / 9 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  have hvar : ∑ i : Fin 3, variance id (juskeviciusMeasure (α i)) =
      (3 : ℝ) * variance id (juskeviciusMeasure (4 / 9 : ℝ)) := by
    rw [Fin.sum_univ_three]
    simpa [α, add_assoc] using variance_juskeviciusMeasure_four_ninths.2
  have hineq := hconj 3 α hα (4 / 9 : ℝ) hα_bar (by exact_mod_cast hvar)
  have hlo := one_third_le_levyConc_juskeviciusMeasure_pi_three
  have hhi := levyConc_juskeviciusMeasure_pi_three_four_ninths
  linarith

end Papers.arxiv_2201_09861
