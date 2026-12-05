module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Information in probability: Another information-theoretic proof of a finite de Finetti
   theorem", arXiv:2204.05033, https://arxiv.org/abs/2204.05033. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05033.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Formalized Source Discrepancies for `arXiv:2204.05033`

Explicit Lean 4 counterexamples documenting quantitative and algebraic discrepancies in
`main.tex`:

1. **Section 1 Pinsker inequality constant (, `main.tex:247`)**: `main.tex:181`
   fixes natural logarithms, yet `\eqref{pinsker}` states
   `D(μ ‖ ν) ≥ (1 / (2 log 2)) ‖μ - ν‖₁²`, which fails on binary Bernoulli measures
   (`pinsker_paper_constant_counterexample`). The sharp natural-log constant on `Bool` is `1 / 2`
   (`pinsker_bool_sharp_constant`).
2. **Lemma 1 Part 2 (, `main.tex:908-909`)**: a concrete cyclic-shift witness
   showing that `W ∈ E_k(Q) ∩ P_ℓ` and the `ℓ∞` bound of Part 1 do not imply the claimed
   entropy bound (`lemma1_part2_cyclic_counterexample`), together with an unconditional binary
   nonexistence theorem at `m = 2`, `k = 30`, `ℓ = 90000` (`lemma1_part2_binary_nonexistence`),
   proved via the support-cardinality bound `finiteShannonEntropy_le_log_support_card`.
3. **Lemma 1 intermediate algebra (`main.tex:970, 973`)**: explicit counterexamples to
   `(1 - x)^(-k) ≤ 1 + k x` (`inv_one_sub_pow_le_one_add_mul_counterexample`) and to
   `(ℓ k)^(2k) / (ℓ k)_{2k} ≤ 1 + 4k / ℓ` (`falling_factorial_ratio_two_mul_counterexample`).

## Main declarations

* `Papers.arxiv_2204_05033.pinsker_paper_constant_counterexample`,
  `Papers.arxiv_2204_05033.pinsker_bool_sharp_constant`.
* `Papers.arxiv_2204_05033.lemma1_part2_cyclic_counterexample`,
  `Papers.arxiv_2204_05033.finiteShannonEntropy_le_log_support_card`,
  `Papers.arxiv_2204_05033.lemma1_part2_binary_nonexistence`.
* `Papers.arxiv_2204_05033.inv_one_sub_pow_le_one_add_mul_counterexample`,
  `Papers.arxiv_2204_05033.falling_factorial_ratio_two_mul_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section PinskerErratum

/-- Binary probability measure `(3/5, 2/5)` on `Bool` witnessing the false natural-log Pinsker
constant in `main.tex:247`. -/
def pinskerCounterMu : Measure Bool :=
  (3 / 5 : ℝ≥0∞) • Measure.dirac true + (2 / 5 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `pinskerCounterMu`. -/
lemma pinskerCounterMu_def :
    pinskerCounterMu =
      (3 / 5 : ℝ≥0∞) • Measure.dirac true + (2 / 5 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- Uniform binary probability measure `(1/2, 1/2)` on `Bool`. -/
def pinskerCounterNu : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `pinskerCounterNu`. -/
lemma pinskerCounterNu_def :
    pinskerCounterNu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `pinskerCounterMu` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_pinskerCounterMu : IsProbabilityMeasure pinskerCounterMu := by
  refine ⟨?_⟩
  rw [pinskerCounterMu_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 2 = 5 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- `pinskerCounterNu` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_pinskerCounterNu : IsProbabilityMeasure pinskerCounterNu :=
  ⟨by rw [pinskerCounterNu_def]; simp [ENNReal.inv_two_add_inv_two]⟩

private lemma bool_prob_sum_real (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {true} + μ.real {false} = 1 := by
  have h1 : (μ.real {true} + μ.real {false} : ℝ) = ∑ b : Bool, μ.real {b} := by
    rw [Fintype.sum_bool]
  rw [h1, ← ENNReal.toReal_one, ← measure_univ (μ := μ), ← Finset.coe_univ,
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

/-- Sharp natural-log Pinsker inequality on `Bool`: the sharp constant with natural logarithms is
`1 / 2` (rather than `1 / (2 log 2)`). -/
theorem pinsker_bool_sharp_constant (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal ((1 / 2 : ℝ) * (∑ b : Bool, |μ.real {b} - ν.real {b}|) ^ 2) ≤ klDiv μ ν := by
  have hfalse : μ.real {false} - ν.real {false} = -(μ.real {true} - ν.real {true}) := by
    linarith [bool_prob_sum_real μ, bool_prob_sum_real ν]
  have hsum : (∑ b : Bool, |μ.real {b} - ν.real {b}|) = 2 * |μ.real {true} - ν.real {true}| := by
    rw [Fintype.sum_bool, hfalse, abs_neg]; ring
  rw [show (1 / 2 : ℝ) * (∑ b : Bool, |μ.real {b} - ν.real {b}|) ^ 2 =
      2 * (μ.real {true} - ν.real {true}) ^ 2 by rw [hsum, mul_pow, sq_abs]; ring]
  exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv (measurableSet_singleton true)

/-- Counterexample to `\eqref{pinsker}` (`main.tex:247`) with natural logarithms: for
`μ = (3/5, 2/5)` and `ν = (1/2, 1/2)` on `Bool`, `D(μ ‖ ν) < (1 / (2 log 2)) ‖μ - ν‖₁²`. -/
theorem pinsker_paper_constant_counterexample :
    IsProbabilityMeasure pinskerCounterMu ∧
      IsProbabilityMeasure pinskerCounterNu ∧
      klDiv pinskerCounterMu pinskerCounterNu <
        ENNReal.ofReal
          ((1 / (2 * Real.log 2)) *
            (∑ b : Bool, |pinskerCounterMu.real {b} - pinskerCounterNu.real {b}|) ^ 2) := by
  have hμ := isProbabilityMeasure_pinskerCounterMu
  have hν := isProbabilityMeasure_pinskerCounterNu
  refine ⟨hμ, hν, ?_⟩
  have hmt : pinskerCounterMu.real {true} = 3 / 5 := by
    simp [pinskerCounterMu_def, measureReal_def, ENNReal.toReal_div]
  have hmf : pinskerCounterMu.real {false} = 2 / 5 := by
    simp [pinskerCounterMu_def, measureReal_def, ENNReal.toReal_div]
  have hnt : pinskerCounterNu.real {true} = 1 / 2 := by
    simp [pinskerCounterNu_def, measureReal_def]
  have hnf : pinskerCounterNu.real {false} = 1 / 2 := by
    simp [pinskerCounterNu_def, measureReal_def]
  have hν_pos : ∀ b : Bool, pinskerCounterNu {b} ≠ 0 := by
    rintro (_ | _) <;> simp [pinskerCounterNu_def]
  have hkl : klDiv pinskerCounterMu pinskerCounterNu =
      ENNReal.ofReal ((3 / 5 : ℝ) * Real.log (6 / 5) + (2 / 5 : ℝ) * Real.log (4 / 5)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool, hmt, hmf, hnt, hnf]; norm_num
  have h6 : Real.log (6 / 5 : ℝ) = Real.log 2 + Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have h4 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have hkl_lt : (3 / 5 : ℝ) * Real.log (6 / 5) + (2 / 5 : ℝ) * Real.log (4 / 5) < 1 / 35 := by
    rw [h6, h4]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  have hl1 : (∑ b : Bool, |pinskerCounterMu.real {b} - pinskerCounterNu.real {b}|) = 1 / 5 := by
    rw [Fintype.sum_bool, hmt, hmf, hnt, hnf]; norm_num
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hrhs_gt : (1 / 35 : ℝ) < (1 / (2 * Real.log 2)) *
      (∑ b : Bool, |pinskerCounterMu.real {b} - pinskerCounterNu.real {b}|) ^ 2 := by
    rw [hl1]
    have hinv : (5 / 7 : ℝ) < 1 / (2 * Real.log 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [hkl, ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hrhs_gt)]
  exact hkl_lt.trans hrhs_gt

/-- Existential form of the Section 1 Pinsker constant counterexample (`main.tex:247`). -/
theorem exists_pinsker_paper_constant_counterexample :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv μ ν <
        ENNReal.ofReal ((1 / (2 * Real.log 2)) * (∑ b : Bool, |μ.real {b} - ν.real {b}|) ^ 2) :=
  ⟨pinskerCounterMu, pinskerCounterNu, pinsker_paper_constant_counterexample⟩

end PinskerErratum

section Lemma1Part2Errata

private lemma sum_indicator_singleton {A : Type*} [Fintype A] (a : A) :
    ∑ b : A, ({a} : Set A).indicator (1 : A → ℝ≥0∞) b = 1 := by
  classical
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma uniform_mem_empiricalTypes {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {t : ℕ} (ht : 0 < t) :
    (PMF.uniformFintype A).toMeasure.toProbabilityMeasure ∈
      empiricalTypes A (t * Fintype.card A - 1) := by
  classical
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hprod_pos : 0 < t * Fintype.card A := Nat.mul_pos ht Fintype.card_pos
  have hcard : Fintype.card (Fin t × A) = t * Fintype.card A - 1 + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.sub_add_cancel hprod_pos]
  let e : Fin t × A ≃ Fin (t * Fintype.card A - 1 + 1) := Fintype.equivFinOfCardEq hcard
  refine ⟨Prod.snd ∘ e.symm, ?_⟩
  rw [empiricalMeasureOfFintype_comp_equiv]
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a),
    PMF.uniformFintype_apply, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ p : Fin t × A, ({a} : Set A).indicator (1 : A → ℝ≥0∞) p.2 = (t : ℝ≥0∞) := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_indicator_singleton a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr ht.ne'))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, mul_comm ((Fintype.card A : ℝ≥0∞)⁻¹),
    ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr ht.ne') (ENNReal.natCast_ne_top _),
    one_mul]

/-- Uniform distribution on `Fin 4` used in the Lemma 1 Part 2 cyclic-shift counterexample. -/
def cyclicShiftQ : ProbabilityMeasure (Fin 4) :=
  (PMF.uniformFintype (Fin 4)).toMeasure.toProbabilityMeasure

/-- Definitional unfolding of `cyclicShiftQ`. -/
lemma cyclicShiftQ_def :
    cyclicShiftQ = (PMF.uniformFintype (Fin 4)).toMeasure.toProbabilityMeasure := by rfl

/-- `cyclicShiftQ` is a `(1600 * 4)`-type on `Fin 4`. -/
theorem cyclicShiftQ_mem_empiricalTypes :
    cyclicShiftQ ∈ empiricalTypes (Fin 4) (1600 * 4 - 1) := by
  simpa [cyclicShiftQ_def, Fintype.card_fin] using
    uniform_mem_empiricalTypes (A := Fin 4) (t := 1600) (by norm_num)

/-- Cyclic shift map `r ↦ (i ↦ i + r)` on `Fin 4`. -/
def cyclicShiftFun (r : Fin 4) : Fin 4 → Fin 4 := fun i ↦ i + r

/-- Definitional unfolding of `cyclicShiftFun`. -/
lemma cyclicShiftFun_def (r : Fin 4) : cyclicShiftFun r = fun i : Fin 4 ↦ i + r := by rfl

private lemma cyclicShiftFun_injective : Function.Injective cyclicShiftFun := by
  intro r₁ r₂ h; simpa [cyclicShiftFun_def] using congrFun h 0

/-- Joint distribution on `Fin 4 → Fin 4` supported uniformly on the 4 cyclic shifts
`i ↦ i + r` for `r : Fin 4`. -/
def cyclicShiftW : ProbabilityMeasure (Fin 4 → Fin 4) :=
  empiricalMeasureOfFintype cyclicShiftFun

/-- Definitional unfolding of `cyclicShiftW`. -/
lemma cyclicShiftW_def : cyclicShiftW = empiricalMeasureOfFintype cyclicShiftFun := by rfl

private lemma cyclicShiftW_apply_singleton (a : Fin 4 → Fin 4) :
    (cyclicShiftW : Measure (Fin 4 → Fin 4)) {a} =
      if ∃ r : Fin 4, cyclicShiftFun r = a then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [cyclicShiftW_def, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin]
  split_ifs with h
  · obtain ⟨r₀, rfl⟩ := h
    have hsum : ∑ r : Fin 4, ({cyclicShiftFun r₀} : Set (Fin 4 → Fin 4)).indicator
        (1 : (Fin 4 → Fin 4) → ℝ≥0∞) (cyclicShiftFun r) = 1 := by
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [cyclicShiftFun_injective.ne hr])
        (fun h0 ↦ absurd (Finset.mem_univ r₀) h0)]; simp
    rw [hsum, mul_one]; norm_num
  · have hsum : ∑ r : Fin 4, ({a} : Set (Fin 4 → Fin 4)).indicator
        (1 : (Fin 4 → Fin 4) → ℝ≥0∞) (cyclicShiftFun r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hne : cyclicShiftFun r ≠ a := fun hr ↦ h ⟨r, hr⟩
        simp [hne]
    rw [hsum, mul_zero]

/-- `cyclicShiftW` is a `1600`-type on `Fin 4 → Fin 4`. -/
theorem cyclicShiftW_mem_empiricalTypes :
    cyclicShiftW ∈ empiricalTypes (Fin 4 → Fin 4) (1600 - 1) := by
  have hcard : Fintype.card (Fin 400 × Fin 4) = 1600 - 1 + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e : Fin 400 × Fin 4 ≃ Fin (1600 - 1 + 1) := Fintype.equivFinOfCardEq hcard
  refine ⟨(fun p : Fin 400 × Fin 4 ↦ cyclicShiftFun p.2) ∘ e.symm, ?_⟩
  rw [empiricalMeasureOfFintype_comp_equiv]
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [cyclicShiftW_def, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinv : (((400 * 4 : ℕ) : ℝ≥0∞))⁻¹ * ((400 : ℕ) : ℝ≥0∞) = ((4 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, mul_comm (((4 : ℕ) : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [← mul_assoc, hinv]

/-- Every one-dimensional marginal of `cyclicShiftW` equals `cyclicShiftQ`, hence
`cyclicShiftW ∈ avgMarginalSet 4 cyclicShiftQ`. -/
theorem cyclicShiftW_mem_avgMarginalSet :
    cyclicShiftW ∈ avgMarginalSet 4 cyclicShiftQ := by
  rw [mem_avgMarginalSet_iff]
  intro a
  have hmarg : ∀ j : Fin 4, ((cyclicShiftW : Measure (Fin 4 → Fin 4)).map (· j)) =
      (cyclicShiftQ : Measure (Fin 4)) := by
    intro j
    have hmap : ((cyclicShiftW : Measure (Fin 4 → Fin 4)).map (· j)) =
        (empiricalMeasureOfFintype (fun r : Fin 4 ↦ j + r) : Measure (Fin 4)) := by
      rw [cyclicShiftW_def, ← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_pi_apply j)]; rfl
    have heq_id : empiricalMeasureOfFintype (fun r : Fin 4 ↦ j + r) =
        empiricalMeasureOfFintype (fun r : Fin 4 ↦ r) := by
      have hfn : (fun r : Fin 4 ↦ j + r) = (fun r : Fin 4 ↦ r) ∘ Equiv.addLeft j := rfl
      rw [hfn, empiricalMeasureOfFintype_comp_equiv]
    rw [hmap, heq_id]
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [empiricalMeasureOfFintype_apply (measurableSet_singleton b), Fintype.card_fin,
      cyclicShiftQ_def, Measure.coe_toProbabilityMeasure,
      PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.uniformFintype_apply,
      Fintype.card_fin, sum_indicator_singleton b, mul_one]
  simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma cyclicShiftW_entropy_eq : finiteShannonEntropy cyclicShiftW = 2 * Real.log 2 := by
  rw [finiteShannonEntropy_def]
  have himg :
      ∑ a : Fin 4 → Fin 4, Real.negMulLog ((cyclicShiftW : Measure (Fin 4 → Fin 4)).real {a}) =
        ∑ a ∈ Finset.univ.image cyclicShiftFun,
          Real.negMulLog ((cyclicShiftW : Measure (Fin 4 → Fin 4)).real {a}) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hno : ¬ ∃ r : Fin 4, cyclicShiftFun r = a := fun ⟨r, hr⟩ ↦
      ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    rw [measureReal_def, cyclicShiftW_apply_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hno), ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [himg, Finset.sum_image (fun r₁ _ r₂ _ h ↦ cyclicShiftFun_injective h)]
  have hterm : ∀ r : Fin 4,
      Real.negMulLog ((cyclicShiftW : Measure (Fin 4 → Fin 4)).real {cyclicShiftFun r}) =
        (1 / 4 : ℝ) * (2 * Real.log 2) := fun r ↦ by
    rw [measureReal_def, cyclicShiftW_apply_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r, rfl⟩ h), ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Real.negMulLog, Real.log_inv, Real.log_four_eq]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma cyclicShiftQ_entropy_eq : finiteShannonEntropy cyclicShiftQ = 2 * Real.log 2 := by
  rw [finiteShannonEntropy_def]
  have hterm : ∀ a : Fin 4,
      Real.negMulLog ((cyclicShiftQ : Measure (Fin 4)).real {a}) =
        (1 / 4 : ℝ) * (2 * Real.log 2) := fun a ↦ by
    rw [measureReal_def, cyclicShiftQ_def, Measure.coe_toProbabilityMeasure,
      PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.negMulLog,
      Real.log_inv, show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.log_four_eq]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma neg_mul_log_div_pow_two_lt {M a b : ℝ} {c d : ℕ} (ha : 0 < a) (hMa : a < M)
    (hMb : M < b) (hb_lt : b < (2 : ℝ) ^ d) (ha_eq : a = ((2 : ℝ) ^ c)⁻¹) :
    -M * Real.log (M / (2 : ℝ) ^ d) < b * (((d : ℝ) + c) * Real.log 2) := by
  have hM_pos : 0 < M := ha.trans hMa
  have hb_pos : 0 < b := hM_pos.trans hMb
  have hlogM : -Real.log M < (c : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log ha hMa
    rw [ha_eq, Real.log_inv, Real.log_pow] at h1; linarith
  have hdiff_pos : 0 < Real.log ((2 : ℝ) ^ d) - Real.log M := by
    linarith [Real.log_lt_log hM_pos (hMb.trans hb_lt)]
  have hdiff_lt : Real.log ((2 : ℝ) ^ d) - Real.log M < ((d : ℝ) + c) * Real.log 2 := by
    rw [Real.log_pow]; linarith
  rw [show -M * Real.log (M / (2 : ℝ) ^ d) = M * (Real.log ((2 : ℝ) ^ d) - Real.log M) by
    rw [Real.log_div hM_pos.ne' (by positivity)]; ring]
  exact (mul_lt_mul_of_pos_right hMb hdiff_pos).trans (mul_lt_mul_of_pos_left hdiff_lt hb_pos)

/-- Cyclic-shift counterexample showing that `W ∈ E_k(Q) ∩ P_ℓ` together with the Part 1 `ℓ∞`
bound does not imply Lemma 1 Part 2 (`main.tex:908-909`): for `A = Fin 4`, `k = 4`, `ℓ = 1600`,
`cyclicShiftW` satisfies `‖W - Q^4‖_∞ ≤ M(1600, 4)` yet violates
`|H(W) - H(Q^4)| ≤ -M log(M / 4^4)`. -/
theorem lemma1_part2_cyclic_counterexample :
    2 ≤ (4 : ℕ) ∧ (4 : ℝ) ≤ Real.sqrt 1600 / 10 ∧
      cyclicShiftQ ∈ empiricalTypes (Fin 4) (1600 * 4 - 1) ∧
      cyclicShiftW ∈ avgMarginalSet 4 cyclicShiftQ ∧
      cyclicShiftW ∈ empiricalTypes (Fin 4 → Fin 4) (1600 - 1) ∧
      (∀ a : Fin 4 → Fin 4,
        |(cyclicShiftW : Measure (Fin 4 → Fin 4)).real {a} -
          (ProbabilityMeasure.pi fun _ : Fin 4 ↦ cyclicShiftQ :
            Measure (Fin 4 → Fin 4)).real {a}| ≤ permRadius 1600 4) ∧
      |finiteShannonEntropy cyclicShiftW -
          finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 4 ↦ cyclicShiftQ)| >
        -permRadius 1600 4 * Real.log (permRadius 1600 4 / (4 : ℝ) ^ 4) := by
  have hM_eq : permRadius 1600 4 = Real.sqrt (89 / 800) := by
    rw [permRadius_def]; push_cast
    rw [show (4 : ℝ) / 1600 = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    congr 1; norm_num
  have hM_low : (1 / 4 : ℝ) < permRadius 1600 4 := by
    rw [hM_eq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hM_high : permRadius 1600 4 < 2 / 5 := by
    rw [hM_eq]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, ?_, cyclicShiftQ_mem_empiricalTypes, cyclicShiftW_mem_avgMarginalSet,
    cyclicShiftW_mem_empiricalTypes, ?_, ?_⟩
  · rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · intro a
    have hQ4 : (ProbabilityMeasure.pi fun _ : Fin 4 ↦ cyclicShiftQ :
          Measure (Fin 4 → Fin 4)).real {a} = 1 / 256 := by
      rw [measureReal_def, ProbabilityMeasure.toMeasure_pi, Measure.pi_singleton]
      have hfac : ∀ i : Fin 4, (cyclicShiftQ : Measure (Fin 4)) {a i} = (4 : ℝ≥0∞)⁻¹ := fun i ↦ by
        rw [cyclicShiftQ_def, Measure.coe_toProbabilityMeasure,
          PMF.toMeasure_apply_singleton _ (a i) (measurableSet_singleton (a i)),
          PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    have hW : (cyclicShiftW : Measure (Fin 4 → Fin 4)).real {a} = 1 / 4 ∨
          (cyclicShiftW : Measure (Fin 4 → Fin 4)).real {a} = 0 := by
      rw [measureReal_def, cyclicShiftW_apply_singleton]
      by_cases h : ∃ r : Fin 4, cyclicShiftFun r = a
      · left; simp [h]
      · right; simp [h]
    rcases hW with hW | hW <;> [rw [hW, hQ4]; rw [hW, hQ4]] <;> norm_num <;> linarith
  · have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpi : finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 4 ↦ cyclicShiftQ) =
        8 * Real.log 2 := by rw [finiteShannonEntropy_pi, cyclicShiftQ_entropy_eq]; norm_num; ring
    have hlhs : |finiteShannonEntropy cyclicShiftW -
          finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 4 ↦ cyclicShiftQ)| =
          6 * Real.log 2 := by
      rw [cyclicShiftW_entropy_eq, hpi,
        show (2 : ℝ) * Real.log 2 - 8 * Real.log 2 = -(6 * Real.log 2) by ring, abs_neg,
        abs_of_pos (mul_pos (by norm_num) hlog2_pos)]
    have hrhs_lt := neg_mul_log_div_pow_two_lt (c := 2) (d := 8) (by norm_num) hM_low hM_high
      (by norm_num) (by norm_num)
    rw [show (4 : ℝ) ^ 4 = (2 : ℝ) ^ 8 by norm_num, hlhs]
    norm_num at hrhs_lt; linarith

/-- Existential form of the Lemma 1 Part 2 cyclic-shift counterexample (`main.tex:908-909`). -/
theorem exists_lemma1_part2_cyclic_counterexample :
    ∃ (Q : ProbabilityMeasure (Fin 4)) (W : ProbabilityMeasure (Fin 4 → Fin 4)),
      Q ∈ empiricalTypes (Fin 4) (1600 * 4 - 1) ∧ W ∈ avgMarginalSet 4 Q ∧
      W ∈ empiricalTypes (Fin 4 → Fin 4) (1600 - 1) ∧
      (∀ a : Fin 4 → Fin 4,
        |(W : Measure (Fin 4 → Fin 4)).real {a} -
          (ProbabilityMeasure.pi fun _ : Fin 4 ↦ Q : Measure (Fin 4 → Fin 4)).real {a}| ≤
          permRadius 1600 4) ∧
      |finiteShannonEntropy W -
          finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 4 ↦ Q)| >
        -permRadius 1600 4 * Real.log (permRadius 1600 4 / (4 : ℝ) ^ 4) :=
  ⟨cyclicShiftQ, cyclicShiftW,
    lemma1_part2_cyclic_counterexample.2.2.1, lemma1_part2_cyclic_counterexample.2.2.2.1,
    lemma1_part2_cyclic_counterexample.2.2.2.2.1, lemma1_part2_cyclic_counterexample.2.2.2.2.2.1,
    lemma1_part2_cyclic_counterexample.2.2.2.2.2.2⟩

/-- Any probability measure on a finite measurable-singleton space supported on a finset `S` has
Shannon entropy at most `Real.log S.card`. -/
theorem finiteShannonEntropy_le_log_card_of_support {B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (W : ProbabilityMeasure B) {S : Finset B}
    (hS : ∀ b : B, b ∉ S → (W : Measure B).real {b} = 0) :
    finiteShannonEntropy W ≤ Real.log S.card := by
  have hsum_univ : ∑ b : B, (W : Measure B).real {b} = 1 := by
    have h1 : ∑ b : B, (W : Measure B) {b} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hsum_S : ∑ b ∈ S, (W : Measure B).real {b} = 1 :=
    (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ hS b hb).trans hsum_univ
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum_S; norm_num at hsum_S
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hH_S : finiteShannonEntropy W = ∑ b ∈ S, Real.negMulLog ((W : Measure B).real {b}) := by
    rw [finiteShannonEntropy_def]
    exact (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ by
      rw [hS b hb, Real.negMulLog_zero]).symm
  have hdiff : finiteShannonEntropy W - Real.log S.card =
      ∑ b ∈ S, (Real.negMulLog ((W : Measure B).real {b}) -
        (W : Measure B).real {b} * Real.log S.card) := by
    rw [hH_S, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_S, one_mul]
  have hterm : ∀ b ∈ S,
      Real.negMulLog ((W : Measure B).real {b}) - (W : Measure B).real {b} * Real.log S.card ≤
        (S.card : ℝ)⁻¹ - (W : Measure B).real {b} := fun b _ ↦ by
    set p : ℝ := (W : Measure B).real {b}
    by_cases hp : p = 0
    · rw [hp, Real.negMulLog_zero, zero_mul, sub_zero, sub_zero]
      exact inv_nonneg.mpr hScard_pos.le
    · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
      rw [show Real.negMulLog p - p * Real.log S.card = p * Real.log ((p * (S.card : ℝ))⁻¹) by
        rw [Real.negMulLog, Real.log_inv, Real.log_mul hp_pos.ne' hScard_pos.ne']; ring]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
        hp_pos.le).trans_eq (by field_simp [hp_pos.ne', hScard_pos.ne'])
  have hsum_le : finiteShannonEntropy W - Real.log S.card ≤ 0 := by
    rw [hdiff]
    calc ∑ b ∈ S, (Real.negMulLog ((W : Measure B).real {b}) -
            (W : Measure B).real {b} * Real.log S.card)
        ≤ ∑ b ∈ S, ((S.card : ℝ)⁻¹ - (W : Measure B).real {b}) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ - ∑ b ∈ S, (W : Measure B).real {b} := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by rw [mul_inv_cancel₀ hScard_pos.ne', hsum_S, sub_self]
  linarith

/-- Any `ℓ`-type `W` (`0 < ℓ`) on a finite measurable-singleton space `B` is supported on at most
`ℓ` points, so `finiteShannonEntropy W ≤ Real.log ℓ`. -/
theorem finiteShannonEntropy_le_log_support_card {B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {l : ℕ} (hl : 0 < l) {W : ProbabilityMeasure B}
    (hW : W ∈ empiricalTypes B (l - 1)) :
    finiteShannonEntropy W ≤ Real.log l := by
  classical
  obtain ⟨x, rfl⟩ := hW
  let S : Finset B := Finset.univ.image x
  have hsupp : ∀ b : B, b ∉ S → (empiricalMeasureOfFintype x : Measure B).real {b} = 0 := by
    intro b hb
    rw [measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton b)]
    have hsum0 : ∑ i : Fin (l - 1 + 1), ({b} : Set B).indicator (1 : B → ℝ≥0∞) (x i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : x i ≠ b := fun h ↦ hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        simp [hne]
    rw [hsum0, mul_zero, ENNReal.toReal_zero]
  have hS_nonempty : S.Nonempty := ⟨x ⟨0, Nat.succ_pos (l - 1)⟩,
    Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos (l - 1)⟩, Finset.mem_univ _, rfl⟩⟩
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_nonempty.card_pos
  have hS_le : (S.card : ℝ) ≤ l := by
    have hc : S.card ≤ l := (Finset.card_image_le).trans <| by
      rw [Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hl]
    exact_mod_cast hc
  exact (finiteShannonEntropy_le_log_card_of_support _ hsupp).trans (Real.log_le_log hS_pos hS_le)

/-- Uniform binary distribution `Q` on `Bool` used in the unconditional Lemma 1 Part 2
nonexistence counterexample. -/
def binaryUniformQ : ProbabilityMeasure Bool :=
  (PMF.uniformFintype Bool).toMeasure.toProbabilityMeasure

/-- Definitional unfolding of `binaryUniformQ`. -/
lemma binaryUniformQ_def :
    binaryUniformQ = (PMF.uniformFintype Bool).toMeasure.toProbabilityMeasure := by rfl

/-- `binaryUniformQ` is a `(90000 * 30)`-type on `Bool`. -/
theorem binaryUniformQ_mem_empiricalTypes :
    binaryUniformQ ∈ empiricalTypes Bool (90000 * 30 - 1) := by
  have heq : 90000 * 30 - 1 = (45000 * 30) * Fintype.card Bool - 1 := by rw [Fintype.card_bool]
  rw [heq, binaryUniformQ_def]
  exact uniform_mem_empiricalTypes (A := Bool) (t := 45000 * 30) (by norm_num)

private lemma binaryUniformQ_entropy_eq : finiteShannonEntropy binaryUniformQ = Real.log 2 := by
  rw [finiteShannonEntropy_def, Fintype.sum_bool]
  have hmass : ∀ b : Bool, (binaryUniformQ : Measure Bool).real {b} = 1 / 2 := fun b ↦ by
    rw [measureReal_def, binaryUniformQ_def, Measure.coe_toProbabilityMeasure,
      PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.uniformFintype_apply,
      Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
  rw [hmass true, hmass false, Real.negMulLog, one_div, Real.log_inv]; ring

/-- Unconditional nonexistence counterexample to Lemma 1 Part 2 (`main.tex:908-909`): for binary
alphabet `Bool` (`m = 2`), `k = 30`, `ℓ = 90000` (`2 ≤ k ≤ √ℓ / 10`), and uniform
`(90000 * 30)`-type `Q = binaryUniformQ`, **every** `90000`-type `W` on `Fin 30 → Bool` violates
`|H(W) - H(Q^30)| ≤ -M(90000, 30) log(M(90000, 30) / 2^30)`. -/
theorem lemma1_part2_binary_nonexistence :
    2 ≤ (30 : ℕ) ∧ (30 : ℝ) ≤ Real.sqrt 90000 / 10 ∧
      binaryUniformQ ∈ empiricalTypes Bool (90000 * 30 - 1) ∧
      ∀ W ∈ empiricalTypes (Fin 30 → Bool) (90000 - 1),
        |finiteShannonEntropy W -
            finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 30 ↦ binaryUniformQ)| >
          -permRadius 90000 30 * Real.log (permRadius 90000 30 / (2 : ℝ) ^ 30) := by
  refine ⟨by norm_num, ?_, binaryUniformQ_mem_empiricalTypes, ?_⟩
  · rw [show (90000 : ℝ) = 300 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · intro W hW
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hW_le : finiteShannonEntropy W < 17 * Real.log 2 := by
      have h1 := finiteShannonEntropy_le_log_support_card (l := 90000) (by norm_num) hW
      have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 90000)
        (by norm_num : (90000 : ℝ) < 2 ^ 17)
      rw [Real.log_pow] at h2; push_cast at h1 h2; linarith
    have hpi : finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 30 ↦ binaryUniformQ) =
          30 * Real.log 2 := by rw [finiteShannonEntropy_pi, binaryUniformQ_entropy_eq]; norm_num
    have hlhs : 13 * Real.log 2 <
          |finiteShannonEntropy W -
            finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 30 ↦ binaryUniformQ)| :=
      (by rw [hpi]; linarith :
          13 * Real.log 2 <
            finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin 30 ↦ binaryUniformQ) -
              finiteShannonEntropy W).trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    have hsqrt_low : (1 / 60 : ℝ) < Real.sqrt (30 / 90000) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt_high : Real.sqrt (30 / 90000 : ℝ) < 1 / 50 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hM_low : (1 / 8 : ℝ) < permRadius 90000 30 := by
      rw [permRadius_def]; exact Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
    have hM_high : permRadius 90000 30 < 1 / 4 := by
      rw [permRadius_def]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at *; linarith)
    have hrhs_lt := neg_mul_log_div_pow_two_lt (c := 3) (d := 30) (by norm_num) hM_low hM_high
      (by norm_num) (by norm_num)
    norm_num at hrhs_lt; linarith

end Lemma1Part2Errata

section Lemma1AlgebraErrata

/-- Counterexample to `(1 - x)^(-k) ≤ 1 + k x` (`main.tex:970`): at `k = 2`, `x = 1/2 ∈ [0, 1)`,
`(1 - 1/2)^(-2) = 4 > 2 = 1 + 2 * (1/2)`. -/
theorem inv_one_sub_pow_le_one_add_mul_counterexample :
    (1 - (1 / 2 : ℝ)) ^ (-2 : ℤ) > 1 + 2 * (1 / 2 : ℝ) := by norm_num

/-- Existential negation of the `main.tex:970` inequality `(1 - x)^(-k) ≤ 1 + k x` on `[0, 1)`. -/
theorem exists_inv_one_sub_pow_gt_one_add_mul :
    ∃ (k : ℕ) (x : ℝ), 0 ≤ x ∧ x < 1 ∧ (1 - x) ^ (-(k : ℤ)) > 1 + (k : ℝ) * x :=
  ⟨2, 1 / 2, by norm_num, by norm_num, inv_one_sub_pow_le_one_add_mul_counterexample⟩

/-- Counterexample to the falling-factorial bound `(ℓ k)^(2k) / (ℓ k)_{2k} ≤ 1 + 4k / ℓ`
(`main.tex:973`): at `ℓ = 4`, `k = 3` (`ℓ > k ≥ 1`), the ratio is `1728 / 385 ≈ 4.488 > 4`. -/
theorem falling_factorial_ratio_two_mul_counterexample :
    1 ≤ (3 : ℕ) ∧ (3 : ℕ) < 4 ∧
      (((4 * 3 : ℕ) : ℝ) ^ (2 * 3)) / (Nat.descFactorial (4 * 3) (2 * 3) : ℝ) >
        1 + 4 * ((3 : ℕ) : ℝ) / (4 : ℕ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hdesc : Nat.descFactorial (4 * 3) (2 * 3) = 665280 := rfl
  rw [hdesc]; norm_num

/-- Existential negation of the `main.tex:973` bound `(ℓ k)^(2k) / (ℓ k)_{2k} ≤ 1 + 4k / ℓ` for
`ℓ > k ≥ 1`. -/
theorem exists_falling_factorial_ratio_two_mul_gt :
    ∃ l k : ℕ, 1 ≤ k ∧ k < l ∧
      ((l * k : ℝ) ^ (2 * k)) / (Nat.descFactorial (l * k) (2 * k) : ℝ) >
        1 + 4 * (k : ℝ) / l := by
  refine ⟨4, 3, by norm_num, by norm_num, ?_⟩
  have hdesc : Nat.descFactorial (4 * 3) (2 * 3) = 665280 := rfl
  rw [hdesc]; norm_num

end Lemma1AlgebraErrata

end Papers.arxiv_2204_05033
