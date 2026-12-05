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
public import Papers.arxiv_2204_05033.ExchangeableBlocks

import Papers.arxiv_2204_05033.PermutationApprox
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Conditional Limit Estimate and Relative-Entropy Bounds (`arXiv:2204.05033`)

Formalizes the Pythagorean relative-entropy identity on $E_k(Q)$, Lemma 3,
the Sanov bridge between `finTypeClass` and `Sanov.lean`, and Lemma 2 from
Subsection 2.1 of Gavalakis and Kontoyiannis (`arXiv:2204.05033`).

## Main declarations

* `Papers.arxiv_2204_05033.klDiv_uniformProd_eq_add_of_avgMarginalSet`,
  `Papers.arxiv_2204_05033.klDiv_uniformProd_pi_ne_top`,
  `Papers.arxiv_2204_05033.klDiv_le_of_avgMarginalSet_mem_divBall`:
  Pythagorean identity on `avgMarginalSet k Q` and characterization of `divBall A k Q r`.
* `Papers.arxiv_2204_05033.klDiv_le_mul_log_of_avgMarginalSet`:
  Lemma 3, uniform bound $D(W \Vert Q^k) \le k \log n$ on $E_k(Q)$.
* `Papers.arxiv_2204_05033.mem_finEmpiricalTypes_iff_mem_empiricalTypes`,
  `Papers.arxiv_2204_05033.pi_finTypeClass_eq_pi_typeClass`,
  `Papers.arxiv_2204_05033.card_finEmpiricalTypes_le`,
  `Papers.arxiv_2204_05033.pi_finTypeClass_le_exp_neg_mul_klDiv`,
  `Papers.arxiv_2204_05033.inv_pow_mul_exp_neg_mul_klDiv_le_pi_finTypeClass`:
  method-of-types bounds transferred to `finEmpiricalTypes` and `finTypeClass`.
* `Papers.arxiv_2204_05033.condExp_klDiv_le_epsBound`:
  Lemma 2, conditional expected KL-divergence bound by `epsBound`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Subsection 2.1 of
  `main.tex` (lines 1089–1193).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section PythagoreanIdentity

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  have h1 : ∑ a : α, μ {a} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

private lemma klDiv_eq_ofReal_sum_log_of_ac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    klDiv μ ν = ENNReal.ofReal (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) ∧
      0 ≤ ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
  have hsum_eq : (∑ x : α, μ.real {x} • llr μ ν x) =
      ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hμ0 : μ {x} = 0
    · simp [measureReal_def, hμ0]
    · have hν_ne : ν {x} ≠ 0 := fun h0 ↦ hμ0 (h h0)
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton μ ν x hν_ne
        (measure_ne_top _ _)]
  have hnn := integral_llr_add_sub_measure_univ_nonneg h Integrable.of_finite
  rw [probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, hsum_eq] at hnn
  have hkl := klDiv_of_ac_of_integrable h Integrable.of_finite
  rw [probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, hsum_eq] at hkl
  exact ⟨hkl, hnn⟩

private lemma sum_eval_mul_log_eq_map {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (W : ProbabilityMeasure (Fin k → A))
    (Q : ProbabilityMeasure A) (j : Fin k) :
    (∑ x : Fin k → A,
        (W : Measure (Fin k → A)).real {x} * Real.log ((Q : Measure A).real {x j})) =
      ∑ a : A, ((W : Measure (Fin k → A)).map (· j)).real {a} *
        Real.log ((Q : Measure A).real {a}) := by
  classical
  have hmap (a : A) :
      ((W : Measure (Fin k → A)).map (· j)).real {a} =
        ∑ x : Fin k → A, if x j = a then (W : Measure (Fin k → A)).real {x} else 0 := by
    rw [measureReal_def, Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton a)]
    have hset : (fun x : Fin k → A ↦ x j) ⁻¹' {a} =
        ((Finset.univ.filter (fun x : Fin k → A ↦ x j = a) : Finset (Fin k → A)) :
          Set (Fin k → A)) := by
      ext x
      simp
    rw [hset, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      Finset.sum_filter]
    rfl
  have hpt (x : Fin k → A) :
      (W : Measure (Fin k → A)).real {x} * Real.log ((Q : Measure A).real {x j}) =
        ∑ a : A, (if x j = a then (W : Measure (Fin k → A)).real {x} else 0) *
          Real.log ((Q : Measure A).real {a}) := by
    rw [Finset.sum_eq_single (x j)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ (x j)) h
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_mul, hmap]

/-- Exact KL divergence of `Q^k` against `uniformProd A k` in terms of `finiteShannonEntropy Q`.
-/
lemma klDiv_pi_uniformProd {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (Q : ProbabilityMeasure A) :
    klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
        (uniformProd A k : Measure (Fin k → A)) =
      ENNReal.ofReal ((k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q)) := by
  rw [← ProbabilityMeasure.toMeasure_pi, klDiv_uniformProd, finiteShannonEntropy_pi]
  congr 1
  ring

/-- The KL divergence of `Q^k` against `uniformProd A k` is finite. -/
lemma klDiv_uniformProd_pi_ne_top {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (Q : ProbabilityMeasure A) :
    klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
      (uniformProd A k : Measure (Fin k → A)) ≠ ⊤ := by
  rw [klDiv_pi_uniformProd]
  exact ENNReal.ofReal_ne_top

private lemma klDiv_pi_uniformProd_nonneg {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (Q : ProbabilityMeasure A) :
    0 ≤ (k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q) := by
  refine mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr ?_)
  rw [finiteShannonEntropy_def, ← shannonEntropyReal_def]
  exact shannonEntropyReal_le_log_card (Q : Measure A)

/-- Pythagorean identity for relative entropy on `avgMarginalSet k Q`:
for `W ∈ E_k(Q)`, $D(W \Vert U_k) = D(W \Vert Q^k) + D(Q^k \Vert U_k)$. -/
theorem klDiv_uniformProd_eq_add_of_avgMarginalSet {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {k : ℕ} (hk : 0 < k)
    {Q : ProbabilityMeasure A} {W : ProbabilityMeasure (Fin k → A)}
    (hW : W ∈ avgMarginalSet k Q) :
    klDiv (W : Measure (Fin k → A)) (uniformProd A k : Measure (Fin k → A)) =
      klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) +
        klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
          (uniformProd A k : Measure (Fin k → A)) := by
  let μ : Measure (Fin k → A) := (W : Measure (Fin k → A))
  let ν : Measure (Fin k → A) := Measure.pi fun _ : Fin k ↦ (Q : Measure A)
  have hac : μ ≪ ν := avgMarginalSet_ac_pi hk hW
  obtain ⟨hkl, hnn⟩ := klDiv_eq_ofReal_sum_log_of_ac μ ν hac
  have hpi_nn := klDiv_pi_uniformProd_nonneg k Q
  rw [klDiv_uniformProd, hkl, klDiv_pi_uniformProd, ← ENNReal.ofReal_add hnn hpi_nn]
  congr 1
  have hterm (x : Fin k → A) :
      μ.real {x} * Real.log (μ.real {x} / ν.real {x}) =
        -Real.negMulLog (μ.real {x}) -
          ∑ j : Fin k, μ.real {x} * Real.log ((Q : Measure A).real {x j}) := by
    by_cases hμ0 : μ {x} = 0
    · simp [measureReal_def, hμ0]
    · have hμ_pos : 0 < μ.real {x} := ENNReal.toReal_pos hμ0 (measure_ne_top _ _)
      have hν_ne : ν {x} ≠ 0 := fun h0 ↦ hμ0 (hac h0)
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hν_ne (measure_ne_top _ _)
      have hpi_sing : ν {x} = ∏ j : Fin k, (Q : Measure A) {x j} := Measure.pi_singleton _ x
      have hQ_ne : ∀ j : Fin k, (Q : Measure A) {x j} ≠ 0 := fun j h0 ↦ by
        apply hν_ne
        rw [hpi_sing]
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have hQ_pos : ∀ j : Fin k, 0 < (Q : Measure A).real {x j} :=
        fun j ↦ ENNReal.toReal_pos (hQ_ne j) (measure_ne_top _ _)
      have hν_real : ν.real {x} = ∏ j : Fin k, (Q : Measure A).real {x j} := by
        rw [measureReal_def, hpi_sing, ENNReal.toReal_prod]
        rfl
      rw [Real.log_div hμ_pos.ne' hν_pos.ne', hν_real,
        Real.log_prod fun j _ ↦ (hQ_pos j).ne', mul_sub, Finset.mul_sum, Real.negMulLog]
      ring
  have hcross :
      (∑ x : Fin k → A, ∑ j : Fin k, μ.real {x} * Real.log ((Q : Measure A).real {x j})) =
        -((k : ℝ) * finiteShannonEntropy Q) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j : Fin k,
        (∑ x : Fin k → A, μ.real {x} * Real.log ((Q : Measure A).real {x j})) =
          ∑ a : A, ((W : Measure (Fin k → A)).map (· j)).real {a} *
            Real.log ((Q : Measure A).real {a}) from
      fun j ↦ sum_eval_mul_log_eq_map k W Q j]
    rw [Finset.sum_comm]
    have havg (a : A) :
        (∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {a}) =
          (k : ℝ) * (Q : Measure A).real {a} := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hWa := (mem_avgMarginalSet_iff.mp hW) a
      calc
        (∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {a})
            = (k : ℝ) * ((k : ℝ)⁻¹ *
                ∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {a}) := by
                field_simp [hk_ne]
        _ = (k : ℝ) * (Q : Measure A).real {a} := by rw [hWa]
    simp_rw [← Finset.sum_mul, havg, finiteShannonEntropy_def, Real.negMulLog, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum_eq :
      (∑ x : Fin k → A, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
          (k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q) =
        (k : ℝ) * Real.log (Fintype.card A) - finiteShannonEntropy W := by
    calc
      (∑ x : Fin k → A, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
            (k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q)
          = ((∑ x : Fin k → A, -Real.negMulLog (μ.real {x})) -
              ∑ x : Fin k → A, ∑ j : Fin k,
                μ.real {x} * Real.log ((Q : Measure A).real {x j})) +
            (k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q) := by
            simp_rw [hterm, Finset.sum_sub_distrib]
      _ = (-finiteShannonEntropy W - -((k : ℝ) * finiteShannonEntropy Q)) +
            (k : ℝ) * (Real.log (Fintype.card A) - finiteShannonEntropy Q) := by
            rw [hcross, Finset.sum_neg_distrib]
            rfl
      _ = (k : ℝ) * Real.log (Fintype.card A) - finiteShannonEntropy W := by ring
  exact hsum_eq.symm

/-- Equivalence on `avgMarginalSet k Q` between membership in `divBall A k Q r` and the relative
entropy bound `klDiv W Q^k ≤ ENNReal.ofReal r`. -/
lemma klDiv_le_of_avgMarginalSet_mem_divBall {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {k : ℕ} (hk : 0 < k)
    {Q : ProbabilityMeasure A} {W : ProbabilityMeasure (Fin k → A)}
    (hW : W ∈ avgMarginalSet k Q) (r : ℝ) :
    W ∈ divBall A k Q r ↔
      klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
        ENNReal.ofReal r := by
  rw [mem_divBall_iff, and_iff_right hW, klDiv_uniformProd_eq_add_of_avgMarginalSet hk hW,
    add_comm (klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
      (uniformProd A k : Measure (Fin k → A))) (ENNReal.ofReal r),
    ENNReal.add_le_add_iff_right (klDiv_uniformProd_pi_ne_top k Q)]

end PythagoreanIdentity

section MaxDivergenceBound

/-- Lemma 3: for any `n`-type `Q` (`0 < n`) and any `W ∈ avgMarginalSet k Q`
(`0 < k`), $D(W \Vert Q^k) \le k \log n$. -/
theorem klDiv_le_mul_log_of_avgMarginalSet {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n k : ℕ} [NeZero n] (hk : 0 < k)
    {Q : ProbabilityMeasure A}
    (hQ : ∃ x₀ : Fin n → A, empiricalMeasureOfFintype x₀ = Q)
    {W : ProbabilityMeasure (Fin k → A)} (hW : W ∈ avgMarginalSet k Q) :
    klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
      ENNReal.ofReal ((k : ℝ) * Real.log n) := by
  classical
  cases nonempty_fintype A
  obtain ⟨x₀, rfl⟩ := hQ
  let μ : Measure (Fin k → A) := (W : Measure (Fin k → A))
  let ν : Measure (Fin k → A) :=
    Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)
  have hac : μ ≪ ν := avgMarginalSet_ac_pi hk hW
  obtain ⟨hkl, -⟩ := klDiv_eq_ofReal_sum_log_of_ac μ ν hac
  rw [hkl]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ_lb : ∀ a : A, (empiricalMeasureOfFintype x₀ : Measure A) {a} ≠ 0 →
      (n : ℝ)⁻¹ ≤ (empiricalMeasureOfFintype x₀ : Measure A).real {a} := by
    intro a ha
    rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin] at ha
    have hsum_ne : ∑ i : Fin n, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i) ≠ 0 :=
      right_ne_zero_of_mul ha
    have hex : ∃ i₀ : Fin n, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i₀) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ hnone i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hxi₀ : x₀ i₀ = a := by
      by_contra hne
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hi₀
    have h1_le : (1 : ℝ≥0∞) ≤ ∑ i : Fin n, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i) := by
      calc
        (1 : ℝ≥0∞) = ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i₀) := by simp [hxi₀]
        _ ≤ ∑ i : Fin n, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i) :=
            Finset.single_le_sum (f := fun i : Fin n ↦
              ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x₀ i))
              (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
    have henn_le : ((n : ℕ) : ℝ≥0∞)⁻¹ ≤ (empiricalMeasureOfFintype x₀ : Measure A) {a} := by
      rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
      exact (mul_one (((n : ℕ) : ℝ≥0∞)⁻¹)).symm.trans_le
        (mul_le_mul_of_nonneg_left h1_le bot_le)
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) henn_le
    rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hterm (x : Fin k → A) :
      μ.real {x} * Real.log (μ.real {x} / ν.real {x}) ≤
        μ.real {x} * ((k : ℝ) * Real.log n) - Real.negMulLog (μ.real {x}) := by
    by_cases hμ0 : μ {x} = 0
    · simp [measureReal_def, hμ0]
    · have hμ_pos : 0 < μ.real {x} := ENNReal.toReal_pos hμ0 (measure_ne_top _ _)
      have hν_ne : ν {x} ≠ 0 := fun h0 ↦ hμ0 (hac h0)
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hν_ne (measure_ne_top _ _)
      have hpi_sing : ν {x} = ∏ i : Fin k, (empiricalMeasureOfFintype x₀ : Measure A) {x i} :=
        Measure.pi_singleton _ x
      have hQ_ne : ∀ i : Fin k, (empiricalMeasureOfFintype x₀ : Measure A) {x i} ≠ 0 :=
        fun i h0 ↦ hν_ne (hpi_sing ▸ Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hν_lb : ((n : ℝ) ^ k)⁻¹ ≤ ν.real {x} := by
        have hprod_lb : (∏ _i : Fin k, (n : ℝ)⁻¹) ≤
            ∏ i : Fin k, (empiricalMeasureOfFintype x₀ : Measure A).real {x i} :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
            fun i _ ↦ hQ_lb (x i) (hQ_ne i)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow] at hprod_lb
        have hν_real : ν.real {x} =
            ∏ i : Fin k, (empiricalMeasureOfFintype x₀ : Measure A).real {x i} := by
          rw [measureReal_def, hpi_sing, ENNReal.toReal_prod]
          rfl
        rwa [← hν_real] at hprod_lb
      have hdiv_le : μ.real {x} / ν.real {x} ≤ μ.real {x} * (n : ℝ) ^ k := by
        calc
          μ.real {x} / ν.real {x}
              ≤ μ.real {x} / ((n : ℝ) ^ k)⁻¹ :=
                div_le_div_of_nonneg_left hμ_pos.le (inv_pos.mpr hnk_pos) hν_lb
          _ = μ.real {x} * (n : ℝ) ^ k := div_inv_eq_mul _ _
      have hlog_le : Real.log (μ.real {x} / ν.real {x}) ≤
          Real.log (μ.real {x}) + (k : ℝ) * Real.log n := by
        calc
          Real.log (μ.real {x} / ν.real {x})
              ≤ Real.log (μ.real {x} * (n : ℝ) ^ k) :=
                Real.log_le_log (div_pos hμ_pos hν_pos) hdiv_le
          _ = Real.log (μ.real {x}) + (k : ℝ) * Real.log n := by
                rw [Real.log_mul hμ_pos.ne' hnk_pos.ne', Real.log_pow]
      calc
        μ.real {x} * Real.log (μ.real {x} / ν.real {x})
            ≤ μ.real {x} * (Real.log (μ.real {x}) + (k : ℝ) * Real.log n) :=
              mul_le_mul_of_nonneg_left hlog_le hμ_pos.le
        _ = μ.real {x} * ((k : ℝ) * Real.log n) - Real.negMulLog (μ.real {x}) := by
              rw [Real.negMulLog]
              ring
  calc
    ∑ x : Fin k → A, μ.real {x} * Real.log (μ.real {x} / ν.real {x})
        ≤ ∑ x : Fin k → A,
            (μ.real {x} * ((k : ℝ) * Real.log n) - Real.negMulLog (μ.real {x})) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x : Fin k → A, μ.real {x}) * ((k : ℝ) * Real.log n) - finiteShannonEntropy W := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, finiteShannonEntropy_def]
    _ = (k : ℝ) * Real.log n - finiteShannonEntropy W := by
          rw [sum_measureReal_singleton_eq_one μ, one_mul]
    _ ≤ (k : ℝ) * Real.log n := sub_le_self _ (finiteShannonEntropy_nonneg W)

end MaxDivergenceBound

section SanovBridge

/-- Membership in `finEmpiricalTypes B l` (`0 < l`) is equivalent to membership in
`empiricalTypes B (l - 1)`. -/
lemma mem_finEmpiricalTypes_iff_mem_empiricalTypes {B : Type*} [Finite B] [MeasurableSpace B]
    (l : ℕ) [NeZero l] (W : ProbabilityMeasure B) :
    W ∈ finEmpiricalTypes B l ↔ W ∈ empiricalTypes B (l - 1) := by
  let e : Fin (l - 1 + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel (NeZero.pos l))
  rw [mem_finEmpiricalTypes_iff, mem_empiricalTypes_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z ∘ e, empiricalMeasureOfFintype_comp_equiv e z⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y ∘ e.symm, empiricalMeasureOfFintype_comp_equiv e.symm y⟩

/-- Pushing `Measure.pi` forward along `finCongr` identifies the product probability of
`finTypeClass l W` with that of `typeClass (l - 1) W`. -/
lemma pi_finTypeClass_eq_pi_typeClass {B : Type*} [Finite B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (l : ℕ) [NeZero l] (μ W : ProbabilityMeasure B) :
    Measure.pi (fun _ : Fin l ↦ (μ : Measure B)) (finTypeClass l W) =
      Measure.pi (fun _ : Fin (l - 1 + 1) ↦ (μ : Measure B)) (typeClass (l - 1) W) := by
  let e : Fin (l - 1 + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel (NeZero.pos l))
  let f : (Fin (l - 1 + 1) → B) ≃ᵐ (Fin l → B) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin l ↦ B) e
  have hmp : MeasurePreserving f
      (Measure.pi fun _ : Fin (l - 1 + 1) ↦ (μ : Measure B))
      (Measure.pi fun _ : Fin l ↦ (μ : Measure B)) :=
    measurePreserving_piCongrLeft (fun _ : Fin l ↦ (μ : Measure B)) e
  have hpre : f ⁻¹' finTypeClass l W = typeClass (l - 1) W := by
    ext y
    simp only [Set.mem_preimage, mem_finTypeClass_iff, mem_typeClass_iff]
    have hcomp : f y ∘ e = y := funext fun i ↦ by
      change f y (e i) = y i
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin l ↦ B) e y i
    rw [← empiricalMeasureOfFintype_comp_equiv e (f y), hcomp]
  rw [← hmp.measure_preimage (measurableSet_finTypeClass l W).nullMeasurableSet, hpre]

/-- Polynomial upper bound `(l + 1) ^ Fintype.card B` on `(finEmpiricalTypes B l).card`. -/
lemma card_finEmpiricalTypes_le (B : Type*) [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (l : ℕ) [NeZero l] :
    (finEmpiricalTypes B l).card ≤ (l + 1) ^ Fintype.card B := by
  have hset :
      (finEmpiricalTypes B l : Set (ProbabilityMeasure B)) = empiricalTypes B (l - 1) := by
    ext W
    exact mem_finEmpiricalTypes_iff_mem_empiricalTypes l W
  have hncard := (ncard_empiricalTypes_bounds (α := B) (l - 1)).2
  rw [← hset, Set.ncard_coe_finset] at hncard
  have hl : l - 1 + 2 = l + 1 := by
    have := NeZero.pos l
    omega
  rwa [hl] at hncard

/-- Method-of-types upper bound for `finTypeClass l W` in `ENNReal.ofReal (Real.exp ...)` form. -/
lemma pi_finTypeClass_le_exp_neg_mul_klDiv {B : Type*} [Finite B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (l : ℕ) [NeZero l] (μ W : ProbabilityMeasure B) {r : ℝ}
    (hr : ENNReal.ofReal r ≤ klDiv (W : Measure B) (μ : Measure B)) :
    Measure.pi (fun _ : Fin l ↦ (μ : Measure B)) (finTypeClass l W) ≤
      ENNReal.ofReal (Real.exp (-(l : ℝ) * r)) := by
  have hup := pi_typeClass_le_exp_neg_mul_sanovRate μ W (l - 1)
  rw [← pi_finTypeClass_eq_pi_typeClass] at hup
  have hl_pos : 0 < l := NeZero.pos l
  have hl_cast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hl_pos
  by_cases htop : sanovRate μ W = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.mul_top_of_neg (by
      rw [← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))), EReal.exp_bot] at hup
    exact hup.trans bot_le
  · have hkl_le : r ≤ (sanovRate μ W).toReal := by
      rcases le_or_gt 0 r with _ | hr0
      · exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (sanovRate_def μ W ▸ hr)
      · exact hr0.le.trans ENNReal.toReal_nonneg
    rw [← EReal.coe_ennreal_toReal htop, hl_cast, ← EReal.coe_neg, ← EReal.coe_mul,
      EReal.exp_coe] at hup
    refine hup.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonpos_left hkl_le (neg_nonpos.mpr (Nat.cast_nonneg l))

/-- Method-of-types lower bound for `finTypeClass l W` when `W ∈ finEmpiricalTypes B l` and
`klDiv W μ ≤ ENNReal.ofReal r` (`0 ≤ r`). -/
lemma inv_pow_mul_exp_neg_mul_klDiv_le_pi_finTypeClass {B : Type*} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {l : ℕ} [NeZero l]
    {μ W : ProbabilityMeasure B} (hW : W ∈ finEmpiricalTypes B l) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : klDiv (W : Measure B) (μ : Measure B) ≤ ENNReal.ofReal r) :
    ENNReal.ofReal (((l + 1 : ℝ) ^ Fintype.card B)⁻¹ * Real.exp (-(l : ℝ) * r)) ≤
      Measure.pi (fun _ : Fin l ↦ (μ : Measure B)) (finTypeClass l W) := by
  have hlow := inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass μ
    ((mem_finEmpiricalTypes_iff_mem_empiricalTypes l W).mp hW)
  rw [← pi_finTypeClass_eq_pi_typeClass] at hlow
  have hl_pos : 0 < l := NeZero.pos l
  have hl_cast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hl_pos
  have hl2 : ((l - 1 : ℕ) + 2 : ℝ≥0∞) = (l + 1 : ℝ≥0∞) := by
    exact_mod_cast show l - 1 + 2 = l + 1 by omega
  have hne_top : sanovRate μ W ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sanovRate_def μ W ▸ hr)
  have htoReal_le : (sanovRate μ W).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr0 (sanovRate_def μ W ▸ hr)
  rw [← EReal.coe_ennreal_toReal hne_top, hl_cast, ← EReal.coe_neg, ← EReal.coe_mul,
    EReal.exp_coe, hl2] at hlow
  have hl1_pos : (0 : ℝ) < (l + 1 : ℝ) ^ Fintype.card B := by positivity
  have hpref_eq : ENNReal.ofReal (((l + 1 : ℝ) ^ Fintype.card B)⁻¹) =
      ((l + 1 : ℝ≥0∞) ^ Fintype.card B)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hl1_pos, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg l) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (((l + 1 : ℝ) ^ Fintype.card B)⁻¹ * Real.exp (-(l : ℝ) * r))
        = ((l + 1 : ℝ≥0∞) ^ Fintype.card B)⁻¹ * ENNReal.ofReal (Real.exp (-(l : ℝ) * r)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hl1_pos.le), hpref_eq]
    _ ≤ ((l + 1 : ℝ≥0∞) ^ Fintype.card B)⁻¹ *
          ENNReal.ofReal (Real.exp (-(l : ℝ) * (sanovRate μ W).toReal)) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left htoReal_le (neg_nonpos.mpr (Nat.cast_nonneg l))))
    _ ≤ Measure.pi (fun _ : Fin l ↦ (μ : Measure B)) (finTypeClass l W) := hlow

end SanovBridge

section ConditionalLimit

/-- Lemma 2: for $n = \ell k$ with $2 \le k \le \sqrt{\ell} / 10$ and any
$n$-type $Q$, the conditional expected KL divergence of $\hat{P}_{Z_1^\ell}$ from $Q^k$ given
$\hat{P}_{Z_1^\ell} \in E_k(Q)$ is bounded above by $\epsilon(n, k)$. -/
theorem condExp_klDiv_le_epsBound {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (hk : 2 ≤ k)
    (hkl : (k : ℝ) ≤ Real.sqrt l / 10) {Q : ProbabilityMeasure A}
    (hQ : ∃ x₀ : Fin (l * k) → A, empiricalMeasureOfFintype x₀ = Q) :
    ∑ W ∈ avgMarginalTypes A l k Q,
      (iidBlockCondProb A l k Q W : ℝ≥0∞) *
        klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
      ENNReal.ofReal (epsBound (Fintype.card A) (l * k) k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have h100 : 100 * k ^ 2 ≤ l := mul_sq_le_of_le_sqrt_div_ten hkl
  have hl400 : 400 ≤ l := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 2]
  have hlk1 : 1 ≤ l * k := Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos l) (NeZero.pos k))
  let m : ℕ := Fintype.card A
  let δ : ℝ := deltaParam m (l * k) k
  have hkn : (k : ℝ) ≤ (((l * k : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ) :=
    (le_rpow_mul_iff_le_sqrt_div_ten hk1).mpr hkl
  have hδ_pos : 0 < δ := deltaParam_pos Fintype.card_pos hk1 hkn
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hdiv_eq : ((l * k : ℕ) : ℝ) / (k : ℝ) = l := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hk_ne]
  have heps_eq : epsBound m (l * k) k =
      2 * δ + (k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
        Real.log ((l * k : ℕ) : ℝ) := by
    rw [epsBound_def, hdiv_eq]
  have hloglk_nn : 0 ≤ Real.log ((l * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hlk1)
  have hQ_ne : (finTypeClass (l * k) Q).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hQ
    exact ⟨x₀, mem_finTypeClass_iff.mpr hx₀⟩
  have hsum_w : ∑ W ∈ avgMarginalTypes A l k Q, (iidBlockCondProb A l k Q W : ℝ≥0∞) = 1 := by
    have h1 := sum_iidBlockCondProb_eq_one hQ_ne
    have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) h1
    rw [ENNReal.coe_one] at hcoe
    push_cast at hcoe
    exact hcoe
  by_cases hm2 : m < 2
  · have hm1 : Fintype.card A ≤ 1 := by dsimp only [m] at hm2; omega
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hm1
    have hzero : ∀ W ∈ avgMarginalTypes A l k Q,
        klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) = 0 := by
      intro W _
      have hW_eq : (W : Measure (Fin k → A)) = Measure.pi fun _ : Fin k ↦ (Q : Measure A) := by
        refine Measure.ext_of_singleton fun x ↦ ?_
        have huniv : ({x} : Set (Fin k → A)) = Set.univ :=
          Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
        rw [huniv, measure_univ, measure_univ]
      rw [hW_eq, klDiv_self]
    rw [Finset.sum_eq_zero fun W hW ↦ by rw [hzero W hW, mul_zero]]
    exact bot_le
  · have hm : 2 ≤ m := Nat.le_of_not_lt hm2
    by_cases hreg : (l : ℝ) * δ ≤ 2 * (m : ℝ) ^ k * Real.log ((l : ℝ) + 1)
    · have hterm_le : ∀ W ∈ avgMarginalTypes A l k Q,
          (iidBlockCondProb A l k Q W : ℝ≥0∞) *
            klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
            (iidBlockCondProb A l k Q W : ℝ≥0∞) *
              ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := fun W hW ↦ by
        gcongr
        exact klDiv_le_mul_log_of_avgMarginalSet (NeZero.pos k) hQ
          (mem_avgMarginalTypes_iff.mp hW).2
      have hsum_le :
          (∑ W ∈ avgMarginalTypes A l k Q,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) *
              klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A))) ≤
            ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := by
        calc
          ∑ W ∈ avgMarginalTypes A l k Q,
              (iidBlockCondProb A l k Q W : ℝ≥0∞) *
                klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A))
              ≤ ∑ W ∈ avgMarginalTypes A l k Q,
                  (iidBlockCondProb A l k Q W : ℝ≥0∞) *
                    ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) :=
                Finset.sum_le_sum hterm_le
          _ = (∑ W ∈ avgMarginalTypes A l k Q, (iidBlockCondProb A l k Q W : ℝ≥0∞)) *
                ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := by
                rw [← Finset.sum_mul]
          _ = ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := by
                rw [hsum_w, one_mul]
      refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hexp_ge : 1 ≤ Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) := by
        have hneg : -(Real.log (((l : ℝ) + 1) ^ (2 * m ^ k))) ≤ -(l : ℝ) * δ := by
          rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          linarith
        have h1 : (((l : ℝ) + 1) ^ (2 * m ^ k))⁻¹ ≤ Real.exp (-(l : ℝ) * δ) := by
          rw [← Real.exp_log (pow_pos hl1_pos (2 * m ^ k)), ← Real.exp_neg]
          exact Real.exp_le_exp.mpr hneg
        calc
          (1 : ℝ) = (((l : ℝ) + 1) ^ (2 * m ^ k))⁻¹ * ((l : ℝ) + 1) ^ (2 * m ^ k) := by
                field_simp [pow_ne_zero (2 * m ^ k) hl1_pos.ne']
          _ ≤ Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hl1_pos.le _)
      have hklog_le : (k : ℝ) * Real.log ((l * k : ℕ) : ℝ) ≤
          (k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
            Real.log ((l * k : ℕ) : ℝ) := by
        calc
          (k : ℝ) * Real.log ((l * k : ℕ) : ℝ)
              = (k : ℝ) * 1 * Real.log ((l * k : ℕ) : ℝ) := by ring
          _ ≤ (k : ℝ) * (Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k)) *
                Real.log ((l * k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg k)) hloglk_nn
          _ = (k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
                Real.log ((l * k : ℕ) : ℝ) := by ring
      rw [heps_eq]
      linarith
    · push Not at hreg
      obtain ⟨W₀, hW₀_mem, hW₀_kl⟩ := exists_avgMarginalSet_type_klDiv_le_delta hk hkl hm hQ hreg
      have hW₀_avg : W₀ ∈ avgMarginalSet k Q := hW₀_mem.1
      have hW₀_emp : W₀ ∈ finEmpiricalTypes (Fin k → A) l :=
        mem_finEmpiricalTypes_iff.mpr hW₀_mem.2
      have hW₀_types : W₀ ∈ avgMarginalTypes A l k Q :=
        mem_avgMarginalTypes_iff.mpr ⟨hW₀_mem.2, hW₀_avg⟩
      let Q_pi : Measure (Fin k → A) := Measure.pi fun _ : Fin k ↦ (Q : Measure A)
      let U_k : ProbabilityMeasure (Fin k → A) := uniformProd A k
      let U : Measure (Fin l → Fin k → A) :=
        Measure.pi fun _ : Fin l ↦ (U_k : Measure (Fin k → A))
      let E : Set (Fin l → Fin k → A) :=
        {z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
      let p : ProbabilityMeasure (Fin k → A) → Prop :=
        fun W ↦ klDiv (W : Measure (Fin k → A)) Q_pi ≤ ENNReal.ofReal (2 * δ)
      let B_set := (avgMarginalTypes A l k Q).filter p
      let C_set := (avgMarginalTypes A l k Q).filter fun W ↦ ¬ p W
      have hsplit :
          (∑ W ∈ avgMarginalTypes A l k Q,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) =
            (∑ W ∈ B_set,
              (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) +
            (∑ W ∈ C_set,
              (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) :=
        (Finset.sum_filter_add_sum_filter_not (avgMarginalTypes A l k Q) p _).symm
      have hB_le :
          (∑ W ∈ B_set,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) ≤
            ENNReal.ofReal (2 * δ) := by
        have hB_sum_le :
            (∑ W ∈ B_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)) ≤ 1 := by
          calc
            ∑ W ∈ B_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)
                ≤ ∑ W ∈ avgMarginalTypes A l k Q, (iidBlockCondProb A l k Q W : ℝ≥0∞) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = 1 := hsum_w
        calc
          ∑ W ∈ B_set,
              (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi
              ≤ ∑ W ∈ B_set, (iidBlockCondProb A l k Q W : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
                refine Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left
                  (Finset.mem_filter.mp hW).2 bot_le
          _ = (∑ W ∈ B_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)) * ENNReal.ofReal (2 * δ) := by
                rw [← Finset.sum_mul]
          _ ≤ 1 * ENNReal.ofReal (2 * δ) := mul_le_mul_of_nonneg_right hB_sum_le bot_le
          _ = ENNReal.ofReal (2 * δ) := one_mul _
      let d_star : ℝ := (k : ℝ) * (Real.log m - finiteShannonEntropy Q)
      have hd_star_nn : 0 ≤ d_star := klDiv_pi_uniformProd_nonneg k Q
      have hD_star_eq : klDiv Q_pi (U_k : Measure (Fin k → A)) = ENNReal.ofReal d_star :=
        klDiv_pi_uniformProd k Q
      have hsub_E : ∀ W ∈ avgMarginalTypes A l k Q, finTypeClass l W ⊆ E := by
        intro W hW z hz
        change empiricalMeasureOfFintype z ∈ avgMarginalSet k Q
        rw [mem_finTypeClass_iff.mp hz]
        exact (mem_avgMarginalTypes_iff.mp hW).2
      have hW₀_U_le : klDiv (W₀ : Measure (Fin k → A)) (U_k : Measure (Fin k → A)) ≤
          ENNReal.ofReal (d_star + δ) := by
        rw [klDiv_uniformProd_eq_add_of_avgMarginalSet (NeZero.pos k) hW₀_avg, hD_star_eq]
        exact (add_le_add hW₀_kl le_rfl).trans_eq
          (by rw [← ENNReal.ofReal_add hδ_pos.le hd_star_nn, add_comm δ d_star])
      have hU_W₀_lb :
          ENNReal.ofReal (((l + 1 : ℝ) ^ (m ^ k))⁻¹ * Real.exp (-(l : ℝ) * (d_star + δ))) ≤
            U (finTypeClass l W₀) := by
        have hlow := inv_pow_mul_exp_neg_mul_klDiv_le_pi_finTypeClass (B := Fin k → A) hW₀_emp
          (by linarith) hW₀_U_le
        simpa [Fintype.card_fun, Fintype.card_fin, m] using hlow
      have hE_lb :
          ENNReal.ofReal (((l + 1 : ℝ) ^ (m ^ k))⁻¹ * Real.exp (-(l : ℝ) * (d_star + δ))) ≤
            U E :=
        hU_W₀_lb.trans (measure_mono (hsub_E W₀ hW₀_types))
      have hl1_pow_pos : (0 : ℝ) < (l + 1 : ℝ) ^ (m ^ k) := by positivity
      have hden_pos :
          0 < ((l + 1 : ℝ) ^ (m ^ k))⁻¹ * Real.exp (-(l : ℝ) * (d_star + δ)) := by
        positivity
      have hU_E_inv_ub : (U E)⁻¹ ≤
          ENNReal.ofReal ((l + 1 : ℝ) ^ (m ^ k) * Real.exp ((l : ℝ) * (d_star + δ))) := by
        have hinv := ENNReal.inv_le_inv.mpr hE_lb
        rw [← ENNReal.ofReal_inv_of_pos hden_pos] at hinv
        refine hinv.trans_eq ?_
        congr 1
        rw [mul_inv, inv_inv, ← Real.exp_neg]
        ring_nf
      have hC_term_ub : ∀ W ∈ C_set,
          U (finTypeClass l W) ≤ ENNReal.ofReal (Real.exp (-(l : ℝ) * (d_star + 2 * δ))) := by
        intro W hW
        have hW_mem := Finset.mem_filter.mp hW
        have hW_avg : W ∈ avgMarginalSet k Q := (mem_avgMarginalTypes_iff.mp hW_mem.1).2
        have hkl_gt : ENNReal.ofReal (2 * δ) < klDiv (W : Measure (Fin k → A)) Q_pi :=
          lt_of_not_ge hW_mem.2
        have hkl_U_ge : ENNReal.ofReal (d_star + 2 * δ) ≤
            klDiv (W : Measure (Fin k → A)) (U_k : Measure (Fin k → A)) := by
          rw [klDiv_uniformProd_eq_add_of_avgMarginalSet (NeZero.pos k) hW_avg, hD_star_eq,
            add_comm d_star (2 * δ), ENNReal.ofReal_add (by linarith) hd_star_nn]
          exact add_le_add hkl_gt.le le_rfl
        exact pi_finTypeClass_le_exp_neg_mul_klDiv l U_k W hkl_U_ge
      have hC_card : C_set.card ≤ (l + 1) ^ (m ^ k) := by
        calc
          C_set.card ≤ (avgMarginalTypes A l k Q).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (finEmpiricalTypes (Fin k → A) l).card :=
                Finset.card_le_card fun W hW ↦ mem_finEmpiricalTypes_iff.mpr
                  (mem_avgMarginalTypes_iff.mp hW).1
          _ ≤ (l + 1) ^ Fintype.card (Fin k → A) := card_finEmpiricalTypes_le (Fin k → A) l
          _ = (l + 1) ^ (m ^ k) := by rw [Fintype.card_fun, Fintype.card_fin]
      have hC_U_sum :
          (∑ W ∈ C_set, U (finTypeClass l W)) ≤
            ENNReal.ofReal ((l + 1 : ℝ) ^ (m ^ k) * Real.exp (-(l : ℝ) * (d_star + 2 * δ))) := by
        calc
          ∑ W ∈ C_set, U (finTypeClass l W)
              ≤ ∑ _W ∈ C_set, ENNReal.ofReal (Real.exp (-(l : ℝ) * (d_star + 2 * δ))) :=
                Finset.sum_le_sum hC_term_ub
          _ = (C_set.card : ℝ≥0∞) *
                ENNReal.ofReal (Real.exp (-(l : ℝ) * (d_star + 2 * δ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((l + 1 : ℝ) ^ (m ^ k)) *
                ENNReal.ofReal (Real.exp (-(l : ℝ) * (d_star + 2 * δ))) := by
                refine mul_le_mul_of_nonneg_right ?_ bot_le
                have hcard_real : (C_set.card : ℝ) ≤ (l + 1 : ℝ) ^ (m ^ k) := by
                  exact_mod_cast hC_card
                rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hcard_real
          _ = ENNReal.ofReal
                ((l + 1 : ℝ) ^ (m ^ k) * Real.exp (-(l : ℝ) * (d_star + 2 * δ))) := by
                rw [← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
      have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
      have hw_eq : ∀ W ∈ C_set,
          (iidBlockCondProb A l k Q W : ℝ≥0∞) = (U E)⁻¹ * U (finTypeClass l W) := by
        intro W hW
        rw [coe_iidBlockCondProb]
        change U[finTypeClass l W | E] = (U E)⁻¹ * U (finTypeClass l W)
        rw [cond_apply hE_meas,
          Set.inter_eq_self_of_subset_right (hsub_E W (Finset.filter_subset _ _ hW))]
      have hC_w_sum :
          (∑ W ∈ C_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)) ≤
            ENNReal.ofReal (((l : ℝ) + 1) ^ (2 * m ^ k) * Real.exp (-(l : ℝ) * δ)) := by
        calc
          ∑ W ∈ C_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)
              = ∑ W ∈ C_set, (U E)⁻¹ * U (finTypeClass l W) :=
                Finset.sum_congr rfl hw_eq
          _ = (U E)⁻¹ * ∑ W ∈ C_set, U (finTypeClass l W) := by rw [← Finset.mul_sum]
          _ ≤ ENNReal.ofReal ((l + 1 : ℝ) ^ (m ^ k) * Real.exp ((l : ℝ) * (d_star + δ))) *
                ENNReal.ofReal
                  ((l + 1 : ℝ) ^ (m ^ k) * Real.exp (-(l : ℝ) * (d_star + 2 * δ))) :=
                mul_le_mul' hU_E_inv_ub hC_U_sum
          _ = ENNReal.ofReal
                (((l + 1 : ℝ) ^ (m ^ k) * Real.exp ((l : ℝ) * (d_star + δ))) *
                  ((l + 1 : ℝ) ^ (m ^ k) * Real.exp (-(l : ℝ) * (d_star + 2 * δ)))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (((l : ℝ) + 1) ^ (2 * m ^ k) * Real.exp (-(l : ℝ) * δ)) := by
                congr 1
                rw [show ((l + 1 : ℝ) ^ (m ^ k) * Real.exp ((l : ℝ) * (d_star + δ))) *
                    ((l + 1 : ℝ) ^ (m ^ k) * Real.exp (-(l : ℝ) * (d_star + 2 * δ))) =
                    ((l + 1 : ℝ) ^ (m ^ k) * (l + 1 : ℝ) ^ (m ^ k)) *
                      (Real.exp ((l : ℝ) * (d_star + δ)) *
                        Real.exp (-(l : ℝ) * (d_star + 2 * δ))) by ring,
                  ← pow_add, ← two_mul, ← Real.exp_add]
                congr 2
                ring
      have hC_le :
          (∑ W ∈ C_set,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) ≤
            ENNReal.ofReal
              ((k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
                Real.log ((l * k : ℕ) : ℝ)) := by
        calc
          ∑ W ∈ C_set,
              (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi
              ≤ ∑ W ∈ C_set, (iidBlockCondProb A l k Q W : ℝ≥0∞) *
                  ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left
                  (klDiv_le_mul_log_of_avgMarginalSet (NeZero.pos k) hQ
                    (mem_avgMarginalTypes_iff.mp (Finset.filter_subset _ _ hW)).2) bot_le
          _ = (∑ W ∈ C_set, (iidBlockCondProb A l k Q W : ℝ≥0∞)) *
                ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) := by
                rw [← Finset.sum_mul]
          _ ≤ ENNReal.ofReal (((l : ℝ) + 1) ^ (2 * m ^ k) * Real.exp (-(l : ℝ) * δ)) *
                ENNReal.ofReal ((k : ℝ) * Real.log ((l * k : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_w_sum bot_le
          _ = ENNReal.ofReal
                ((k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
                  Real.log ((l * k : ℕ) : ℝ)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
      calc
        ∑ W ∈ avgMarginalTypes A l k Q,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi
            = (∑ W ∈ B_set,
                (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) +
              (∑ W ∈ C_set,
                (iidBlockCondProb A l k Q W : ℝ≥0∞) * klDiv (W : Measure (Fin k → A)) Q_pi) :=
              hsplit
        _ ≤ ENNReal.ofReal (2 * δ) +
              ENNReal.ofReal
                ((k : ℝ) * Real.exp (-(l : ℝ) * δ) * ((l : ℝ) + 1) ^ (2 * m ^ k) *
                  Real.log ((l * k : ℕ) : ℝ)) := add_le_add hB_le hC_le
        _ = ENNReal.ofReal (epsBound m (l * k) k) := by
              rw [← ENNReal.ofReal_add (by linarith) (by positivity), ← heps_eq]

end ConditionalLimit

end Papers.arxiv_2204_05033
