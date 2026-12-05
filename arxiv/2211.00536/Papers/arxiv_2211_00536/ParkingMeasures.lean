module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2211_00536.CircularProtocol

import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Probability Measures, Vacancy PMFs, and the `n = 3` Parking Table

This module constructs the canonical `MeasureTheory.Measure` probability spaces for biased coin
flips and uniform preference sampling on one-way and circular streets, defines `oneWayParkProb`
and `circleVacantPMF` (`f_α`), proves modular-shift invariance of `circleVacantPMF`, and verifies
Example 1 (`(1, 2, 2)` vs. `(2, 2, 1)`) together with all 27 entries and total sum `16` of Table 1
(`probability_table.tex`).

## Main declarations

* `Papers.arxiv_2211_00536.coinWeight`, `Papers.arxiv_2211_00536.coinBernoulliMeasure`,
  `Papers.arxiv_2211_00536.coinVecMeasure`, `Papers.arxiv_2211_00536.unifFinMeasure`,
  `Papers.arxiv_2211_00536.oneWayParkingMeasure`,
  `Papers.arxiv_2211_00536.circleParkingMeasure`:
  coin-flip weights and canonical product probability measures.
* `Papers.arxiv_2211_00536.oneWayParkProb`, `Papers.arxiv_2211_00536.circleVacantPMF`,
  `Papers.arxiv_2211_00536.circleVacantPMF_eq_cond_real`,
  `Papers.arxiv_2211_00536.circleVacantPMF_circleShift`,
  `Papers.arxiv_2211_00536.circleVacantPMF_castSucc_last`:
  one-way parking probabilities and conditional circular vacancy PMFs.
* `Papers.arxiv_2211_00536.oneWayParkProb_fin3_122`,
  `Papers.arxiv_2211_00536.oneWayParkProb_fin3_221`,
  `Papers.arxiv_2211_00536.oneWayParkProb_fin3_122_ne_221`,
  `Papers.arxiv_2211_00536.probTableFin3`,
  `Papers.arxiv_2211_00536.oneWayParkProb_fin3_eq_table`,
  `Papers.arxiv_2211_00536.sum_oneWayParkProb_fin3`:
  lack of permutation symmetry, full 27-entry verification of Table 1, and `p`-invariant sum `16`.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{ex:3cars}`, `\label{table:probs}`
  (`probability_table.tex`), `\label{lemma:pmf-modular}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open Combinatorics MeasureTheory

namespace Papers.arxiv_2211_00536

/-! ### Canonical probability measures, parking probabilities, and circular vacancy PMFs -/

/-- Product coin-flip weight `∏ r, (if ω r then p else 1 - p)` of `ω : Fin m → Bool`. -/
def coinWeight {m : ℕ} (p : ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ r : Fin m, if ω r then p else 1 - p

theorem coinWeight_def {m : ℕ} (p : ℝ) (ω : Fin m → Bool) :
    coinWeight p ω = ∏ r : Fin m, if ω r then p else 1 - p := by rfl

/-- Nonnegativity of `coinWeight p ω` when `0 ≤ p ≤ 1`. -/
theorem coinWeight_nonneg {m : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ω : Fin m → Bool) :
    0 ≤ coinWeight p ω := by
  rw [coinWeight_def]; refine Finset.prod_nonneg fun r _ ↦ ?_; split_ifs <;> linarith

/-- The coin-flip weights sum to `1` over all `ω : Fin m → Bool` for every `p : ℝ`. -/
@[simp, grind =]
theorem sum_coinWeight (m : ℕ) (p : ℝ) : ∑ ω : Fin m → Bool, coinWeight p ω = 1 := by
  classical
  have hprod := (Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ if b then p else 1 - p)).symm
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
    Finset.prod_const_one] at hprod
  exact hprod

@[simp, grind =]
theorem coinWeight_not {m : ℕ} (p : ℝ) (ω : Fin m → Bool) :
    coinWeight (1 - p) (Bool.not ∘ ω) = coinWeight p ω := by
  rw [coinWeight_def, coinWeight_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  dsimp only [Function.comp_apply]
  rcases Bool.dichotomy (ω r) with h | h <;> simp [h]

/-- Biased Bernoulli measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
noncomputable def coinBernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem coinBernoulliMeasure_def (p : ℝ) :
    coinBernoulliMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  rfl

private theorem coinBernoulliMeasure_singleton (p : ℝ) (b : Bool) :
    coinBernoulliMeasure p {b} = ENNReal.ofReal (if b then p else 1 - p) := by
  cases b <;> simp [coinBernoulliMeasure_def]

/-- `coinBernoulliMeasure p` is a probability measure for `p ∈ Set.Icc 0 1`. -/
theorem isProbabilityMeasure_coinBernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (coinBernoulliMeasure p) := by
  constructor; rw [coinBernoulliMeasure_def]
  simp only [add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply', Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Product measure on `Fin m → Bool` of `m` independent `p`-biased coin flips. -/
noncomputable def coinVecMeasure (m : ℕ) (p : ℝ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ ↦ coinBernoulliMeasure p

theorem coinVecMeasure_def (m : ℕ) (p : ℝ) :
    coinVecMeasure m p = Measure.pi fun _ ↦ coinBernoulliMeasure p := by rfl

/-- `coinVecMeasure m p` is a probability measure for `p ∈ Set.Icc 0 1`. -/
theorem isProbabilityMeasure_coinVecMeasure (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (coinVecMeasure m p) := by
  have : IsProbabilityMeasure (coinBernoulliMeasure p) :=
    isProbabilityMeasure_coinBernoulliMeasure hp
  rw [coinVecMeasure_def]; infer_instance

/-- Real singleton mass of `coinVecMeasure m p` equals `coinWeight p ω` for `p ∈ Set.Icc 0 1`. -/
theorem coinVecMeasure_real_singleton (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (ω : Fin m → Bool) : (coinVecMeasure m p).real {ω} = coinWeight p ω := by
  have : IsProbabilityMeasure (coinBernoulliMeasure p) :=
    isProbabilityMeasure_coinBernoulliMeasure hp
  rw [measureReal_def, coinVecMeasure_def, Measure.pi_singleton]
  simp only [coinBernoulliMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ ↦ by split_ifs <;> linarith [hp.1, hp.2],
    ← coinWeight_def, ENNReal.toReal_ofReal (coinWeight_nonneg hp.1 hp.2 ω)]

/-- Evaluation of `(coinVecMeasure m p).real S` as a finite sum of `coinWeight p` for
`p ∈ Set.Icc 0 1`. -/
theorem coinVecMeasure_real_apply (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (S : Set (Fin m → Bool)) [DecidablePred (· ∈ S)] :
    (coinVecMeasure m p).real S = ∑ ω ∈ Finset.univ.filter (· ∈ S), coinWeight p ω := by
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  calc (coinVecMeasure m p).real S
      = (coinVecMeasure m p).real
          ((Finset.univ.filter (· ∈ S) : Finset (Fin m → Bool)) : Set (Fin m → Bool)) := by
          congr 1; ext ω; simp
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ S), (coinVecMeasure m p).real {ω} :=
          (sum_measureReal_singleton _).symm
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ S), coinWeight p ω :=
          Finset.sum_congr rfl fun ω _ ↦ coinVecMeasure_real_singleton m hp ω

/-- Uniform probability measure on a finite measurable space `X`. -/
noncomputable def unifFinMeasure (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • ∑ x : X, Measure.dirac x

theorem unifFinMeasure_def (X : Type*) [Fintype X] [MeasurableSpace X] :
    unifFinMeasure X = (Fintype.card X : ℝ≥0∞)⁻¹ • ∑ x : X, Measure.dirac x := by rfl

/-- Singleton mass under `unifFinMeasure X` equals `(Fintype.card X)⁻¹`. -/
theorem unifFinMeasure_singleton (X : Type*) [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    unifFinMeasure X {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  classical rw [unifFinMeasure_def]; simp [smul_apply, sum_apply, Set.indicator]

/-- `unifFinMeasure X` is a probability measure whenever `X` is nonempty. -/
theorem isProbabilityMeasure_unifFinMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace X] :
    IsProbabilityMeasure (unifFinMeasure X) := by
  constructor; rw [unifFinMeasure_def]
  simp only [smul_apply, sum_apply, MeasurableSet.univ, Measure.dirac_apply', Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Joint probability measure on `(Fin m → Fin n) × (Fin m → Bool)` for one-way parking. -/
noncomputable def oneWayParkingMeasure (n m : ℕ) (p : ℝ) :
    Measure ((Fin m → Fin n) × (Fin m → Bool)) :=
  (unifFinMeasure (Fin m → Fin n)).prod (coinVecMeasure m p)

theorem oneWayParkingMeasure_def (n m : ℕ) (p : ℝ) :
    oneWayParkingMeasure n m p = (unifFinMeasure (Fin m → Fin n)).prod (coinVecMeasure m p) := by
  rfl

/-- `oneWayParkingMeasure n m p` is a probability measure when `1 ≤ n` and `p ∈ Set.Icc 0 1`. -/
theorem isProbabilityMeasure_oneWayParkingMeasure {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) : IsProbabilityMeasure (oneWayParkingMeasure n m p) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have : IsProbabilityMeasure (unifFinMeasure (Fin m → Fin n)) :=
    isProbabilityMeasure_unifFinMeasure (Fin m → Fin n)
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  rw [oneWayParkingMeasure_def]; infer_instance

/-- Joint probability measure on `(Fin m → Fin N) × (Fin m → Bool)` for circular parking. -/
noncomputable def circleParkingMeasure (N m : ℕ) (p : ℝ) :
    Measure ((Fin m → Fin N) × (Fin m → Bool)) :=
  (unifFinMeasure (Fin m → Fin N)).prod (coinVecMeasure m p)

theorem circleParkingMeasure_def (N m : ℕ) (p : ℝ) :
    circleParkingMeasure N m p = (unifFinMeasure (Fin m → Fin N)).prod (coinVecMeasure m p) := by
  rfl

/-- `circleParkingMeasure N m p` is a probability measure when `1 ≤ N` and `p ∈ Set.Icc 0 1`. -/
theorem isProbabilityMeasure_circleParkingMeasure {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) : IsProbabilityMeasure (circleParkingMeasure N m p) := by
  have : Nonempty (Fin m → Fin N) := ⟨fun _ ↦ ⟨0, hN⟩⟩
  have : IsProbabilityMeasure (unifFinMeasure (Fin m → Fin N)) :=
    isProbabilityMeasure_unifFinMeasure (Fin m → Fin N)
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  rw [circleParkingMeasure_def]; infer_instance

/-- Probability `oneWayParkProb p α` that all `m` cars with preference vector `α : Fin m → Fin n`
park on the one-way street `Fin n` under forward probability `p`. -/
def oneWayParkProb {n m : ℕ} (p : ℝ) (α : Fin m → Fin n) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (OneWayAllPark α), coinWeight p ω

theorem oneWayParkProb_def {n m : ℕ} (p : ℝ) (α : Fin m → Fin n) :
    oneWayParkProb p α = ∑ ω ∈ Finset.univ.filter (OneWayAllPark α), coinWeight p ω := by rfl

/-- Nonnegativity of `oneWayParkProb p α` when `p ∈ Set.Icc 0 1`. -/
theorem oneWayParkProb_nonneg {n m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α : Fin m → Fin n) :
    0 ≤ oneWayParkProb p α :=
  Finset.sum_nonneg fun ω _ ↦ coinWeight_nonneg hp.1 hp.2 ω

/-- Measure-theoretic representation of `oneWayParkProb p α` for `p ∈ Set.Icc 0 1`. -/
theorem oneWayParkProb_eq_measureReal {n m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (α : Fin m → Fin n) :
    oneWayParkProb p α = (coinVecMeasure m p).real {ω | OneWayAllPark α ω} :=
  (coinVecMeasure_real_apply m hp {ω | OneWayAllPark α ω}).symm

/-- Joint probability under `oneWayParkingMeasure n m p` that all `m` cars park equals
`(∑ α, oneWayParkProb p α) / n ^ m` whenever `1 ≤ n` and `p ∈ Set.Icc 0 1`. -/
theorem oneWayParkingMeasure_real_allPark {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    (oneWayParkingMeasure n m p).real {x | OneWayAllPark x.1 x.2} =
      (∑ α : Fin m → Fin n, oneWayParkProb p α) / ((n : ℝ) ^ m) := by
  classical
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have : IsProbabilityMeasure (unifFinMeasure (Fin m → Fin n)) :=
    isProbabilityMeasure_unifFinMeasure (Fin m → Fin n)
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  have : IsProbabilityMeasure (oneWayParkingMeasure n m p) :=
    isProbabilityMeasure_oneWayParkingMeasure hn m hp
  let E : Set ((Fin m → Fin n) × (Fin m → Bool)) := {x | OneWayAllPark x.1 x.2}
  have hsing : ∀ x : (Fin m → Fin n) × (Fin m → Bool),
      (oneWayParkingMeasure n m p).real {x} = ((n : ℝ) ^ m)⁻¹ * coinWeight p x.2 := by
    rintro ⟨α, ω⟩
    rw [oneWayParkingMeasure_def, ← Set.singleton_prod_singleton, measureReal_prod_prod,
      coinVecMeasure_real_singleton m hp ω]
    congr 1; rw [measureReal_def, unifFinMeasure_singleton, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ENNReal.toReal_inv]; simp
  have hset : (oneWayParkingMeasure n m p).real E =
      ∑ x ∈ Finset.univ.filter (· ∈ E), (oneWayParkingMeasure n m p).real {x} := by
    calc (oneWayParkingMeasure n m p).real E
        = (oneWayParkingMeasure n m p).real
            ((Finset.univ.filter (· ∈ E) : Finset _) : Set _) := by congr 1; ext x; simp
      _ = _ := (sum_measureReal_singleton _).symm
  rw [show {x | OneWayAllPark x.1 x.2} = E from rfl, hset, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hrow : ∀ α : Fin m → Fin n,
      (∑ ω : Fin m → Bool, if (α, ω) ∈ E then (oneWayParkingMeasure n m p).real {(α, ω)} else 0) =
        ((n : ℝ) ^ m)⁻¹ * oneWayParkProb p α := fun α ↦ by
    rw [oneWayParkProb_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : OneWayAllPark α ω <;> simp [E, h, hsing (α, ω)]
  simp_rw [hrow, ← Finset.mul_sum, div_eq_inv_mul]

/-- Circular vacancy probability `circleVacantPMF p α i` (`f_α(i)`) that spot `i : Fin N` remains
vacant after all `m` cars with preference vector `α` act on `Fin N`. -/
def circleVacantPMF {N m : ℕ} (p : ℝ) (α : Fin m → Fin N) (i : Fin N) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω ↦ i ∉ circleOccupiedFinal α ω), coinWeight p ω

theorem circleVacantPMF_def {N m : ℕ} (p : ℝ) (α : Fin m → Fin N) (i : Fin N) :
    circleVacantPMF p α i =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ i ∉ circleOccupiedFinal α ω), coinWeight p ω := by rfl

/-- Measure-theoretic representation of `circleVacantPMF` for `p ∈ Set.Icc 0 1`. -/
theorem circleVacantPMF_eq_measureReal {N m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (α : Fin m → Fin N) (i : Fin N) :
    circleVacantPMF p α i = (coinVecMeasure m p).real {ω | i ∉ circleOccupiedFinal α ω} :=
  (coinVecMeasure_real_apply m hp {ω | i ∉ circleOccupiedFinal α ω}).symm

/-- Conditional probability representation of `circleVacantPMF p α i` given `α` under
`circleParkingMeasure N m p` for `p ∈ Set.Icc 0 1`. -/
theorem circleVacantPMF_eq_cond_real {N m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (α : Fin m → Fin N) (i : Fin N) :
    (ProbabilityTheory.cond (circleParkingMeasure N m p) {x | x.1 = α}).real
        {x | i ∉ circleOccupiedFinal x.1 x.2} = circleVacantPMF p α i := by
  have : Nonempty (Fin m → Fin N) := ⟨fun _ ↦ i⟩
  have : IsProbabilityMeasure (unifFinMeasure (Fin m → Fin N)) :=
    isProbabilityMeasure_unifFinMeasure (Fin m → Fin N)
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  have : IsProbabilityMeasure (circleParkingMeasure N m p) :=
    isProbabilityMeasure_circleParkingMeasure i.pos m hp
  let S : Set ((Fin m → Fin N) × (Fin m → Bool)) := ({α} : Set _) ×ˢ Set.univ
  let T : Set ((Fin m → Fin N) × (Fin m → Bool)) := {x | i ∉ circleOccupiedFinal x.1 x.2}
  have hS_eq : {x : (Fin m → Fin N) × (Fin m → Bool) | x.1 = α} = S := by ext ⟨a, b⟩; simp [S]
  have hST_eq : S ∩ T = ({α} : Set _) ×ˢ {ω | i ∉ circleOccupiedFinal α ω} := by
    ext ⟨a, b⟩; simp only [S, T, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
  rw [hS_eq, measureReal_def,
    ProbabilityTheory.cond_apply ((measurableSet_singleton α).prod MeasurableSet.univ), hST_eq,
    circleParkingMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    unifFinMeasure_singleton]
  have hc_ne0 : (Fintype.card (Fin m → Fin N) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hc_netop : (Fintype.card (Fin m → Fin N) : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul, ← measureReal_def,
    ← circleVacantPMF_eq_measureReal hp α i]

/-- Modular-shift invariance of `circleVacantPMF`. -/
theorem circleVacantPMF_circleShift {N m : ℕ} [NeZero N] (p : ℝ) (k : ℕ) (α : Fin m → Fin N)
    (i : Fin N) :
    circleVacantPMF p (circleShift k ∘ α) (circleShift k i) = circleVacantPMF p α i := by
  rw [circleVacantPMF_def, circleVacantPMF_def]; congr 1; ext ω
  simp [circleOccupiedFinal_def, circleOccupiedBefore_circleShift,
    (circleShift_injective k).eq_iff]

/-- Whenever `m ≤ N`, summing `circleVacantPMF p α i` over all `i : Fin N` equals `N - m`. -/
theorem sum_circleVacantPMF {N m : ℕ} (hmN : m ≤ N) (p : ℝ) (α : Fin m → Fin N) :
    ∑ i : Fin N, circleVacantPMF p α i = ((N - m : ℕ) : ℝ) := by
  simp only [circleVacantPMF_def, Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner : ∀ ω : Fin m → Bool,
      (∑ i : Fin N, if i ∉ circleOccupiedFinal α ω then coinWeight p ω else 0) =
        ((N - m : ℕ) : ℝ) * coinWeight p ω := fun ω ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2
    rw [← card_sdiff_circleOccupiedFinal hmN α ω]; congr 1; ext i; simp
  simp_rw [hinner, ← Finset.mul_sum, sum_coinWeight, mul_one]

/-- Coupling identity between circular vacancy at `Fin.last n` and `oneWayParkProb`. -/
theorem circleVacantPMF_castSucc_last {n m : ℕ} (p : ℝ) (α₀ : Fin m → Fin n) :
    circleVacantPMF p (Fin.castSucc ∘ α₀) (Fin.last n) = oneWayParkProb p α₀ := by
  simp [circleVacantPMF_def, oneWayParkProb_def]

/-- At `p = 1`, `oneWayParkProb 1 α` is the indicator of classical parking functions. -/
theorem oneWayParkProb_one {n : ℕ} (α : Fin n → Fin n) :
    oneWayParkProb 1 α = if IsParkingFunction α then 1 else 0 := by
  classical
  have hcw : ∀ ω : Fin n → Bool, coinWeight 1 ω = if ω = (fun _ ↦ true) then 1 else 0 := fun ω ↦ by
    by_cases h : ω = fun _ ↦ true
    · subst h; simp [coinWeight_def]
    · simp only [h, ↓reduceIte, coinWeight_def]
      have hex : ∃ r : Fin n, ω r = false := by
        by_contra hall; apply h; funext r
        cases hω : ω r
        · exact absurd ⟨r, hω⟩ hall
        · rfl
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  rw [oneWayParkProb_def, Finset.sum_filter]; simp only [hcw]
  have hcongr : ∀ x : Fin n → Bool,
      (if OneWayAllPark α x then (if x = fun _ ↦ true then (1 : ℝ) else 0) else 0) =
        if x = fun _ ↦ true then (if OneWayAllPark α (fun _ ↦ true) then 1 else 0) else 0 := by
    intro x; by_cases hx : x = fun _ ↦ true
    · subst hx; simp
    · simp [hx]
  simp_rw [hcongr]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hpf : IsParkingFunction α
  · simp [hpf, (oneWayAllPark_const_true_iff_isParkingFunction α).mpr hpf]
  · simp [hpf, mt (oneWayAllPark_const_true_iff_isParkingFunction α).mp hpf]

/-- Street-reversal symmetry for one-way parking probabilities. -/
theorem oneWayParkProb_rev {n m : ℕ} (p : ℝ) (α : Fin m → Fin n) :
    oneWayParkProb (1 - p) (Fin.rev ∘ α) = oneWayParkProb p α := by
  rw [oneWayParkProb_def, oneWayParkProb_def, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_bij (fun ω _ ↦ Bool.not ∘ ω) (fun _ _ ↦ Finset.mem_univ _)
    (fun ω₁ _ ω₂ _ h ↦ funext fun r ↦ Bool.not_inj (congrFun h r))
    (fun ω _ ↦ ⟨Bool.not ∘ ω, Finset.mem_univ _, funext fun r ↦ Bool.not_not (ω r)⟩) fun ω _ ↦ ?_
  have hnot_not : Bool.not ∘ (Bool.not ∘ ω) = ω := funext fun r ↦ Bool.not_not (ω r)
  have hiff : OneWayAllPark (Fin.rev ∘ α) ω ↔ OneWayAllPark α (Bool.not ∘ ω) := by
    have h := oneWayAllPark_rev α (Bool.not ∘ ω); rwa [hnot_not] at h
  have hwt : coinWeight (1 - p) ω = coinWeight p (Bool.not ∘ ω) := by
    have h := coinWeight_not p (Bool.not ∘ ω); rwa [hnot_not] at h
  by_cases hp : OneWayAllPark α (Bool.not ∘ ω)
  · simp [hiff.mpr hp, hp, hwt]
  · simp [mt hiff.mp hp, hp]

/-! ### Example (`n = 3`) and full 27-entry verification of `probability_table.tex` -/

private def allParkBool3 (α : Fin 3 → Fin 3) (ω : Fin 3 → Bool) : Bool :=
  (oneWayParkAt α ω 0).isSome && (oneWayParkAt α ω 1).isSome && (oneWayParkAt α ω 2).isSome

private theorem allParkBool3_eq_true_iff (α : Fin 3 → Fin 3) (ω : Fin 3 → Bool) :
    allParkBool3 α ω = true ↔ OneWayAllPark α ω := by
  simp only [allParkBool3, Bool.and_eq_true, oneWayAllPark_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ r ↦ by fin_cases r <;> assumption, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩

private def fin3BoolEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun b := ![b.1, b.2.1, b.2.2]
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv b := by rcases b with ⟨b₀, b₁, b₂⟩; rfl
  right_inv ω := by ext i; fin_cases i <;> rfl

private theorem coinWeight_fin3 (p : ℝ) (b₀ b₁ b₂ : Bool) :
    coinWeight p ![b₀, b₁, b₂] =
      (if b₀ then p else 1 - p) * (if b₁ then p else 1 - p) * (if b₂ then p else 1 - p) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [coinWeight_def, hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc]
  rfl

private theorem oneWayParkProb_fin3_expand (p : ℝ) (α : Fin 3 → Fin 3) :
    oneWayParkProb p α =
      (if allParkBool3 α ![true, true, true] then p * p * p else 0) +
      (if allParkBool3 α ![true, true, false] then p * p * (1 - p) else 0) +
      (if allParkBool3 α ![true, false, true] then p * (1 - p) * p else 0) +
      (if allParkBool3 α ![true, false, false] then p * (1 - p) * (1 - p) else 0) +
      (if allParkBool3 α ![false, true, true] then (1 - p) * p * p else 0) +
      (if allParkBool3 α ![false, true, false] then (1 - p) * p * (1 - p) else 0) +
      (if allParkBool3 α ![false, false, true] then (1 - p) * (1 - p) * p else 0) +
      (if allParkBool3 α ![false, false, false] then (1 - p) * (1 - p) * (1 - p) else 0) := by
  rw [oneWayParkProb_def, Finset.sum_filter]
  simp_rw [← allParkBool3_eq_true_iff]
  rw [← fin3BoolEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_mk,
    coinWeight_fin3]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Closed-form polynomial table of all 27 preference vectors `α : Fin 3 → Fin 3` matching
`probability_table.tex`. -/
def probTableFin3 (p : ℝ) (α : Fin 3 → Fin 3) : ℝ :=
  match (α 0).1, (α 1).1, (α 2).1 with
  | 0, 0, 0 => p ^ 2
  | 0, 0, 1 => p ^ 2
  | 0, 0, 2 => p
  | 0, 1, 0 => p
  | 0, 1, 1 => p
  | 0, 1, 2 => 1
  | 0, 2, 0 => p
  | 0, 2, 1 => 1
  | 0, 2, 2 => 1 - p
  | 1, 0, 0 => p
  | 1, 0, 1 => p
  | 1, 0, 2 => 1
  | 1, 1, 0 => p + (1 - p) * p
  | 1, 1, 1 => 2 * p * (1 - p)
  | 1, 1, 2 => p * (1 - p) + (1 - p)
  | 1, 2, 0 => 1
  | 1, 2, 1 => 1 - p
  | 1, 2, 2 => 1 - p
  | 2, 0, 0 => p
  | 2, 0, 1 => 1
  | 2, 0, 2 => 1 - p
  | 2, 1, 0 => 1
  | 2, 1, 1 => 1 - p
  | 2, 1, 2 => 1 - p
  | 2, 2, 0 => 1 - p
  | 2, 2, 1 => (1 - p) ^ 2
  | 2, 2, 2 => (1 - p) ^ 2
  | _, _, _ => 0

private def allParkMaskFin3 (α : Fin 3 → Fin 3) : List Bool :=
  [allParkBool3 α ![true, true, true],
   allParkBool3 α ![true, true, false],
   allParkBool3 α ![true, false, true],
   allParkBool3 α ![true, false, false],
   allParkBool3 α ![false, true, true],
   allParkBool3 α ![false, true, false],
   allParkBool3 α ![false, false, true],
   allParkBool3 α ![false, false, false]]

private def tableMaskFin3 (a₀ a₁ a₂ : ℕ) : List Bool :=
  match a₀, a₁, a₂ with
  | 0, 0, 0 => [true, false, false, false, true, false, false, false]
  | 0, 0, 1 => [true, false, false, false, true, false, false, false]
  | 0, 0, 2 => [true, true, false, false, true, true, false, false]
  | 0, 1, 0 => [true, false, true, false, true, false, true, false]
  | 0, 1, 1 => [true, false, true, false, true, false, true, false]
  | 0, 1, 2 => [true, true, true, true, true, true, true, true]
  | 0, 2, 0 => [true, false, true, false, true, false, true, false]
  | 0, 2, 1 => [true, true, true, true, true, true, true, true]
  | 0, 2, 2 => [false, true, false, true, false, true, false, true]
  | 1, 0, 0 => [true, false, true, false, true, false, true, false]
  | 1, 0, 1 => [true, false, true, false, true, false, true, false]
  | 1, 0, 2 => [true, true, true, true, true, true, true, true]
  | 1, 1, 0 => [true, true, true, false, true, true, true, false]
  | 1, 1, 1 => [false, true, true, false, false, true, true, false]
  | 1, 1, 2 => [false, true, true, true, false, true, true, true]
  | 1, 2, 0 => [true, true, true, true, true, true, true, true]
  | 1, 2, 1 => [false, true, false, true, false, true, false, true]
  | 1, 2, 2 => [false, true, false, true, false, true, false, true]
  | 2, 0, 0 => [true, false, true, false, true, false, true, false]
  | 2, 0, 1 => [true, true, true, true, true, true, true, true]
  | 2, 0, 2 => [false, true, false, true, false, true, false, true]
  | 2, 1, 0 => [true, true, true, true, true, true, true, true]
  | 2, 1, 1 => [false, true, false, true, false, true, false, true]
  | 2, 1, 2 => [false, true, false, true, false, true, false, true]
  | 2, 2, 0 => [false, false, true, true, false, false, true, true]
  | 2, 2, 1 => [false, false, false, true, false, false, false, true]
  | 2, 2, 2 => [false, false, false, true, false, false, false, true]
  | _, _, _ => [false, false, false, false, false, false, false, false]

private theorem allParkMaskFin3_eq_tableMaskFin3 :
    ∀ α : Fin 3 → Fin 3, allParkMaskFin3 α = tableMaskFin3 (α 0).1 (α 1).1 (α 2).1 := by
  decide

/-- Every entry of `probability_table.tex` equals `oneWayParkProb p α`. -/
theorem oneWayParkProb_fin3_eq_table (p : ℝ) (α : Fin 3 → Fin 3) :
    oneWayParkProb p α = probTableFin3 p α := by
  have hm := allParkMaskFin3_eq_tableMaskFin3 α
  rw [oneWayParkProb_fin3_expand]
  unfold allParkMaskFin3 at hm
  unfold probTableFin3
  generalize α 0 = a₀, α 1 = a₁, α 2 = a₂ at hm ⊢
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    (simp only [tableMaskFin3, List.cons.injEq, and_true] at hm ⊢
     rcases hm with ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩
     simp only [m1, m2, m3, m4, m5, m6, m7, m8, ↓reduceIte, Bool.false_eq_true]
     ring)

/-- On `Fin 3`, the zero-indexed preference vector `![0, 1, 1]` (1-indexed `(1, 2, 2)`) parks all
three cars with probability `p`. -/
theorem oneWayParkProb_fin3_122 (p : ℝ) :
    oneWayParkProb p (![0, 1, 1] : Fin 3 → Fin 3) = p := by
  simp [oneWayParkProb_fin3_eq_table, probTableFin3]

/-- On `Fin 3`, the zero-indexed preference vector `![1, 1, 0]` (1-indexed `(2, 2, 1)`) parks all
three cars with probability `p + (1 - p) * p`. -/
theorem oneWayParkProb_fin3_221 (p : ℝ) :
    oneWayParkProb p (![1, 1, 0] : Fin 3 → Fin 3) = p + (1 - p) * p := by
  simp [oneWayParkProb_fin3_eq_table, probTableFin3]

/-- Lack of permutation symmetry under the probabilistic parking protocol: for `0 < p < 1`, the
rearranged preference vectors `![0, 1, 1]` and `![1, 1, 0]` have strictly different parking
probabilities. -/
theorem oneWayParkProb_fin3_122_ne_221 {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    oneWayParkProb p (![0, 1, 1] : Fin 3 → Fin 3) ≠
      oneWayParkProb p (![1, 1, 0] : Fin 3 → Fin 3) := by
  rw [oneWayParkProb_fin3_122, oneWayParkProb_fin3_221]
  have hpos : 0 < (1 - p) * p := mul_pos (sub_pos.mpr hp₁) hp₀
  linarith

private theorem card_oneWayAllPark_fin3 :
    ∀ ω : Fin 3 → Bool,
      (Finset.univ.filter fun α : Fin 3 → Fin 3 ↦ OneWayAllPark α ω).card = 16 := by
  decide

/-- Summing `oneWayParkProb p α` over all `27` preference vectors `α : Fin 3 → Fin 3` yields `16`
identically for every `p : ℝ`. -/
theorem sum_oneWayParkProb_fin3 (p : ℝ) :
    ∑ α : Fin 3 → Fin 3, oneWayParkProb p α = 16 := by
  simp only [oneWayParkProb_def, Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner : ∀ ω : Fin 3 → Bool,
      (∑ α : Fin 3 → Fin 3, if OneWayAllPark α ω then coinWeight p ω else 0) =
        16 * coinWeight p ω := fun ω ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_oneWayAllPark_fin3 ω, nsmul_eq_mul]; norm_num
  simp_rw [hinner, ← Finset.mul_sum, sum_coinWeight, mul_one]

end Papers.arxiv_2211_00536
