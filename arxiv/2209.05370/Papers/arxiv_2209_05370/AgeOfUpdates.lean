module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Naby Ndiaye, El Houcine Bergou,
   Mounir Ghogho, Hajar El Hammouti, "Age-of-Updates Optimization for UAV-assisted Networks",
   arXiv:2209.05370, https://arxiv.org/abs/2209.05370. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Age-of-Updates Process and Expected Global AoU

This module formalizes the Age-of-Updates (AoU) stochastic process and its expectation
formulae from Section II.C of *Age-of-Updates Optimization for UAV-assisted Networks*
(`arXiv:2209.05370`).

## Main declarations

* `Papers.arxiv_2209_05370.IsBernoulliIndicator`: Bernoulli `{0, 1}` indicator random
  variable predicate with integrability, range bounds, and probability-expectation identity.
* `Papers.arxiv_2209_05370.deviceUavAoU` and `Papers.arxiv_2209_05370.aouFromSeq`:
  device-to-UAV AoU recurrence and its finite-history deterministic representation.
* `Papers.arxiv_2209_05370.uavAoU` and `Papers.arxiv_2209_05370.globalAoU`:
  UAV-level and global AoU at the macro base station.
* `Papers.arxiv_2209_05370.globalAoUWithAge` and
  `Papers.arxiv_2209_05370.expected_globalAoUWithAge_eq`: expected global AoU when the
  previous-slot ages are treated as deterministic values.
* `Papers.arxiv_2209_05370.expected_deviceUavAoU_succ` and
  `Papers.arxiv_2209_05370.expected_globalAoU_eq`: unconditional expectation formulae under
  mutual temporal independence of the Bernoulli association indicators.
* `Papers.arxiv_2209_05370.counterexample_literal_lemma1_ne`: a four-point uniform
  probability space showing that pulling the random variable `deviceUavAoU` outside the
  expectation fails in general.

## Source correspondence

* Bernoulli association variables (`A_{i,u}`, `B_u`): `IsBernoulliIndicator`.
* Device-to-UAV AoU update (`T_{i,u}[k+1] = (T_{i,u}[k]+1)(1 - A_{i,u}[k])`): `deviceUavAoU`.
* UAV-to-BS AoU (`T_u[k+1]`) and global AoU (`AoU[k+1]`): `uavAoU`, `globalAoU`.
* Lemma 1 (expected global AoU): `expected_globalAoUWithAge_eq` (fixed-age formulation) and
  `expected_globalAoU_eq` (unconditional stochastic-age formulation).

## Formalization Notes

In `arXiv:2209.05370` (Section II.C, Lemma 1), the proof and statement treat the random
quantity `T_{i,u}[k-1]` as constant with respect to `E[·]` while taking expectations over
`A_{i,u}[k-1]` and `B_u[k]`, leaving `T_{i,u}[k-1]` outside the expectation on the
right-hand side. When `T_{i,u}[k-1]` is the random process defined by the AoU recurrence, the
literal right-hand side remains `ω`-dependent and disagrees with `E[AoU[k+1]]` (see
`counterexample_literal_lemma1_ne`). Replacing `T_{i,u}[k-1]` by `E[T_{i,u}[k-1]]` under
mutual independence yields the unconditional formula `expected_globalAoU_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05370

open MeasureTheory ProbabilityTheory

section Bernoulli

/-- A real-valued random variable `X` on `(Ω, μ)` is a Bernoulli indicator with parameter `p`
if it is measurable, takes values in `{0, 1}`, and has expectation `p`. -/
def IsBernoulliIndicator {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (p : ℝ) (μ : Measure Ω) : Prop :=
  Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1) ∧ ∫ ω, X ω ∂μ = p

/-- Equivalence unfolding `IsBernoulliIndicator`. -/
lemma isBernoulliIndicator_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (p : ℝ) (μ : Measure Ω) :
    IsBernoulliIndicator X p μ ↔
      Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1) ∧ ∫ ω, X ω ∂μ = p :=
  Iff.rfl

namespace IsBernoulliIndicator

/-- Measurability of a Bernoulli indicator `X`. -/
lemma measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) : Measurable X :=
  hX.1

/-- Pointwise `{0, 1}` value property of a Bernoulli indicator `X`. -/
lemma eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) (ω : Ω) : X ω = 0 ∨ X ω = 1 :=
  hX.2.1 ω

/-- Expectation identity `∫ ω, X ω ∂μ = p` for a Bernoulli indicator `X`. -/
lemma integral_eq {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) : ∫ ω, X ω ∂μ = p :=
  hX.2.2

/-- Nonnegativity of a Bernoulli indicator `X`. -/
lemma nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) (ω : Ω) : 0 ≤ X ω := by
  rcases hX.eq_zero_or_one ω with h | h <;> simp [h]

/-- Upper bound `X ω ≤ 1` for a Bernoulli indicator `X`. -/
lemma le_one {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) (ω : Ω) : X ω ≤ 1 := by
  rcases hX.eq_zero_or_one ω with h | h <;> simp [h]

/-- Integrability of a Bernoulli indicator `X` on any finite measure space. -/
lemma integrable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : IsBernoulliIndicator X p μ) : Integrable X μ := by
  refine (integrable_const (1 : ℝ)).mono' hX.measurable.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hX.nonneg ω)]
  exact hX.le_one ω

/-- The real measure of `{ω | X ω = 1}` equals the expectation parameter `p`. -/
lemma prob_one_eq {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) : μ.real {ω | X ω = 1} = p := by
  have hset : MeasurableSet {ω | X ω = (1 : ℝ)} :=
    hX.measurable (measurableSet_singleton 1)
  have hind : ∀ ω, X ω = {ω | X ω = (1 : ℝ)}.indicator 1 ω := by
    intro ω
    by_cases hω : X ω = 1
    · simp [Set.indicator_of_mem, hω]
    · have h0 : X ω = 0 := (hX.eq_zero_or_one ω).resolve_right hω
      simp [Set.indicator_of_notMem, h0]
  rw [← hX.integral_eq, integral_congr_ae (ae_of_all _ hind)]
  exact (integral_indicator_one hset).symm

/-- Nonnegativity of the Bernoulli parameter `p`. -/
lemma param_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    (hX : IsBernoulliIndicator X p μ) : 0 ≤ p := by
  rw [← hX.integral_eq]
  exact integral_nonneg hX.nonneg

/-- Upper bound `p ≤ 1` for the Bernoulli parameter on a probability space. -/
lemma param_le_one {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {p : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsBernoulliIndicator X p μ) : p ≤ 1 := by
  rw [← hX.integral_eq]
  calc
    ∫ ω, X ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
      integral_mono hX.integrable (integrable_const 1) hX.le_one
    _ = 1 := by simp

end IsBernoulliIndicator

end Bernoulli

section AoUDefinitions

/-- Recursive device-to-UAV Age-of-Updates process `T_{i,u}[k]`, starting at `0` at time `0`
and updating via `(T[k] + 1) * (1 - A[k])`. -/
def deviceUavAoU {Ω : Type*} (A : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => (deviceUavAoU A k ω + 1) * (1 - A k ω)

/-- Base-case evaluation `deviceUavAoU A 0 ω = 0`. -/
@[simp]
lemma deviceUavAoU_zero {Ω : Type*} (A : ℕ → Ω → ℝ) (ω : Ω) :
    deviceUavAoU A 0 ω = 0 := rfl

/-- One-step recurrence evaluation for `deviceUavAoU`. -/
@[simp]
lemma deviceUavAoU_succ {Ω : Type*} (A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    deviceUavAoU A (k + 1) ω = (deviceUavAoU A k ω + 1) * (1 - A k ω) := rfl

/-- Deterministic polynomial function of the first `k` indicator values computing the
device-to-UAV AoU at step `k`. -/
def aouFromSeq : (k : ℕ) → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, s => (aouFromSeq k (fun m : Fin k ↦ s m.castSucc) + 1) * (1 - s (Fin.last k))

/-- Base-case evaluation `aouFromSeq 0 s = 0`. -/
@[simp]
lemma aouFromSeq_zero (s : Fin 0 → ℝ) : aouFromSeq 0 s = 0 := rfl

/-- One-step recurrence evaluation for `aouFromSeq`. -/
@[simp]
lemma aouFromSeq_succ (k : ℕ) (s : Fin (k + 1) → ℝ) :
    aouFromSeq (k + 1) s =
      (aouFromSeq k (fun m : Fin k ↦ s m.castSucc) + 1) * (1 - s (Fin.last k)) := rfl

/-- Representation of `deviceUavAoU A k` as `aouFromSeq k` applied to the prefix `Fin k → ℝ`. -/
lemma deviceUavAoU_eq_aouFromSeq {Ω : Type*} (A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    deviceUavAoU A k ω = aouFromSeq k (fun m : Fin k ↦ A m ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [deviceUavAoU_succ, aouFromSeq_succ, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Measurability of the finite-history AoU polynomial `aouFromSeq k`. -/
lemma aouFromSeq_measurable (k : ℕ) : Measurable (aouFromSeq k) := by
  induction k with
  | zero =>
    simp [aouFromSeq]
  | succ k ih =>
    have hproj : Measurable (fun (s : Fin (k + 1) → ℝ) (m : Fin k) ↦ s m.castSucc) :=
      Measurable.of_eval (fun m ↦ measurable_pi_apply m.castSucc)
    exact ((ih.comp hproj).add measurable_const).mul
      (measurable_const.sub (measurable_pi_apply (Fin.last k)))

/-- Pointwise nonnegativity of `deviceUavAoU` when all indicators satisfy `A m ω ≤ 1`. -/
lemma deviceUavAoU_nonneg {Ω : Type*} {A : ℕ → Ω → ℝ} {ω : Ω}
    (hA : ∀ m, A m ω ≤ 1) : ∀ k, 0 ≤ deviceUavAoU A k ω
  | 0 => le_rfl
  | k + 1 =>
    mul_nonneg (add_nonneg (deviceUavAoU_nonneg hA k) zero_le_one) (sub_nonneg.mpr (hA k))

/-- Linear upper bound `deviceUavAoU A k ω ≤ k` when `0 ≤ A m ω ≤ 1`. -/
lemma deviceUavAoU_le_nat {Ω : Type*} {A : ℕ → Ω → ℝ} {ω : Ω}
    (hA0 : ∀ m, 0 ≤ A m ω) (hA1 : ∀ m, A m ω ≤ 1) : ∀ k, deviceUavAoU A k ω ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [deviceUavAoU_succ, Nat.cast_succ]
    have h1 : 0 ≤ deviceUavAoU A k ω + 1 := add_nonneg (deviceUavAoU_nonneg hA1 k) zero_le_one
    have h2 : 1 - A k ω ≤ 1 := sub_le_self 1 (hA0 k)
    calc
      (deviceUavAoU A k ω + 1) * (1 - A k ω)
          ≤ (deviceUavAoU A k ω + 1) * 1 := mul_le_mul_of_nonneg_left h2 h1
      _ = deviceUavAoU A k ω + 1 := mul_one _
      _ ≤ (k : ℝ) + 1 := add_le_add (deviceUavAoU_le_nat hA0 hA1 k) le_rfl

/-- Measurability of `deviceUavAoU A k` when every `A m` is measurable. -/
lemma deviceUavAoU_measurable {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → ℝ}
    (hA : ∀ m, Measurable (A m)) (k : ℕ) : Measurable (deviceUavAoU A k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact (ih.add measurable_const).mul (measurable_const.sub (hA k))

/-- Integrability of `deviceUavAoU A k` on any finite measure space for `[0, 1]`-valued `A`. -/
lemma deviceUavAoU_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ℕ → Ω → ℝ} (hAm : ∀ m, Measurable (A m))
    (hA0 : ∀ m ω, 0 ≤ A m ω) (hA1 : ∀ m ω, A m ω ≤ 1) (k : ℕ) :
    Integrable (deviceUavAoU A k) μ := by
  refine (integrable_const (k : ℝ)).mono' (deviceUavAoU_measurable hAm k).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (deviceUavAoU_nonneg (fun m ↦ hA1 m ω) k)]
  exact deviceUavAoU_le_nat (fun m ↦ hA0 m ω) (fun m ↦ hA1 m ω) k

/-- Age-of-Updates `T_u[k]` at the macro base station for updates transiting through UAV `u`.
Here slot index `k` uses `T_{i,u}[k - 1]`, `A_{i,u}[k - 1]`, and `B_u[k]`. -/
def uavAoU {Ω I U : Type*} [Fintype I]
    (T : I → U → ℕ → Ω → ℝ) (A : I → U → ℕ → Ω → ℝ) (B : U → ℕ → Ω → ℝ)
    (u : U) (k : ℕ) (ω : Ω) : ℝ :=
  (∑ i : I, T i u (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω)

/-- Unfolding lemma for `uavAoU`. -/
lemma uavAoU_def {Ω I U : Type*} [Fintype I]
    (T : I → U → ℕ → Ω → ℝ) (A : I → U → ℕ → Ω → ℝ) (B : U → ℕ → Ω → ℝ)
    (u : U) (k : ℕ) (ω : Ω) :
    uavAoU T A B u k ω =
      (∑ i : I, T i u (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω) := rfl

/-- Global Age-of-Updates at the macro base station, summed over all UAVs `u` and devices `i`. -/
def globalAoU {Ω I U : Type*} [Fintype I] [Fintype U]
    (T : I → U → ℕ → Ω → ℝ) (A : I → U → ℕ → Ω → ℝ) (B : U → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ u : U, ∑ i : I, (T i u (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω)

/-- Unfolding lemma for `globalAoU`. -/
lemma globalAoU_def {Ω I U : Type*} [Fintype I] [Fintype U]
    (T : I → U → ℕ → Ω → ℝ) (A : I → U → ℕ → Ω → ℝ) (B : U → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    globalAoU T A B k ω =
      ∑ u : U, ∑ i : I, (T i u (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω) := rfl

/-- Global Age-of-Updates with deterministic previous-slot ages `Tval : I → U → ℝ`. -/
def globalAoUWithAge {Ω I U : Type*} [Fintype I] [Fintype U]
    (Tval : I → U → ℝ) (A : I → U → Ω → ℝ) (B : U → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ u : U, ∑ i : I, (Tval i u * A i u ω + 1) * (1 - B u ω)

/-- Unfolding lemma for `globalAoUWithAge`. -/
lemma globalAoUWithAge_def {Ω I U : Type*} [Fintype I] [Fintype U]
    (Tval : I → U → ℝ) (A : I → U → Ω → ℝ) (B : U → Ω → ℝ) (ω : Ω) :
    globalAoUWithAge Tval A B ω =
      ∑ u : U, ∑ i : I, (Tval i u * A i u ω + 1) * (1 - B u ω) := rfl

end AoUDefinitions

section Expectations

private lemma term_integrable_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y Z : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (hXY : IndepFun X Y μ) (hXY_Z : IndepFun (fun ω ↦ X ω * Y ω) Z μ) :
    Integrable (fun ω ↦ (X ω * Y ω + 1) * (1 - Z ω)) μ := by
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ := hXY.integrable_mul hX hY
  have hXYZ_int : Integrable (fun ω ↦ (X ω * Y ω) * Z ω) μ :=
    hXY_Z.integrable_mul hXY_int hZ
  have h1Z_int : Integrable (fun ω ↦ 1 - Z ω) μ := (integrable_const (1 : ℝ)).sub hZ
  have h_eq : (fun ω ↦ (X ω * Y ω + 1) * (1 - Z ω)) =
      fun ω ↦ X ω * Y ω + (1 - Z ω) - (X ω * Y ω) * Z ω := by
    ext ω
    ring
  rw [h_eq]
  exact (hXY_int.add h1Z_int).sub hXYZ_int

private lemma integral_term_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y Z : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (hXY : IndepFun X Y μ) (hXY_Z : IndepFun (fun ω ↦ X ω * Y ω) Z μ) :
    ∫ ω, (X ω * Y ω + 1) * (1 - Z ω) ∂μ =
      (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) + (1 - ∫ ω, Z ω ∂μ) -
        (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) * (∫ ω, Z ω ∂μ) := by
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ := hXY.integrable_mul hX hY
  have hXYZ_int : Integrable (fun ω ↦ (X ω * Y ω) * Z ω) μ :=
    hXY_Z.integrable_mul hXY_int hZ
  have h1Z_int : Integrable (fun ω ↦ 1 - Z ω) μ := (integrable_const (1 : ℝ)).sub hZ
  have h_eq : (fun ω ↦ (X ω * Y ω + 1) * (1 - Z ω)) =
      fun ω ↦ X ω * Y ω + (1 - Z ω) - (X ω * Y ω) * Z ω := by
    ext ω
    ring
  have hsum_int : Integrable (fun ω ↦ X ω * Y ω + (1 - Z ω)) μ := hXY_int.add h1Z_int
  rw [h_eq, integral_sub hsum_int hXYZ_int, integral_add hXY_int h1Z_int,
    integral_sub (integrable_const (1 : ℝ)) hZ, integral_const, probReal_univ, one_smul]
  have hE_XY : ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
    hXY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
  have hE_XYZ : ∫ ω, (X ω * Y ω) * Z ω ∂μ =
      (∫ ω, X ω * Y ω ∂μ) * (∫ ω, Z ω ∂μ) :=
    hXY_Z.integral_fun_mul_eq_mul_integral hXY_int.aestronglyMeasurable hZ.aestronglyMeasurable
  rw [hE_XYZ, hE_XY]

/-- Expected global AoU when the previous-slot ages `Tval : I → U → ℝ` are deterministic and
each pair `(A_{i,u}, B_u)` is independent. -/
theorem expected_globalAoUWithAge_eq {Ω I U : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Tval : I → U → ℝ) (A : I → U → Ω → ℝ) (B : U → Ω → ℝ) (a : I → U → ℝ) (b : U → ℝ)
    (hA_int : ∀ i u, Integrable (A i u) μ) (hA_exp : ∀ i u, ∫ ω, A i u ω ∂μ = a i u)
    (hB_int : ∀ u, Integrable (B u) μ) (hB_exp : ∀ u, ∫ ω, B u ω ∂μ = b u)
    (hAB_indep : ∀ i u, IndepFun (A i u) (B u) μ) :
    ∫ ω, globalAoUWithAge Tval A B ω ∂μ =
      ∑ u : U, ∑ i : I, (Tval i u * a i u + (1 - b u) - Tval i u * a i u * b u) := by
  have hterm_int : ∀ u i,
      Integrable (fun ω ↦ (Tval i u * A i u ω + 1) * (1 - B u ω)) μ := by
    intro u i
    exact term_integrable_of_indepFun (integrable_const (Tval i u)) (hA_int i u) (hB_int u)
      (indepFun_const_left (Tval i u) (A i u))
      ((hAB_indep i u).comp (measurable_const.mul measurable_id) measurable_id)
  have hinner_int : ∀ u,
      Integrable (fun ω ↦ ∑ i : I, (Tval i u * A i u ω + 1) * (1 - B u ω)) μ := fun u ↦
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int u i
  simp only [globalAoUWithAge]
  rw [integral_finsetSum Finset.univ fun u _ ↦ hinner_int u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int u i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_eval := integral_term_of_indepFun (integrable_const (Tval i u)) (hA_int i u) (hB_int u)
    (indepFun_const_left (Tval i u) (A i u))
    ((hAB_indep i u).comp (measurable_const.mul measurable_id) measurable_id)
  simp only [integral_const, probReal_univ, one_smul, hA_exp i u, hB_exp u] at h_eval
  exact h_eval

/-- Independence of `deviceUavAoU A m` from `A m` derived from mutual temporal independence of
the sequence `A`. -/
lemma indepFun_deviceUavAoU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ → Ω → ℝ} (hAm : ∀ n, Measurable (A n)) (hA_indep : iIndepFun A μ) (m : ℕ) :
    IndepFun (deviceUavAoU A m) (A m) μ := by
  classical
  let S : Finset ℕ := Finset.range m
  let T : Finset ℕ := {m}
  have hST : Disjoint S T := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have h_fin : IndepFun (fun ω (x : S) ↦ A x.1 ω) (fun ω (y : T) ↦ A y.1 ω) μ :=
    hA_indep.indepFun_finset S T hST hAm
  let φ : (S → ℝ) → ℝ := fun f ↦
    aouFromSeq m (fun j : Fin m ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩)
  let ψ : (T → ℝ) → ℝ := fun g ↦ g ⟨m, Finset.mem_singleton_self m⟩
  have hφ : Measurable φ :=
    (aouFromSeq_measurable m).comp (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := measurable_pi_apply _
  have h_comp := h_fin.comp hφ hψ
  have h_left : φ ∘ (fun ω (x : S) ↦ A x.1 ω) = deviceUavAoU A m := by
    ext ω
    exact (deviceUavAoU_eq_aouFromSeq A m ω).symm
  have h_right : ψ ∘ (fun ω (y : T) ↦ A y.1 ω) = A m := rfl
  rwa [h_left, h_right] at h_comp

/-- One-step expectation recurrence for `deviceUavAoU` from pairwise independence between
`deviceUavAoU A m` and `A m`. -/
theorem expected_deviceUavAoU_succ_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ} {m : ℕ} {a : ℝ}
    (hT_int : Integrable (deviceUavAoU A m) μ) (hA_int : Integrable (A m) μ)
    (hA_exp : ∫ ω, A m ω ∂μ = a) (hIndep : IndepFun (deviceUavAoU A m) (A m) μ) :
    ∫ ω, deviceUavAoU A (m + 1) ω ∂μ = (∫ ω, deviceUavAoU A m ω ∂μ + 1) * (1 - a) := by
  have h1A_int : Integrable (fun ω ↦ 1 - A m ω) μ := (integrable_const (1 : ℝ)).sub hA_int
  have hIndep' : IndepFun (deviceUavAoU A m) (fun ω ↦ 1 - A m ω) μ :=
    hIndep.comp measurable_id (measurable_const.sub measurable_id)
  have hmul_int : Integrable (fun ω ↦ deviceUavAoU A m ω * (1 - A m ω)) μ :=
    hIndep'.integrable_mul hT_int h1A_int
  have h_eq : deviceUavAoU A (m + 1) =
      fun ω ↦ deviceUavAoU A m ω * (1 - A m ω) + (1 - A m ω) := by
    ext ω
    rw [deviceUavAoU_succ]
    ring
  rw [h_eq, integral_add hmul_int h1A_int,
    hIndep'.integral_fun_mul_eq_mul_integral hT_int.aestronglyMeasurable
      h1A_int.aestronglyMeasurable,
    integral_sub (integrable_const (1 : ℝ)) hA_int, integral_const, probReal_univ, one_smul,
    hA_exp]
  ring

/-- One-step expectation recurrence for `deviceUavAoU` under mutual temporal independence of the
Bernoulli indicator sequence `A i u`. -/
theorem expected_deviceUavAoU_succ {Ω I U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : I → U → ℕ → Ω → ℝ) (a : I → U → ℕ → ℝ) (i : I) (u : U)
    (m : ℕ) (hA : ∀ n, IsBernoulliIndicator (A i u n) (a i u n) μ)
    (hIndep : iIndepFun (A i u) μ) :
    ∫ ω, deviceUavAoU (A i u) (m + 1) ω ∂μ =
      (∫ ω, deviceUavAoU (A i u) m ω ∂μ + 1) * (1 - a i u m) :=
  expected_deviceUavAoU_succ_of_indepFun
    (deviceUavAoU_integrable (fun n ↦ (hA n).measurable) (fun n ω ↦ (hA n).nonneg ω)
      (fun n ω ↦ (hA n).le_one ω) m)
    (hA m).integrable (hA m).integral_eq
    (indepFun_deviceUavAoU (fun n ↦ (hA n).measurable) hIndep m)

private lemma indepFun_deviceUavAoU_mul_last {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ → Ω → ℝ} {B : Ω → ℝ}
    (hAm : ∀ n, Measurable (A n)) (hBm : Measurable B)
    (hIndep : iIndepFun (fun x : Option ℕ ↦ Option.elim x B A) μ) (m : ℕ) :
    IndepFun (fun ω ↦ deviceUavAoU A m ω * A m ω) B μ := by
  classical
  let S : Finset (Option ℕ) := insert (some m) ((Finset.range m).image some)
  let T : Finset (Option ℕ) := {none}
  have hST : Disjoint S T := by simp [S, T]
  have hOpt_meas : ∀ x : Option ℕ, Measurable (Option.elim x B A) := by
    rintro (_ | n)
    · exact hBm
    · exact hAm n
  have h_fin : IndepFun
      (fun ω (x : S) ↦ Option.elim x.1 B A ω)
      (fun ω (y : T) ↦ Option.elim y.1 B A ω) μ :=
    hIndep.indepFun_finset S T hST hOpt_meas
  let φ : (S → ℝ) → ℝ := fun f ↦
    aouFromSeq m (fun j : Fin m ↦
      f ⟨some j.1, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem some (Finset.mem_range.mpr j.2))⟩) *
      f ⟨some m, Finset.mem_insert_self (some m) _⟩
  let ψ : (T → ℝ) → ℝ := fun g ↦ g ⟨none, Finset.mem_singleton_self none⟩
  have hφ : Measurable φ :=
    ((aouFromSeq_measurable m).comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)).mul
      (measurable_pi_apply _)
  have hψ : Measurable ψ := measurable_pi_apply _
  have h_comp := h_fin.comp hφ hψ
  have h_left : φ ∘ (fun ω (x : S) ↦ Option.elim x.1 B A ω) =
      fun ω ↦ deviceUavAoU A m ω * A m ω := by
    ext ω
    simp only [Function.comp_apply, φ, Option.elim_some]
    rw [deviceUavAoU_eq_aouFromSeq A m ω]
  have h_right : ψ ∘ (fun ω (y : T) ↦ Option.elim y.1 B A ω) = B := rfl
  rwa [h_left, h_right] at h_comp

/-- Exact unconditional expectation formula for `globalAoU` when `T` is given by `deviceUavAoU`
and for each `(i, u)` the temporal indicator family `A i u` together with `B u k` is mutually
independent. -/
theorem expected_globalAoU_eq {Ω I U : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : I → U → ℕ → Ω → ℝ) (B : U → ℕ → Ω → ℝ) (a : I → U → ℕ → ℝ) (b : U → ℕ → ℝ)
    (k : ℕ)
    (hA : ∀ i u m, IsBernoulliIndicator (A i u m) (a i u m) μ)
    (hB : ∀ u, IsBernoulliIndicator (B u k) (b u k) μ)
    (hIndep : ∀ i u, iIndepFun (fun x : Option ℕ ↦ Option.elim x (B u k) (A i u)) μ) :
    ∫ ω, globalAoU (fun i u ↦ deviceUavAoU (A i u)) A B k ω ∂μ =
      ∑ u : U, ∑ i : I,
        ((∫ ω, deviceUavAoU (A i u) (k - 1) ω ∂μ) * a i u (k - 1) + (1 - b u k) -
          (∫ ω, deviceUavAoU (A i u) (k - 1) ω ∂μ) * a i u (k - 1) * b u k) := by
  have hT_int : ∀ i u, Integrable (deviceUavAoU (A i u) (k - 1)) μ := fun i u ↦
    deviceUavAoU_integrable (fun m ↦ (hA i u m).measurable) (fun m ω ↦ (hA i u m).nonneg ω)
      (fun m ω ↦ (hA i u m).le_one ω) (k - 1)
  have hTA_indep : ∀ i u, IndepFun (deviceUavAoU (A i u) (k - 1)) (A i u (k - 1)) μ :=
    fun i u ↦ indepFun_deviceUavAoU (fun m ↦ (hA i u m).measurable)
      ((hIndep i u).precomp (g := some) (Option.some_injective ℕ)) (k - 1)
  have hTAB_indep : ∀ i u,
      IndepFun (fun ω ↦ deviceUavAoU (A i u) (k - 1) ω * A i u (k - 1) ω) (B u k) μ :=
    fun i u ↦ indepFun_deviceUavAoU_mul_last (fun m ↦ (hA i u m).measurable)
      (hB u).measurable (hIndep i u) (k - 1)
  have hterm_int : ∀ u i,
      Integrable (fun ω ↦
        (deviceUavAoU (A i u) (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω)) μ :=
    fun u i ↦ term_integrable_of_indepFun (hT_int i u) (hA i u (k - 1)).integrable
      (hB u).integrable (hTA_indep i u) (hTAB_indep i u)
  have hinner_int : ∀ u,
      Integrable (fun ω ↦
        ∑ i : I, (deviceUavAoU (A i u) (k - 1) ω * A i u (k - 1) ω + 1) * (1 - B u k ω)) μ :=
    fun u ↦ integrable_finsetSum Finset.univ fun i _ ↦ hterm_int u i
  simp only [globalAoU]
  rw [integral_finsetSum Finset.univ fun u _ ↦ hinner_int u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int u i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_eval := integral_term_of_indepFun (hT_int i u) (hA i u (k - 1)).integrable
    (hB u).integrable (hTA_indep i u) (hTAB_indep i u)
  rw [(hA i u (k - 1)).integral_eq, (hB u).integral_eq] at h_eval
  exact h_eval

end Expectations

section Counterexample

/-- Literal right-hand side of the expectation formula in Section II.C when the random age
`T_{i,u}[k - 1]` is left outside the expectation. -/
def literalLemma1Rhs {Ω I U : Type*} [Fintype I] [Fintype U]
    (T : I → U → ℕ → Ω → ℝ) (a : I → U → ℕ → ℝ) (b : U → ℕ → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ u : U, ∑ i : I,
    (T i u (k - 1) ω * a i u (k - 1) + (1 - b u k) -
      T i u (k - 1) ω * a i u (k - 1) * b u k)

/-- Uniform probability mass function on the four-point space `Bool × Bool`. -/
noncomputable def fourPointPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Uniform probability measure on `Bool × Bool`. -/
noncomputable def fourPointMeasure : Measure (Bool × Bool) :=
  fourPointPMF.toMeasure

/-- Probability-measure instance proof for `fourPointMeasure`. -/
lemma fourPointMeasure_isProbability : IsProbabilityMeasure fourPointMeasure :=
  PMF.toMeasure.isProbabilityMeasure fourPointPMF

/-- Counterexample device-to-UAV Bernoulli process on `Bool × Bool`: at slot `0` it returns
the first coordinate indicator; at slot `1` it returns the second coordinate indicator; at
slots `≥ 2` it is identically `0`. -/
def ceA (_ : Fin 1) (_ : Fin 1) : ℕ → Bool × Bool → ℝ
  | 0, (x, _) => if x then 1 else 0
  | 1, (_, y) => if y then 1 else 0
  | _ + 2, _ => 0

/-- Counterexample UAV-to-BS Bernoulli process on `Bool × Bool`, identically `0`. -/
def ceB (_ : Fin 1) (_ : ℕ) (_ : Bool × Bool) : ℝ := 0

/-- Counterexample marginal activation probabilities for `ceA`. -/
noncomputable def ceAProb (_ : Fin 1) (_ : Fin 1) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | _ + 2 => 0

/-- Counterexample marginal activation probabilities for `ceB`. -/
def ceBProb (_ : Fin 1) (_ : ℕ) : ℝ := 0

private lemma fourPointMeasure_integral_eq (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂fourPointMeasure =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hsum : ∫ ω, f ω ∂fourPointMeasure =
      ∑ ω : Bool × Bool, (fourPointPMF ω).toReal • f ω :=
    PMF.integral_eq_sum fourPointPMF f
  rw [hsum]
  simp only [fourPointPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma ceA_measurable (i u : Fin 1) (m : ℕ) : Measurable (ceA i u m) :=
  Measurable.of_discrete

private lemma ceB_measurable (u : Fin 1) (m : ℕ) : Measurable (ceB u m) :=
  measurable_const

/-- Verification that `ceA i u m` is a Bernoulli indicator with parameter `ceAProb i u m`. -/
lemma ceA_isBernoulli (i u : Fin 1) (m : ℕ) :
    IsBernoulliIndicator (ceA i u m) (ceAProb i u m) fourPointMeasure := by
  refine ⟨ceA_measurable i u m, ?_, ?_⟩
  · intro ⟨x, y⟩
    match m with
    | 0 => cases x <;> simp [ceA]
    | 1 => cases y <;> simp [ceA]
    | n + 2 => simp [ceA]
  · rw [fourPointMeasure_integral_eq]
    match m with
    | 0 => simp [ceA, ceAProb]; norm_num
    | 1 => simp [ceA, ceAProb]; norm_num
    | n + 2 => simp [ceA, ceAProb]

/-- Verification that `ceB u m` is a Bernoulli indicator with parameter `ceBProb u m`. -/
lemma ceB_isBernoulli (u : Fin 1) (m : ℕ) :
    IsBernoulliIndicator (ceB u m) (ceBProb u m) fourPointMeasure := by
  refine ⟨ceB_measurable u m, fun _ ↦ Or.inl rfl, ?_⟩
  simp [ceB, ceBProb]

private lemma fourPointMeasure_real_apply (s : Set (Bool × Bool)) :
    fourPointMeasure.real s =
      (s.indicator (1 : Bool × Bool → ℝ) (false, false) +
       s.indicator (1 : Bool × Bool → ℝ) (false, true) +
       s.indicator (1 : Bool × Bool → ℝ) (true, false) +
       s.indicator (1 : Bool × Bool → ℝ) (true, true)) / 4 := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete), fourPointMeasure_integral_eq]

private lemma ce_pair_indep (s0 s1 : Set ℝ) :
    fourPointMeasure (ceA 0 0 0 ⁻¹' s0 ∩ ceA 0 0 1 ⁻¹' s1) =
      fourPointMeasure (ceA 0 0 0 ⁻¹' s0) * fourPointMeasure (ceA 0 0 1 ⁻¹' s1) := by
  classical
  have : IsProbabilityMeasure fourPointMeasure := fourPointMeasure_isProbability
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  change fourPointMeasure.real (ceA 0 0 0 ⁻¹' s0 ∩ ceA 0 0 1 ⁻¹' s1) =
    fourPointMeasure.real (ceA 0 0 0 ⁻¹' s0) * fourPointMeasure.real (ceA 0 0 1 ⁻¹' s1)
  rw [fourPointMeasure_real_apply, fourPointMeasure_real_apply, fourPointMeasure_real_apply]
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_inter_iff, Set.mem_preimage, ceA]
  by_cases h0f : (0 : ℝ) ∈ s0 <;> by_cases h0t : (1 : ℝ) ∈ s0 <;>
    by_cases h1f : (0 : ℝ) ∈ s1 <;> by_cases h1t : (1 : ℝ) ∈ s1 <;>
    norm_num [h0f, h0t, h1f, h1t]

/-- Mutual independence of the counterexample family `(ceA i u, ceB u k)` under
`fourPointMeasure`. -/
lemma ce_iIndepFun (i u : Fin 1) (k : ℕ) :
    iIndepFun (fun x : Option ℕ ↦ Option.elim x (ceB u k) (ceA i u)) fourPointMeasure := by
  classical
  have hi0 : i = 0 := Subsingleton.elim i 0
  have hu0 : u = 0 := Subsingleton.elim u 0
  subst hi0 hu0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let f : Option ℕ → Bool × Bool → ℝ := fun x ↦ Option.elim x (ceB 0 k) (ceA 0 0)
  by_cases h_empty : ∃ x ∈ S, f x ⁻¹' sets x = ∅
  · rcases h_empty with ⟨x, hxS, hx_emp⟩
    have h_inter_emp : (⋂ y ∈ S, f y ⁻¹' sets y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω x hxS
        rw [hx_emp] at this
        exact this
    rw [h_inter_emp, measure_empty, Finset.prod_eq_zero hxS (by rw [hx_emp, measure_empty])]
  · push Not at h_empty
    have h_univ : ∀ x ∈ S, x ≠ some 0 → x ≠ some 1 → f x ⁻¹' sets x = Set.univ := by
      intro x hxS hx0 hx1
      obtain ⟨ω, hω⟩ := h_empty x hxS
      have hfx0 : f x ω = 0 := by
        cases x with
        | none => rfl
        | some n =>
          rcases n with _ | _ | n
          · exact False.elim (hx0 rfl)
          · exact False.elim (hx1 rfl)
          · rfl
      have h0mem : (0 : ℝ) ∈ sets x := by simpa [hfx0] using hω
      ext ω'
      have hfx0' : f x ω' = 0 := by
        cases x with
        | none => rfl
        | some n =>
          rcases n with _ | _ | n
          · exact False.elim (hx0 rfl)
          · exact False.elim (hx1 rfl)
          · rfl
      simp [f, hfx0', h0mem]
    let K : Finset (Option ℕ) := S ∩ {some 0, some 1}
    have h_lhs : (⋂ x ∈ S, f x ⁻¹' sets x) = ⋂ x ∈ K, f x ⁻¹' sets x := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, K]
      constructor
      · intro h x hx
        exact h x hx.1
      · intro h x hxS
        by_cases hx : x = some 0 ∨ x = some 1
        · exact h x ⟨hxS, hx⟩
        · push Not at hx
          rw [h_univ x hxS hx.1 hx.2]
          exact Set.mem_univ ω
    have h_rhs : ∏ x ∈ S, fourPointMeasure (f x ⁻¹' sets x) =
        ∏ x ∈ K, fourPointMeasure (f x ⁻¹' sets x) := by
      rw [← Finset.prod_sdiff (s₁ := K) (s₂ := S) Finset.inter_subset_left]
      have h_sdiff_one : ∏ x ∈ S \ K, fourPointMeasure (f x ⁻¹' sets x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
        have hx0 : x ≠ some 0 := fun h ↦ hxK (Finset.mem_inter.mpr ⟨hxS, by simp [h]⟩)
        have hx1 : x ≠ some 1 := fun h ↦ hxK (Finset.mem_inter.mpr ⟨hxS, by simp [h]⟩)
        rw [h_univ x hxS hx0 hx1]
        exact fourPointMeasure_isProbability.measure_univ
      rw [h_sdiff_one, one_mul]
    rw [h_lhs, h_rhs]
    by_cases h0 : some 0 ∈ S <;> by_cases h1 : some 1 ∈ S
    · have hK : K = {some 0, some 1} := by
        ext x
        simp [K, h0, h1]
      rw [hK]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
        Set.iInter_iInter_eq_left, Finset.prod_pair (by decide : (some 0 : Option ℕ) ≠ some 1)]
      exact ce_pair_indep (sets (some 0)) (sets (some 1))
    · have hK : K = {some 0} := by
        ext x
        simp only [K, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, rfl | rfl⟩
          · rfl
          · exact False.elim (h1 hxS)
        · rintro rfl
          exact ⟨h0, Or.inl rfl⟩
      rw [hK]
      simp
    · have hK : K = {some 1} := by
        ext x
        simp only [K, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, rfl | rfl⟩
          · exact False.elim (h0 hxS)
          · rfl
        · rintro rfl
          exact ⟨h1, Or.inr rfl⟩
      rw [hK]
      simp
    · have hK : K = ∅ := by
        ext x
        simp only [K, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro hxS (rfl | rfl)
        · exact h0 hxS
        · exact h1 hxS
      rw [hK]
      simpa using fourPointMeasure_isProbability.measure_univ

/-- Exact expected global AoU at slot `k = 2` on the four-point counterexample space:
`E[AoU[3]] = 5 / 4`. -/
theorem counterexample_expected_globalAoU_eq :
    ∫ ω, globalAoU (fun i u ↦ deviceUavAoU (ceA i u)) ceA ceB 2 ω ∂fourPointMeasure = 5 / 4 := by
  have : IsProbabilityMeasure fourPointMeasure := fourPointMeasure_isProbability
  have h_eq := expected_globalAoU_eq ceA ceB ceAProb ceBProb 2
    ceA_isBernoulli (fun u ↦ ceB_isBernoulli u 2) (fun i u ↦ ce_iIndepFun i u 2)
  have hT1 : ∫ ω, deviceUavAoU (ceA 0 0) 1 ω ∂fourPointMeasure = 1 / 2 := by
    rw [fourPointMeasure_integral_eq]
    simp [deviceUavAoU, ceA]
    norm_num
  rw [h_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Nat.add_one_sub_one, hT1, ceAProb, ceBProb]
  norm_num

/-- Evaluation of `literalLemma1Rhs` at sample `(true, false)` yields `1`. -/
theorem counterexample_literal_rhs_true_false :
    literalLemma1Rhs (fun i u ↦ deviceUavAoU (ceA i u)) ceAProb ceBProb 2 (true, false) = 1 := by
  simp [literalLemma1Rhs, deviceUavAoU, ceA, ceAProb, ceBProb]

/-- Evaluation of `literalLemma1Rhs` at sample `(false, false)` yields `3 / 2`. -/
theorem counterexample_literal_rhs_false_false :
    literalLemma1Rhs (fun i u ↦ deviceUavAoU (ceA i u)) ceAProb ceBProb 2 (false, false) =
      3 / 2 := by
  simp [literalLemma1Rhs, deviceUavAoU, ceA, ceAProb, ceBProb]
  norm_num

/-- Refutation of the literal random-age expectation formula: `literalLemma1Rhs` varies with `ω`
(`1 ≠ 3 / 2`) and differs from `E[AoU[3]] = 5 / 4`. -/
theorem counterexample_literal_lemma1_ne :
    (∃ ω, literalLemma1Rhs (fun i u ↦ deviceUavAoU (ceA i u)) ceAProb ceBProb 2 ω ≠
      ∫ ω', globalAoU (fun i u ↦ deviceUavAoU (ceA i u)) ceA ceB 2 ω' ∂fourPointMeasure) ∧
    (literalLemma1Rhs (fun i u ↦ deviceUavAoU (ceA i u)) ceAProb ceBProb 2 (true, false) ≠
      literalLemma1Rhs (fun i u ↦ deviceUavAoU (ceA i u)) ceAProb ceBProb 2 (false, false)) := by
  refine ⟨⟨(true, false), ?_⟩, ?_⟩
  · rw [counterexample_literal_rhs_true_false, counterexample_expected_globalAoU_eq]
    norm_num
  · rw [counterexample_literal_rhs_true_false, counterexample_literal_rhs_false_false]
    norm_num

end Counterexample

end Papers.arxiv_2209_05370
