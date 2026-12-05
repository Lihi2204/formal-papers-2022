module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "Analyzing XOR-Forrelation Through
   Stochastic Calculus", lipics-stacs-2022-60, DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.60.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2022_60.Forrelation

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-XOR Forrelation: Proposition 7 and End-to-End Distinguishability Bound

This module completes Section 4 of `lipics-stacs-2022-60`:

1. Defines the partial Forrelation decision problem `forrelationPartial H ε` (`F`) and its `k`-XOR
   composition `kXorForrelation H ε` (`F^(k)`).
2. Defines the rounded distributions `D̃_S`, `D̃_{even, k}`, and `D̃_{odd, k}` via
   `roundedBlockExpect`, `roundedEvenExpect`, and `roundedOddExpect`.
3. Proves **Proposition 7**: `F^(k)` outputs `1` on `D̃_{even, k}` and `-1` on `D̃_{odd, k}` with
   probability at least
   `1 - k * (4 n exp(-1 / (8 ε)) + exp(-n / 64) + 4 exp(-2 n ε^2 / 256) + exp(-2 n ε^2 / 64))`.
4. Connects **Theorem 4** to the rounded distributions via randomized rounding expectation
   invariance (`theorem4_rounded_forrelation_distinguishability` and
   `theorem4_rounded_sylvesterHadamard`), bounding the distinguishing advantage
   `|E_{D̃_{even,k}}[f] - E_{D̃_{odd,k}}[f]|` by `2 * (2 ε / √n)^k * L`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Cslib.BitString
open scoped NNReal ENNReal BigOperators Matrix

namespace Papers.lipics_stacs_2022_60

/-! ### Partial Forrelation problem `F` and `k`-XOR Forrelation `F^(k)` -/

/-- The partial Forrelation decision problem `F` from Section 4 of `lipics-stacs-2022-60`:
`F(x, y) = -1` if `φ(x, y) ≥ ε / 2`, `F(x, y) = 1` if `φ(x, y) ≤ ε / 4`, and undefined (`none`)
in the gap `(ε / 4, ε / 2)`. -/
def forrelationPartial {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (ε : ℝ)
    (b : ι ⊕ ι → Bool) : Option ℝ :=
  if ε / 2 ≤ forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) then
    some (-1)
  else if forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) ≤ ε / 4 then
    some 1
  else
    none

theorem forrelationPartial_of_ge {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {ε : ℝ}
    {b : ι ⊕ ι → Bool}
    (h : ε / 2 ≤ forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr))) :
    forrelationPartial H ε b = some (-1) := by
  simp [forrelationPartial, h]

theorem forrelationPartial_of_le {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {ε : ℝ}
    (hε : 0 < ε) {b : ι ⊕ ι → Bool}
    (h : forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) ≤ ε / 4) :
    forrelationPartial H ε b = some 1 := by
  have hnot : ¬ (ε / 2 ≤ forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr))) := by
    linarith
  simp [forrelationPartial, hnot, h]

/-- The `k`-XOR Forrelation partial function `F^(k)(z_1, ..., z_k) = ∏_{m=1}^k F(z_m)`. -/
def kXorForrelation {k : ℕ} {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (ε : ℝ)
    (b : Fin k → ι ⊕ ι → Bool) : Option ℝ :=
  if h : ∀ m : Fin k, (forrelationPartial H ε (b m)).isSome then
    some (∏ m : Fin k, (forrelationPartial H ε (b m)).get (h m))
  else
    none

theorem kXorForrelation_eq_some_of_blocks {k : ℕ} {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} {ε : ℝ} {S : Finset (Fin k)} {b : Fin k → ι ⊕ ι → Bool}
    (hS : ∀ m : Fin k,
      if m ∈ S then forrelationPartial H ε (b m) = some (-1)
      else forrelationPartial H ε (b m) = some 1) :
    kXorForrelation H ε b = some ((-1 : ℝ) ^ #S) := by
  have hsome : ∀ m : Fin k, (forrelationPartial H ε (b m)).isSome := fun m ↦ by
    have hm := hS m
    by_cases h : m ∈ S <;> simp [h] at hm <;> simp [hm]
  rw [kXorForrelation, dite_eq_left hsome]
  congr 1
  have hprod : ∏ m : Fin k, (forrelationPartial H ε (b m)).get (hsome m) =
      ∏ m : Fin k, if m ∈ S then (-1 : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hm := hS m
    by_cases h : m ∈ S
    · simp only [h, ↓reduceIte] at hm ⊢
      simp [hm]
    · simp only [h, ↓reduceIte] at hm ⊢
      simp [hm]
  rw [hprod, ← Finset.prod_filter]
  have hfilt : (Finset.univ.filter fun m : Fin k ↦ m ∈ S) = S := by
    ext m; simp
  rw [hfilt, Finset.prod_const]

/-! ### Rounded distributions `D̃_S`, `D̃_{even, k}`, and `D̃_{odd, k}` -/

/-- The `m`-th continuous block of `D_S` under stopped standard Brownian motions `X_m`:
`(X_m(τ_m), H X_m(τ_m))` if `m ∈ S`, and `0` if `m ∉ S`. -/
def stoppedForrelationBlock {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Fin k → Type*}
    (H : Matrix ι ι ℝ)
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (S : Finset (Fin k)) (ω : ∀ m : Fin k, Ω m) (m : Fin k) : ι ⊕ ι → ℝ :=
  if m ∈ S then (forrelationPair H (X m ((τ m (ω m)).untopA) (ω m))).ofLp else 0

/-- Expectation of a discrete function `g : (Fin k → ι ⊕ ι → Bool) → ℝ` under the rounded
distribution `D̃_S`. -/
def roundedBlockExpect {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    (H : Matrix ι ι ℝ) (P : ∀ m, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (S : Finset (Fin k)) (g : (Fin k → ι ⊕ ι → Bool) → ℝ) : ℝ :=
  ∫ ω, (∑ b : Fin k → ι ⊕ ι → Bool,
    (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) * g b)
    ∂(Measure.pi P)

/-- Expectation under `D̃_{even, k}` (uniform mixture of `D̃_S` over even `|S|`). -/
def roundedEvenExpect {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    (H : Matrix ι ι ℝ) (P : ∀ m, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (g : (Fin k → ι ⊕ ι → Bool) → ℝ) : ℝ :=
  (#(evenSubsets k) : ℝ)⁻¹ * ∑ S ∈ evenSubsets k, roundedBlockExpect H P X τ S g

/-- Expectation under `D̃_{odd, k}` (uniform mixture of `D̃_S` over odd `|S|`). -/
def roundedOddExpect {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    (H : Matrix ι ι ℝ) (P : ∀ m, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (g : (Fin k → ι ⊕ ι → Bool) → ℝ) : ℝ :=
  (#(oddSubsets k) : ℝ)⁻¹ * ∑ S ∈ oddSubsets k, roundedBlockExpect H P X τ S g

/-! ### Proposition 7: High-Probability Correctness of `k`-XOR Forrelation -/

/-- Single-block error probability on `D̃_1`: combining Lemma 6 and Proposition 5,
`E[Pr_{b ~ (X_τ, H X_τ)}[F(b) ≠ -1]]` is bounded by
`4 n exp(-1 / (8 ε)) + exp(-n / 64) + 4 exp(-2 n ε^2 / 256)`. -/
theorem single_block_forrelation_error_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    let τ := forrelationExitTime H X ε
    ∫ ω, (∑ b : ι ⊕ ι → Bool with forrelationPartial H (ε : ℝ) b ≠ some (-1),
        roundingWeight (forrelationPair H (X ((τ ω).untopA) ω)).ofLp b) ∂P ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) +
        4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256) := by
  intro τ
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E_bad : Set Ω :=
    {ω | forrelation H (X ((τ ω).untopA) ω).ofLp (H *ᵥ (X ((τ ω).untopA) ω).ofLp) <
      (3 / 4 : ℝ) * (ε : ℝ)}
  let f_err : Ω → ℝ := fun ω ↦
    ∑ b : ι ⊕ ι → Bool with forrelationPartial H (ε : ℝ) b ≠ some (-1),
      roundingWeight (forrelationPair H (X ((τ ω).untopA) ω)).ofLp b
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_forrelationExitTime hX H ε
  have hτ_le : ∀ ω, τ ω ≤ ε := forrelationExitTime_le H X ε
  have hτ_coe : ∀ ω, ((τ ω).untopA : WithTop ℝ≥0) = τ ω := fun ω ↦ by
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω)
    cases h : τ ω with
    | top => exact absurd h hne
    | coe q => rfl
  have hcoord_bound : ∀ ω p, |(forrelationPair H (X ((τ ω).untopA) ω)).ofLp p| ≤ 1 := fun ω p ↦ by
    have h1 := abs_forrelationPair_le_half_of_le_exitTime hX H ε ω ((τ ω).untopA)
      (hτ_coe ω).le p
    linarith
  have hXτ_meas : Measurable (fun ω ↦ X ((τ ω).untopA) ω) :=
    (measurable_stoppedValue hX.isStronglyProgressive hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hpair_meas : ∀ p : ι ⊕ ι,
      Measurable (fun ω ↦ (forrelationPair H (X ((τ ω).untopA) ω)).ofLp p) := fun p ↦ by
    cases p with
    | inl i =>
      have hinl : (fun ω ↦ (forrelationPair H (X ((τ ω).untopA) ω)).ofLp (Sum.inl i)) =
          fun ω ↦ X ((τ ω).untopA) ω i := funext fun ω ↦ forrelationPair_inl H _ i
      rw [hinl]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hXτ_meas
    | inr i =>
      have hsum : (fun ω ↦ (forrelationPair H (X ((τ ω).untopA) ω)).ofLp (Sum.inr i)) =
          fun ω ↦ ∑ j : ι, H i j * X ((τ ω).untopA) ω j := by
        ext ω; simp [forrelationPair_inr, Matrix.mulVec, dotProduct]
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hXτ_meas)
  have hf_meas : Measurable f_err := by
    refine Finset.measurable_sum _ fun b _ ↦ ?_
    simp_rw [roundingWeight_def]
    refine Finset.measurable_prod Finset.univ fun p _ ↦ ?_
    cases hb : b p
    · simp only [coordRoundingWeight_false]
      exact (measurable_const.add (hpair_meas p)).div_const 2
    · simp only [coordRoundingWeight_true]
      exact (measurable_const.sub (hpair_meas p)).div_const 2
  have hf_le_one : ∀ ω, f_err ω ≤ 1 := fun ω ↦ by
    calc f_err ω
        ≤ ∑ b : ι ⊕ ι → Bool, roundingWeight (forrelationPair H (X ((τ ω).untopA) ω)).ofLp b :=
          Finset.sum_le_univ_sum_of_nonneg fun b ↦ roundingWeight_nonneg (hcoord_bound ω) b
      _ = 1 := sum_roundingWeight _
  have hf_nonneg : ∀ ω, 0 ≤ f_err ω := fun ω ↦
    Finset.sum_nonneg fun b _ ↦ roundingWeight_nonneg (hcoord_bound ω) b
  have hf_int : Integrable f_err P :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg ω)]; exact hf_le_one ω)
  have hE_meas : MeasurableSet E_bad := by
    have hphi_meas : Measurable (fun ω ↦ forrelation H (X ((τ ω).untopA) ω).ofLp
        (H *ᵥ (X ((τ ω).untopA) ω).ofLp)) := by
      have heq : (fun ω ↦ forrelation H (X ((τ ω).untopA) ω).ofLp
            (H *ᵥ (X ((τ ω).untopA) ω).ofLp)) =
          fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ((τ ω).untopA) ω i) ^ 2 :=
        funext fun ω ↦ forrelation_mulVec_self_of_symm hH_mul _
      rw [heq]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hXτ_meas).pow_const 2)
    exact hphi_meas measurableSet_Iio
  -- Pointwise bound: `f_err ω ≤ E_bad.indicator 1 ω + 4 exp(-2 n ε^2 / 256)`.
  let c5 : ℝ := 4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256)
  have hpt : ∀ ω, f_err ω ≤ E_bad.indicator (fun _ ↦ (1 : ℝ)) ω + c5 := fun ω ↦ by
    by_cases hω : ω ∈ E_bad
    · rw [Set.indicator_of_mem hω]
      have hc5 : 0 ≤ c5 := by positivity
      linarith [hf_le_one ω]
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hge : (3 / 4 : ℝ) * (ε : ℝ) ≤
          forrelation H (X ((τ ω).untopA) ω).ofLp (H *ᵥ (X ((τ ω).untopA) ω).ofLp) :=
        not_lt.1 hω
      have hsub : (Finset.univ.filter fun b : ι ⊕ ι → Bool ↦
            forrelationPartial H (ε : ℝ) b ≠ some (-1)) ⊆
          (Finset.univ.filter fun b : ι ⊕ ι → Bool ↦
            (ε : ℝ) / 4 < |forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) -
              forrelation H (X ((τ ω).untopA) ω).ofLp (H *ᵥ (X ((τ ω).untopA) ω).ofLp)|) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hlt : forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) < (ε : ℝ) / 2 := by
          by_contra hnot
          exact hb (forrelationPartial_of_ge (not_lt.1 hnot))
        rw [lt_abs]
        exact Or.inr (by linarith)
      have hsum_pair : (forrelationPair H (X ((τ ω).untopA) ω)).ofLp =
          Sum.elim (X ((τ ω).untopA) ω).ofLp (H *ᵥ (X ((τ ω).untopA) ω).ofLp) := by
        ext p
        cases p with
        | inl i => exact forrelationPair_inl H _ i
        | inr i => exact forrelationPair_inr H _ i
      have hH1 : Hᵀ * H = 1 := by rw [hH_symm, hH_mul]
      have hH2 : H * Hᵀ = 1 := by rw [hH_symm, hH_mul]
      have hx : ∀ i, |(X ((τ ω).untopA) ω).ofLp i| ≤ 1 := fun i ↦ by
        simpa only [forrelationPair_inl] using hcoord_bound ω (Sum.inl i)
      have hy : ∀ i, |(H *ᵥ (X ((τ ω).untopA) ω).ofLp) i| ≤ 1 := fun i ↦ by
        simpa only [forrelationPair_inr] using hcoord_bound ω (Sum.inr i)
      calc f_err ω
          ≤ ∑ b : ι ⊕ ι → Bool with
              (ε : ℝ) / 4 < |forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) -
                forrelation H (X ((τ ω).untopA) ω).ofLp (H *ᵥ (X ((τ ω).untopA) ω).ofLp)|,
              roundingWeight (forrelationPair H (X ((τ ω).untopA) ω)).ofLp b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦
              roundingWeight_nonneg (hcoord_bound ω) b
        _ ≤ c5 := by
            rw [hsum_pair]
            exact proposition5_rounding_concentration hH1 hH2 hx hy ε.coe_nonneg
  have hrhs_int : Integrable (fun ω ↦ E_bad.indicator (fun _ ↦ (1 : ℝ)) ω + c5) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas |>.add (integrable_const c5)
  have hint_le : ∫ ω, f_err ω ∂P ≤ ∫ ω, (E_bad.indicator (fun _ ↦ (1 : ℝ)) ω + c5) ∂P :=
    integral_mono hf_int hrhs_int hpt
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hE_meas) (integrable_const c5),
    MeasureTheory.integral_indicator_const (1 : ℝ) hE_meas, integral_const] at hint_le
  simp only [smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hint_le
  have hbad_le : (P E_bad).toReal ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) := by
    have h6 := lemma6_forrelation_lower_tail hH_symm hH_mul hX hε
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  linarith

/-- Single-block error probability on `U_N`: from Equation (8),
`Pr_{b ~ U_N}[F(b) ≠ 1] ≤ exp(-2 n ε^2 / 64)`. -/
theorem single_block_uniform_error_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH1 : Hᵀ * H = 1) {ε : ℝ} (hε : 0 < ε) :
    ∑ b : ι ⊕ ι → Bool with forrelationPartial H ε b ≠ some 1,
        roundingWeight (0 : ι ⊕ ι → ℝ) b ≤
      Real.exp (-(2 * (Fintype.card ι : ℝ)) * ε ^ 2 / 64) := by
  have hsub : (Finset.univ.filter fun b : ι ⊕ ι → Bool ↦ forrelationPartial H ε b ≠ some 1) ⊆
      (Finset.univ.filter fun b : ι ⊕ ι → Bool ↦
        ε / 4 < forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr))) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    by_contra hnot
    exact hb (forrelationPartial_of_le hε (not_lt.1 hnot))
  have h0 : ∀ p : ι ⊕ ι, |(0 : ι ⊕ ι → ℝ) p| ≤ 1 := fun _ ↦ by norm_num
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ roundingWeight_nonneg h0 b).trans
    (equation8_uniform_tail hH1 hε.le)

/-- **Proposition 7 (fixed-`S` bound)**:
For every subset `S ⊆ Fin k`, under `D̃_S`, `kXorForrelation H ε` outputs `some ((-1)^|S|)` with
probability at least `1 - |S| * δ_1 - (k - |S|) * δ_0`. -/
theorem proposition7_fixed_S {k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) (1 : Matrix ι ι ℝ) (X m) (P m))
    {ε : ℝ≥0} (hε : 0 < ε) (S : Finset (Fin k)) :
    let τ : ∀ m, Ω m → WithTop ℝ≥0 := fun m ↦ forrelationExitTime H (X m) ε
    let δ1 : ℝ := 4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
      Real.exp (-(Fintype.card ι : ℝ) / 64) +
      4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256)
    let δ0 : ℝ := Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64)
    1 - (#S : ℝ) * δ1 - ((k - #S : ℕ) : ℝ) * δ0 ≤
      roundedBlockExpect H P X τ S
        (fun b ↦ if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0) := by
  intro τ δ1 δ0
  have : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (hX m).isProbabilityMeasure
  have hblock_bound : ∀ ω m p, |stoppedForrelationBlock H X τ S ω m p| ≤ 1 := fun ω m p ↦ by
    unfold stoppedForrelationBlock
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      have hne : τ m (ω m) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (forrelationExitTime_le H (X m) ε (ω m))
      have hcoe : ((τ m (ω m)).untopA : WithTop ℝ≥0) = τ m (ω m) := by
        cases h : τ m (ω m) with
        | top => exact absurd h hne
        | coe q => rfl
      have h1 := abs_forrelationPair_le_half_of_le_exitTime (hX m) H ε (ω m)
        ((τ m (ω m)).untopA) hcoe.le p
      linarith
    · simp [hm]
  -- Pointwise lower bound on the discrete success probability via union bound over `m : Fin k`.
  let blockErr : (m : Fin k) → Ω m → ℝ := fun m ωm ↦
    if m ∈ S then
      ∑ bm : ι ⊕ ι → Bool with forrelationPartial H (ε : ℝ) bm ≠ some (-1),
        roundingWeight (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp bm
    else
      ∑ bm : ι ⊕ ι → Bool with forrelationPartial H (ε : ℝ) bm ≠ some 1,
        roundingWeight (0 : ι ⊕ ι → ℝ) bm
  have hpt : ∀ ω : ∀ m : Fin k, Ω m,
      1 - ∑ m : Fin k, blockErr m (ω m) ≤
        ∑ b : Fin k → ι ⊕ ι → Bool,
          (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
            (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0) := fun ω ↦ by
    have hsum_all : ∑ b : Fin k → ι ⊕ ι → Bool,
        ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun m _ ↦ sum_roundingWeight _
    have hcompl :
        (∑ b : Fin k → ι ⊕ ι → Bool,
          (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
            (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0)) +
        (∑ b : Fin k → ι ⊕ ι → Bool with kXorForrelation H (ε : ℝ) b ≠ some ((-1 : ℝ) ^ #S),
          ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) = 1 := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      have heq : ∑ b : Fin k → ι ⊕ ι → Bool,
          ((∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
            (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0) +
            if kXorForrelation H (ε : ℝ) b ≠ some ((-1 : ℝ) ^ #S) then
              ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)
            else 0) =
          ∑ b : Fin k → ι ⊕ ι → Bool,
            ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) :=
        Finset.sum_congr rfl fun b _ ↦ by
          by_cases h : kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) <;> simp [h]
      rw [heq, hsum_all]
    suffices herr :
        ∑ b : Fin k → ι ⊕ ι → Bool with kXorForrelation H (ε : ℝ) b ≠ some ((-1 : ℝ) ^ #S),
          ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) ≤
        ∑ m : Fin k, blockErr m (ω m) by
      linarith
    have hmargin : ∀ m : Fin k,
        blockErr m (ω m) =
          ∑ b : Fin k → ι ⊕ ι → Bool,
            (if (if m ∈ S then forrelationPartial H (ε : ℝ) (b m) ≠ some (-1)
                else forrelationPartial H (ε : ℝ) (b m) ≠ some 1) then
              ∏ j : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω j) (b j)
            else 0) := fun m ↦ by
      have hfact :
          ∑ b : Fin k → ι ⊕ ι → Bool,
            (if (if m ∈ S then forrelationPartial H (ε : ℝ) (b m) ≠ some (-1)
                else forrelationPartial H (ε : ℝ) (b m) ≠ some 1) then
              ∏ j : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω j) (b j)
            else 0) =
          ∏ j : Fin k,
            ∑ bj : ι ⊕ ι → Bool,
              if j = m then
                if (if m ∈ S then forrelationPartial H (ε : ℝ) bj ≠ some (-1)
                    else forrelationPartial H (ε : ℝ) bj ≠ some 1) then
                  roundingWeight (stoppedForrelationBlock H X τ S ω j) bj
                else 0
              else roundingWeight (stoppedForrelationBlock H X τ S ω j) bj := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hbad : if m ∈ S then forrelationPartial H (ε : ℝ) (b m) ≠ some (-1)
            else forrelationPartial H (ε : ℝ) (b m) ≠ some 1
        · rw [ite_eq_left hbad]
          refine (Finset.prod_congr rfl fun j _ ↦ ?_).symm
          by_cases hjm : j = m
          · subst hjm; simp [hbad]
          · simp [hjm]
        · rw [ite_eq_right hbad]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          simp [hbad]
      rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      have hrest : ∏ j ∈ Finset.univ.erase m,
          ∑ bj : ι ⊕ ι → Bool,
            (if j = m then
              if (if m ∈ S then forrelationPartial H (ε : ℝ) bj ≠ some (-1)
                  else forrelationPartial H (ε : ℝ) bj ≠ some 1) then
                roundingWeight (stoppedForrelationBlock H X τ S ω j) bj
              else 0
            else roundingWeight (stoppedForrelationBlock H X τ S ω j) bj) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjm : j ≠ m := (Finset.mem_erase.1 hj).1
        simp only [hjm, ↓reduceIte]
        exact sum_roundingWeight _
      rw [hrest, mul_one]
      simp only [↓reduceIte, blockErr, stoppedForrelationBlock]
      by_cases hm : m ∈ S
      · simp [hm, Finset.sum_filter]
      · simp [hm, Finset.sum_filter]
    simp_rw [hmargin]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hprod_nn : 0 ≤ ∏ j : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω j) (b j) :=
      Finset.prod_nonneg fun j _ ↦ roundingWeight_nonneg (hblock_bound ω j) (b j)
    by_cases hfail : kXorForrelation H (ε : ℝ) b ≠ some ((-1 : ℝ) ^ #S)
    · rw [ite_eq_left hfail]
      have hex : ∃ m : Fin k,
          if m ∈ S then forrelationPartial H (ε : ℝ) (b m) ≠ some (-1)
          else forrelationPartial H (ε : ℝ) (b m) ≠ some 1 := by
        by_contra hall
        push Not at hall
        have hgood : ∀ m : Fin k,
            if m ∈ S then forrelationPartial H (ε : ℝ) (b m) = some (-1)
            else forrelationPartial H (ε : ℝ) (b m) = some 1 := fun m ↦ by
          have hm := hall m
          by_cases h : m ∈ S <;> simpa [h] using hm
        exact hfail (kXorForrelation_eq_some_of_blocks hgood)
      obtain ⟨m, hm⟩ := hex
      let term : Fin k → ℝ := fun m' ↦
        if (if m' ∈ S then forrelationPartial H (ε : ℝ) (b m') ≠ some (-1)
            else forrelationPartial H (ε : ℝ) (b m') ≠ some 1) then
          ∏ j : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω j) (b j)
        else 0
      calc ∏ j : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω j) (b j)
          = term m := by simp only [term, ite_eq_left hm]
        _ ≤ ∑ m' : Fin k, term m' :=
            Finset.single_le_sum (f := term)
              (fun m' _ ↦ by dsimp only [term]; split_ifs <;> linarith) (Finset.mem_univ m)
    · rw [ite_eq_right hfail]
      exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> linarith
  -- Measurability & integrability of both sides over `Measure.pi P`.
  have hpair_meas : ∀ m : Fin k, ∀ p : ι ⊕ ι,
      Measurable (fun ωm : Ω m ↦ (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp p) := by
    intro m p
    have hτ_st : IsStoppingTime (ℱ m) (τ m) := isStoppingTime_forrelationExitTime (hX m) H ε
    have hXτ : Measurable (fun ωm : Ω m ↦ X m ((τ m ωm).untopA) ωm) :=
      (measurable_stoppedValue (hX m).isStronglyProgressive hτ_st).mono
        hτ_st.measurableSpace_le le_rfl
    cases p with
    | inl i =>
      have hinl : (fun ωm : Ω m ↦ (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp (Sum.inl i)) =
          fun ωm ↦ X m ((τ m ωm).untopA) ωm i := funext fun ωm ↦ forrelationPair_inl H _ i
      rw [hinl]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hXτ
    | inr i =>
      have hsum : (fun ωm : Ω m ↦ (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp (Sum.inr i)) =
          fun ωm ↦ ∑ j : ι, H i j * X m ((τ m ωm).untopA) ωm j := by
        ext ωm; simp [forrelationPair_inr, Matrix.mulVec, dotProduct]
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hXτ)
  have hwt_meas : ∀ (m : Fin k) (bm : ι ⊕ ι → Bool),
      Measurable (fun ωm : Ω m ↦
        roundingWeight (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp bm) := fun m bm ↦ by
    simp_rw [roundingWeight_def]
    refine Finset.measurable_prod Finset.univ fun p _ ↦ ?_
    cases hb : bm p
    · simp only [coordRoundingWeight_false]
      exact (measurable_const.add (hpair_meas m p)).div_const 2
    · simp only [coordRoundingWeight_true]
      exact (measurable_const.sub (hpair_meas m p)).div_const 2
  have herr_meas : ∀ m : Fin k, Measurable (blockErr m) := fun m ↦ by
    unfold blockErr
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      exact Finset.measurable_sum _ fun bm _ ↦ hwt_meas m bm
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  have herr_bound : ∀ m ωm, 0 ≤ blockErr m ωm ∧ blockErr m ωm ≤ 1 := fun m ωm ↦ by
    unfold blockErr
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      have hne : τ m ωm ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (forrelationExitTime_le H (X m) ε ωm)
      have hcoe : ((τ m ωm).untopA : WithTop ℝ≥0) = τ m ωm := by
        cases h : τ m ωm with
        | top => exact absurd h hne
        | coe q => rfl
      have hbd : ∀ p, |(forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp p| ≤ 1 := fun p ↦ by
        have h1 := abs_forrelationPair_le_half_of_le_exitTime (hX m) H ε ωm
          ((τ m ωm).untopA) hcoe.le p
        linarith
      refine ⟨Finset.sum_nonneg fun bm _ ↦ roundingWeight_nonneg hbd bm, ?_⟩
      calc ∑ bm with forrelationPartial H (ε : ℝ) bm ≠ some (-1),
              roundingWeight (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp bm
          ≤ ∑ bm : ι ⊕ ι → Bool,
              roundingWeight (forrelationPair H (X m ((τ m ωm).untopA) ωm)).ofLp bm :=
            Finset.sum_le_univ_sum_of_nonneg fun bm ↦ roundingWeight_nonneg hbd bm
        _ = 1 := sum_roundingWeight _
    · simp only [hm, ↓reduceIte]
      have h0 : ∀ p : ι ⊕ ι, |(0 : ι ⊕ ι → ℝ) p| ≤ 1 := fun _ ↦ by norm_num
      refine ⟨Finset.sum_nonneg fun bm _ ↦ roundingWeight_nonneg h0 bm, ?_⟩
      calc ∑ bm with forrelationPartial H (ε : ℝ) bm ≠ some 1, roundingWeight (0 : ι ⊕ ι → ℝ) bm
          ≤ ∑ bm : ι ⊕ ι → Bool, roundingWeight (0 : ι ⊕ ι → ℝ) bm :=
            Finset.sum_le_univ_sum_of_nonneg fun bm ↦ roundingWeight_nonneg h0 bm
        _ = 1 := sum_roundingWeight _
  have herr_int_pi : ∀ m : Fin k, Integrable (fun ω : ∀ j : Fin k, Ω j ↦ blockErr m (ω m))
      (Measure.pi P) := fun m ↦
    Integrable.of_bound ((herr_meas m).comp (measurable_pi_apply m)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (herr_bound m (ω m)).1]
        exact (herr_bound m (ω m)).2)
  have hlhs_int : Integrable (fun ω : ∀ j : Fin k, Ω j ↦ 1 - ∑ m : Fin k, blockErr m (ω m))
      (Measure.pi P) :=
    (integrable_const (1 : ℝ)).sub (integrable_finsetSum Finset.univ fun m _ ↦ herr_int_pi m)
  have hrhs_int : Integrable (fun ω : ∀ j : Fin k, Ω j ↦
      ∑ b : Fin k → ι ⊕ ι → Bool,
        (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
          (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0))
      (Measure.pi P) := by
    have hmeas : Measurable (fun ω : ∀ j : Fin k, Ω j ↦
        ∑ b : Fin k → ι ⊕ ι → Bool,
          (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
            (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0)) := by
      refine Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.mul ?_ measurable_const
      refine Finset.measurable_prod Finset.univ fun m _ ↦ ?_
      unfold stoppedForrelationBlock
      by_cases hm : m ∈ S
      · simp only [hm, ↓reduceIte]
        exact (hwt_meas m (b m)).comp (measurable_pi_apply m)
      · simp only [hm, ↓reduceIte]
        exact measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ b : Fin k → ι ⊕ ι → Bool,
        (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
          (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0) :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg
        (Finset.prod_nonneg fun m _ ↦ roundingWeight_nonneg (hblock_bound ω m) (b m))
        (by split_ifs <;> norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc _ ≤ ∑ b : Fin k → ι ⊕ ι → Bool,
            ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) :=
          Finset.sum_le_sum fun b _ ↦ by
            have hnn' : 0 ≤ ∏ m : Fin k,
                roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) :=
              Finset.prod_nonneg fun m _ ↦ roundingWeight_nonneg (hblock_bound ω m) (b m)
            split_ifs <;> linarith
      _ = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun m _ ↦ sum_roundingWeight _
  -- Integrate `hpt` over `Measure.pi P` and evaluate each 1D marginal.
  have hint := integral_mono hlhs_int hrhs_int hpt
  rw [integral_sub (integrable_const (1 : ℝ))
      (integrable_finsetSum Finset.univ fun m _ ↦ herr_int_pi m),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one,
    integral_finsetSum Finset.univ fun m _ ↦ herr_int_pi m] at hint
  have hmarg : ∀ m : Fin k,
      ∫ ω, blockErr m (ω m) ∂(Measure.pi P) = ∫ ωm, blockErr m ωm ∂(P m) := fun m ↦ by
    have hmp := measurePreserving_eval P m
    rw [← hmp.map_eq,
      integral_map (measurable_pi_apply m).aemeasurable (herr_meas m).aestronglyMeasurable]
  simp_rw [hmarg] at hint
  have hH1 : Hᵀ * H = 1 := by rw [hH_symm, hH_mul]
  have hsum_err : ∑ m : Fin k, ∫ ωm, blockErr m ωm ∂(P m) ≤
      (#S : ℝ) * δ1 + ((k - #S : ℕ) : ℝ) * δ0 := by
    have hterm : ∀ m : Fin k,
        ∫ ωm, blockErr m ωm ∂(P m) ≤ if m ∈ S then δ1 else δ0 := fun m ↦ by
      unfold blockErr
      by_cases hm : m ∈ S
      · simp only [hm, ↓reduceIte]
        exact single_block_forrelation_error_le hH_symm hH_mul (hX m) hε
      · simp only [hm, ↓reduceIte]
        rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul]
        exact single_block_uniform_error_le hH1 (NNReal.coe_pos.2 hε)
    calc ∑ m : Fin k, ∫ ωm, blockErr m ωm ∂(P m)
        ≤ ∑ m : Fin k, if m ∈ S then δ1 else δ0 := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (#S : ℝ) * δ1 + ((k - #S : ℕ) : ℝ) * δ0 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have h1 : #(Finset.univ.filter fun m : Fin k ↦ m ∈ S) = #S := by
            have : (Finset.univ.filter fun m : Fin k ↦ m ∈ S) = S := by ext m; simp
            rw [this]
          have h2 : #(Finset.univ.filter fun m : Fin k ↦ m ∉ S) = k - #S := by
            have : (Finset.univ.filter fun m : Fin k ↦ m ∉ S) = Sᶜ := by ext m; simp
            rw [this, Finset.card_compl, Fintype.card_fin]
          rw [h1, h2]
  change 1 - (#S : ℝ) * δ1 - ((k - #S : ℕ) : ℝ) * δ0 ≤
    ∫ ω, (∑ b : Fin k → ι ⊕ ι → Bool,
      (∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m)) *
        (if kXorForrelation H (ε : ℝ) b = some ((-1 : ℝ) ^ #S) then 1 else 0)) ∂(Measure.pi P)
  linarith

/-- **Proposition 7 (even mixture `D̃_{even, k}`)**:
For `1 ≤ k`, `F^(k)` outputs `some 1` on `D̃_{even, k}` with probability at least
`1 - k * (4 n exp(-1 / (8 ε)) + exp(-n / 64) + 4 exp(-2 n ε^2 / 256) + exp(-2 n ε^2 / 64))`. -/
theorem proposition7_even {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) (1 : Matrix ι ι ℝ) (X m) (P m))
    {ε : ℝ≥0} (hε : 0 < ε) :
    let τ : ∀ m, Ω m → WithTop ℝ≥0 := fun m ↦ forrelationExitTime H (X m) ε
    let δ : ℝ := 4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
      Real.exp (-(Fintype.card ι : ℝ) / 64) +
      4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256) +
      Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64)
    1 - (k : ℝ) * δ ≤
      roundedEvenExpect H P X τ
        (fun b ↦ if kXorForrelation H (ε : ℝ) b = some 1 then 1 else 0) := by
  intro τ δ
  unfold roundedEvenExpect
  have hcard_pos : (0 : ℝ) < (#(evenSubsets k) : ℝ) := by
    rw [(card_evenSubsets_eq_oddSubsets k hk).1]
    positivity
  have hterm : ∀ S ∈ evenSubsets k,
      1 - (k : ℝ) * δ ≤ roundedBlockExpect H P X τ S
        (fun b ↦ if kXorForrelation H (ε : ℝ) b = some 1 then 1 else 0) := fun S hS ↦ by
    have hEven : Even #S := mem_evenSubsets.1 hS
    have hpow : (-1 : ℝ) ^ #S = 1 := hEven.neg_one_pow
    have hfix := proposition7_fixed_S hH_symm hH_mul hX hε S
    rw [hpow] at hfix
    have hS_le : (#S : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
    have hsub_le : ((k - #S : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k #S
    have hδ1_nn : 0 ≤ 4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) +
        4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256) := by positivity
    have hδ0_nn : 0 ≤ Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64) := by positivity
    have h1 : (#S : ℝ) * (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) +
        4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256)) +
        ((k - #S : ℕ) : ℝ) * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64) ≤
        (k : ℝ) * δ := by
      dsimp only [δ]
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
  rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul

/-- **Proposition 7 (odd mixture `D̃_{odd, k}`)**:
For `1 ≤ k`, `F^(k)` outputs `some (-1)` on `D̃_{odd, k}` with probability at least
`1 - k * (4 n exp(-1 / (8 ε)) + exp(-n / 64) + 4 exp(-2 n ε^2 / 256) + exp(-2 n ε^2 / 64))`. -/
theorem proposition7_odd {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) (1 : Matrix ι ι ℝ) (X m) (P m))
    {ε : ℝ≥0} (hε : 0 < ε) :
    let τ : ∀ m, Ω m → WithTop ℝ≥0 := fun m ↦ forrelationExitTime H (X m) ε
    let δ : ℝ := 4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
      Real.exp (-(Fintype.card ι : ℝ) / 64) +
      4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256) +
      Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64)
    1 - (k : ℝ) * δ ≤
      roundedOddExpect H P X τ
        (fun b ↦ if kXorForrelation H (ε : ℝ) b = some (-1) then 1 else 0) := by
  intro τ δ
  unfold roundedOddExpect
  have hcard_pos : (0 : ℝ) < (#(oddSubsets k) : ℝ) := by
    rw [(card_evenSubsets_eq_oddSubsets k hk).2]
    positivity
  have hterm : ∀ S ∈ oddSubsets k,
      1 - (k : ℝ) * δ ≤ roundedBlockExpect H P X τ S
        (fun b ↦ if kXorForrelation H (ε : ℝ) b = some (-1) then 1 else 0) := fun S hS ↦ by
    have hOdd : Odd #S := mem_oddSubsets.1 hS
    have hpow : (-1 : ℝ) ^ #S = -1 := hOdd.neg_one_pow
    have hfix := proposition7_fixed_S hH_symm hH_mul hX hε S
    rw [hpow] at hfix
    have hS_le : (#S : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
    have hsub_le : ((k - #S : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k #S
    have hδ1_nn : 0 ≤ 4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) +
        4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256) := by positivity
    have hδ0_nn : 0 ≤ Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64) := by positivity
    have h1 : (#S : ℝ) * (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64) +
        4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 256)) +
        ((k - #S : ℕ) : ℝ) * Real.exp (-(2 * (Fintype.card ι : ℝ)) * (ε : ℝ) ^ 2 / 64) ≤
        (k : ℝ) * δ := by
      dsimp only [δ]
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
  rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul

/-! ### End-to-End Theorem 4 Bridge on Rounded Distributions `D̃_{even, k}` and `D̃_{odd, k}` -/

/-- Randomized rounding expectation invariance on each block mixture `D̃_S`:
for any Boolean function `f : (Fin k × (ι ⊕ ι) → Bool) → ℝ`,
`E_{D̃_S}[f] = E_{D_S}[multilinearEval f]`. -/
theorem roundedBlockExpect_eq_expectBlock {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    (H : Matrix ι ι ℝ) (P : ∀ m, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (S : Finset (Fin k)) (f : (Fin k × (ι ⊕ ι) → Bool) → ℝ) :
    roundedBlockExpect H P X τ S (fun b ↦ f (Function.uncurry b)) =
      expectBlock P (fun m t ω ↦ forrelationPair H (X m t ω)) τ f S := by
  unfold roundedBlockExpect
  rw [expectBlock_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  let z : Fin k × (ι ⊕ ι) → ℝ :=
    stoppedBlockProcess (fun m t ω ↦ forrelationPair H (X m t ω)) τ S ω
  have hround : multilinearEval f z =
      ∑ b : Fin k × (ι ⊕ ι) → Bool, roundingWeight z b * f b := by
    have hf : ∀ b : Fin k × (ι ⊕ ι) → Bool,
        f b = ∑ T : Finset (Fin k × (ι ⊕ ι)), fourierCoeff f T * chi ℝ T b :=
      fun b ↦ (sum_fourierCoeff_mul_chi f b).symm
    symm
    simp_rw [hf, Finset.mul_sum]
    rw [Finset.sum_comm, multilinearEval_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    calc ∑ b, roundingWeight z b * (fourierCoeff f T * chi ℝ T b)
        = fourierCoeff f T * ∑ b, roundingWeight z b * chi ℝ T b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = fourierCoeff f T * ∏ i ∈ T, z i := by rw [sum_roundingWeight_mul_chi]
  dsimp only
  rw [hround]
  let e : (Fin k × (ι ⊕ ι) → Bool) ≃ (Fin k → ι ⊕ ι → Bool) := Equiv.curry (Fin k) (ι ⊕ ι) Bool
  refine Fintype.sum_equiv e.symm _ _ fun b ↦ ?_
  have hwt : roundingWeight z (e.symm b) =
      ∏ m : Fin k, roundingWeight (stoppedForrelationBlock H X τ S ω m) (b m) := by
    simp only [roundingWeight_def, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
    have hz : z (m, p) = stoppedForrelationBlock H X τ S ω m p := by
      dsimp only [z]
      rw [stoppedBlockProcess_apply]
      unfold stoppedForrelationBlock
      by_cases hm : m ∈ S <;> simp [hm]
    rw [hz]
    rfl
  rw [hwt]
  rfl

/-- For `1 ≤ k`, the distinguishing advantage `E_{D̃_{even, k}}[f] - E_{D̃_{odd, k}}[f]` equals
`2 * expectAlt` of the coupled Brownian process `(X_m, H X_m)`. -/
theorem roundedEvenExpect_sub_roundedOddExpect {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    (H : Matrix ι ι ℝ) (P : ∀ m, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × (ι ⊕ ι) → Bool) → ℝ) :
    roundedEvenExpect H P X τ (fun b ↦ f (Function.uncurry b)) -
        roundedOddExpect H P X τ (fun b ↦ f (Function.uncurry b)) =
      2 * expectAlt P (fun m t ω ↦ forrelationPair H (X m t ω)) τ f := by
  obtain ⟨hE, hO⟩ := card_evenSubsets_eq_oddSubsets k hk
  have hev : roundedEvenExpect H P X τ (fun b ↦ f (Function.uncurry b)) =
      expectEven P (fun m t ω ↦ forrelationPair H (X m t ω)) τ f := by
    unfold roundedEvenExpect
    rw [expectEven_def, hE]
    push_cast
    simp_rw [roundedBlockExpect_eq_expectBlock]
  have hod : roundedOddExpect H P X τ (fun b ↦ f (Function.uncurry b)) =
      expectOdd P (fun m t ω ↦ forrelationPair H (X m t ω)) τ f := by
    unfold roundedOddExpect
    rw [expectOdd_def, hO]
    push_cast
    simp_rw [roundedBlockExpect_eq_expectBlock]
  rw [hev, hod]
  exact expectEven_sub_expectOdd_eq_two_mul_expectAlt hk P
    (fun m t ω ↦ forrelationPair H (X m t ω)) τ f

/-- **End-to-end Theorem 4 distinguishability bound on `D̃_{even, k}` vs `D̃_{odd, k}`**:
For `1 ≤ k`, symmetric orthogonal `H` with `|H i j| ≤ γ`, `k` independent standard Brownian
motions `X_m` stopped at `τ_m = forrelationExitTime H (X_m) ε`, and any Boolean function
`f : (Fin k × (ι ⊕ ι) → Bool) → ℝ` with uniform level-`2k` Fourier `L₁` bound `L` under all
restrictions,
`|E_{D̃_{even, k}}[f] - E_{D̃_{odd, k}}[f]| ≤ 2 * (2 * ε * γ)^k * L`. -/
theorem theorem4_rounded_forrelation_distinguishability {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (hH_bound : ∀ i j, |H i j| ≤ γ)
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) (1 : Matrix ι ι ℝ) (X m) (P m))
    (ε : ℝ≥0) (f : (Fin k × (ι ⊕ ι) → Bool) → ℝ) {L : ℝ}
    (hL : ∀ ρ : Fin k × (ι ⊕ ι) → Option Bool,
      ∑ S with #S = 2 * k, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    let τ : ∀ m, Ω m → WithTop ℝ≥0 := fun m ↦ forrelationExitTime H (X m) ε
    |roundedEvenExpect H P X τ (fun b ↦ f (Function.uncurry b)) -
        roundedOddExpect H P X τ (fun b ↦ f (Function.uncurry b))| ≤
      2 * (2 * (ε : ℝ) * γ) ^ k * L := by
  intro τ
  rw [roundedEvenExpect_sub_roundedOddExpect hk, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hZ : ∀ m, IsFilteredBrownian (ℱ m) (forrelationCov H)
      (fun t ω ↦ forrelationPair H (X m t ω)) (P m) := fun m ↦
    isFilteredBrownian_forrelationPair hH_symm hH_mul (hX m)
  have hτ_st : ∀ m, IsStoppingTime (ℱ m) (τ m) := fun m ↦
    isStoppingTime_forrelationExitTime (hX m) H ε
  have hτ_le : ∀ m ω, τ m ω ≤ ε := fun m ω ↦ forrelationExitTime_le H (X m) ε ω
  have hbound : ∀ m ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ m ω → ∀ p : ι ⊕ ι,
      |forrelationPair H (X m s ω) p| ≤ 1 / 2 := fun m ω s hs p ↦
    abs_forrelationPair_le_half_of_le_exitTime (hX m) H ε ω s hs p
  have hcov : ∀ p q : ι ⊕ ι, p ≠ q → |forrelationCov H p q| ≤ γ := fun p q hpq ↦
    abs_forrelationCov_offDiag hγ hH_bound hpq
  have hL0 : 0 ≤ L :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hL fun _ ↦ none)
  have hthm4 := theorem4_half_box hZ hτ_st hτ_le hγ hL0 hbound hcov f hL
  linarith

/-- Specialization of `theorem4_rounded_forrelation_distinguishability` to the `2^m × 2^m`
Sylvester–Hadamard matrix `sylvesterHadamard m` (`γ = 1 / √(2^m)`). -/
theorem theorem4_rounded_sylvesterHadamard {k m : ℕ} (hk : 1 ≤ k)
    {Ω : Fin k → Type*} {mΩ : ∀ j, MeasurableSpace (Ω j)}
    {ℱ : ∀ j, Filtration ℝ≥0 (mΩ j)}
    {P : ∀ j, Measure (Ω j)}
    {X : ∀ j : Fin k, ℝ≥0 → Ω j → EuclideanSpace ℝ (Fin m → Bool)}
    (hX : ∀ j, IsFilteredBrownian (ℱ j) (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℝ) (X j) (P j))
    (ε : ℝ≥0) (f : (Fin k × ((Fin m → Bool) ⊕ (Fin m → Bool)) → Bool) → ℝ) {L : ℝ}
    (hL : ∀ ρ : Fin k × ((Fin m → Bool) ⊕ (Fin m → Bool)) → Option Bool,
      ∑ S with #S = 2 * k, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    let H := sylvesterHadamard m
    let τ : ∀ j, Ω j → WithTop ℝ≥0 := fun j ↦ forrelationExitTime H (X j) ε
    |roundedEvenExpect H P X τ (fun b ↦ f (Function.uncurry b)) -
        roundedOddExpect H P X τ (fun b ↦ f (Function.uncurry b))| ≤
      2 * (2 * (ε : ℝ) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) ^ k * L :=
  theorem4_rounded_forrelation_distinguishability hk
    (sylvesterHadamard_symmetric m) (sylvesterHadamard_mul_self m)
    (by positivity) (fun x y ↦ (abs_sylvesterHadamard_apply m x y).le) hX ε f hL

end Papers.lipics_stacs_2022_60
