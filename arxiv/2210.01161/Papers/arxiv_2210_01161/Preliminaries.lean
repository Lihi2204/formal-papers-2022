module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Toghani, César A. Uribe,
   "Unbounded Gradients in Federated Learning with Buffered Asynchronous Aggregation",
   arXiv:2210.01161 (v1), https://arxiv.org/abs/2210.01161v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Algebraic, Analytic, and Probabilistic Preliminaries for Buffered Asynchronous FL

Reusable inner-product inequalities, discrete index-counting bounds for bounded-staleness double
sums, Carathéodory joint measurability, differentiation under the integral sign, independent-block
Fubini evaluation lemmas, and mini-batch variance reduction in real Hilbert spaces.

## Main declarations

- **Inner-product, exponential & discrete sum inequalities**:
  `Papers.arxiv_2210_01161.norm_add_sq_le_of_pos`,
  `Papers.arxiv_2210_01161.two_mul_inner_le_of_pos`,
  `Papers.arxiv_2210_01161.neg_two_mul_inner_le_of_pos`,
  `Papers.arxiv_2210_01161.norm_sum_sq_le_card_mul_sum_norm_sq`,
  `Papers.arxiv_2210_01161.norm_four_add_sq_le`,
  `Papers.arxiv_2210_01161.one_add_inv_pow_sub_one_le_two`,
  `Papers.arxiv_2210_01161.sum_Ico_sum_Ico_le`.
- **Independence & Fubini reduction**:
  `Papers.arxiv_2210_01161.indepFun_of_indepFun_prod_left`,
  `Papers.arxiv_2210_01161.integrable_comp_indepFun`,
  `Papers.arxiv_2210_01161.integral_comp_indepFun`,
  `Papers.arxiv_2210_01161.integral_uniform_select`.
- **Calculus & mini-batch variance reduction**:
  `Papers.arxiv_2210_01161.measurable_uncurry_of_continuous_measurable`,
  `Papers.arxiv_2210_01161.hasGradientAt_integral_of_dominated`,
  `Papers.arxiv_2210_01161.gradient_integral_eq`,
  `Papers.arxiv_2210_01161.batch_integral_eq`,
  `Papers.arxiv_2210_01161.batch_norm_sq_sub_integral_le`.

## Source correspondence

Corresponds to the elementary vector inequalities (Equations `(10a)`–`(10c)`), the batch stochastic
gradient variance bound (Equation `(7)`), and the expectation tower steps in Section `3` of
Toghani and Uribe, *Unbounded Gradients in Federated Learning with Buffered Asynchronous
Aggregation* (`arXiv:2210.01161v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

/-! ### Inner-product, exponential, and finite-sum inequalities -/

section InnerProductInequalities

/-- Young's inequality for squared norms in a real seminormed group:
`‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2` for `0 < α`. -/
theorem norm_add_sq_le_of_pos {H : Type*} [SeminormedAddCommGroup H] (u v : H) {α : ℝ}
    (hα : 0 < α) :
    ‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt α * ‖u‖ - (Real.sqrt α)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    have hinv : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by rw [← mul_inv, hsqrt]
    have hcancel : Real.sqrt α * ‖u‖ * ((Real.sqrt α)⁻¹ * ‖v‖) = ‖u‖ * ‖v‖ := by
      have hsne : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
      calc
        Real.sqrt α * ‖u‖ * ((Real.sqrt α)⁻¹ * ‖v‖)
            = (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖u‖ * ‖v‖) := by ring
        _ = 1 * (‖u‖ * ‖v‖) := by rw [mul_inv_cancel₀ hsne]
        _ = ‖u‖ * ‖v‖ := one_mul _
    nlinarith
  exact (sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) h1).trans h2

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Cauchy–Schwarz bound for the squared norm of a finite sum in a seminormed group:
`‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {H : Type*} [SeminormedAddCommGroup H]
    {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq_real s (fun i ↦ ‖v i‖)
  have hnonneg : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  exact (sq_le_sq' (by linarith [norm_nonneg (∑ i ∈ s, v i)]) h1).trans h2

/-- Four-term squared norm inequality `‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 +
‖d‖ ^ 2)`. -/
theorem norm_four_add_sq_le {H : Type*} [SeminormedAddCommGroup H] (a b c d : H) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  let v : Fin 4 → H := ![a, b, c, d]
  have hsum : ∑ i : Fin 4, v i = a + b + c + d := by
    simp [v, Fin.sum_univ_four, add_assoc]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ v
  rw [hsum, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four] at hcs
  simpa [v, add_assoc] using hcs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Peter–Paul inner-product upper bound `2 * ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2` for
`0 < α`. -/
theorem two_mul_inner_le_of_pos (u v : H) {α : ℝ} (hα : 0 < α) :
    2 * ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2 := by
  have h1 : 2 * ⟪u, v⟫_ℝ ≤ 2 * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (by positivity)
  have h2 : 2 * (‖u‖ * ‖v‖) ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt α * ‖u‖ - (Real.sqrt α)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    have hinv : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by rw [← mul_inv, hsqrt]
    have hcancel : Real.sqrt α * ‖u‖ * ((Real.sqrt α)⁻¹ * ‖v‖) = ‖u‖ * ‖v‖ := by
      have hsne : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
      calc
        Real.sqrt α * ‖u‖ * ((Real.sqrt α)⁻¹ * ‖v‖)
            = (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖u‖ * ‖v‖) := by ring
        _ = 1 * (‖u‖ * ‖v‖) := by rw [mul_inv_cancel₀ hsne]
        _ = ‖u‖ * ‖v‖ := one_mul _
    nlinarith
  exact h1.trans h2

/-- Negative Peter–Paul inner-product bound `-2 * ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2` for
`0 < α`. -/
theorem neg_two_mul_inner_le_of_pos (u v : H) {α : ℝ} (hα : 0 < α) :
    -2 * ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2 := by
  have h := two_mul_inner_le_of_pos (-u) v hα
  simpa [inner_neg_left, norm_neg] using h

end InnerProductInequalities

/-- Elementary exponential bound `(1 + (Q : ℝ)⁻¹) ^ Q - 1 ≤ 2` for every positive integer `Q`. -/
theorem one_add_inv_pow_sub_one_le_two {Q : ℕ} (hQ : 0 < Q) :
    (1 + (Q : ℝ)⁻¹) ^ Q - 1 ≤ 2 := by
  have hle : 1 + (Q : ℝ)⁻¹ ≤ Real.exp ((Q : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (Q : ℝ)⁻¹]
  have hpow : (1 + (Q : ℝ)⁻¹) ^ Q ≤ Real.exp 1 := by
    calc
      (1 + (Q : ℝ)⁻¹) ^ Q ≤ (Real.exp ((Q : ℝ)⁻¹)) ^ Q :=
        pow_le_pow_left₀ (by positivity) hle Q
      _ = Real.exp ((Q : ℝ) * (Q : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
        have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
        rw [mul_inv_cancel₀ hQne]
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

/-- Index-counting bound for the nested bounded-staleness sum:
`∑ t ∈ range T, ∑ s ∈ Ico (t - τ) t, ∑ u ∈ Ico (s - τ) (s + 1), a u ≤
τ * (τ + 1) * ∑ u ∈ range T, a u` for any nonnegative sequence `a : ℕ → ℝ`. -/
theorem sum_Ico_sum_Ico_le (T τ : ℕ) (a : ℕ → ℝ) (ha : ∀ u, 0 ≤ a u) :
    (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
      ∑ u ∈ Finset.Ico (s - τ) (s + 1), a u) ≤
      (τ : ℝ) * ((τ : ℝ) + 1) * ∑ u ∈ Finset.range T, a u := by
  have hrew : ∀ t ∈ Finset.range T, ∀ s ∈ Finset.Ico (t - τ) t,
      ∀ u ∈ Finset.Ico (s - τ) (s + 1),
      a u = ∑ v ∈ Finset.range T, if u = v then a v else 0 := by
    intro t ht s hs u hu
    have huT : u ∈ Finset.range T := by
      rw [Finset.mem_range] at ht ⊢
      rw [Finset.mem_Ico] at hs hu
      omega
    have hsum : (∑ v ∈ Finset.range T, if u = v then a v else 0) = a u := by
      simp [huT]
    exact hsum.symm
  have h1 : (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
      ∑ u ∈ Finset.Ico (s - τ) (s + 1), a u) =
      ∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
        if v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0 := by
    calc
      (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
          ∑ u ∈ Finset.Ico (s - τ) (s + 1), a u)
        = ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
            ∑ u ∈ Finset.Ico (s - τ) (s + 1),
              ∑ v ∈ Finset.range T, if u = v then a v else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun s hs ↦
            Finset.sum_congr rfl fun u hu ↦ hrew t ht s hs u hu
      _ = ∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
            ∑ u ∈ Finset.Ico (s - τ) (s + 1), if u = v then a v else 0 := by
          simp_rw [Finset.sum_comm (s := Finset.range T)]
      _ = ∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
            if v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t _ ↦
            Finset.sum_congr rfl fun s _ ↦ ?_
          simp
  have h2 : (∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t,
      if v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0) =
      ∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
        if s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : Finset.Ico (t - τ) t ⊆ Finset.range T := by
      intro s hs
      rw [Finset.mem_range] at ht ⊢
      rw [Finset.mem_Ico] at hs
      omega
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hs, hv⟩ ↦ ⟨hsub hs, hs, hv⟩, fun ⟨_, hs, hv⟩ ↦ ⟨hs, hv⟩⟩
  rw [h1, h2]
  have hterm : ∀ v ∈ Finset.range T,
      (∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
        if s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0) ≤
        (τ : ℝ) * ((τ : ℝ) + 1) * a v := by
    intro v _
    rw [Finset.sum_comm]
    have hs_bound : ∀ s ∈ Finset.range T,
        (∑ t ∈ Finset.range T,
          if s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0) ≤
          if s ∈ Finset.Ico v (v + τ + 1) then (τ : ℝ) * a v else 0 := by
      intro s _
      split_ifs with hsv
      · have hsub : (Finset.range T).filter
            (fun t ↦ s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1)) ⊆
            Finset.Ico (s + 1) (s + τ + 1) := by
          intro t ht
          rw [Finset.mem_filter, Finset.mem_Ico] at ht
          rw [Finset.mem_Ico]
          omega
        rw [← Finset.sum_filter]
        calc
          (∑ _t ∈ (Finset.range T).filter
              (fun t ↦ s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1)), a v)
            ≤ ∑ _t ∈ Finset.Ico (s + 1) (s + τ + 1), a v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha v
          _ = (τ : ℝ) * a v := by
              rw [Finset.sum_const, Nat.card_Ico,
                show s + τ + 1 - (s + 1) = τ by omega, nsmul_eq_mul]
      · have hempty : ∀ t ∈ Finset.range T,
            ¬ (s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1)) := by
          intro t _ ⟨hst, hvs⟩
          rw [Finset.mem_Ico] at hst hvs hsv
          omega
        exact Finset.sum_nonpos fun t ht ↦ by
          split_ifs with h
          · exact False.elim (hempty t ht h)
          · rfl
    calc
      (∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T,
          if s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0)
        ≤ ∑ s ∈ Finset.range T,
            if s ∈ Finset.Ico v (v + τ + 1) then (τ : ℝ) * a v else 0 :=
          Finset.sum_le_sum hs_bound
      _ ≤ ∑ _s ∈ Finset.Ico v (v + τ + 1), (τ : ℝ) * a v := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs ↦ (Finset.mem_filter.mp hs).2)
            fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg τ) (ha v)
      _ = (τ : ℝ) * ((τ : ℝ) + 1) * a v := by
          rw [Finset.sum_const, Nat.card_Ico, show v + τ + 1 - v = τ + 1 by omega, nsmul_eq_mul]
          push_cast
          ring
  calc
    (∑ v ∈ Finset.range T, ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
        if s ∈ Finset.Ico (t - τ) t ∧ v ∈ Finset.Ico (s - τ) (s + 1) then a v else 0)
      ≤ ∑ v ∈ Finset.range T, (τ : ℝ) * ((τ : ℝ) + 1) * a v := Finset.sum_le_sum hterm
    _ = (τ : ℝ) * ((τ : ℝ) + 1) * ∑ v ∈ Finset.range T, a v := by rw [← Finset.mul_sum]

/-! ### Independence and Fubini reduction lemmas -/

section ProbabilityHelpers

/-- If `X` is independent of `(Y, Z)` and `Y` is independent of `Z` under a probability measure,
then `Y` is independent of `(X, Z)`. -/
theorem indepFun_of_indepFun_prod_left {Ω α β γ : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h1 : IndepFun X (fun ω ↦ (Y ω, Z ω)) μ) (h2 : IndepFun Y Z μ) :
    IndepFun Y (fun ω ↦ (X ω, Z ω)) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable (hX.prodMk hZ).aemeasurable]
  have hprobY : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprobXZ : IsProbabilityMeasure (μ.map (fun ω ↦ (X ω, Z ω))) :=
    ⟨by rw [Measure.map_apply (hX.prodMk hZ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfin1 : IsFiniteMeasure (μ.map (fun ω ↦ (Y ω, (X ω, Z ω)))) :=
    Measure.isFiniteMeasure_map (μ := μ) (f := fun ω ↦ (Y ω, (X ω, Z ω)))
  refine Measure.ext_prod fun {B AC} hB hAC ↦ ?_
  rw [Measure.map_apply (hY.prodMk (hX.prodMk hZ)) (hB.prod hAC)]
  have hpre : (fun ω ↦ (Y ω, (X ω, Z ω))) ⁻¹' (B ×ˢ AC) =
      Y ⁻¹' B ∩ (fun ω ↦ (X ω, Z ω)) ⁻¹' AC := by
    ext ω
    simp [Set.mem_prod]
  rw [hpre]
  let ν₁ : Measure (α × γ) := (μ.restrict (Y ⁻¹' B)).map (fun ω ↦ (X ω, Z ω))
  let ν₂ : Measure (α × γ) := μ (Y ⁻¹' B) • μ.map (fun ω ↦ (X ω, Z ω))
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    Measure.isFiniteMeasure_map (μ := μ.restrict (Y ⁻¹' B)) (f := fun ω ↦ (X ω, Z ω))
  have hν₂_fin : IsFiniteMeasure ν₂ :=
    ⟨by
      dsimp [ν₂]
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    have hpre1 : (fun ω ↦ (X ω, Z ω)) ⁻¹' (A ×ˢ C) = X ⁻¹' A ∩ Z ⁻¹' C := rfl
    dsimp [ν₁, ν₂]
    rw [Measure.map_apply (hX.prodMk hZ) (hA.prod hC), hpre1,
      Measure.restrict_apply ((hX hA).inter (hZ hC)),
      smul_apply, smul_eq_mul, Measure.map_apply (hX.prodMk hZ) (hA.prod hC), hpre1]
    have h1_rect := (indepFun_iff_measure_inter_preimage_eq_mul.mp h1) A (B ×ˢ C)
      hA (hB.prod hC)
    have h2_rect := (indepFun_iff_measure_inter_preimage_eq_mul.mp h2) B C hB hC
    have hXZ : IndepFun X Z μ := h1.comp measurable_id measurable_snd
    have hXZ_rect := (indepFun_iff_measure_inter_preimage_eq_mul.mp hXZ) A C hA hC
    have hset : (X ⁻¹' A ∩ Z ⁻¹' C) ∩ Y ⁻¹' B =
        X ⁻¹' A ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ C) := by
      ext ω
      simp [Set.mem_prod]
      tauto
    rw [hset, h1_rect, show (fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ C) = Y ⁻¹' B ∩ Z ⁻¹' C from rfl,
      h2_rect, hXZ_rect]
    ring
  have heval := congrArg (fun m : Measure (α × γ) ↦ m AC) hν_eq
  dsimp [ν₁, ν₂] at heval
  rw [Measure.map_apply (hX.prodMk hZ) hAC,
    Measure.restrict_apply ((hX.prodMk hZ) hAC),
    smul_apply, smul_eq_mul, Measure.map_apply (hX.prodMk hZ) hAC,
    Set.inter_comm] at heval
  rw [Measure.prod_prod, Measure.map_apply hY hB, Measure.map_apply (hX.prodMk hZ) hAC]
  exact heval

/-- Integrability of `ω ↦ Φ (X ω) (Y ω)` for independent `X` and `Y` via Fubini's theorem. -/
theorem integrable_comp_indepFun {Ω α β E : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure β}
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hν : Measure.map Y μ = ν)
    {Φ : α → β → E} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (h_int_y : ∀ x, Integrable (fun y ↦ Φ x y) ν)
    (h_int_x : Integrable (fun ω ↦ ∫ y, ‖Φ (X ω) y‖ ∂ν) μ) :
    Integrable (fun ω ↦ Φ (X ω) (Y ω)) μ := by
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [← hν, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  change Integrable (Function.uncurry Φ ∘ fun ω ↦ (X ω, Y ω)) μ
  rw [← integrable_map_measure hΦ.aestronglyMeasurable (hX.prodMk hY).aemeasurable,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hν,
    integrable_prod_iff hΦ.aestronglyMeasurable]
  refine ⟨Eventually.of_forall h_int_y, ?_⟩
  change Integrable ((fun x ↦ ∫ y, ‖Function.uncurry Φ (x, y)‖ ∂ν) ∘ X) μ at h_int_x
  rwa [← integrable_map_measure hΦ.norm.integral_prod_right'.aestronglyMeasurable hX.aemeasurable]
    at h_int_x

/-- Fubini evaluation `∫ ω, Φ (X ω) (Y ω) ∂μ = ∫ ω, (∫ y, Φ (X ω) y ∂ν) ∂μ` for independent `X`
and `Y` where `Measure.map Y μ = ν`. -/
theorem integral_comp_indepFun {Ω α β E : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure β}
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hν : Measure.map Y μ = ν)
    {Φ : α → β → E} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (h_int_y : ∀ x, Integrable (fun y ↦ Φ x y) ν)
    (h_int_x : Integrable (fun ω ↦ ∫ y, ‖Φ (X ω) y‖ ∂ν) μ) :
    (∫ ω, Φ (X ω) (Y ω) ∂μ) = ∫ ω, (∫ y, Φ (X ω) y ∂ν) ∂μ := by
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [← hν, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_prod : Integrable (Function.uncurry Φ) ((μ.map X).prod ν) := by
    rw [integrable_prod_iff hΦ.aestronglyMeasurable]
    refine ⟨Eventually.of_forall h_int_y, ?_⟩
    change Integrable ((fun x ↦ ∫ y, ‖Function.uncurry Φ (x, y)‖ ∂ν) ∘ X) μ at h_int_x
    rwa [← integrable_map_measure hΦ.norm.integral_prod_right'.aestronglyMeasurable hX.aemeasurable]
      at h_int_x
  calc
    (∫ ω, Φ (X ω) (Y ω) ∂μ)
      = ∫ ω, (Function.uncurry Φ ∘ fun ω ↦ (X ω, Y ω)) ω ∂μ := rfl
    _ = ∫ z, Function.uncurry Φ z ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (hX.prodMk hY).aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ z, Function.uncurry Φ z ∂((μ.map X).prod ν) := by
        rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hν]
    _ = ∫ x, ∫ y, Φ x y ∂ν ∂(μ.map X) := integral_prod (Function.uncurry Φ) hint_prod
    _ = ∫ ω, ((fun x ↦ ∫ y, Φ x y ∂ν) ∘ X) ω ∂μ :=
        integral_map hX.aemeasurable hΦ.integral_prod_right.aestronglyMeasurable
    _ = ∫ ω, (∫ y, Φ (X ω) y ∂ν) ∂μ := rfl

/-- Expectation over a uniform client selector `sel : Ω → Fin n` independent of `F : Fin n → Ω → ℝ`:
`∫ ω, F (sel ω) ω ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, F i ω ∂μ`. -/
theorem integral_uniform_select {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {sel : Ω → Fin n} (hsel : Measurable sel)
    (h_unif : ∀ i : Fin n, μ {ω | sel ω = i} = (n : ℝ≥0∞)⁻¹)
    {F : Fin n → Ω → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (h_indep : ∀ i, IndepFun sel (F i) μ) :
    Integrable (fun ω ↦ F (sel ω) ω) μ ∧
      (∫ ω, F (sel ω) ω ∂μ) = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, F i ω ∂μ := by
  let ind : Fin n → Ω → ℝ := fun i ω ↦ if sel ω = i then 1 else 0
  have hind_meas : ∀ i, Measurable (ind i) := fun i ↦
    Measurable.ite (hsel (measurableSet_singleton i)) measurable_const measurable_const
  have hind_int : ∀ i, Integrable (ind i) μ := fun i ↦
    Integrable.of_bound (hind_meas i).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_indep : ∀ i, IndepFun (ind i) (F i) μ := fun i ↦ by
    have hcomp : ind i = (fun x : Fin n ↦ if x = i then (1 : ℝ) else 0) ∘ sel := rfl
    rw [hcomp]
    exact (h_indep i).comp
      (Measurable.ite (measurableSet_singleton i) measurable_const measurable_const) measurable_id
  have hterm_int : ∀ i, Integrable (fun ω ↦ ind i ω * F i ω) μ := fun i ↦
    (hind_indep i).integrable_mul (hind_int i) (hF_int i)
  have hsum_eq : (fun ω ↦ F (sel ω) ω) = fun ω ↦ ∑ i : Fin n, ind i ω * F i ω := by
    ext ω
    simp [ind]
  have hint_all : Integrable (fun ω ↦ F (sel ω) ω) μ := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  refine ⟨hint_all, ?_⟩
  rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hterm_val : ∀ i : Fin n, (∫ ω, ind i ω * F i ω ∂μ) = (n : ℝ)⁻¹ * ∫ ω, F i ω ∂μ := by
    intro i
    rw [(hind_indep i).integral_fun_mul_eq_mul_integral
      (hind_int i).aestronglyMeasurable (hF_int i).aestronglyMeasurable]
    have hind_ev : (∫ ω, ind i ω ∂μ) = (n : ℝ)⁻¹ := by
      have hset : ind i = Set.indicator (sel ⁻¹' {i}) (fun _ ↦ (1 : ℝ)) :=
        funext fun ω ↦ by simp [ind, Set.indicator]
      rw [hset, integral_indicator (hsel (measurableSet_singleton i)), setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def,
        show (sel ⁻¹' {i}) = {ω | sel ω = i} from rfl,
        h_unif i, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hind_ev]
  simp_rw [hterm_val, ← Finset.mul_sum]

end ProbabilityHelpers

/-! ### Carathéodory measurability, integral differentiation, and mini-batch variance -/

section CalculusAndBatch

/-- Carathéodory joint measurability: a map `F : X → Z → Y` between second-countable spaces
(with `X` locally compact and `Y` regular, Borel-measurable) that is continuous in `x` for each `z`
and measurable in `z` for each `x` is jointly measurable on `X × Z`. -/
theorem measurable_uncurry_of_continuous_measurable {X Y Z : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z]
    {F : X → Z → Y}
    (hcont : ∀ z, Continuous (fun x ↦ F x z))
    (hmeas : ∀ x, Measurable (fun z ↦ F x z)) :
    Measurable (Function.uncurry F) := by
  let g : Z → C(X, Y) := fun z ↦ ⟨fun x ↦ F x z, hcont z⟩
  have hg : Measurable g := ContinuousMap.measurable_iff_eval.2 hmeas
  have hdecomp : Function.uncurry F =
      (fun p : C(X, Y) × X ↦ p.1 p.2) ∘ (fun p : X × Z ↦ (g p.2, p.1)) := rfl
  rw [hdecomp]
  exact continuous_eval.measurable.comp ((hg.comp measurable_snd).prodMk measurable_fst)

/-- Differentiation under the integral sign for real Hilbert-space gradients: if `w ↦ ℓ w ξ` is
differentiable everywhere with locally integrable gradient envelope, then
`HasGradientAt (fun w ↦ ∫ ξ, ℓ w ξ ∂p) (∫ ξ, gradient (fun u ↦ ℓ u ξ) w ∂p) w`. -/
theorem hasGradientAt_integral_of_dominated {S H : Type*} [MeasurableSpace S] {p : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℓ : H → S → ℝ}
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (h_int : ∀ w, Integrable (fun ξ ↦ ℓ w ξ) p)
    (h_grad_meas : ∀ w, AEStronglyMeasurable (fun ξ ↦ gradient (fun u ↦ ℓ u ξ) w) p)
    (h_dom : ∀ w₀ : H, ∃ r > 0, ∃ B : S → ℝ, Integrable B p ∧
      ∀ ξ, ∀ w ∈ Metric.ball w₀ r, ‖gradient (fun u ↦ ℓ u ξ) w‖ ≤ B ξ)
    (w₀ : H) :
    HasGradientAt (fun w ↦ ∫ ξ, ℓ w ξ ∂p) (∫ ξ, gradient (fun u ↦ ℓ u ξ) w₀ ∂p) w₀ := by
  obtain ⟨r, hr, B, hB_int, hB_bound⟩ := h_dom w₀
  let F' : H → S → StrongDual ℝ H := fun w ξ ↦ InnerProductSpace.toDual ℝ H
    (gradient (fun u ↦ ℓ u ξ) w)
  have hF'_meas : AEStronglyMeasurable (F' w₀) p :=
    (InnerProductSpace.toDual ℝ H).continuous.comp_aestronglyMeasurable (h_grad_meas w₀)
  have h_fderiv : ∀ᵐ ξ ∂p, ∀ w ∈ Metric.ball w₀ r, HasFDerivAt (fun u ↦ ℓ u ξ) (F' w ξ) w :=
    Eventually.of_forall fun ξ w _ ↦ (h_diff w ξ).hasGradientAt.hasFDerivAt
  have h_bound : ∀ᵐ ξ ∂p, ∀ w ∈ Metric.ball w₀ r, ‖F' w ξ‖ ≤ B ξ :=
    Eventually.of_forall fun ξ w hw ↦ by
      rw [LinearIsometryEquiv.norm_map]
      exact hB_bound ξ w hw
  have hfderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds w₀ hr)
    (Eventually.of_forall fun w ↦ (h_int w).aestronglyMeasurable)
    (h_int w₀)
    hF'_meas
    h_bound
    hB_int
    h_fderiv
  have hgrad_int : Integrable (fun ξ ↦ gradient (fun u ↦ ℓ u ξ) w₀) p := by
    refine ⟨h_grad_meas w₀, ?_⟩
    have hle : ∀ᵐ ξ ∂p, ‖gradient (fun u ↦ ℓ u ξ) w₀‖ ≤ B ξ :=
      Eventually.of_forall fun ξ ↦ hB_bound ξ w₀ (Metric.mem_ball_self hr)
    exact (hB_int.mono' (h_grad_meas w₀) hle).2
  have hdual_eq : (∫ ξ, F' w₀ ξ ∂p) =
      InnerProductSpace.toDual ℝ H (∫ ξ, gradient (fun u ↦ ℓ u ξ) w₀ ∂p) := by
    let φ := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
    simpa [F', φ] using φ.integral_comp_comm hgrad_int
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual_eq]
  exact hfderiv_int

/-- Gradient of an expectation equals the expectation of the stochastic gradient under dominated
gradient bounds. -/
theorem gradient_integral_eq {S H : Type*} [MeasurableSpace S] {p : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℓ : H → S → ℝ}
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (h_int : ∀ w, Integrable (fun ξ ↦ ℓ w ξ) p)
    (h_grad_meas : ∀ w, AEStronglyMeasurable (fun ξ ↦ gradient (fun u ↦ ℓ u ξ) w) p)
    (h_dom : ∀ w₀ : H, ∃ r > 0, ∃ B : S → ℝ, Integrable B p ∧
      ∀ ξ, ∀ w ∈ Metric.ball w₀ r, ‖gradient (fun u ↦ ℓ u ξ) w‖ ≤ B ξ)
    (w₀ : H) :
    gradient (fun w ↦ ∫ ξ, ℓ w ξ ∂p) w₀ = ∫ ξ, gradient (fun u ↦ ℓ u ξ) w₀ ∂p :=
  (hasGradientAt_integral_of_dominated h_diff h_int h_grad_meas h_dom w₀).gradient

/-- Unbiasedness of an empirical average of `m ≥ 1` identically distributed Hilbert-space random
variables. -/
theorem batch_integral_eq {S H Ω : Type*} [MeasurableSpace S] {p : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {g : S → H} (hg_meas : StronglyMeasurable g) (hg_int : Integrable g p)
    {m : ℕ} (hm : 0 < m) {ξ : Fin m → Ω → S}
    (hξ_meas : ∀ r, Measurable (ξ r))
    (hξ_law : ∀ r, Measure.map (ξ r) μ = p) :
    Integrable (fun ω ↦ (m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω)) μ ∧
      (∫ ω, (m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) ∂μ) = ∫ x, g x ∂p := by
  have hterm_int : ∀ r : Fin m, Integrable (fun ω ↦ g (ξ r ω)) μ := fun r ↦ by
    change Integrable (g ∘ ξ r) μ
    rw [← integrable_map_measure hg_meas.aestronglyMeasurable (hξ_meas r).aemeasurable, hξ_law r]
    exact hg_int
  have hint : Integrable (fun ω ↦ (m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω)) μ :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hterm_int r).smul (m : ℝ)⁻¹
  refine ⟨hint, ?_⟩
  rw [integral_smul, integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  have hterm_eq : ∀ r : Fin m, (∫ ω, g (ξ r ω) ∂μ) = ∫ x, g x ∂p := fun r ↦ by
    rw [← integral_map (hξ_meas r).aemeasurable (hg_meas.aestronglyMeasurable (μ := μ.map (ξ r))),
      hξ_law r]
  simp_rw [hterm_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- Variance reduction for an empirical average of `m ≥ 1` i.i.d. Hilbert-space random variables:
`∫ ω, ‖(m : ℝ)⁻¹ • ∑ r, g (ξ r ω) - m₀‖ ^ 2 ∂μ ≤ σ ^ 2 / m`, where `m₀ = ∫ x, g x ∂p`. -/
theorem batch_norm_sq_sub_integral_le {S H Ω : Type*} [MeasurableSpace S] {p : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : S → H} (hg_meas : StronglyMeasurable g) (hg_int : Integrable g p)
    {σ : ℝ}
    (hg_sq : Integrable (fun x ↦ ‖g x - ∫ y, g y ∂p‖ ^ 2) p)
    (hvar : (∫ x, ‖g x - ∫ y, g y ∂p‖ ^ 2 ∂p) ≤ σ ^ 2)
    {m : ℕ} (hm : 0 < m) {ξ : Fin m → Ω → S}
    (hξ_meas : ∀ r, Measurable (ξ r))
    (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ r, Measure.map (ξ r) μ = p) :
    Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - ∫ y, g y ∂p‖ ^ 2) μ ∧
      (∫ ω, ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - ∫ y, g y ∂p‖ ^ 2 ∂μ) ≤ σ ^ 2 / m := by
  let m₀ : H := ∫ y, g y ∂p
  let Y : Fin m → Ω → H := fun r ω ↦ g (ξ r ω) - m₀
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcomp_int : ∀ r, Integrable (fun ω ↦ g (ξ r ω)) μ := fun r ↦ by
    change Integrable (g ∘ ξ r) μ
    rw [← integrable_map_measure hg_meas.aestronglyMeasurable (hξ_meas r).aemeasurable, hξ_law r]
    exact hg_int
  have hY_int : ∀ r, Integrable (Y r) μ := fun r ↦ (hcomp_int r).sub (integrable_const m₀)
  have hY_mean : ∀ r, (∫ ω, Y r ω ∂μ) = 0 := fun r ↦ by
    have hcomp : (∫ ω, g (ξ r ω) ∂μ) = m₀ := by
      rw [← integral_map (hξ_meas r).aemeasurable (hg_meas.aestronglyMeasurable (μ := μ.map (ξ r))),
        hξ_law r]
    rw [integral_sub (hcomp_int r) (integrable_const m₀), hcomp, integral_const]
    simp [measureReal_def]
  have hY_sq_meas : StronglyMeasurable (fun x ↦ ‖g x - m₀‖ ^ 2) :=
    (hg_meas.sub stronglyMeasurable_const).norm.pow 2
  have hY_sq_int : ∀ r, Integrable (fun ω ↦ ‖Y r ω‖ ^ 2) μ := fun r ↦ by
    change Integrable ((fun x ↦ ‖g x - m₀‖ ^ 2) ∘ ξ r) μ
    rw [← integrable_map_measure hY_sq_meas.aestronglyMeasurable (hξ_meas r).aemeasurable, hξ_law r]
    exact hg_sq
  have hY_sq_val : ∀ r, (∫ ω, ‖Y r ω‖ ^ 2 ∂μ) ≤ σ ^ 2 := fun r ↦ by
    have heq : (∫ ω, ‖Y r ω‖ ^ 2 ∂μ) = ∫ x, ‖g x - m₀‖ ^ 2 ∂p := by
      rw [← integral_map (hξ_meas r).aemeasurable
        (hY_sq_meas.aestronglyMeasurable (μ := μ.map (ξ r))), hξ_law r]
    exact heq ▸ hvar
  have hY_cross : ∀ r s : Fin m, r ≠ s →
      Integrable (fun ω ↦ ⟪Y r ω, Y s ω⟫_ℝ) μ ∧ (∫ ω, ⟪Y r ω, Y s ω⟫_ℝ ∂μ) = 0 := by
    intro r s hrs
    have hind : IndepFun (Y r) (Y s) μ :=
      (hξ_ind.indepFun hrs).comp (hg_meas.measurable.sub_const m₀) (hg_meas.measurable.sub_const m₀)
    refine ⟨hind.integrable_bilin (hY_int r) (hY_int s) (innerSL ℝ), ?_⟩
    change (∫ ω, (innerSL ℝ (Y r ω)) (Y s ω) ∂μ) = 0
    rw [hind.integral_bilin (hY_int r) (hY_int s) (innerSL ℝ)]
    simp [hY_mean r, hY_mean s]
  have hdecomp : ∀ ω, ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - m₀‖ ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * (∑ r : Fin m, ‖Y r ω‖ ^ 2 +
        ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, ⟪Y r ω, Y s ω⟫_ℝ) := by
    intro ω
    have hdiff : (m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - m₀ =
        (m : ℝ)⁻¹ • ∑ r : Fin m, Y r ω := by
      have hsumY : (∑ r : Fin m, Y r ω) = (∑ r : Fin m, g (ξ r ω)) - (m : ℝ) • m₀ := by
        simp [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ m]
      rw [hsumY, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    have hrow : ∀ r : Fin m, ⟪Y r ω, ∑ s : Fin m, Y s ω⟫_ℝ =
        ‖Y r ω‖ ^ 2 + ∑ s ∈ Finset.univ.erase r, ⟪Y r ω, Y s ω⟫_ℝ := fun r ↦ by
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), real_inner_self_eq_norm_sq]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hint_diag : Integrable (fun ω ↦ ∑ r : Fin m, ‖Y r ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun r _ ↦ hY_sq_int r
  have hint_off : Integrable (fun ω ↦ ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, ⟪Y r ω, Y s ω⟫_ℝ) μ :=
    integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum (Finset.univ.erase r) fun s hs ↦
        (hY_cross r s (Finset.ne_of_mem_erase hs).symm).1
  have hfun_eq : (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - m₀‖ ^ 2) =
      fun ω ↦ (m : ℝ)⁻¹ ^ 2 * (∑ r : Fin m, ‖Y r ω‖ ^ 2 +
        ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, ⟪Y r ω, Y s ω⟫_ℝ) := funext hdecomp
  have hint_total : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - m₀‖ ^ 2) μ := by
    rw [hfun_eq]
    exact (hint_diag.add hint_off).const_mul ((m : ℝ)⁻¹ ^ 2)
  refine ⟨hint_total, ?_⟩
  rw [hfun_eq, integral_const_mul, integral_add hint_diag hint_off,
    integral_finsetSum Finset.univ fun r _ ↦ hY_sq_int r,
    integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum (Finset.univ.erase r) fun s hs ↦
        (hY_cross r s (Finset.ne_of_mem_erase hs).symm).1]
  have hoff_zero :
      (∑ r : Fin m, ∫ ω, ∑ s ∈ Finset.univ.erase r, ⟪Y r ω, Y s ω⟫_ℝ ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase r) fun s hs ↦
      (hY_cross r s (Finset.ne_of_mem_erase hs).symm).1]
    exact Finset.sum_eq_zero fun s hs ↦ (hY_cross r s (Finset.ne_of_mem_erase hs).symm).2
  rw [hoff_zero, add_zero]
  calc
    (m : ℝ)⁻¹ ^ 2 * ∑ r : Fin m, ∫ ω, ‖Y r ω‖ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ ^ 2 * ∑ _r : Fin m, σ ^ 2 := by
        gcongr with r
        exact hY_sq_val r
    _ = (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * σ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = σ ^ 2 / m := by
        field_simp [hm_ne]

end CalculusAndBatch

end Papers.arxiv_2210_01161
