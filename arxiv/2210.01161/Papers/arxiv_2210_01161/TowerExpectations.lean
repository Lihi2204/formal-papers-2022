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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Papers.arxiv_2210_01161.Algorithm
public import Papers.arxiv_2210_01161.Coupling
public import Papers.arxiv_2210_01161.Integrability
public import Papers.arxiv_2210_01161.Trajectory

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_01161.Preliminaries

/-!
# Conditional Expectation Identities and Delayed Local Drift Bounds

Fubini-coupled conditional expectation identities for uniform client selections and delayed
mini-batch stochastic gradients, together with the delayed local client drift recurrence
(Equations `(21)`–`(24)`) in Section `3` of Toghani and Uribe (*Unbounded Gradients in Federated
Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`).

## Main declarations

- `Papers.arxiv_2210_01161.integral_clientSel_eval`
- `Papers.arxiv_2210_01161.integral_inner_grad_batchGrad_eq`
- `Papers.arxiv_2210_01161.delayed_localIterate_drift_le`

## Source correspondence

- Uniform client selection expectation:
  `integral_clientSel_eval`.
- Delayed mini-batch unbiasedness inner-product identity:
  `integral_inner_grad_batchGrad_eq`.
- Delayed local trajectory drift recurrence (Equations `(21)`–`(24)`, `\label{eq:s6}`–
  `\label{eq:s6-2-2}`): `delayed_localIterate_drift_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section TowerExpectations

/-- Conditional expectation over uniform client selection `clientSel t k` at server round `t`. -/
theorem integral_clientSel_eval {n K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : ℕ}
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    (hcs : ∀ t k, Measurable (clientSel t k)) (t : ℕ) (k : Fin K)
    {F : Fin n → Ω → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (h_indep : ∀ i, IndepFun (clientSel t k) (F i) μ) :
    Integrable (fun ω ↦ F (clientSel t k ω) ω) μ ∧
      (∫ ω, F (clientSel t k ω) ω ∂μ) = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, F i ω ∂μ :=
  integral_uniform_select (hcs t k) (hstale.2.2.1 t k) hF_int h_indep

private lemma localTrajectory_inner_localGrad_bound {n d Q m : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    (i : Fin n) [IsProbabilityMeasure (p i)] (η : ℝ) (q : Fin Q)
    {A B : ℝ}
    (htraj : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : Fin Q → Fin m → S i ↦ ‖localIterate (ℓ i) η m v y q.1‖ ^ 2)
        (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q.1‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤ A * ‖v‖ ^ 2 + B)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : Fin Q → Fin m → S i ↦
      ⟪gradient (globalObjective n p ℓ) u,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ)
      (batchMeasure (p i) Q m) ∧
    (∫ y : Fin Q → Fin m → S i,
      ‖⟪gradient (globalObjective n p ℓ) u,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖
      ∂(batchMeasure (p i) Q m)) ≤
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (L ^ 2 * (A * ‖v‖ ^ 2 + B) +
        ‖gradient (localObjective p ℓ i) 0‖ ^ 2) := by
  let ν := batchMeasure (p i) Q m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_batchMeasure (p i) Q m
  let g₀ := gradient (localObjective p ℓ i) 0
  have hgrad_loc_meas : Measurable (gradient (localObjective p ℓ i)) :=
    (hsmooth.2.1 i).continuous_grad.measurable
  have hm_y : Measurable (fun y : Fin Q → Fin m → S i ↦
      ⟪gradient (globalObjective n p ℓ) u,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ) :=
    continuous_inner.measurable.comp
      (measurable_const.prodMk (hgrad_loc_meas.comp
        ((measurable_localIterate_uncurry hreg i η q.1).comp
          (measurable_const.prodMk measurable_id))))
  have hpt : ∀ y : Fin Q → Fin m → S i,
      ‖⟪gradient (globalObjective n p ℓ) u,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖ ≤
        (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * (L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) := by
    intro y
    set gu := gradient (globalObjective n p ℓ) u
    set w := localIterate (ℓ i) η m v y q.1
    set glw := gradient (localObjective p ℓ i) w
    rw [Real.norm_eq_abs]
    have hcs_in := abs_real_inner_le_norm gu glw
    have h2 : ‖glw‖ ^ 2 ≤ 2 * L ^ 2 * ‖w‖ ^ 2 + 2 * ‖g₀‖ ^ 2 := by
      have hsp : glw = (glw - g₀) + g₀ := by abel
      have hsq := norm_add_sq_le_of_pos (glw - g₀) g₀ zero_lt_one
      norm_num at hsq
      have hlip : ‖glw - g₀‖ ≤ L * ‖w‖ := by
        simpa [glw, g₀] using (hsmooth.2.1 i).lipschitz w 0
      have hlip_sq : ‖glw - g₀‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
        calc
          ‖glw - g₀‖ ^ 2 ≤ (L * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
          _ = L ^ 2 * ‖w‖ ^ 2 := by ring
      have hnorm_eq : ‖glw‖ ^ 2 = ‖(glw - g₀) + g₀‖ ^ 2 := congrArg (‖·‖ ^ 2) hsp
      linarith
    have ham : ‖gu‖ * ‖glw‖ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (1 / 2 : ℝ) * ‖glw‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gu‖ - ‖glw‖)]
    calc
      |⟪gu, glw⟫_ℝ| ≤ ‖gu‖ * ‖glw‖ := hcs_in
      _ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (1 / 2 : ℝ) * ‖glw‖ ^ 2 := ham
      _ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (1 / 2 : ℝ) * (2 * L ^ 2 * ‖w‖ ^ 2 + 2 * ‖g₀‖ ^ 2) := by
        gcongr
      _ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (3 / 2 : ℝ) * (L ^ 2 * ‖w‖ ^ 2 + ‖g₀‖ ^ 2) := by
        have hnn_w : 0 ≤ L ^ 2 * ‖w‖ ^ 2 := by positivity
        have hnn_g : 0 ≤ ‖g₀‖ ^ 2 := sq_nonneg _
        linarith
  obtain ⟨hint_w, hbd_w⟩ := htraj v
  have hi_w : Integrable (fun y : Fin Q → Fin m → S i ↦
      L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2) ν :=
    hint_w.const_mul (L ^ 2)
  have hi_inner : Integrable (fun y : Fin Q → Fin m → S i ↦
      L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ν :=
    hi_w.add (integrable_const (μ := ν) _)
  have hi_scaled : Integrable (fun y : Fin Q → Fin m → S i ↦
      (3 / 2 : ℝ) * (L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2)) ν :=
    hi_inner.const_mul _
  have hint_rhs : Integrable (fun y : Fin Q → Fin m → S i ↦
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2)) ν :=
    (integrable_const (μ := ν) _).add hi_scaled
  have hint_main : Integrable (fun y : Fin Q → Fin m → S i ↦
      ⟪gradient (globalObjective n p ℓ) u,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ) ν :=
    hint_rhs.mono' hm_y.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hint_main, ?_⟩
  have hint_rhs_eq : (∫ y : Fin Q → Fin m → S i,
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ∂ν) =
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (L ^ 2 * (∫ y : Fin Q → Fin m → S i,
        ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 ∂ν) + ‖g₀‖ ^ 2) := by
    rw [integral_add
        (integrable_const (μ := ν) ((1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2))
        hi_scaled,
      integral_const, integral_const_mul,
      integral_add hi_w (integrable_const (μ := ν) (‖g₀‖ ^ 2)),
      integral_const_mul, integral_const]
    simp [measureReal_def]
  calc
    (∫ y : Fin Q → Fin m → S i,
        ‖⟪gradient (globalObjective n p ℓ) u,
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖ ∂ν)
      ≤ ∫ y : Fin Q → Fin m → S i,
          (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
          (3 / 2 : ℝ) * (L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ∂ν :=
        integral_mono hint_main.norm hint_rhs hpt
    _ = (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * (L ^ 2 * (∫ y : Fin Q → Fin m → S i,
          ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 ∂ν) + ‖g₀‖ ^ 2) := hint_rhs_eq
    _ ≤ (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * (L ^ 2 * (A * ‖v‖ ^ 2 + B) + ‖g₀‖ ^ 2) := by
        gcongr

private lemma localTrajectory_inner_batchGrad_bound {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m) (η : ℝ) (q : Fin Q)
    {A B : ℝ}
    (htraj : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : Fin Q → Fin m → S i ↦ ‖localIterate (ℓ i) η m v y q.1‖ ^ 2)
        (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q.1‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤ A * ‖v‖ ^ 2 + B)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∫ y : Fin Q → Fin m → S i,
      ‖⟪gradient (globalObjective n p ℓ) u,
        gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖
      ∂(batchMeasure (p i) Q m)) ≤
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (σ ^ 2 / bmin + L ^ 2 * (A * ‖v‖ ^ 2 + B) +
        ‖gradient (localObjective p ℓ i) 0‖ ^ 2) := by
  let ν := batchMeasure (p i) Q m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_batchMeasure (p i) Q m
  let g₀ := gradient (localObjective p ℓ i) 0
  obtain ⟨hint_var, hbd_var⟩ := localTrajectory_step_variance_le hreg hvar i hQ hbmin hm η v q
  obtain ⟨hint_w, hbd_w⟩ := htraj v
  have hint_main := (localTrajectory_step_unbiased hreg hsmooth hvar i hQ hbmin hm η
    (gradient (globalObjective n p ℓ) u) v q).1
  have hpt : ∀ y : Fin Q → Fin m → S i,
      ‖⟪gradient (globalObjective n p ℓ) u,
        gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖ ≤
        (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * (‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y q.1) -
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
          L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) := by
    intro y
    set gu := gradient (globalObjective n p ℓ) u
    set w := localIterate (ℓ i) η m v y q.1
    set gbw := gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) w
    set glw := gradient (localObjective p ℓ i) w
    rw [Real.norm_eq_abs]
    have hcs_in := abs_real_inner_le_norm gu gbw
    have h3 : ‖gbw‖ ^ 2 ≤
        3 * ‖gbw - glw‖ ^ 2 + 3 * L ^ 2 * ‖w‖ ^ 2 + 3 * ‖g₀‖ ^ 2 := by
      have hsp : gbw = (gbw - glw) + (glw - g₀) + g₀ := by abel
      let vec : Fin 3 → EuclideanSpace ℝ (Fin d) := ![gbw - glw, glw - g₀, g₀]
      have hsum_v : ∑ k : Fin 3, vec k = (gbw - glw) + (glw - g₀) + g₀ := by
        simp [vec, Fin.sum_univ_three]
      have hcs3 := norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ vec
      rw [hsum_v, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hcs3
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hcs3
      have hlip : ‖glw - g₀‖ ≤ L * ‖w‖ := by
        simpa [glw, g₀] using (hsmooth.2.1 i).lipschitz w 0
      have hlip_sq : ‖glw - g₀‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
        calc
          ‖glw - g₀‖ ^ 2 ≤ (L * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
          _ = L ^ 2 * ‖w‖ ^ 2 := by ring
      have hnorm_eq : ‖gbw‖ ^ 2 = ‖(gbw - glw) + (glw - g₀) + g₀‖ ^ 2 :=
        congrArg (‖·‖ ^ 2) hsp
      calc
        ‖gbw‖ ^ 2 = ‖(gbw - glw) + (glw - g₀) + g₀‖ ^ 2 := hnorm_eq
        _ ≤ ↑3 * (‖gbw - glw‖ ^ 2 + ‖glw - g₀‖ ^ 2 + ‖g₀‖ ^ 2) := hcs3
        _ ≤ 3 * ‖gbw - glw‖ ^ 2 + 3 * L ^ 2 * ‖w‖ ^ 2 + 3 * ‖g₀‖ ^ 2 := by
          nlinarith
    have ham : ‖gu‖ * ‖gbw‖ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (1 / 2 : ℝ) * ‖gbw‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gu‖ - ‖gbw‖)]
    calc
      |⟪gu, gbw⟫_ℝ| ≤ ‖gu‖ * ‖gbw‖ := hcs_in
      _ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 + (1 / 2 : ℝ) * ‖gbw‖ ^ 2 := ham
      _ ≤ (1 / 2 : ℝ) * ‖gu‖ ^ 2 +
          (1 / 2 : ℝ) * (3 * ‖gbw - glw‖ ^ 2 + 3 * L ^ 2 * ‖w‖ ^ 2 + 3 * ‖g₀‖ ^ 2) := by
        gcongr
      _ = (1 / 2 : ℝ) * ‖gu‖ ^ 2 +
          (3 / 2 : ℝ) * (‖gbw - glw‖ ^ 2 + L ^ 2 * ‖w‖ ^ 2 + ‖g₀‖ ^ 2) := by ring
  have hi_w : Integrable (fun y : Fin Q → Fin m → S i ↦
      L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2) ν :=
    hint_w.const_mul (L ^ 2)
  have hi_12 : Integrable (fun y : Fin Q → Fin m → S i ↦
      ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
      L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2) ν :=
    hint_var.add hi_w
  have hi_123 : Integrable (fun y : Fin Q → Fin m → S i ↦
      ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
      L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ν :=
    hi_12.add (integrable_const (μ := ν) (‖g₀‖ ^ 2))
  have hi_scaled : Integrable (fun y : Fin Q → Fin m → S i ↦
      (3 / 2 : ℝ) * (‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
        L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2)) ν :=
    hi_123.const_mul (3 / 2 : ℝ)
  have hint_rhs : Integrable (fun y : Fin Q → Fin m → S i ↦
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
        L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2)) ν :=
    (integrable_const (μ := ν) ((1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2)).add
      hi_scaled
  have hint_rhs_eq : (∫ y : Fin Q → Fin m → S i,
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * (‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
        L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ∂ν) =
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
      (3 / 2 : ℝ) * ((∫ y : Fin Q → Fin m → S i,
          ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y q.1) -
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 ∂ν) +
        L ^ 2 * (∫ y : Fin Q → Fin m → S i,
          ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 ∂ν) + ‖g₀‖ ^ 2) := by
    rw [integral_add
        (integrable_const (μ := ν) ((1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2))
        hi_scaled,
      integral_const, integral_const_mul,
      integral_add hi_12 (integrable_const (μ := ν) (‖g₀‖ ^ 2)),
      integral_add hint_var hi_w,
      integral_const_mul, integral_const]
    dsimp only [ν]
    simp [measureReal_def]
  calc
    (∫ y : Fin Q → Fin m → S i,
        ‖⟪gradient (globalObjective n p ℓ) u,
          gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y q.1)⟫_ℝ‖ ∂ν)
      ≤ ∫ y : Fin Q → Fin m → S i,
          (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
          (3 / 2 : ℝ) * (‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
              (localIterate (ℓ i) η m v y q.1) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 +
            L ^ 2 * ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 + ‖g₀‖ ^ 2) ∂ν :=
        integral_mono hint_main.norm hint_rhs hpt
    _ = (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * ((∫ y : Fin Q → Fin m → S i,
            ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
              (localIterate (ℓ i) η m v y q.1) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2 ∂ν) +
          L ^ 2 * (∫ y : Fin Q → Fin m → S i,
            ‖localIterate (ℓ i) η m v y q.1‖ ^ 2 ∂ν) + ‖g₀‖ ^ 2) := hint_rhs_eq
    _ ≤ (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ) u‖ ^ 2 +
        (3 / 2 : ℝ) * (σ ^ 2 / bmin + L ^ 2 * (A * ‖v‖ ^ 2 + B) + ‖g₀‖ ^ 2) := by
        gcongr

private lemma measurable_decide_eq_nat {α : Type*} [MeasurableSpace α]
    (g : α → ℕ) (k : ℕ) (hg : Measurable g) :
    Measurable (fun a ↦ decide (g a = k)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = Set.univ := by
      ext a; cases h : decide (g a = k) <;> simp_all
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = g ⁻¹' {k} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases ha : g a = k <;> simp [ha, ht, hf]
    rw [hpre]; exact hg (measurableSet_singleton k)
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = (g ⁻¹' {k})ᶜ := by
      ext a; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      by_cases ha : g a = k <;> simp [ha, ht, hf]
    rw [hpre]; exact (hg (measurableSet_singleton k)).compl
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = ∅ := by
      ext a; cases h : decide (g a = k) <;> simp_all
    rw [hpre]; exact MeasurableSet.empty

private lemma slice_inner_grad_batchGrad_eq {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : Fin Q)
    (s₀ : Fin (t + 1)) :
    Integrable (fun ω ↦ if delay t i ω = s₀.1 then
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
      else 0) μ ∧
    Integrable (fun ω ↦ if delay t i ω = s₀.1 then
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
      else 0) μ ∧
    (∫ ω, (if delay t i ω = s₀.1 then
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
      else 0) ∂μ) =
    ∫ ω, (if delay t i ω = s₀.1 then
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
      else 0) ∂μ := by
  have hb_pos : ∀ j, 0 < b j := fun j ↦ lt_of_lt_of_le hbmin (hb j)
  have : IsProbabilityMeasure (batchMeasure (p i) Q (b i)) :=
    isProbabilityMeasure_batchMeasure (p i) Q (b i)
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have h_indep := hsamp.2.2.2.1
  have h_law := hsamp.2.2.2.2.1
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hbg := measurable_batchGradient_single (m := b i) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  have hgrad_loc_meas : Measurable (gradient (localObjective p ℓ i)) :=
    (hsmooth.2.1 i).continuous_grad.measurable
  obtain ⟨A, B, hA, hB, htraj⟩ :=
    localTrajectory_secondMoment_bound hreg hsmooth hvar i hQ hbmin (hb i) η q.1
  let g₀ := gradient (localObjective p ℓ i) 0
  have hind := indepFun_batches_at_of_le hreg hQ hb_pos hsamp η β w₀ i s₀.1 t
    (Nat.lt_succ_iff.mp s₀.2)
  have hmap := map_batches_at_eq_batchMeasure hbat h_indep h_law s₀.1 i inferInstance
  let tFin : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let X : Ω → Bool × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦
    (decide (delay t i ω = s₀.1),
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t,
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω s₀.1)
  let Y : Ω → (Fin Q → Fin (b i) → S i) := fun ω q' r ↦ batches s₀.1 i q' r ω
  have hX_meas : Measurable X :=
    (measurable_decide_eq_nat (delay t i) s₀.1 (hdel t i)).prodMk
      ((measurable_serverIterateWithout hreg b η β w₀ hcs hdel hbat i s₀.1 t).prodMk
        (measurable_serverIterateWithout hreg b η β w₀ hcs hdel hbat i s₀.1 s₀.1))
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun q' ↦ measurable_pi_iff.mpr fun r ↦ hbat s₀.1 i q' r
  have hXY : IndepFun X Y μ := by
    let pX : (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) →
        Bool × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (decide (z.2 t = s₀.1), z.1 tFin, z.1 s₀)
    have hpX_meas : Measurable pX :=
      (measurable_decide_eq_nat
        (fun z : (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) ↦ z.2 t) s₀.1
        ((measurable_pi_apply t).comp measurable_snd)).prodMk
        (((measurable_pi_apply tFin).comp measurable_fst).prodMk
          ((measurable_pi_apply s₀).comp measurable_fst))
    exact hind.comp hpX_meas measurable_id
  let Φ₁ : Bool × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (Fin Q → Fin (b i) → S i) → ℝ := fun x y ↦
    if x.1 then
      ⟪gradient (globalObjective n p ℓ) x.2.1,
        gradient (fun z ↦ batchObjective (ℓ i) (b i) z (y q))
          (localIterate (ℓ i) η (b i) x.2.2 y q.1)⟫_ℝ
    else 0
  let Φ₂ : Bool × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (Fin Q → Fin (b i) → S i) → ℝ := fun x y ↦
    if x.1 then
      ⟪gradient (globalObjective n p ℓ) x.2.1,
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i) x.2.2 y q.1)⟫_ℝ
    else 0
  have hloc_u := measurable_localIterate_uncurry (Q := Q) (m := b i) hreg i η q.1
  have hfl_set : MeasurableSet {z : (Bool × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × (Fin Q → Fin (b i) → S i) | z.1.1 = true} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton true)
  have hsub_u : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × (Fin Q → Fin (b i) → S i) ↦ z.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hsub_loc : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × (Fin Q → Fin (b i) → S i) ↦
      localIterate (ℓ i) η (b i) z.1.2.2 z.2 q.1) :=
    hloc_u.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hΦ₁_meas : StronglyMeasurable (Function.uncurry Φ₁) := by
    have hm1 : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × (Fin Q → Fin (b i) → S i) ↦
        ⟪gradient (globalObjective n p ℓ) z.1.2.1,
          gradient (fun x ↦ batchObjective (ℓ i) (b i) x (z.2 q))
            (localIterate (ℓ i) η (b i) z.1.2.2 z.2 q.1)⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hglob.continuous_grad.measurable.comp hsub_u).prodMk
          (hbg.comp (hsub_loc.prodMk ((measurable_pi_apply q).comp measurable_snd))))
    exact (Measurable.ite hfl_set hm1 measurable_const).stronglyMeasurable
  have hΦ₂_meas : StronglyMeasurable (Function.uncurry Φ₂) := by
    have hm2 : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × (Fin Q → Fin (b i) → S i) ↦
        ⟪gradient (globalObjective n p ℓ) z.1.2.1,
          gradient (localObjective p ℓ i)
            (localIterate (ℓ i) η (b i) z.1.2.2 z.2 q.1)⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hglob.continuous_grad.measurable.comp hsub_u).prodMk
          (hgrad_loc_meas.comp hsub_loc))
    exact (Measurable.ite hfl_set hm2 measurable_const).stronglyMeasurable
  have hΦ₁_norm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖Φ₁ x y‖) := hΦ₁_meas.norm
  have hΦ₂_norm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖Φ₂ x y‖) := hΦ₂_meas.norm
  have hint_y1 : ∀ x, Integrable (fun y ↦ Φ₁ x y) (batchMeasure (p i) Q (b i)) := by
    rintro ⟨fl, u, v⟩
    cases fl
    · simp [Φ₁]
    · exact (localTrajectory_step_unbiased hreg hsmooth hvar i hQ hbmin (hb i) η
        (gradient (globalObjective n p ℓ) u) v q).1
  have hloc_bound := localTrajectory_inner_localGrad_bound hreg hsmooth i η q htraj
  have hbatch_bound :=
    localTrajectory_inner_batchGrad_bound hreg hsmooth hvar i hQ hbmin (hb i) η q htraj
  have hint_y2 : ∀ x, Integrable (fun y ↦ Φ₂ x y) (batchMeasure (p i) Q (b i)) := by
    rintro ⟨fl, u, v⟩
    cases fl
    · simp [Φ₂]
    · exact (hloc_bound u v).1
  have hgu_no_int : Integrable (fun ω ↦ ‖gradient (globalObjective n p ℓ)
      (serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t)‖ ^ 2) μ := by
    have hw_no := integrable_norm_sq_serverIterateWithout hreg hsmooth hvar hQ hbmin hb
      hsamp η β w₀ i s₀.1 t
    have hw_no_m := measurable_serverIterateWithout hreg b η β w₀ hcs hdel hbat i s₀.1 t
    have hm_g : Measurable (fun ω ↦ ‖gradient (globalObjective n p ℓ)
        (serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t)‖ ^ 2) :=
      (hglob.continuous_grad.measurable.comp hw_no_m).norm.pow_const 2
    let gg₀ := gradient (globalObjective n p ℓ) 0
    have hrhs : Integrable (fun ω ↦ 2 * L ^ 2 * ‖serverIterateWithout ℓ b η β w₀ clientSel
        delay batches i s₀.1 ω t‖ ^ 2 + 2 * ‖gg₀‖ ^ 2) μ :=
      (hw_no.const_mul (2 * L ^ 2)).add (integrable_const _)
    refine hrhs.mono' hm_g.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set w := serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t
    have h2 : ‖gradient (globalObjective n p ℓ) w‖ ^ 2 ≤
        2 * ‖gradient (globalObjective n p ℓ) w - gg₀‖ ^ 2 + 2 * ‖gg₀‖ ^ 2 := by
      have h := norm_add_sq_le_of_pos (gradient (globalObjective n p ℓ) w - gg₀) gg₀ zero_lt_one
      norm_num at h
      simpa [sub_add_cancel] using h
    have hlip : ‖gradient (globalObjective n p ℓ) w - gg₀‖ ≤ L * ‖w‖ := by
      simpa [gg₀] using hglob.lipschitz w 0
    have hlip_sq : ‖gradient (globalObjective n p ℓ) w - gg₀‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
      calc
        ‖gradient (globalObjective n p ℓ) w - gg₀‖ ^ 2 ≤ (L * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = L ^ 2 * ‖w‖ ^ 2 := by ring
    linarith
  have hv_no_int : Integrable (fun ω ↦ ‖serverIterateWithout ℓ b η β w₀ clientSel delay batches
      i s₀.1 ω s₀.1‖ ^ 2) μ :=
    integrable_norm_sq_serverIterateWithout hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ i s₀.1 s₀.1
  have hint_x1 : Integrable (fun ω ↦
      ∫ y, ‖Φ₁ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) μ := by
    have hm_int : Measurable (fun ω ↦
        ∫ y, ‖Φ₁ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) :=
      hΦ₁_norm.integral_prod_right.measurable.comp hX_meas
    have hv_sc : Integrable (fun ω ↦ L ^ 2 * (A * ‖serverIterateWithout ℓ b η β w₀
        clientSel delay batches i s₀.1 ω s₀.1‖ ^ 2 + B)) μ :=
      ((hv_no_int.const_mul A).add (integrable_const (μ := μ) B)).const_mul (L ^ 2)
    have hrhs : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ)
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t)‖ ^ 2 +
        (3 / 2 : ℝ) * (σ ^ 2 / bmin + L ^ 2 * (A * ‖serverIterateWithout ℓ b η β w₀
          clientSel delay batches i s₀.1 ω s₀.1‖ ^ 2 + B) + ‖g₀‖ ^ 2)) μ :=
      (hgu_no_int.const_mul (1 / 2 : ℝ)).add
        ((((integrable_const (μ := μ) (σ ^ 2 / bmin)).add hv_sc).add
          (integrable_const (μ := μ) (‖g₀‖ ^ 2))).const_mul (3 / 2 : ℝ))
    refine hrhs.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    dsimp only [X, Φ₁]
    split_ifs
    · exact hbatch_bound _ _
    · simp only [norm_zero, integral_zero]
      have hσ0 : 0 ≤ σ ^ 2 / bmin := by positivity
      positivity
  have hint_x2 : Integrable (fun ω ↦
      ∫ y, ‖Φ₂ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) μ := by
    have hm_int : Measurable (fun ω ↦
        ∫ y, ‖Φ₂ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) :=
      hΦ₂_norm.integral_prod_right.measurable.comp hX_meas
    have hv_sc : Integrable (fun ω ↦ L ^ 2 * (A * ‖serverIterateWithout ℓ b η β w₀
        clientSel delay batches i s₀.1 ω s₀.1‖ ^ 2 + B)) μ :=
      ((hv_no_int.const_mul A).add (integrable_const (μ := μ) B)).const_mul (L ^ 2)
    have hrhs : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ)
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω t)‖ ^ 2 +
        (3 / 2 : ℝ) * (L ^ 2 * (A * ‖serverIterateWithout ℓ b η β w₀
          clientSel delay batches i s₀.1 ω s₀.1‖ ^ 2 + B) + ‖g₀‖ ^ 2)) μ :=
      (hgu_no_int.const_mul (1 / 2 : ℝ)).add
        ((hv_sc.add (integrable_const (μ := μ) (‖g₀‖ ^ 2))).const_mul (3 / 2 : ℝ))
    refine hrhs.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    dsimp only [X, Φ₂]
    split_ifs
    · exact (hloc_bound _ _).2
    · simp only [norm_zero, integral_zero]
      positivity
  have hint_1 := integrable_comp_indepFun hX_meas hY_meas hXY hmap hΦ₁_meas hint_y1 hint_x1
  have hint_2 := integrable_comp_indepFun hX_meas hY_meas hXY hmap hΦ₂_meas hint_y2 hint_x2
  have heq_1 := integral_comp_indepFun hX_meas hY_meas hXY hmap hΦ₁_meas hint_y1 hint_x1
  have heq_2 := integral_comp_indepFun hX_meas hY_meas hXY hmap hΦ₂_meas hint_y2 hint_x2
  have hcoinc1 : (fun ω ↦ Φ₁ (X ω) (Y ω)) =
      fun ω ↦ if delay t i ω = s₀.1 then
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
            (localIterate (ℓ i) η (b i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
              (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
        else 0 := by
    ext ω
    dsimp only [Φ₁, X, Y]
    by_cases hdel_eq : delay t i ω = s₀.1
    · simp only [hdel_eq, decide_true, ↓reduceIte]
      have hs1 := serverIterate_eq_serverIterateWithout_of_boundedStaleness
        ℓ b η β w₀ hstale batches i s₀.1 ω t hdel_eq t le_rfl
      have hs2 := serverIterate_eq_serverIterateWithout_of_boundedStaleness
        ℓ b η β w₀ hstale batches i s₀.1 ω t hdel_eq s₀.1 (Nat.lt_succ_iff.mp s₀.2)
      rw [hs1, hs2]
    · simp [hdel_eq]
  have hcoinc2 : (fun ω ↦ Φ₂ (X ω) (Y ω)) =
      fun ω ↦ if delay t i ω = s₀.1 then
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          gradient (localObjective p ℓ i)
            (localIterate (ℓ i) η (b i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
              (fun q' r ↦ batches s₀.1 i q' r ω) q.1)⟫_ℝ
        else 0 := by
    ext ω
    dsimp only [Φ₂, X, Y]
    by_cases hdel_eq : delay t i ω = s₀.1
    · simp only [hdel_eq, decide_true, ↓reduceIte]
      have hs1 := serverIterate_eq_serverIterateWithout_of_boundedStaleness
        ℓ b η β w₀ hstale batches i s₀.1 ω t hdel_eq t le_rfl
      have hs2 := serverIterate_eq_serverIterateWithout_of_boundedStaleness
        ℓ b η β w₀ hstale batches i s₀.1 ω t hdel_eq s₀.1 (Nat.lt_succ_iff.mp s₀.2)
      rw [hs1, hs2]
    · simp [hdel_eq]
  rw [hcoinc1] at hint_1 heq_1
  rw [hcoinc2] at hint_2 heq_2
  refine ⟨hint_1, hint_2, ?_⟩
  rw [heq_1, heq_2]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Φ₁, Φ₂]
  split_ifs
  · exact (localTrajectory_step_unbiased hreg hsmooth hvar i hQ hbmin (hb i) η
      (gradient (globalObjective n p ℓ) (X ω).2.1) (X ω).2.2 q).2
  · rfl

/-- Conditional unbiasedness of delayed mini-batch gradients inner-producted with `∇ f(w^t)`:
`𝔼[⟪∇ f(w^t), ∇ f̃_i(w_{i, q}^{\tau_i^t})⟫] = 𝔼[⟪∇ f(w^t), ∇ f_i(w_{i, q}^{\tau_i^t})⟫]`. -/
theorem integral_inner_grad_batchGrad_eq {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : Fin Q) :
    Integrable (fun ω ↦
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (fun x ↦ batchObjective (ℓ i) (b i) x
          (fun r ↦ batches (delay t i ω) i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)⟫_ℝ) μ ∧
    (∫ ω,
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (fun x ↦ batchObjective (ℓ i) (b i) x
          (fun r ↦ batches (delay t i ω) i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)⟫_ℝ ∂μ) =
    ∫ ω,
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)⟫_ℝ ∂μ := by
  let term1 : ℕ → Ω → ℝ := fun s ω ↦
    ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s i q r ω))
        (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
          (fun q' r ↦ batches s i q' r ω) q.1)⟫_ℝ
  let term2 : ℕ → Ω → ℝ := fun s ω ↦
    ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      gradient (localObjective p ℓ i)
        (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
          (fun q' r ↦ batches s i q' r ω) q.1)⟫_ℝ
  have hs_slice : ∀ s₀ : Fin (t + 1),
      Integrable (fun ω ↦ if delay t i ω = s₀.1 then term1 s₀.1 ω else 0) μ ∧
      Integrable (fun ω ↦ if delay t i ω = s₀.1 then term2 s₀.1 ω else 0) μ ∧
      (∫ ω, (if delay t i ω = s₀.1 then term1 s₀.1 ω else 0) ∂μ) =
        ∫ ω, (if delay t i ω = s₀.1 then term2 s₀.1 ω else 0) ∂μ :=
    fun s₀ ↦ slice_inner_grad_batchGrad_eq hn hreg hsmooth hvar hQ hbmin hb hstale hsamp
      η β w₀ t i q s₀
  have hsum1 : (fun ω ↦ term1 (delay t i ω) ω) =
      fun ω ↦ ∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then term1 s₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay t i (hstale.1 t i) term1)
  have hsum2 : (fun ω ↦ term2 (delay t i ω) ω) =
      fun ω ↦ ∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then term2 s₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay t i (hstale.1 t i) term2)
  have hint_all1 : Integrable (fun ω ↦ term1 (delay t i ω) ω) μ := by
    rw [hsum1]
    exact integrable_finsetSum Finset.univ fun s₀ _ ↦ (hs_slice s₀).1
  refine ⟨hint_all1, ?_⟩
  rw [hsum1, hsum2, integral_finsetSum Finset.univ fun s₀ _ ↦ (hs_slice s₀).1,
    integral_finsetSum Finset.univ fun s₀ _ ↦ (hs_slice s₀).2.1]
  exact Finset.sum_congr rfl fun s₀ _ ↦ (hs_slice s₀).2.2

private lemma geom_sum_one_add_inv_le {Q : ℕ} (hQ : 0 < Q) :
    (∑ k ∈ Finset.range Q, (1 + (Q : ℝ)⁻¹) ^ k) ≤ 2 * (Q : ℝ) := by
  let r : ℝ := 1 + (Q : ℝ)⁻¹
  have htel : ∀ M : ℕ, (r - 1) * (∑ k ∈ Finset.range M, r ^ k) = r ^ M - 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hr1 : r - 1 = (Q : ℝ)⁻¹ := by simp [r]
  have hsum_eq : (∑ k ∈ Finset.range Q, r ^ k) = (Q : ℝ) * (r ^ Q - 1) := by
    have h := htel Q
    rw [hr1] at h
    calc
      (∑ k ∈ Finset.range Q, r ^ k)
        = (Q : ℝ) * ((Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, r ^ k) := by
          rw [← mul_assoc, mul_inv_cancel₀ hQne, one_mul]
      _ = (Q : ℝ) * (r ^ Q - 1) := by rw [h]
  rw [hsum_eq]
  have hexp := one_add_inv_pow_sub_one_le_two hQ
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  nlinarith

private lemma localTrajectory_drift_le {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m) {η : ℝ}
    (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ q ≤ Q,
      Integrable (fun y : Fin Q → Fin m → S i ↦
        ‖localIterate (ℓ i) η m v y q - v‖ ^ 2) (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤
        2 * (Q : ℝ) * (4 * (1 + 2 * (Q : ℝ)) * η ^ 2 *
          (σ ^ 2 / bmin +
            ‖gradient (localObjective p ℓ i) v - gradient (globalObjective n p ℓ) v‖ ^ 2 +
            ‖gradient (globalObjective n p ℓ) v‖ ^ 2)) := by
  let ν := batchMeasure (p i) Q m
  have : IsProbabilityMeasure ν := isProbabilityMeasure_batchMeasure (p i) Q m
  let R : ℝ := 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 *
    (σ ^ 2 / bmin +
      ‖gradient (localObjective p ℓ i) v - gradient (globalObjective n p ℓ) v‖ ^ 2 +
      ‖gradient (globalObjective n p ℓ) v‖ ^ 2)
  have hR0 : 0 ≤ R := by
    have hσ : 0 ≤ σ ^ 2 / bmin := by positivity
    positivity
  let r : ℝ := 1 + (Q : ℝ)⁻¹
  have hrec : ∀ q ≤ Q,
      Integrable (fun y : Fin Q → Fin m → S i ↦
        ‖localIterate (ℓ i) η m v y q - v‖ ^ 2) ν ∧
      (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) ≤
        R * ∑ k ∈ Finset.range q, r ^ k := by
    intro q
    induction q with
    | zero =>
      intro _
      simp
    | succ q ih =>
      intro hq_succ
      have hq_lt : q < Q := hq_succ
      obtain ⟨hint_q, hbd_q⟩ := ih (Nat.le_of_lt hq_lt)
      let qFin : Fin Q := ⟨q, hq_lt⟩
      obtain ⟨hint_var, hbd_var⟩ :=
        localTrajectory_step_variance_le hreg hvar i hQ hbmin hm η v qFin
      change Integrable (fun y : Fin Q → Fin m → S i ↦
          ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin)) (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2) ν at hint_var
      change (∫ y : Fin Q → Fin m → S i,
          ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin)) (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 ∂ν) ≤
          σ ^ 2 / bmin at hbd_var
      have hmeas_next : Measurable (fun y : Fin Q → Fin m → S i ↦
          ‖localIterate (ℓ i) η m v y (q + 1) - v‖ ^ 2) :=
        (((measurable_localIterate_uncurry (Q := Q) (m := m) hreg i η (q + 1)).comp
          (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2
      have hpoint : ∀ y : Fin Q → Fin m → S i,
          ‖localIterate (ℓ i) η m v y (q + 1) - v‖ ^ 2 ≤
            (1 + (2 * (Q : ℝ))⁻¹ + 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2) *
              ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 +
            4 * (1 + 2 * (Q : ℝ)) * η ^ 2 *
              ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
                  (localIterate (ℓ i) η m v y q) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 +
            4 * (1 + 2 * (Q : ℝ)) * η ^ 2 *
              (‖gradient (localObjective p ℓ i) v - gradient (globalObjective n p ℓ) v‖ ^ 2 +
                ‖gradient (globalObjective n p ℓ) v‖ ^ 2) := by
        intro y
        set u := localIterate (ℓ i) η m v y q
        set gb := gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin)) u
        set glu := gradient (localObjective p ℓ i) u
        set glv := gradient (localObjective p ℓ i) v
        set ggv := gradient (globalObjective n p ℓ) v
        have hstep_eq : localIterate (ℓ i) η m v y (q + 1) - v =
            (u - v) + ((-η • (gb - glu)) + (-η • (glu - glv)) +
              (-η • (glv - ggv)) + (-η • ggv)) := by
          rw [localIterate_succ]
          simp only [hq_lt, ↓reduceDIte]
          change (u - η • gb) - v = (u - v) + ((-η • (gb - glu)) + (-η • (glu - glv)) +
            (-η • (glv - ggv)) + (-η • ggv))
          simp only [neg_smul, smul_sub]
          abel
        rw [hstep_eq]
        have hα : (0 : ℝ) < (2 * (Q : ℝ))⁻¹ := by positivity
        have hy := norm_add_sq_le_of_pos (u - v)
          ((-η • (gb - glu)) + (-η • (glu - glv)) + (-η • (glv - ggv)) + (-η • ggv)) hα
        rw [inv_inv] at hy
        have h4 := norm_four_add_sq_le
          (-η • (gb - glu)) (-η • (glu - glv)) (-η • (glv - ggv)) (-η • ggv)
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h4
        have hlip : ‖glu - glv‖ ≤ L * ‖u - v‖ := (hsmooth.2.1 i).lipschitz u v
        have hlip_sq : ‖glu - glv‖ ^ 2 ≤ L ^ 2 * ‖u - v‖ ^ 2 := by
          calc
            ‖glu - glv‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlip 2
            _ = L ^ 2 * ‖u - v‖ ^ 2 := by ring
        have hquad_u : (1 + 2 * (Q : ℝ)) * (4 * (η ^ 2 * ‖glu - glv‖ ^ 2)) ≤
            4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 * ‖u - v‖ ^ 2 := by
          calc
            (1 + 2 * (Q : ℝ)) * (4 * (η ^ 2 * ‖glu - glv‖ ^ 2))
              = 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * ‖glu - glv‖ ^ 2 := by ring
            _ ≤ 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * (L ^ 2 * ‖u - v‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hlip_sq (by positivity)
            _ = 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 * ‖u - v‖ ^ 2 := by ring
        have h4' : (1 + 2 * (Q : ℝ)) *
            ‖-η • (gb - glu) + -η • (glu - glv) + -η • (glv - ggv) + -η • ggv‖ ^ 2 ≤
            (1 + 2 * (Q : ℝ)) * (4 * (η ^ 2 * ‖gb - glu‖ ^ 2 + η ^ 2 * ‖glu - glv‖ ^ 2 +
              η ^ 2 * ‖glv - ggv‖ ^ 2 + η ^ 2 * ‖ggv‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      set c₁ : ℝ := 1 + (2 * (Q : ℝ))⁻¹ + 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2
      set c₂ : ℝ := 4 * (1 + 2 * (Q : ℝ)) * η ^ 2
      set c₃ : ℝ := c₂ *
        (‖gradient (localObjective p ℓ i) v - gradient (globalObjective n p ℓ) v‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ) v‖ ^ 2)
      have hi1 : Integrable (fun y : Fin Q → Fin m → S i ↦
          c₁ * ‖localIterate (ℓ i) η m v y q - v‖ ^ 2) ν :=
        hint_q.const_mul c₁
      have hi2 : Integrable (fun y : Fin Q → Fin m → S i ↦
          c₂ * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
              (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2) ν :=
        hint_var.const_mul c₂
      have hi12 : Integrable (fun y : Fin Q → Fin m → S i ↦
          c₁ * ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 +
          c₂ * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
              (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2) ν :=
        hi1.add hi2
      have hint_rhs : Integrable (fun y : Fin Q → Fin m → S i ↦
          c₁ * ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 +
          c₂ * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
              (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 + c₃) ν :=
        hi12.add (integrable_const (μ := ν) c₃)
      have hint_next : Integrable (fun y : Fin Q → Fin m → S i ↦
          ‖localIterate (ℓ i) η m v y (q + 1) - v‖ ^ 2) ν := by
        refine hint_rhs.mono' hmeas_next.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpoint y
      refine ⟨hint_next, ?_⟩
      have hint_eq : (∫ y : Fin Q → Fin m → S i,
          c₁ * ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 +
          c₂ * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
              (localIterate (ℓ i) η m v y q) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 + c₃ ∂ν) =
          c₁ * (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) +
          c₂ * (∫ y : Fin Q → Fin m → S i,
            ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
                (localIterate (ℓ i) η m v y q) -
              gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 ∂ν) + c₃ := by
        rw [integral_add hi12 (integrable_const (μ := ν) c₃), integral_add hi1 hi2,
          integral_const_mul, integral_const_mul, integral_const]
        simp [measureReal_def]
      have hcoef : c₁ ≤ r := by
        have h12 : (2 * (Q : ℝ))⁻¹ + (2 * (Q : ℝ))⁻¹ = (Q : ℝ)⁻¹ := by ring
        dsimp only [c₁, r]
        linarith
      have hint_nn : 0 ≤ ∫ y : Fin Q → Fin m → S i,
          ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hr0 : 0 ≤ r := by positivity
      calc
        (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y (q + 1) - v‖ ^ 2 ∂ν)
          ≤ ∫ y : Fin Q → Fin m → S i,
              c₁ * ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 +
              c₂ * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
                  (localIterate (ℓ i) η m v y q) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 + c₃ ∂ν :=
            integral_mono hint_next hint_rhs hpoint
        _ = c₁ * (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) +
            c₂ * (∫ y : Fin Q → Fin m → S i,
              ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
                  (localIterate (ℓ i) η m v y q) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 ∂ν) +
            c₃ := hint_eq
        _ ≤ r * (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) +
            c₂ * (σ ^ 2 / bmin) + c₃ := by
            have h1 : c₁ * (∫ y : Fin Q → Fin m → S i,
                ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) ≤
                r * (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν) :=
              mul_le_mul_of_nonneg_right hcoef hint_nn
            have h2 : c₂ * (∫ y : Fin Q → Fin m → S i,
                ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y qFin))
                    (localIterate (ℓ i) η m v y q) -
                  gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q)‖ ^ 2 ∂ν) ≤
                c₂ * (σ ^ 2 / bmin) :=
              mul_le_mul_of_nonneg_left hbd_var (by positivity)
            linarith
        _ ≤ r * (R * ∑ k ∈ Finset.range q, r ^ k) + R := by
            have h1 := mul_le_mul_of_nonneg_left hbd_q hr0
            have hR_eq : c₂ * (σ ^ 2 / bmin) + c₃ = R := by
              dsimp only [c₂, c₃, R]
              ring
            linarith
        _ = R * ∑ k ∈ Finset.range (q + 1), r ^ k := by
            rw [Finset.sum_range_succ', mul_add, pow_zero, mul_one,
              Finset.mul_sum, Finset.mul_sum]
            have hsum_k : (∑ k ∈ Finset.range q, r * (R * r ^ k)) =
                ∑ k ∈ Finset.range q, R * r ^ (k + 1) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsum_k, ← Finset.mul_sum]
  intro q hq
  obtain ⟨hint_q, hbd_q⟩ := hrec q hq
  refine ⟨hint_q, ?_⟩
  have hsum_mono : (∑ k ∈ Finset.range q, r ^ k) ≤ ∑ k ∈ Finset.range Q, r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun _ _ _ ↦ by positivity
  have hgeom : (∑ k ∈ Finset.range Q, r ^ k) ≤ 2 * (Q : ℝ) :=
    geom_sum_one_add_inv_le hQ
  calc
    (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y q - v‖ ^ 2 ∂ν)
      ≤ R * ∑ k ∈ Finset.range q, r ^ k := hbd_q
    _ ≤ R * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left (hsum_mono.trans hgeom) hR0
    _ = 2 * (Q : ℝ) * R := by ring

private lemma slice_delayed_localIterate_drift_le {n d Q K bmin : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η : ℝ} (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) (i : Fin n) (q : ℕ) (hq : q ≤ Q)
    (hu_int : ∀ u : ℕ,
      Integrable (fun ω ↦
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ ∧
      Integrable (fun ω ↦
        ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ)
    (u₀ : Fin (s + 1)) :
    let C : ℝ := 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2
    Integrable (fun ω ↦ if delay s i ω = u₀.1 then
      ‖localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)
          (fun q' r ↦ batches u₀.1 i q' r ω) q -
        serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1‖ ^ 2
      else 0) μ ∧
    Integrable (fun ω ↦ if delay s i ω = u₀.1 then
      C * (σ ^ 2 / bmin +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
        ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)
      else 0) μ ∧
    (∫ ω, (if delay s i ω = u₀.1 then
      ‖localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)
          (fun q' r ↦ batches u₀.1 i q' r ω) q -
        serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1‖ ^ 2
      else 0) ∂μ) ≤
      ∫ ω, (if delay s i ω = u₀.1 then
        C * (σ ^ 2 / bmin +
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)
        else 0) ∂μ := by
  intro C
  have hb_pos : ∀ j, 0 < b j := fun j ↦ lt_of_lt_of_le hbmin (hb j)
  have : IsProbabilityMeasure (batchMeasure (p i) Q (b i)) :=
    isProbabilityMeasure_batchMeasure (p i) Q (b i)
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have h_indep := hsamp.2.2.2.1
  have h_law := hsamp.2.2.2.2.1
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hind := indepFun_batches_at_of_le hreg hQ hb_pos hsamp η β w₀ i u₀.1 u₀.1 le_rfl
  have hmap := map_batches_at_eq_batchMeasure hbat h_indep h_law u₀.1 i inferInstance
  let X : Ω → Bool × EuclideanSpace ℝ (Fin d) := fun ω ↦
    (decide (delay s i ω = u₀.1),
      serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)
  let Y : Ω → (Fin Q → Fin (b i) → S i) := fun ω q' r ↦ batches u₀.1 i q' r ω
  have hX_meas : Measurable X :=
    (measurable_decide_eq_nat (delay s i) u₀.1 (hdel s i)).prodMk
      (measurable_serverIterate hreg b η β w₀ hcs hdel hbat u₀.1)
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun q' ↦ measurable_pi_iff.mpr fun r ↦ hbat u₀.1 i q' r
  have hXY : IndepFun X Y μ := by
    let pX : (Fin (u₀.1 + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) →
        Bool × EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (decide (z.2 s = u₀.1), z.1 ⟨u₀.1, Nat.lt_succ_self u₀.1⟩)
    have hpX_meas : Measurable pX :=
      (measurable_decide_eq_nat
        (fun z : (Fin (u₀.1 + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) ↦ z.2 s) u₀.1
        ((measurable_pi_apply s).comp measurable_snd)).prodMk
        ((measurable_pi_apply (⟨u₀.1, Nat.lt_succ_self u₀.1⟩ : Fin (u₀.1 + 1))).comp
          measurable_fst)
    have hcomp : pX ∘ (fun ω ↦ (fun r : Fin (u₀.1 + 1) ↦
        serverIterateWithout ℓ b η β w₀ clientSel delay batches i u₀.1 ω r.1,
        fun t ↦ delay t i ω)) = X := by
      refine funext fun ω ↦ Prod.ext rfl ?_
      dsimp only [pX, X, Function.comp_apply]
      exact (serverIterate_eq_serverIterateWithout_of_le ℓ b η β w₀ clientSel delay
        batches i u₀.1 ω u₀.1 le_rfl).symm
    rw [← hcomp]
    exact hind.comp hpX_meas measurable_id
  let Φ : Bool × EuclideanSpace ℝ (Fin d) → (Fin Q → Fin (b i) → S i) → ℝ :=
    fun x y ↦ if x.1 then ‖localIterate (ℓ i) η (b i) x.2 y q - x.2‖ ^ 2 else 0
  let G : Bool × EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    if x.1 then C * (σ ^ 2 / bmin +
      ‖gradient (localObjective p ℓ i) x.2 - gradient (globalObjective n p ℓ) x.2‖ ^ 2 +
      ‖gradient (globalObjective n p ℓ) x.2‖ ^ 2) else 0
  have hloc_u := measurable_localIterate_uncurry (Q := Q) (m := b i) hreg i η q
  have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) := by
    have hfl : MeasurableSet {z : (Bool × EuclideanSpace ℝ (Fin d)) ×
        (Fin Q → Fin (b i) → S i) | z.1.1 = true} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton true)
    have hterm : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d)) ×
        (Fin Q → Fin (b i) → S i) ↦
        ‖localIterate (ℓ i) η (b i) z.1.2 z.2 q - z.1.2‖ ^ 2) :=
      ((hloc_u.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
        (measurable_snd.comp measurable_fst)).norm.pow_const 2
    exact (Measurable.ite hfl hterm measurable_const).stronglyMeasurable
  have hΦ_norm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖Φ x y‖) := hΦ_meas.norm
  have hint_y : ∀ x, Integrable (fun y ↦ Φ x y) (batchMeasure (p i) Q (b i)) := by
    rintro ⟨fl, v⟩
    cases fl
    · simp [Φ]
    · exact (localTrajectory_drift_le hreg hsmooth hvar i hQ hbmin (hb i) hstep v q hq).1
  have hbd_y : ∀ x, (∫ y, Φ x y ∂(batchMeasure (p i) Q (b i))) ≤ G x := by
    rintro ⟨fl, v⟩
    cases fl
    · simp [Φ, G]
    · have hle := (localTrajectory_drift_le hreg hsmooth hvar i hQ hbmin (hb i) hstep v q hq).2
      have hC : C = 2 * (Q : ℝ) * (4 * (1 + 2 * (Q : ℝ)) * η ^ 2) := by
        dsimp [C]; ring
      dsimp only [Φ, G]
      rw [hC, mul_assoc]
      exact hle
  have hint_rhs_slice : Integrable (fun ω ↦
      if delay s i ω = u₀.1 then
        C * (σ ^ 2 / bmin +
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)
      else 0) μ := by
    have hfull : Integrable (fun ω ↦
        C * (σ ^ 2 / bmin +
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)) μ :=
      (((integrable_const _).add (hu_int u₀.1).1).add (hu_int u₀.1).2).const_mul C
    have h := hfull.indicator (@hdel s i {u₀.1} (measurableSet_singleton u₀.1))
    have heq : (delay s i ⁻¹' {u₀.1}).indicator (fun ω ↦
        C * (σ ^ 2 / bmin +
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)) =
        fun ω ↦ if delay s i ω = u₀.1 then
          C * (σ ^ 2 / bmin +
            ‖gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
            ‖gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)
        else 0 :=
      funext fun ω ↦ by by_cases hω : delay s i ω = u₀.1 <;> simp [hω]
    exact heq ▸ h
  have hGX_eq : (fun ω ↦ G (X ω)) = fun ω ↦ if delay s i ω = u₀.1 then
      C * (σ ^ 2 / bmin +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 +
        ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2)
      else 0 := by
    ext ω
    dsimp only [G, X]
    by_cases hdel_eq : delay s i ω = u₀.1
    · simp [hdel_eq]
    · simp [hdel_eq]
  have hint_GX : Integrable (fun ω ↦ G (X ω)) μ := hGX_eq ▸ hint_rhs_slice
  have hint_x : Integrable (fun ω ↦
      ∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) μ := by
    have hm_int : Measurable (fun ω ↦
        ∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) :=
      hΦ_norm.integral_prod_right.measurable.comp hX_meas
    refine hint_GX.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : ∀ y, 0 ≤ Φ (X ω) y := fun y ↦ by dsimp [Φ]; split_ifs <;> positivity
    have hint_eq : (∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) =
        ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i)) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
    exact hbd_y (X ω)
  have hcoinc : (fun ω ↦ Φ (X ω) (Y ω)) =
      fun ω ↦ if delay s i ω = u₀.1 then
        ‖localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)
            (fun q' r ↦ batches u₀.1 i q' r ω) q -
          serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1‖ ^ 2
        else 0 := by
    ext ω
    dsimp only [Φ, X, Y]
    by_cases hdel_eq : delay s i ω = u₀.1
    · simp [hdel_eq]
    · simp [hdel_eq]
  have hint_comp := integrable_comp_indepFun hX_meas hY_meas hXY hmap hΦ_meas hint_y hint_x
  have hint_eq := integral_comp_indepFun hX_meas hY_meas hXY hmap hΦ_meas hint_y hint_x
  rw [hcoinc] at hint_comp hint_eq
  refine ⟨hint_comp, hint_rhs_slice, ?_⟩
  rw [hint_eq, ← hGX_eq]
  have hint_outer : Integrable (fun ω ↦ ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i))) μ := by
    have hm_int : Measurable (fun ω ↦
        ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i))) :=
      hΦ_meas.integral_prod_right.measurable.comp hX_meas
    refine hint_GX.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : ∀ y, 0 ≤ Φ (X ω) y := fun y ↦ by dsimp [Φ]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (integral_nonneg hnn)]
    exact hbd_y (X ω)
  exact integral_mono hint_outer hint_GX fun ω ↦ hbd_y (X ω)

/-- Delayed local client trajectory drift bound `𝔼‖w_{i, q}^{\tau_i^s} - w^{\tau_i^s}‖^2` for all
`s : ℕ`, `i : Fin n`, and `q ≤ Q`. -/
theorem delayed_localIterate_drift_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η : ℝ} (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) (i : Fin n) (q : ℕ) (hq : q ≤ Q) :
    Integrable (fun ω ↦
      ‖localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))
          (fun q' r ↦ batches (delay s i ω) i q' r ω) q -
        serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)‖ ^ 2) μ ∧
    (∫ ω,
      ‖localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))
          (fun q' r ↦ batches (delay s i ω) i q' r ω) q -
        serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)‖ ^ 2 ∂μ) ≤
      8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 *
        (σ ^ 2 / bmin +
          (∫ ω, ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ) +
          (∫ ω, ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ)) := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  let C : ℝ := 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2
  let drift : ℕ → Ω → ℝ := fun u ω ↦
    ‖localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω u)
        (fun q' r ↦ batches u i q' r ω) q -
      serverIterate ℓ b η β w₀ clientSel delay batches ω u‖ ^ 2
  let rhsTerm : ℕ → Ω → ℝ := fun u ω ↦
    C * (σ ^ 2 / bmin +
      ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 +
      ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2)
  have hu_int : ∀ u : ℕ,
      Integrable (fun ω ↦
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ ∧
      Integrable (fun ω ↦
        ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ := by
    intro u
    have hg := integrable_norm_sq_grad_globalObjective hn hreg hsmooth hvar hQ hbmin hb hsamp
      η β w₀ u
    have hl := integrable_norm_sq_grad_localObjective hreg hsmooth hvar hQ hbmin hb hsamp
      η β w₀ i u
    refine ⟨?_, hg⟩
    have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat u
    have hm : Measurable (fun ω ↦
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) :=
      (((hsmooth.2.1 i).continuous_grad.measurable.comp hw_meas).sub
        (hglob.continuous_grad.measurable.comp hw_meas)).norm.pow_const 2
    have hrhs : Integrable (fun ω ↦
        2 * ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 +
        2 * ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ :=
      (hl.const_mul 2).add (hg.const_mul 2)
    refine hrhs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have h2 := norm_add_sq_le_of_pos
      (gradient (localObjective p ℓ i) (serverIterate ℓ b η β w₀ clientSel delay batches ω u))
      (-gradient (globalObjective n p ℓ) (serverIterate ℓ b η β w₀ clientSel delay batches ω u))
      zero_lt_one
    norm_num at h2
    simpa [norm_neg] using h2
  have hs_slice : ∀ u₀ : Fin (s + 1),
      Integrable (fun ω ↦ if delay s i ω = u₀.1 then drift u₀.1 ω else 0) μ ∧
      Integrable (fun ω ↦ if delay s i ω = u₀.1 then rhsTerm u₀.1 ω else 0) μ ∧
      (∫ ω, (if delay s i ω = u₀.1 then drift u₀.1 ω else 0) ∂μ) ≤
        ∫ ω, (if delay s i ω = u₀.1 then rhsTerm u₀.1 ω else 0) ∂μ :=
    fun u₀ ↦ slice_delayed_localIterate_drift_le hn hreg hsmooth hvar hQ hbmin hb hsamp
      hstep β w₀ s i q hq hu_int u₀
  have hsum_drift : (fun ω ↦ drift (delay s i ω) ω) =
      fun ω ↦ ∑ u₀ : Fin (s + 1), if delay s i ω = u₀.1 then drift u₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay s i (hstale.1 s i) drift)
  have hsum_rhs : (fun ω ↦ rhsTerm (delay s i ω) ω) =
      fun ω ↦ ∑ u₀ : Fin (s + 1), if delay s i ω = u₀.1 then rhsTerm u₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay s i (hstale.1 s i) rhsTerm)
  have hint_drift : Integrable (fun ω ↦ drift (delay s i ω) ω) μ := by
    rw [hsum_drift]
    exact integrable_finsetSum Finset.univ fun u₀ _ ↦ (hs_slice u₀).1
  have hint_rhs_all : Integrable (fun ω ↦ rhsTerm (delay s i ω) ω) μ := by
    rw [hsum_rhs]
    exact integrable_finsetSum Finset.univ fun u₀ _ ↦ (hs_slice u₀).2.1
  have hhet_del : Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2) μ := by
    have hsum_h : (fun ω ↦ ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2) =
        fun ω ↦ ∑ u₀ : Fin (s + 1), if delay s i ω = u₀.1 then
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 else 0 :=
      funext (sum_fin_succ_ite_delay_eq delay s i (hstale.1 s i) fun u ω ↦
        ‖gradient (localObjective p ℓ i) (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2)
    rw [hsum_h]
    refine integrable_finsetSum Finset.univ fun u₀ _ ↦ ?_
    have h := (hu_int u₀.1).1.indicator (@hdel s i {u₀.1} (measurableSet_singleton u₀.1))
    have heq : (delay s i ⁻¹' {u₀.1}).indicator (fun ω ↦
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2) =
        fun ω ↦ if delay s i ω = u₀.1 then
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2
        else 0 :=
      funext fun ω ↦ by by_cases hω : delay s i ω = u₀.1 <;> simp [hω]
    exact heq ▸ h
  have hgrad_del : Integrable (fun ω ↦
      ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2) μ := by
    have hsum_g : (fun ω ↦ ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2) =
        fun ω ↦ ∑ u₀ : Fin (s + 1), if delay s i ω = u₀.1 then
          ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2 else 0 :=
      funext (sum_fin_succ_ite_delay_eq delay s i (hstale.1 s i) fun u ω ↦
        ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2)
    rw [hsum_g]
    refine integrable_finsetSum Finset.univ fun u₀ _ ↦ ?_
    have h := (hu_int u₀.1).2.indicator (@hdel s i {u₀.1} (measurableSet_singleton u₀.1))
    have heq : (delay s i ⁻¹' {u₀.1}).indicator (fun ω ↦
        ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2) =
        fun ω ↦ if delay s i ω = u₀.1 then
          ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u₀.1)‖ ^ 2
        else 0 :=
      funext fun ω ↦ by by_cases hω : delay s i ω = u₀.1 <;> simp [hω]
    exact heq ▸ h
  refine ⟨hint_drift, ?_⟩
  have hrhs_eq : (∫ ω, rhsTerm (delay s i ω) ω ∂μ) =
      C * (σ ^ 2 / bmin +
        (∫ ω, ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ) +
        (∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ)) := by
    dsimp only [rhsTerm]
    have h12 : Integrable (fun ω ↦ σ ^ 2 / bmin +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2) μ :=
      (integrable_const (μ := μ) _).add hhet_del
    rw [integral_const_mul, integral_add h12 hgrad_del,
      integral_add (integrable_const (μ := μ) _) hhet_del, integral_const]
    simp [measureReal_def]
  calc
    (∫ ω, drift (delay s i ω) ω ∂μ)
      = ∑ u₀ : Fin (s + 1), ∫ ω, (if delay s i ω = u₀.1 then drift u₀.1 ω else 0) ∂μ := by
          rw [hsum_drift, integral_finsetSum Finset.univ fun u₀ _ ↦ (hs_slice u₀).1]
    _ ≤ ∑ u₀ : Fin (s + 1), ∫ ω, (if delay s i ω = u₀.1 then rhsTerm u₀.1 ω else 0) ∂μ :=
          Finset.sum_le_sum fun u₀ _ ↦ (hs_slice u₀).2.2
    _ = ∫ ω, rhsTerm (delay s i ω) ω ∂μ := by
          rw [hsum_rhs, integral_finsetSum Finset.univ fun u₀ _ ↦ (hs_slice u₀).2.1]
    _ = C * (σ ^ 2 / bmin +
          (∫ ω, ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω)) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ) +
          (∫ ω, ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s i ω))‖ ^ 2 ∂μ)) :=
        hrhs_eq

end TowerExpectations

end Papers.arxiv_2210_01161
