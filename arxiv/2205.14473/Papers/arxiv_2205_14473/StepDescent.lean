module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.Errata
public import Papers.arxiv_2205_14473.UpdateBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Efficient-Adam: Conditional Step Sizes and One-Step Descent (`arXiv:2205.14473v1`)

Filtration-adapted conditional second moments, effective step sizes, one-step $L$-smoothness
virtual-iterate descent, repaired cumulative virtual-descent drift bounds, and uniform-pick
expected squared gradient norm bounds for Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo,
*"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`).

## Main declarations

- **Conditional second moment & effective step size (`Notation 1`)**: `adamCondSecondMoment`,
  `adamCondSecondMoment_nonneg`, `adamCondSecondMoment_ae_eq`, `adamCondSecondMoment_ae_le`,
  `stronglyMeasurable_adamCondSecondMoment`, `adamCondVHat`, `adamCondVHat_pos`,
  `stronglyMeasurable_adamCondVHat`, `sum_adamCondVHat_ae_le`, `adamCondEtaHat`,
  `adamCondEtaHat_nonneg`, `stronglyMeasurable_adamCondEtaHat`.
- **One-step $L$-smoothness descent**: `virtualHat_descent_le_of_quant`,
  `expected_virtualHat_descent_le_of_quant`, `expected_virtualHat_descent_le`.
- **Cumulative drift bound (Repaired Lemma 7)**: `sum_adamNotationMt_le_of_quant`,
  `sum_adamNotationMt_le`.
- **Uniform-pick expected squared gradient norm bound (Lemma 8)**:
  `expected_grad_norm_sq_uniform_le`.

## Source correspondence

- `texfiles/supplementary_proof.tex`: Appendix A Notation `\ref{notation-thm1}`,
  Repaired Lemma `\ref{Mtmulbit}`, Lemma `\ref{multitau}`, and the one-step descent estimate
  in the proof of Theorem `\ref{complexity-quantization}`.

## Formalization Notes

See `Papers/arxiv_2205_14473/Errata.lean` regarding the repaired `(2 - δ_s)` factor on the
quantizer bias term in Lemma `\ref{Mtmulbit}`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Internal Truncation and Summation Helpers -/

/-- Constant discrete-time filtration on a measurable space. -/
def constFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω) : Filtration ℕ mΩ where
  seq _ := mΩ
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

/-- Horizon-truncated stochastic gradient sequence zeroed out at step indices `k ≥ T`. -/
def truncGrad {d N : ℕ} (T : ℕ)
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
  fun k i ↦ if k < T then g k i else 0

@[simp] theorem truncGrad_apply {d N : ℕ} (T : ℕ)
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin N) :
    truncGrad T g k i = if k < T then g k i else 0 := rfl

lemma efficientAdamRun_truncGrad_eq {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {t : ℕ} :
    ∀ s ≤ t,
      efficientAdamRun x₁ α β θ eps T Q_s Q_w (truncGrad t g) s =
        efficientAdamRun x₁ α β θ eps T Q_s Q_w g s := by
  intro s hs
  induction s with
  | zero => simp [efficientAdamRun_zero]
  | succ s ih =>
    rw [efficientAdamRun_succ, efficientAdamRun_succ, ih (Nat.le_of_succ_le hs)]
    have hs_lt : s < t := hs
    rw [show truncGrad t g s = g s from by ext i j; simp [truncGrad, hs_lt]]

lemma measurable_efficientAdamState_lt {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hg_meas : ∀ k < t, ∀ i, StronglyMeasurable[ℱ (k + 1)] (g k i))
    {s : ℕ} (hs : s ≤ t) :
    Measurable[ℱ s]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).x) ∧
      Measurable[ℱ s]
        (fun ω ↦
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).eServer) ∧
      (∀ i, Measurable[ℱ s]
        (fun ω ↦
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).eWorker i)) ∧
      (∀ i j, Measurable[ℱ s]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).m i j)) ∧
      (∀ i j, Measurable[ℱ s]
        (fun ω ↦
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).v i j)) := by
  let gT : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k i ω ↦ truncGrad t (fun m i' ↦ g m i' ω) k i
  have hgT_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (gT k i) := fun k i ↦ by
    by_cases hk : k < t
    · convert hg_meas k hk i using 2 with ω; simp [gT, truncGrad, hk]
    · convert (stronglyMeasurable_const :
          StronglyMeasurable[ℱ (k + 1)] (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))))
        using 2 with ω; simp [gT, truncGrad, hk]
  have hrun : ∀ ω,
      efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) s =
        efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s :=
    fun ω ↦ efficientAdamRun_truncGrad_eq x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s hs
  simpa [hrun] using measurable_efficientAdamState ℱ x₁ α β θ eps T hQs_meas hQw_meas gT hgT_meas s

lemma measurable_adamDelta_lt {Ω : Type*} [MeasureSpace Ω]
    {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t < T)
    (hg_meas : ∀ k < T, ∀ i, Measurable (g k i)) (i : Fin N) :
    Measurable fun ω ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i := by
  have hst := measurable_efficientAdamState_lt (constFiltration inferInstance)
    x₁ α β θ eps T hQs_meas hQw_meas g
    (fun k hk i' ↦ (hg_meas k hk i').stronglyMeasurable) ht
  simp_rw [adamDelta_def]
  exact measurable_vecOfFn fun j ↦
    (measurable_const.mul (hst.2.2.2.1 i j)).div (hst.2.2.2.2 i j).sqrt

/-! ### Conditional Second Moment and Effective Step Size (`Notation 1`) -/

/-- Nonnegative conditional second moment `σ_{t,i,j}^2 = max 0 (𝔼[(g_t^(i)_j)^2 | ℱ_t])`. -/
noncomputable def adamCondSecondMoment {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) : ℝ :=
  max 0 (volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω)

@[simp, grind =]
theorem adamCondSecondMoment_def {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    adamCondSecondMoment ℱ g t i j ω =
      max 0 (volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω) := rfl

/-- Pointwise nonnegativity of `adamCondSecondMoment`. -/
theorem adamCondSecondMoment_nonneg {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    0 ≤ adamCondSecondMoment ℱ g t i j ω :=
  le_max_left 0 _

/-- Almost-everywhere equality between `adamCondSecondMoment` and the raw conditional
expectation `𝔼[(g_t^(i)_j)^2 | ℱ_t]`. -/
theorem adamCondSecondMoment_ae_eq {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) :
    adamCondSecondMoment ℱ g t i j =ᵐ[volume]
      volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] := by
  filter_upwards [condExp_nonneg (m := ℱ t) (μ := volume)
    (ae_of_all volume fun ω' ↦ sq_nonneg (g t i ω' j))] with ω hω
  exact max_eq_right hω

/-- Almost-everywhere upper bound `adamCondSecondMoment ≤ G^2` under bounded stochastic
gradients. -/
theorem adamCondSecondMoment_ae_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (t : ℕ) (i : Fin N) (j : Fin d)
    (hg : ∀ ω, ‖g t i ω‖ ≤ G) :
    adamCondSecondMoment ℱ g t i j ≤ᵐ[volume] fun _ ↦ G ^ 2 := by
  have hle : volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ≤ᵐ[volume] fun _ ↦ G ^ 2 := by
    refine condExp_le_nonneg_const (sq_nonneg G) (ae_of_all volume fun ω' ↦ ?_)
    have hsq_le : (g t i ω' j) ^ 2 ≤ ‖g t i ω'‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (g t i ω' k)) (Finset.mem_univ j)
    exact le_trans hsq_le (pow_le_pow_left₀ (norm_nonneg _) (hg ω') 2)
  filter_upwards [hle] with ω hω
  exact max_le (sq_nonneg G) hω

/-- Filtration measurability of `adamCondSecondMoment` with respect to `ℱ t`. -/
theorem stronglyMeasurable_adamCondSecondMoment {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) :
    StronglyMeasurable[ℱ t] (adamCondSecondMoment ℱ g t i j) :=
  (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp

/-- Conditional second-moment proxy `v̂_{t,i,j} = θ_t v_{t-1,i,j} + (1 - θ_t) σ_{t,i,j}^2`. -/
noncomputable def adamCondVHat {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) : ℝ :=
  adamThetaStep θ T *
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).v i j +
    (1 - adamThetaStep θ T) * adamCondSecondMoment ℱ g t i j ω

@[simp, grind =]
theorem adamCondVHat_def {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω =
      adamThetaStep θ T *
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).v i j +
        (1 - adamThetaStep θ T) * adamCondSecondMoment ℱ g t i j ω := rfl

/-- Strict positivity of `adamCondVHat` whenever `0 < eps` and `0 < θ < T`. -/
theorem adamCondVHat_pos {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hθ0 : 0 < θ) (hθT : θ < (T : ℝ)) (heps : 0 < eps)
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    0 < adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have hθ_lt1 : adamThetaStep θ T < 1 := by
    rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos
  have hv_pos := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w
    (fun k i' ↦ g k i' ω) (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := hθ_lt1) t i j
  rw [adamCondVHat_def]
  linarith [mul_pos hθ_pos hv_pos,
    mul_nonneg (sub_pos.mpr hθ_lt1).le (adamCondSecondMoment_nonneg ℱ g t i j ω)]

/-- Filtration measurability of `adamCondVHat` with respect to `ℱ t`. -/
theorem stronglyMeasurable_adamCondVHat {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (hg_meas : ∀ k < t, ∀ i', StronglyMeasurable[ℱ (k + 1)] (g k i'))
    (i : Fin N) (j : Fin d) :
    StronglyMeasurable[ℱ t] (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j) := by
  have hv_meas := (measurable_efficientAdamState_lt ℱ x₁ α β θ eps T hQs_meas hQw_meas g hg_meas
    le_rfl).2.2.2.2 i j |>.stronglyMeasurable
  exact (hv_meas.const_mul (adamThetaStep θ T)).add
    ((stronglyMeasurable_adamCondSecondMoment ℱ g t i j).const_mul (1 - adamThetaStep θ T))

/-- Almost-everywhere bound on the coordinate sum of `adamCondVHat`:
`∑ j : Fin d, v̂_{t,i,j} ≤ G^2 + ε d` a.e. -/
theorem sum_adamCondVHat_ae_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hθ0 : 0 ≤ θ) (hθT : θ ≤ (T : ℝ)) (heps : 0 ≤ eps)
    (t : ℕ) (i : Fin N) (hg_meas : Measurable (g t i))
    (hg_bound : ∀ k ≤ t, ∀ ω, ‖g k i ω‖ ≤ G) :
    (fun ω ↦ ∑ j : Fin d, adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) ≤ᵐ[volume]
      fun _ ↦ G ^ 2 + eps * (d : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_nn : 0 ≤ adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_nonneg, div_le_one hT_pos]; exact hθT
  have hθ_le1 : adamThetaStep θ T ≤ 1 := by
    rw [adamThetaStep_def]; linarith [div_nonneg hθ0 hT_pos.le]
  have h_conv : ∀ a b : ℝ, a ≤ G ^ 2 + eps * (d : ℝ) → b ≤ G ^ 2 →
      adamThetaStep θ T * a + (1 - adamThetaStep θ T) * b ≤ G ^ 2 + eps * (d : ℝ) :=
    fun a b ha hb ↦ by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left ha hθ_nn)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hθ_le1))
      have h2 := mul_le_mul_of_nonneg_right hθ_le1 (mul_nonneg heps (Nat.cast_nonneg d))
      linarith
  have hv_sum : ∀ s ≤ t, ∀ ω,
      ∑ j : Fin d,
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).v i j ≤
        G ^ 2 + eps * (d : ℝ) := by
    intro s hs ω
    induction s with
    | zero =>
      simp only [efficientAdamRun_v_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (d : ℝ) eps]
      linarith [sq_nonneg G]
    | succ s ih =>
      simp_rw [efficientAdamRun_v_succ, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← norm_sq_eq_sum_sq]
      exact h_conv _ _ (ih (Nat.le_of_succ_le hs))
        (pow_le_pow_left₀ (norm_nonneg _) (hg_bound s (Nat.le_of_succ_le hs) ω) 2)
  have hint_sq : ∀ j : Fin d, Integrable (fun ω ↦ (g t i ω j) ^ 2) volume := fun j ↦
    Integrable.of_bound
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hg_meas).pow_const
        2).aestronglyMeasurable
      (G ^ 2) (ae_of_all volume fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_trans (show (g t i ω j) ^ 2 ≤ ‖g t i ω‖ ^ 2 from by
          rw [norm_sq_eq_sum_sq]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
          (pow_le_pow_left₀ (norm_nonneg _) (hg_bound t le_rfl ω) 2))
  have hsum_ce :
      (∑ j : Fin d, volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t]) =ᵐ[volume]
        volume[fun ω' ↦ ∑ j : Fin d, (g t i ω' j) ^ 2 | ℱ t] := by
    have hce := (condExp_finsetSum (s := (Finset.univ : Finset (Fin d)))
      (fun j _ ↦ hint_sq j) (ℱ t)).symm
    rwa [show (∑ j : Fin d, fun ω' ↦ (g t i ω' j) ^ 2) =
      fun ω' ↦ ∑ j : Fin d, (g t i ω' j) ^ 2 from by ext ω'; simp only [Finset.sum_apply]] at hce
  have hce_le :
      volume[fun ω' ↦ ∑ j : Fin d, (g t i ω' j) ^ 2 | ℱ t] ≤ᵐ[volume] fun _ ↦ G ^ 2 :=
    condExp_le_nonneg_const (sq_nonneg G) (ae_of_all volume fun ω' ↦ by
      rw [← norm_sq_eq_sum_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hg_bound t le_rfl ω') 2)
  filter_upwards [ae_all_iff.mpr fun j ↦ adamCondSecondMoment_ae_eq ℱ g t i j, hsum_ce, hce_le]
    with ω hω1 hω2 hω3
  have hσ_sum : (∑ j : Fin d, adamCondSecondMoment ℱ g t i j ω) ≤ G ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hω1 j,
      show (∑ j : Fin d, volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω) =
        volume[fun ω' ↦ ∑ j : Fin d, (g t i ω' j) ^ 2 | ℱ t] ω from by
          simpa only [Finset.sum_apply] using hω2]
    exact hω3
  simp_rw [adamCondVHat_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact h_conv _ _ (hv_sum t le_rfl ω) hσ_sum

/-- Conditional effective step size `η̂_{t,i,j} = α_t / √v̂_{t,i,j}`. -/
noncomputable def adamCondEtaHat {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) : ℝ :=
  adamAlphaStep α T / Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)

@[simp, grind =]
theorem adamCondEtaHat_def {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω =
      adamAlphaStep α T / Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) := rfl

/-- Pointwise nonnegativity of `adamCondEtaHat` when `0 ≤ α`. -/
theorem adamCondEtaHat_nonneg {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hα : 0 ≤ α) (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    0 ≤ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω := by
  rw [adamCondEtaHat_def, adamAlphaStep_def]
  exact div_nonneg (div_nonneg hα (Real.sqrt_nonneg T)) (Real.sqrt_nonneg _)

/-- Filtration measurability of `adamCondEtaHat` with respect to `ℱ t`. -/
theorem stronglyMeasurable_adamCondEtaHat {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (hg_meas : ∀ k < t, ∀ i', StronglyMeasurable[ℱ (k + 1)] (g k i'))
    (i : Fin N) (j : Fin d) :
    StronglyMeasurable[ℱ t] (adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j) :=
  (measurable_const.div
    (stronglyMeasurable_adamCondVHat ℱ x₁ α β θ eps T hQs_meas hQw_meas g t hg_meas i
      j).measurable.sqrt).stronglyMeasurable

/-! ### One-Step $L$-Smoothness Descent for Virtual Iterates -/

lemma continuous_gradient_of_lip {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖) :
    Continuous (gradient F) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff]
  simp_rw [dist_eq_norm]
  intro ε hε
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, zero_lt_one, fun w _ ↦ lt_of_le_of_lt (by simpa using hF_lip w z) hε⟩
  · refine ⟨ε / L, div_pos hε hL_pos, fun w hw ↦ ?_⟩
    calc ‖gradient F w - gradient F z‖ ≤ L * ‖w - z‖ := hF_lip w z
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hw hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma norm_gradient_le_of_lip {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F x‖ ≤ ‖gradient F 0‖ + L * ‖x‖ := by
  have h1 := norm_le_insert' (gradient F x) (gradient F 0)
  have h2 : ‖gradient F x - gradient F 0‖ ≤ L * ‖x‖ := by simpa only [sub_zero] using hF_lip x 0
  linarith

lemma norm_adamDeltaBar_le {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) :
    ‖adamDeltaBar x₁ α β θ eps T Q_s Q_w g t‖ ≤
      Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)) := by
  let C : ℝ := Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ))
  rw [adamDeltaBar_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  by_cases hN : N = 0
  · subst hN; simp [Real.sqrt_nonneg]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  calc
    (N : ℝ)⁻¹ * ‖∑ i : Fin N, adamDelta x₁ α β θ eps T Q_s Q_w g t i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Real.le_sqrt_of_sq_le
            (adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ t i))
          (inv_nonneg.mpr hN_pos.le)
    _ = C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

lemma norm_adamVirtualHat_le {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (s : ℕ) :
    ‖adamVirtualHat x₁ α β θ eps T Q_s Q_w g s‖ ≤
      ‖x₁‖ + (s : ℝ) * Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [adamVirtualHat_succ, Nat.cast_add, Nat.cast_one]
    have htri := norm_add_le (adamVirtualHat x₁ α β θ eps T Q_s Q_w g s)
      (adamDeltaBar x₁ α β θ eps T Q_s Q_w g s)
    have hd := norm_adamDeltaBar_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ s
    linarith

lemma integrable_F_adamVirtualHat {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hF_diff : Differentiable ℝ F)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (s : ℕ) (hg_meas : ∀ k < s, ∀ i, Measurable (g k i)) :
    Integrable
      (fun ω ↦ F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s))
      volume := by
  have hst := measurable_efficientAdamState_lt (constFiltration inferInstance)
    x₁ α β θ eps T hQs_meas hQw_meas g
    (fun k hk i ↦ (hg_meas k hk i).stronglyMeasurable) le_rfl
  have hxhat_meas : Measurable
      (fun ω ↦ adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s) := by
    have heq :
        (fun ω ↦ adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s) =
          fun ω ↦
            ((efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).x -
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).eServer) -
              ((N : ℝ)⁻¹) • ∑ i : Fin N,
                (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).eWorker i := by
      ext ω; rw [adamVirtualHat_def, adamVirtualTilde_def, adamAvgWorkerError_def]
    rw [heq]
    exact (hst.1.sub hst.2.1).sub
      (Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hst.2.2.1 i)
        ((N : ℝ)⁻¹))
  obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (‖x₁‖ + (s : ℝ) * Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)))
    ).exists_bound_of_continuousOn hF_diff.continuous.continuousOn
  exact Integrable.of_bound (hF_diff.continuous.measurable.comp hxhat_meas).aestronglyMeasurable
    M_F (ae_of_all volume fun ω ↦ hM_F _ (mem_closedBall_zero_iff.mpr
      (norm_adamVirtualHat_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
        hT hβ0 hβ1 hθ0 heps hγ s)))

private lemma norm_add4_le (a b c d : ℝ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma sum_pow_mul_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ)
    {f : ℕ → ℝ} {B : ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf : ∀ k < t, f k ≤ B) :
    ∑ k ∈ Finset.range t, (1 - δ) ^ (t - k) * f k ≤ (t : ℝ) * B := by
  calc
    ∑ k ∈ Finset.range t, (1 - δ) ^ (t - k) * f k ≤ ∑ _k ∈ Finset.range t, 1 * B :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul
        (pow_le_one₀ (sub_nonneg.mpr hδ1) (by linarith))
        (hf k (Finset.mem_range.mp hk)) (hf_nn k) zero_le_one
    _ = (t : ℝ) * B := by simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Pathwise integrand for the one-step virtual-descent drift quantity `M_t`. -/
noncomputable def mtTerm {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L δ_s δ_w : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  ⟪gradient F st.x, adamDeltaBar x₁ α β θ eps T Q_s Q_w g t⟫_ℝ +
    (L * (2 - δ_s) / (N : ℝ)) *
      ∑ i : Fin N, ‖st.eServer‖ * ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
      ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
      ∑ i : Fin N, ∑ j : Fin N,
        ‖st.eWorker i‖ * ‖adamDelta x₁ α β θ eps T Q_s Q_w g t j‖

@[simp] theorem mtTerm_def {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L δ_s δ_w : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    mtTerm F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t =
      ⟪gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x,
          adamDeltaBar x₁ α β θ eps T Q_s Q_w g t⟫_ℝ +
        (L * (2 - δ_s) / (N : ℝ)) *
          ∑ i : Fin N, ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ *
            ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
          ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N,
            ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ *
              ‖adamDelta x₁ α β θ eps T Q_s Q_w g t j‖ := rfl

/-- Server quantization contraction inequality evaluated at step `l`. -/
def QsErrAt {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_s δ_s' : ℝ) (l : ℕ) : Prop :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g l
  ‖(adamServerAvg x₁ α β θ eps T Q_s Q_w g l + st.eServer) -
      Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g l + st.eServer)‖ ≤
    (1 - δ_s) * ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l + st.eServer‖ + δ_s'

@[simp] theorem QsErrAt_def {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_s δ_s' : ℝ) (l : ℕ) :
    QsErrAt x₁ α β θ eps T Q_s Q_w g δ_s δ_s' l =
      (‖(adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer) -
          Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer)‖ ≤
        (1 - δ_s) * ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer‖ + δ_s') := rfl

/-- Server quantization growth bound evaluated at step `l`. -/
def QsNormAt {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_s : ℝ) (l : ℕ) : Prop :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g l
  ‖Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g l + st.eServer)‖ ≤
    (2 - δ_s) * ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l + st.eServer‖

@[simp] theorem QsNormAt_def {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_s : ℝ) (l : ℕ) :
    QsNormAt x₁ α β θ eps T Q_s Q_w g δ_s l =
      (‖Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer)‖ ≤
        (2 - δ_s) * ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer‖) := rfl

/-- Worker `i` quantization contraction inequality evaluated at step `l`. -/
def QwErrAt {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_w δ_w' : ℝ) (l : ℕ) (i : Fin N) : Prop :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g l
  ‖(-adamDelta x₁ α β θ eps T Q_s Q_w g l i + st.eWorker i) -
      Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l i + st.eWorker i)‖ ≤
    (1 - δ_w) * ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l i + st.eWorker i‖ + δ_w'

@[simp] theorem QwErrAt_def {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_w δ_w' : ℝ) (l : ℕ) (i : Fin N) :
    QwErrAt x₁ α β θ eps T Q_s Q_w g δ_w δ_w' l i =
      (‖(-adamDelta x₁ α β θ eps T Q_s Q_w g l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i) -
          Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i)‖ ≤
        (1 - δ_w) * ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i‖ + δ_w') := rfl

/-- Worker `i` quantization growth bound evaluated at step `l`. -/
def QwNormAt {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_w : ℝ) (l : ℕ) (i : Fin N) : Prop :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g l
  ‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l i + st.eWorker i)‖ ≤
    (2 - δ_w) * ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l i + st.eWorker i‖

@[simp] theorem QwNormAt_def {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (δ_w : ℝ) (l : ℕ) (i : Fin N) :
    QwNormAt x₁ α β θ eps T Q_s Q_w g δ_w l i =
      (‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i)‖ ≤
        (2 - δ_w) * ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i‖) := rfl

private lemma div_nat_mul_le (N : ℕ) {c a b : ℝ} (hc : 0 ≤ c) (hb_nn : 0 ≤ b)
    (hb : a ≤ (N : ℝ) * b) : (c / (N : ℝ)) * a ≤ c * b := by
  by_cases hN : N = 0
  · subst hN; simp only [Nat.cast_zero, div_zero, zero_mul]; exact mul_nonneg hc hb_nn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  calc
    (c / (N : ℝ)) * a ≤ (c / (N : ℝ)) * ((N : ℝ) * b) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg hc hN_pos.le)
    _ = c * b := by field_simp [hN_pos.ne']

lemma sum_univ_le {N : ℕ} {f : Fin N → ℝ} (B : ℝ) (hf : ∀ i, f i ≤ B) :
    ∑ i : Fin N, f i ≤ (N : ℝ) * B := by
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ f B fun i _ ↦ hf i

lemma avg_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (N : ℕ) (u : Fin N → E) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2 := by
  have h2 : (∑ i : Fin N, ‖u i‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i ↦ ‖u i‖))
  have h3 : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ≤ (N : ℝ)⁻¹ := by
    by_cases hN : N = 0
    · subst hN; simp
    rw [sq, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), mul_one]
  calc
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖) ^ 2 = ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ‖u i‖) ^ 2 := by ring
    _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (((N : ℝ)⁻¹) ^ 2 * (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 := by ring
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma norm_adamDeltaBar_le_avg {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ) (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖adamDeltaBar x₁ α β θ eps T Q_s Q_w g t‖ ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ := by
  rw [adamDeltaBar_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))

lemma trajectory_bounds_of_quant {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w') (t : ℕ) :
    ∃ B_grad B_eS B_eW B_Δ : ℝ,
      0 ≤ B_grad ∧ 0 ≤ B_eS ∧ 0 ≤ B_eW ∧ 0 ≤ B_Δ ∧
      ∀ (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ l < t, QsErrAt x₁ α β θ eps T Q_s Q_w g δ_s δ_s' l) →
        (∀ l < t, ∀ i : Fin N, QwErrAt x₁ α β θ eps T Q_s Q_w g δ_w δ_w' l i) →
        (∀ l < t, ∀ i : Fin N, QwNormAt x₁ α β θ eps T Q_s Q_w g δ_w l i) →
        ‖gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x‖ ≤ B_grad ∧
          ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ ≤ B_eS ∧
          (∀ i, ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ ≤ B_eW) ∧
          (∀ i, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ≤ B_Δ) ∧
          ‖adamDeltaBar x₁ α β θ eps T Q_s Q_w g t‖ ≤ B_Δ := by
  let B_Δ : ℝ := Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ))
  let B_eW : ℝ := (t : ℝ) * B_Δ + δ_w' / δ_w
  let B_eS : ℝ :=
    (2 - δ_w) * (t : ℝ) * B_Δ + (2 - δ_w) * (t : ℝ) * ((t : ℝ) * B_Δ) +
      (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w))
  let B_x : ℝ := ‖x₁‖ + (t : ℝ) * B_Δ + B_eS + B_eW
  let B_grad : ℝ := ‖gradient F 0‖ + |L| * B_x
  have hBΔ_nn : 0 ≤ B_Δ := Real.sqrt_nonneg _
  have h2mw_nn : 0 ≤ 2 - δ_w := by linarith
  have hBeW_nn : 0 ≤ B_eW :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg t) hBΔ_nn) (div_nonneg hδw' hδw0.le)
  have hBeS_nn : 0 ≤ B_eS := by
    have h1 : 0 ≤ δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w) :=
      add_nonneg (div_nonneg hδs' hδs0.le)
        (div_nonneg (mul_nonneg (mul_nonneg h2mw_nn (sub_nonneg.mpr hδs1)) hδw')
          (mul_pos hδs0 hδw0).le)
    dsimp only [B_eS]; positivity
  refine ⟨B_grad, B_eS, B_eW, B_Δ,
    add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg L) (by positivity : 0 ≤ B_x)),
    hBeS_nn, hBeW_nn, hBΔ_nn, fun g hQs hQw_err hQw_norm ↦ ?_⟩
  have hΔ : ∀ k i, ‖adamDelta x₁ α β θ eps T Q_s Q_w g k i‖ ≤ B_Δ := fun k i ↦
    Real.le_sqrt_of_sq_le
      (adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ k i)
  have heW : ∀ i, ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ ≤ B_eW := by
    intro i
    linarith [eWorker_norm_le_of_quant x₁ α β θ eps T Q_s Q_w g hδw0 hδw1 hδw' t i
      (fun k hk ↦ hQw_err k hk i),
      sum_pow_mul_le hδw0.le hδw1 t (fun k ↦ norm_nonneg _) (fun k _ ↦ hΔ k i)]
  have heS : ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ ≤ B_eS := by
    have hraw := eServer_norm_le_of_quant x₁ α β θ eps T Q_s Q_w g
      hδs0 hδs1 hδs' hδw0 hδw1 hδw' t hQs hQw_err hQw_norm
    have hsum1 := div_nat_mul_le N h2mw_nn (mul_nonneg (Nat.cast_nonneg t) hBΔ_nn)
      ((sum_pow_mul_le hδs0.le hδs1 t (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun l _ ↦ sum_univ_le B_Δ fun j ↦ hΔ l j).trans_eq (by ring))
    have hsum2 := div_nat_mul_le N h2mw_nn
      (mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (Nat.cast_nonneg t) hBΔ_nn))
      ((sum_pow_mul_le hδs0.le hδs1 t
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg (sub_nonneg.mpr hδw1) _) (norm_nonneg _))
        fun l hl ↦ sum_univ_le ((t : ℝ) * B_Δ) fun j ↦
          le_trans (sum_pow_mul_le hδw0.le hδw1 l (fun k ↦ norm_nonneg _) (fun k _ ↦ hΔ k j))
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) hBΔ_nn)).trans_eq (by ring))
    linarith
  have hx : ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x‖ ≤ B_x := by
    have hx_eq : (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x =
        adamVirtualHat x₁ α β θ eps T Q_s Q_w g t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer +
          adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t := by
      rw [adamVirtualHat_def, adamVirtualTilde_def]; abel
    have hE : ‖adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t‖ ≤ B_eW := by
      rw [adamAvgWorkerError_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), ← one_div]
      simpa only [one_mul] using
        div_nat_mul_le N zero_le_one hBeW_nn (le_trans (norm_sum_le _ _) (sum_univ_le B_eW heW))
    rw [hx_eq]
    linarith [norm_adamVirtualHat_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ t,
      norm_add_le (adamVirtualHat x₁ α β θ eps T Q_s Q_w g t +
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer)
        (adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t),
      norm_add_le (adamVirtualHat x₁ α β θ eps T Q_s Q_w g t)
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer]
  have hgrad : ‖gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x‖ ≤ B_grad := by
    linarith [norm_gradient_le_of_lip hF_lip (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x,
      mul_le_mul (le_abs_self L) hx (norm_nonneg _) (abs_nonneg L)]
  exact ⟨hgrad, heS, heW, hΔ t,
    norm_adamDeltaBar_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ t⟩

/-- Pathwise one-step $L$-smoothness virtual-iterate descent inequality. -/
theorem virtualHat_descent_le_of_quant {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_s δ_w : ℝ}
    (hF_diff : Differentiable ℝ F) (hL : 0 ≤ L)
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hδs1 : δ_s ≤ 1) (hδw1 : δ_w ≤ 1) (t : ℕ) :
    F (adamVirtualHat x₁ α β θ eps T Q_s Q_w g (t + 1)) ≤
      F (adamVirtualHat x₁ α β θ eps T Q_s Q_w g t) +
        (⟪gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x,
            adamDeltaBar x₁ α β θ eps T Q_s Q_w g t⟫_ℝ +
          (L * (2 - δ_s) / (N : ℝ)) *
            ∑ i : Fin N, ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ *
              ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
            ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ *
                ‖adamDelta x₁ α β θ eps T Q_s Q_w g t j‖) := by
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  let xhat := adamVirtualHat x₁ α β θ eps T Q_s Q_w g t
  let xtilde := adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t
  let E := adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t
  let Δ := adamDelta x₁ α β θ eps T Q_s Q_w g t
  let Δbar := adamDeltaBar x₁ α β θ eps T Q_s Q_w g t
  have hquad := smooth_quadratic_descent hF_diff hL hF_lip xhat (xhat + Δbar)
  rw [add_sub_cancel_left] at hquad
  have h2ms : 1 ≤ 2 - δ_s := by linarith
  have h2mw : 1 ≤ 2 - δ_w := by linarith
  have hprod : 1 ≤ (2 - δ_s) * (2 - δ_w) := by nlinarith
  have hΔbar_norm := norm_adamDeltaBar_le_avg x₁ α β θ eps T Q_s Q_w g t
  have hE_norm : ‖E‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖st.eWorker i‖ := by
    dsimp only [E, st]
    rw [adamAvgWorkerError_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hterm1 :
      ⟪gradient F xhat - gradient F xtilde, Δbar⟫_ℝ ≤
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖ := by
    have hdiff_x : xhat - xtilde = -E := by
      dsimp only [xhat, xtilde, E]; rw [adamVirtualHat_def]; abel
    have hlip : ‖gradient F xhat - gradient F xtilde‖ ≤ L * ‖E‖ := by
      have h0 := hF_lip xhat xtilde; rwa [hdiff_x, norm_neg] at h0
    have hmul : L * ‖E‖ * ‖Δbar‖ ≤
        (L / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖ := by
      calc
        L * ‖E‖ * ‖Δbar‖
            ≤ L * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖st.eWorker i‖) * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hE_norm hL) hΔbar_norm (norm_nonneg _)
                (mul_nonneg hL (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
        _ = (L / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖ := by
              rw [← Finset.sum_mul_sum]; ring
    exact le_trans (real_inner_le_norm (gradient F xhat - gradient F xtilde) Δbar)
      (le_trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)) (le_trans hmul
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg (N : ℝ)))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
  have hterm2 :
      ⟪gradient F xtilde - gradient F st.x, Δbar⟫_ℝ ≤
        (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N, ‖st.eServer‖ * ‖Δ i‖ := by
    have hdiff_x : xtilde - st.x = -st.eServer := by
      dsimp only [xtilde]; rw [adamVirtualTilde_def]; abel
    have hlip : ‖gradient F xtilde - gradient F st.x‖ ≤ L * ‖st.eServer‖ := by
      have h0 := hF_lip xtilde st.x; rwa [hdiff_x, norm_neg] at h0
    have hmul : L * ‖st.eServer‖ * ‖Δbar‖ ≤
        (L / (N : ℝ)) * ∑ i : Fin N, ‖st.eServer‖ * ‖Δ i‖ := by
      calc
        L * ‖st.eServer‖ * ‖Δbar‖ ≤ L * ‖st.eServer‖ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖) :=
          mul_le_mul_of_nonneg_left hΔbar_norm (mul_nonneg hL (norm_nonneg _))
        _ = (L / (N : ℝ)) * ∑ i : Fin N, ‖st.eServer‖ * ‖Δ i‖ := by
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    exact le_trans (real_inner_le_norm (gradient F xtilde - gradient F st.x) Δbar)
      (le_trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)) (le_trans hmul
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
  have hterm3 :
      (L / 2) * ‖Δbar‖ ^ 2 ≤ (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, ‖Δ i‖ ^ 2 := by
    have hsq : ‖Δbar‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖ ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) hΔbar_norm 2) (avg_norm_sq_le N Δ)
    calc
      (L / 2) * ‖Δbar‖ ^ 2 ≤ (L / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hL zero_le_two)
      _ = (L / 2 / (N : ℝ)) * ∑ i : Fin N, ‖Δ i‖ ^ 2 := by ring
      _ ≤ (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, ‖Δ i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hinner_split :
      ⟪gradient F xhat, Δbar⟫_ℝ =
        ⟪gradient F st.x, Δbar⟫_ℝ + ⟪gradient F xhat - gradient F xtilde, Δbar⟫_ℝ +
          ⟪gradient F xtilde - gradient F st.x, Δbar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [adamVirtualHat_succ]
  dsimp only [st, xhat, Δ, Δbar] at hquad hinner_split hterm1 hterm2 hterm3 ⊢
  linarith

private lemma norm_mul_le_of_nonneg {c x b : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hb : x ≤ b) :
    ‖c * x‖ ≤ c * b := by
  rw [Real.norm_of_nonneg (mul_nonneg hc hx)]; exact mul_le_mul_of_nonneg_left hb hc

lemma integrable_mtTerm {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (t : ℕ) (ht : t < T) (hg_meas : ∀ k < T, ∀ i, Measurable (g k i))
    (hQs : ∀ l < t, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' l)
    (hQw_err : ∀ l < t, ∀ i : Fin N, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' l i)
    (hQw_norm : ∀ l < t, ∀ i : Fin N, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w l i) :
    Integrable (fun ω ↦ mtTerm F x₁ α β θ eps L δ_s δ_w T Q_s Q_w (fun k i' ↦ g k i' ω) t)
      volume := by
  have hst_t := measurable_efficientAdamState_lt (constFiltration inferInstance)
    x₁ α β θ eps T hQs_meas hQw_meas g
    (fun k hk i ↦ (hg_meas k hk i).stronglyMeasurable) ht.le
  have hm_Δ := measurable_adamDelta_lt x₁ α β θ eps T hQs_meas hQw_meas g ht hg_meas
  have hm_Δbar : Measurable fun ω ↦
      adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := by
    simp_rw [adamDeltaBar_def]
    exact Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hm_Δ i) ((N : ℝ)⁻¹)
  have hm_grad : Measurable fun ω ↦
      gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x :=
    (continuous_gradient_of_lip hL hF_lip).measurable.comp hst_t.1
  have hm_total : Measurable fun ω ↦
      mtTerm F x₁ α β θ eps L δ_s δ_w T Q_s Q_w (fun k i' ↦ g k i' ω) t :=
    (((Continuous.measurable2 continuous_inner hm_grad hm_Δbar).add (Measurable.const_mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ hst_t.2.1.norm.mul (hm_Δ i).norm) _)).add
      (Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ (hm_Δ i).norm.pow_const 2)
        _)).add (Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (hst_t.2.2.1 i).norm.mul (hm_Δ j).norm) _)
  obtain ⟨B_grad, B_eS, B_eW, B_Δ, hBg, hBeS, hBeW, hBΔ, hbd⟩ :=
    trajectory_bounds_of_quant F x₁ α β θ eps L T Q_s Q_w hF_lip
      hT hβ0 hβ1 hθ0 heps hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
  refine Integrable.of_bound hm_total.aestronglyMeasurable
    (B_grad * B_Δ + (L * (2 - δ_s) / (N : ℝ)) * ((N : ℝ) * (B_eS * B_Δ)) +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ((N : ℝ) * B_Δ ^ 2) +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) * ((N : ℝ) * ((N : ℝ) * (B_eW * B_Δ))))
    (ae_of_all volume fun ω ↦ ?_)
  obtain ⟨hg_bd, heS_bd, heW_bd, hΔ_bd, hΔbar_bd⟩ := hbd (fun k i' ↦ g k i' ω)
    (fun l hl ↦ hQs l hl ω) (fun l hl i ↦ hQw_err l hl i ω) (fun l hl i ↦ hQw_norm l hl i ω)
  have h2ms : 0 ≤ 2 - δ_s := by linarith
  have h2mw : 0 ≤ 2 - δ_w := by linarith
  refine le_trans (norm_add4_le _ _ _ _) (add_le_add (add_le_add (add_le_add
    (le_trans (norm_inner_le_norm _ _) (mul_le_mul hg_bd hΔbar_bd (norm_nonneg _) hBg))
    (norm_mul_le_of_nonneg (div_nonneg (mul_nonneg hL h2ms) (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (sum_univ_le (B_eS * B_Δ) fun i ↦ mul_le_mul heS_bd (hΔ_bd i) (norm_nonneg _) hBeS)))
    (norm_mul_le_of_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hL h2ms) h2mw) (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_univ_le (B_Δ ^ 2) fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hΔ_bd i) 2)))
    (norm_mul_le_of_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hL h2ms) h2mw) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (sum_univ_le ((N : ℝ) * (B_eW * B_Δ)) fun i ↦ sum_univ_le (B_eW * B_Δ) fun j ↦
        mul_le_mul (heW_bd i) (hΔ_bd j) (norm_nonneg _) hBeW)))

/-- Expected one-step $L$-smoothness descent for the combined virtual iterate under
trajectory-restricted quantization bounds. -/
theorem expected_virtualHat_descent_le_of_quant {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (t : ℕ) (ht : t < T)
    (hF_diff : Differentiable ℝ F) (hL : 0 ≤ L)
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k < T, ∀ i, Measurable (g k i))
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs : ∀ l < t, ∀ ω,
      ‖(adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eServer) -
        Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eServer)‖ ≤
        (1 - δ_s) *
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eServer‖ + δ_s')
    (hQw_err : ∀ l < t, ∀ i : Fin N, ∀ ω,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eWorker i) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eWorker i)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eWorker i‖ + δ_w')
    (hQw_norm : ∀ l < t, ∀ i : Fin N, ∀ ω,
      ‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eWorker i)‖ ≤
        (2 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) l).eWorker i‖) :
    ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)) ∂volume ≤
      ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t) ∂volume +
        adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
  have hint_t := integrable_F_adamVirtualHat F x₁ α β θ eps T g hF_diff hT hβ0 hβ1 hθ0 heps hγ
    hQs_meas hQw_meas t (fun k hk i ↦ hg_meas k (lt_trans hk ht) i)
  have hint_succ := integrable_F_adamVirtualHat F x₁ α β θ eps T g hF_diff hT hβ0 hβ1 hθ0 heps hγ
    hQs_meas hQw_meas (t + 1) (fun k hk i ↦ hg_meas k (lt_of_lt_of_le hk ht) i)
  have hint_mt := integrable_mtTerm F x₁ α β θ eps L T g
    hL hF_lip hT hβ0 hβ1 hθ0 heps hγ hQs_meas hQw_meas
    hδs0 hδs1 hδs' hδw0 hδw1 hδw' t ht hg_meas hQs hQw_err hQw_norm
  have hmono :
      ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)) ∂volume ≤
        ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t) +
          mtTerm F x₁ α β θ eps L δ_s δ_w T Q_s Q_w (fun k i' ↦ g k i' ω) t ∂volume :=
    integral_mono hint_succ (hint_t.add hint_mt) fun ω ↦
      virtualHat_descent_le_of_quant F x₁ α β θ eps L T Q_s Q_w (fun k i' ↦ g k i' ω)
        hF_diff hL hF_lip hδs1 hδw1 t
  rw [integral_add hint_t hint_mt] at hmono
  exact hmono

/-- Expected one-step $L$-smoothness descent for the combined virtual iterate under global
two-way quantization maps. -/
theorem expected_virtualHat_descent_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} [NeZero d]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (t : ℕ) (ht : t < T)
    (hF_diff : Differentiable ℝ F) (hL : 0 ≤ L)
    (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k < T, ∀ i, Measurable (g k i))
    (hQs : IsQuantizationMap Q_s δ_s δ_s') (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)) ∂volume ≤
      ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t) ∂volume +
        adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t :=
  expected_virtualHat_descent_le_of_quant F x₁ α β θ eps L T Q_s Q_w g t ht
    hF_diff hL hF_lip hT hβ0 hβ1 hθ0 heps hγ hQs_meas hQw_meas hg_meas
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

end Papers.arxiv_2205_14473

