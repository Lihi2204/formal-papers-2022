module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.CesaroLemmas

import Mathlib.Probability.Independence.Integration

/-!
# Convergence Analysis of Stochastic Adam Under Condition `\eqref{max_1}` (Section 3.2)

Formalization of Section 3.2 (`\label{subsec:3.2}`, lines 623--924) and the corresponding proofs in
Appendix A (lines 1745--1959) of Hideaki Iiduka, *"Theoretical analysis of Adam using
hyperparameters close to one without Lipschitz smoothness"* (`arXiv:2206.13290v1`). Under the
monotone bias-corrected second-moment condition `v̂_{k,i} ≤ v̂_{k+1,i}` (`\eqref{max_1}`,
`StochasticAdam.IsMonotoneSecondMomentHat`), the Cesaro averages of
`𝔼[⟪m_k, θ_k - θ★⟫]` and `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` admit `O(K^{-r})` convergence rates without
assuming convexity of `f` or Lipschitz continuity of `∇f`.

## Main declarations

- **Theorem 3.5 (`\label{c2}`, `\eqref{key_1}`)**: `StochasticAdam.thm_c2_firstMoment`,
  `StochasticAdam.thm_c2_grad`, `StochasticAdam.thm_c2`, and `StochasticAdam.thm_c2_rate_decomp`
  for constant learning rate and constant moment hyperparameters (`\eqref{constant_lr}`).
- **Theorem 3.6 & optimal `b₂ = 1` specialization**:
  `StochasticAdam.thm_c3_firstMoment`, `StochasticAdam.thm_c3_grad`, `StochasticAdam.thm_c3`,
  `min_one_sub_half_pos`, `min_one_sub_half_le_half`, and `StochasticAdam.thm_c3_opt` for constant
  learning rate with diminishing second-moment schedule (`\eqref{constant_lr_1}`).
- **Theorem 3.7 & optimal `a = 1/2` specialization**:
  `StochasticAdam.thm_d2_firstMoment`, `StochasticAdam.thm_d2_grad`, `StochasticAdam.thm_d2`,
  `min_one_sub_pos`, `min_one_sub_le_half`, and `StochasticAdam.thm_d2_opt` for diminishing
  learning rate with constant moment hyperparameters (`\eqref{diminishing_lr_1}`).
- **Theorem 3.8 & optimal `a + b₂ / 2 = 1/2` specialization**:
  `diminishing_lr_2_params_iff`, `StochasticAdam.thm_d3_firstMoment`,
  `StochasticAdam.thm_d3_grad`, `StochasticAdam.thm_d3`, `min_one_sub_add_half_le_half`, and
  `StochasticAdam.thm_d3_opt` for diminishing learning rate and diminishing second-moment schedule
  (`\eqref{diminishing_lr_2}`).

## Source correspondence

- `arXiv:2206.13290v1`, Section 3.2, lines 623--924 (`\label{c2}`, `\eqref{key_1}`,
  `\eqref{constant_lr_1}`, `\eqref{diminishing_lr_1}`,
  `\eqref{diminishing_lr_2}`).
- `arXiv:2206.13290v1`, Appendix A, lines 1745--1959 (proofs of Theorems `\ref{c2}`, `\ref{c3}`,
  `\ref{d2}`, and `\ref{d3}`).

## Formalization Notes

All main theorem statements hold verbatim
as compiled. In Appendix A (`\label{int}`, lines 1850--1868), the antiderivative step used in the
proofs of Theorems `\ref{c3}`, `\ref{d2}`, and `\ref{d3}` omits a factor `(1 - p)⁻¹`; here those
exact compiled bounds are derived unconditionally via
`StochasticAdam.cesaro_firstMoment_inner_le_of_rpow` and
`StochasticAdam.cesaro_grad_inner_le_of_rpow` (`CesaroLemmas.lean`; see `Errata.lean` and
`README.md#formalization-notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2206_13290

/-! ### Schedule and algebraic reduction helpers -/

section ScheduleHelpers

private lemma cesaro_inner_comm {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (u v : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪u k ω, v k ω⟫_ℝ ∂μ =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪v k ω, u k ω⟫_ℝ ∂μ := by
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  exact real_inner_comm (v k ω) (u k ω)

private lemma diminishingLr_of_one_le {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    diminishingLr a k = (k : ℝ) ^ (-a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [diminishingLr_succ]
  push_cast
  rfl

private lemma diminishingLrZero_of_one_le {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    diminishingLrZero a k = (k : ℝ) ^ (-a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [diminishingLrZero_succ]
  push_cast
  rfl

private lemma diminishingLr_pos_of_one_le {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    0 < diminishingLr a k := by
  rw [diminishingLr_of_one_le hk]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hk) (-a)

private lemma diminishingLrZero_pos_of_one_le {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    0 < diminishingLrZero a k := by
  rw [diminishingLrZero_of_one_le hk]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hk) (-a)

private lemma sqrt_one_sub_diminishingBeta2_pow_succ {b₂ : ℝ} (hb2_0 : 0 < b₂) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.sqrt (1 - (diminishingBeta2 b₂ k) ^ (k + 1)) = (k : ℝ) ^ (-(b₂ / 2)) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  rw [one_sub_diminishingBeta2_pow_succ hb2_0 hk, Real.sqrt_eq_rpow, ← Real.rpow_mul hk0]
  congr 1
  ring

private lemma sqrt_one_sub_const_pow_succ_le_one {β₂ : ℝ} (hβ2_0 : 0 ≤ β₂) (k : ℕ) :
    Real.sqrt (1 - β₂ ^ (k + 1)) ≤ 1 := by
  calc
    Real.sqrt (1 - β₂ ^ (k + 1)) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt (by linarith [pow_nonneg hβ2_0 (k + 1)])
    _ = 1 := Real.sqrt_one

private lemma sqrt_one_sub_le_sqrt_one_sub_pow_succ {β₂ : ℝ} (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    Real.sqrt (1 - β₂) ≤ Real.sqrt (1 - β₂ ^ (K + 1)) := by
  refine Real.sqrt_le_sqrt ?_
  have hpow : β₂ ^ (K + 1) ≤ β₂ ^ 1 := pow_le_pow_of_le_one hβ2_0 hβ2_1.le (by omega)
  linarith [pow_one β₂]

private lemma const_schedule_main_terms_le {num1 V v_inf α β₁ β₂ : ℝ} {K : ℕ}
    (hnum1 : 0 ≤ num1) (hV : 0 ≤ V) (hv : 0 < v_inf) (hα : 0 < α)
    (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1) (hK : 1 ≤ K) :
    num1 / (2 * β₁ * α * Real.sqrt (1 - β₂ ^ (K + 1)) * (K : ℝ)) +
        V / (2 * Real.sqrt v_inf * β₁ * (1 - β₁) * (K : ℝ)) *
          (∑ k ∈ Finset.Icc 1 K, α * Real.sqrt (1 - β₂ ^ (k + 1))) ≤
      num1 / (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) +
        α / (2 * Real.sqrt v_inf * β₁ * (1 - β₁)) * V := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1β1 : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hrt_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
  have hrt_le := sqrt_one_sub_le_sqrt_one_sub_pow_succ hβ2_0 hβ2_1 hK
  have hden_pos : 0 < 2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) := by positivity
  have hden_le : 2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) ≤
      2 * β₁ * α * Real.sqrt (1 - β₂ ^ (K + 1)) * (K : ℝ) := by
    have hcomm : 2 * β₁ * α = 2 * α * β₁ := by ring
    rw [hcomm]
    gcongr
  have hterm1 : num1 / (2 * β₁ * α * Real.sqrt (1 - β₂ ^ (K + 1)) * (K : ℝ)) ≤
      num1 / (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) :=
    div_le_div_of_nonneg_left hnum1 hden_pos hden_le
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, α * Real.sqrt (1 - β₂ ^ (k + 1)) ≤ (K : ℝ) * α := by
    calc
      ∑ k ∈ Finset.Icc 1 K, α * Real.sqrt (1 - β₂ ^ (k + 1))
          ≤ ∑ _k ∈ Finset.Icc 1 K, α * 1 :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (sqrt_one_sub_const_pow_succ_le_one hβ2_0 k) hα.le
      _ = (K : ℝ) * α := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul, mul_one]
  have hv_rt : 0 < Real.sqrt v_inf := Real.sqrt_pos.mpr hv
  have hpref_nn : 0 ≤ V / (2 * Real.sqrt v_inf * β₁ * (1 - β₁) * (K : ℝ)) := by positivity
  have hterm2 : V / (2 * Real.sqrt v_inf * β₁ * (1 - β₁) * (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, α * Real.sqrt (1 - β₂ ^ (k + 1))) ≤
      α / (2 * Real.sqrt v_inf * β₁ * (1 - β₁)) * V := by
    refine (mul_le_mul_of_nonneg_left hsum_le hpref_nn).trans_eq ?_
    field_simp [hv_rt.ne', hβ1_0.ne', h1β1.ne', hKpos.ne']
  exact add_le_add hterm1 hterm2

private lemma diminishing_lr_2_prod {a b₂ : ℝ} (hb2_0 : 0 < b₂) {k : ℕ} (hk : 1 ≤ k) :
    diminishingLrZero a k * Real.sqrt (1 - (diminishingBeta2 b₂ k) ^ (k + 1)) =
      1 * (k : ℝ) ^ (-(a + b₂ / 2)) := by
  rw [diminishingLrZero_of_one_le hk, sqrt_one_sub_diminishingBeta2_pow_succ hb2_0 hk, one_mul,
    ← Real.rpow_add (by exact_mod_cast hk : (0 : ℝ) < k)]
  congr 1
  ring

private lemma sqrt_rate_eq {A c₁ κ c₂ V D G B S β₁ p : ℝ} (hβ1 : β₁ ≠ 0) (hp : p = 1 / 2)
    (K : ℕ) :
    A / (c₁ * (K : ℝ) ^ (1 - p)) + κ / (c₂ * (K : ℝ) ^ p) * V +
        (1 - β₁) / β₁ * D * G + (1 - β₁) * D * (B + S) =
      (A / c₁ + κ / c₂ * V) / Real.sqrt (K : ℝ) +
        (D * G + β₁ * D * (B + S)) * ((1 - β₁) / β₁) := by
  have hp1 : 1 - p = 1 / 2 := by linarith
  rw [hp1, hp, ← Real.sqrt_eq_rpow]
  have h1 : A / (c₁ * Real.sqrt (K : ℝ)) + κ / (c₂ * Real.sqrt (K : ℝ)) * V =
      (A / c₁ + κ / c₂ * V) / Real.sqrt (K : ℝ) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hbias : (1 - β₁) / β₁ * D * G + (1 - β₁) * D * (B + S) =
      (D * G + β₁ * D * (B + S)) * ((1 - β₁) / β₁) := by
    field_simp [hβ1]
  linarith

end ScheduleHelpers

/-! ### Exponent trade-off lemmas (`arXiv:2206.13290v1` lines 788--792, 849--872, 911--915) -/

/-- Strict positivity `0 < min (1 - b₂ / 2) (b₂ / 2)` for `b₂ ∈ (0, 2)`
(`arXiv:2206.13290v1`, Section 3.2.1, line 790). -/
theorem min_one_sub_half_pos {b₂ : ℝ} (hb2_0 : 0 < b₂) (hb2_2 : b₂ < 2) :
    0 < min (1 - b₂ / 2) (b₂ / 2) :=
  lt_min (by linarith) (by linarith)

/-- The rate exponent `min (1 - b₂ / 2) (b₂ / 2)` in Theorem `\ref{c3}` is at most `1 / 2`, with
equality if and only if `b₂ = 1` (`arXiv:2206.13290v1`, Section 3.2.1, lines 788--792). -/
theorem min_one_sub_half_le_half (b₂ : ℝ) :
    min (1 - b₂ / 2) (b₂ / 2) ≤ 1 / 2 ∧ (min (1 - b₂ / 2) (b₂ / 2) = 1 / 2 ↔ b₂ = 1) := by
  have h1 := min_le_left (1 - b₂ / 2) (b₂ / 2)
  have h2 := min_le_right (1 - b₂ / 2) (b₂ / 2)
  refine ⟨by linarith, ⟨fun h ↦ by linarith, ?_⟩⟩
  rintro rfl
  norm_num

/-- Strict positivity `0 < min (1 - a) a` for `a ∈ (0, 1)` (`arXiv:2206.13290v1`, Section 3.2.2,
lines 849--853). -/
theorem min_one_sub_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < min (1 - a) a :=
  lt_min (by linarith) ha0

/-- The rate exponent `min (1 - a) a` in Theorem `\ref{d2}` is at most `1 / 2`, with equality if
and only if `a = 1 / 2` (`arXiv:2206.13290v1`, Section 3.2.2, lines 849--853). -/
theorem min_one_sub_le_half (a : ℝ) :
    min (1 - a) a ≤ 1 / 2 ∧ (min (1 - a) a = 1 / 2 ↔ a = 1 / 2) := by
  have h1 := min_le_left (1 - a) a
  have h2 := min_le_right (1 - a) a
  refine ⟨by linarith, ⟨fun h ↦ by linarith, ?_⟩⟩
  rintro rfl
  norm_num

/-- Equivalence of the hyperparameter conditions for schedule `\eqref{diminishing_lr_2}`
(`arXiv:2206.13290v1`, Section 3.2.2, lines 869--872): `a < 1` and `b₂ < 2` are implied by
`0 < a`, `0 < b₂`, and `0 < 1 - a - b₂ / 2`. -/
theorem diminishing_lr_2_params_iff (a b₂ : ℝ) :
    (0 < a ∧ a < 1 ∧ 0 < b₂ ∧ b₂ < 2 ∧ 0 < 1 - a - b₂ / 2) ↔
      (0 < a ∧ 0 < b₂ ∧ 0 < 1 - a - b₂ / 2) := by
  constructor
  · rintro ⟨ha0, _, hb2_0, _, hab⟩
    exact ⟨ha0, hb2_0, hab⟩
  · rintro ⟨ha0, hb2_0, hab⟩
    exact ⟨ha0, by linarith, hb2_0, by linarith, hab⟩

/-- The rate exponent `min (1 - (a + b₂ / 2)) (a + b₂ / 2)` in Theorem `\ref{d3}` is at most
`1 / 2`, with equality if and only if `a + b₂ / 2 = 1 / 2` (`arXiv:2206.13290v1`, Section 3.2.2,
lines 911--915). -/
theorem min_one_sub_add_half_le_half (a b₂ : ℝ) :
    min (1 - (a + b₂ / 2)) (a + b₂ / 2) ≤ 1 / 2 ∧
      (min (1 - (a + b₂ / 2)) (a + b₂ / 2) = 1 / 2 ↔ a + b₂ / 2 = 1 / 2) :=
  min_one_sub_le_half (a + b₂ / 2)

/-! ### Section 3.2.1: Constant learning rate rule under Condition `\eqref{max_1}` -/

section WithMonotoneCondition

variable {d b : ℕ} [NeZero d] [NeZero b] {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace Ξ] (adam : StochasticAdam d b Ω Ξ) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Theorem 3.5, first-moment bound (`\label{c2}`, `arXiv:2206.13290v1` lines 632--648, proof
lines 1745--1779): Cesaro upper bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under Condition `\eqref{max_1}` and
constant schedule `\eqref{constant_lr}`. The bound holds for every reference point `θ_star ∈ ℝ^d`,
in particular any stationary point of `f`. -/
theorem StochasticAdam.thm_c2_firstMoment
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) +
      α / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  rw [cesaro_inner_comm μ adam.firstMoment (fun k ω ↦ adam.params k ω - θ_star) K]
  have h31 := adam.lem_3_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_0)
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_1)
    hvStar hMono
    (fun k _ ↦ by rw [hlr_eq, constLr_apply]; exact hα)
    (fun _ _ _ _ _ ↦ by simp [hlr_eq])
    θ_star hD hK
  simp only [hlr_eq, hβ2_eq, constLr_apply] at h31
  have hDtilde0 : 0 ≤ adam.coordDiffSqSup θ_star := adam.coordDiffSqSup_nonneg θ_star hD
  have h1β1_pow : 0 ≤ 1 - β₁ ^ (K + 1) := sub_nonneg.mpr (pow_le_one₀ hβ1_0.le hβ1_1.le)
  have hnum1 : 0 ≤ (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup *
      (1 - β₁ ^ (K + 1)) := by positivity
  have hmain := const_schedule_main_terms_le hnum1 (by positivity : 0 ≤ σ ^ 2 / b + G ^ 2)
    hvStar hα hβ1_0 hβ1_1 hβ2_0 hβ2_1 hK
  linarith

/-- Theorem 3.5, gradient bound (`\label{c2}`, `arXiv:2206.13290v1` lines 649--669, proof
lines 1780--1805): Cesaro upper bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under Condition `\eqref{max_1}`
and constant schedule `\eqref{constant_lr}`. -/
theorem StochasticAdam.thm_c2_grad
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) +
      α / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  rw [cesaro_inner_comm μ (fun k ω ↦ gradient f (adam.params k ω))
    (fun k ω ↦ adam.params k ω - θ) K]
  have h41 := adam.lem_4_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_0)
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_1)
    hvStar hMono
    (fun k _ ↦ by rw [hlr_eq, constLr_apply]; exact hα)
    (fun _ _ _ _ _ ↦ by simp [hlr_eq])
    θ hD hK
  simp only [hlr_eq, hβ2_eq, constLr_apply] at h41
  have hDtilde0 : 0 ≤ adam.coordDiffSqSup θ := adam.coordDiffSqSup_nonneg θ hD
  have h1β1_pow : 0 ≤ 1 - β₁ ^ (K + 1) := sub_nonneg.mpr (pow_le_one₀ hβ1_0.le hβ1_1.le)
  have hnum1 : 0 ≤ (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup *
      (1 - β₁ ^ (K + 1)) := by positivity
  have hmain := const_schedule_main_terms_le hnum1 (by positivity : 0 ≤ σ ^ 2 / b + G ^ 2)
    hvStar hα hβ1_0 hβ1_1 hβ2_0 hβ2_1 hK
  linarith

/-- Theorem 3.5 (`\label{c2}`, `arXiv:2206.13290v1` lines 632--669): joint first-moment and
gradient Cesaro upper bounds under Condition `\eqref{max_1}` and constant schedule
`\eqref{constant_lr}`. -/
theorem StochasticAdam.thm_c2
    {σ G B α β₁ β₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hD : ∀ θ j ω, ‖adam.params j ω - θ‖ ≤ D θ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
          (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) +
        α / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ_star * G +
        (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (K : ℕ), 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
          (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) +
        α / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun _ hK ↦ adam.thm_c2_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono θ_star
      (hD θ_star) hK,
    fun θ _ hK ↦ adam.thm_c2_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono θ (hD θ) hK⟩

/-- Rate decomposition `\eqref{key_1}` (`arXiv:2206.13290v1`, Section 3.2.1, lines 684--692):
under the hypotheses of Theorem `\ref{c2}`, the Cesaro average of `𝔼[⟪m_k, θ_k - θ★⟫]` decomposes
explicitly into `C₀ / K + C₁ * α + C₂ * (α / b) + C₃ * ((1 - β₁) / β₁)` with `K`-independent
nonnegative constants `C₀, C₁, C₂, C₃`. -/
theorem StochasticAdam.thm_c2_rate_decomp
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      ((d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
          (2 * α * β₁ * Real.sqrt (1 - β₂))) / (K : ℝ) +
      (G ^ 2 / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))) * α +
      (σ ^ 2 / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))) * (α / b) +
      (D * G + β₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) * ((1 - β₁) / β₁) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  have hc2 := adam.thm_c2_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono θ_star hD hK
  have hDtilde0 : 0 ≤ adam.coordDiffSqSup θ_star := adam.coordDiffSqSup_nonneg θ_star hD
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ2_1
  have hpow_le : 1 - β₁ ^ (K + 1) ≤ 1 := by linarith [pow_nonneg hβ1_0.le (K + 1)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h0_le : (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup *
        (1 - β₁ ^ (K + 1)) / (2 * α * β₁ * Real.sqrt (1 - β₂) * (K : ℝ)) ≤
      ((d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
        (2 * α * β₁ * Real.sqrt (1 - β₂))) / (K : ℝ) := by
    rw [← div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (by positivity) hpow_le
  have hrest : α / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D * G +
        (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) =
      (G ^ 2 / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))) * α +
        (σ ^ 2 / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))) * (α / b) +
        (D * G + β₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) * ((1 - β₁) / β₁) := by
    have hv_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
    have h1β1_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ1_1).ne'
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    field_simp [hv_ne, hβ1_0.ne', h1β1_ne, hb_ne]
    ring
  linarith

/-- Theorem 3.6, first-moment bound (`\label{c3}`, `arXiv:2206.13290v1` lines 751--766, proof
lines 1807--1883): Cesaro upper bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under Condition `\eqref{max_1}` and
schedule `\eqref{constant_lr_1}` (`α_k = α`, `β_{1k} = β₁`, `β_{2k} = (1 - k^{-b₂})^{1/(k+1)}`). -/
theorem StochasticAdam.thm_c3_firstMoment
    {σ G B D α β₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂) (hb2_2 : b₂ < 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
        (2 * α * β₁ * (K : ℝ) ^ (1 - b₂ / 2)) +
      α / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (b₂ / 2)) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ adam.firstMoment (fun k ω ↦ adam.params k ω - θ_star) K]
  exact adam.cesaro_firstMoment_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_nonneg hb2_0 j)
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_lt_one hb2_0 j)
    hvStar hMono
    (fun k _ ↦ by rw [hlr_eq, constLr_apply]; exact hα)
    (fun _ _ _ _ _ ↦ by simp [hlr_eq])
    θ_star hD hK (by linarith : b₂ / 2 < 1) hα.le hα
    (fun k hk ↦ by
      rw [hlr_eq, constLr_apply, hβ2_eq, sqrt_one_sub_diminishingBeta2_pow_succ hb2_0 hk])
    (by
      rw [hlr_eq, constLr_apply, hβ2_eq, sqrt_one_sub_diminishingBeta2_pow_succ hb2_0 hK])

/-- Theorem 3.6, gradient bound (`\label{c3}`, `arXiv:2206.13290v1` lines 767--786, proof
lines 1884--1903): Cesaro upper bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under Condition `\eqref{max_1}`
and schedule `\eqref{constant_lr_1}`. -/
theorem StochasticAdam.thm_c3_grad
    {σ G B D α β₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂) (hb2_2 : b₂ < 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * α * β₁ * (K : ℝ) ^ (1 - b₂ / 2)) +
      α / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (b₂ / 2)) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ (fun k ω ↦ gradient f (adam.params k ω))
    (fun k ω ↦ adam.params k ω - θ) K]
  exact adam.cesaro_grad_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_nonneg hb2_0 j)
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_lt_one hb2_0 j)
    hvStar hMono
    (fun k _ ↦ by rw [hlr_eq, constLr_apply]; exact hα)
    (fun _ _ _ _ _ ↦ by simp [hlr_eq])
    θ hD hK (by linarith : b₂ / 2 < 1) hα.le hα
    (fun k hk ↦ by
      rw [hlr_eq, constLr_apply, hβ2_eq, sqrt_one_sub_diminishingBeta2_pow_succ hb2_0 hk])
    (by
      rw [hlr_eq, constLr_apply, hβ2_eq, sqrt_one_sub_diminishingBeta2_pow_succ hb2_0 hK])

/-- Theorem 3.6 (`\label{c3}`, `arXiv:2206.13290v1` lines 751--786): joint first-moment and
gradient Cesaro upper bounds under Condition `\eqref{max_1}` and schedule
`\eqref{constant_lr_1}`. -/
theorem StochasticAdam.thm_c3
    {σ G B α β₁ b₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂) (hb2_2 : b₂ < 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hD : ∀ θ j ω, ‖adam.params j ω - θ‖ ≤ D θ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
          (2 * α * β₁ * (K : ℝ) ^ (1 - b₂ / 2)) +
        α / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (b₂ / 2)) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ_star * G +
        (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (K : ℕ), 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
          (2 * α * β₁ * (K : ℝ) ^ (1 - b₂ / 2)) +
        α / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (b₂ / 2)) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun _ hK ↦ adam.thm_c3_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq hb2_0 hb2_2 hvStar hMono θ_star
      (hD θ_star) hK,
    fun θ _ hK ↦ adam.thm_c3_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq hb2_0 hb2_2 hvStar hMono θ (hD θ) hK⟩

/-- Optimal `b₂ = 1` specialization of Theorem `\ref{c3}` (`arXiv:2206.13290v1`, Section 3.2.1,
lines 792--800): explicit `O(1 / √K + (1 - β₁) / β₁)` Cesaro upper bound. -/
theorem StochasticAdam.thm_c3_opt
    {σ G B D α β₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = constLr α) (hα : 0 < α)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      ((d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup / (2 * α * β₁) +
          α / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2)) /
        Real.sqrt (K : ℝ) +
      (D * G + β₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) * ((1 - β₁) / β₁) := by
  have hc3 := adam.thm_c3_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hlr_eq hα hβ1_eq hβ1_0 hβ1_1 hβ2_eq (by norm_num) (by norm_num) hvStar hMono θ_star hD hK
  exact hc3.trans_eq (sqrt_rate_eq hβ1_0.ne' (by norm_num : (1 : ℝ) / 2 = 1 / 2) K)

/-! ### Section 3.2.2: Diminishing learning rate rule under Condition `\eqref{max_1}` -/

/-- Theorem 3.7, first-moment bound (`\label{d2}`, `arXiv:2206.13290v1` lines 811--827, proof
lines 1905--1952): Cesaro upper bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under Condition `\eqref{max_1}` and
schedule `\eqref{diminishing_lr_1}` (`α_k = k^{-a}`, `β_{1k} = β₁`, `β_{2k} = β₂`). -/
theorem StochasticAdam.thm_d2_firstMoment
    {σ G B D a β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLr a) (ha0 : 0 < a) (ha1 : a < 1)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
        (2 * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) ^ (1 - a)) +
      1 / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ a) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ adam.firstMoment (fun k ω ↦ adam.params k ω - θ_star) K]
  have h := adam.cesaro_firstMoment_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_0)
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_1)
    hvStar hMono
    (fun k hk ↦ by rw [hlr_eq]; exact diminishingLr_pos_of_one_le hk)
    (by rw [hlr_eq]; exact (diminishingLr_antitone ha0.le).antitoneOn (Set.Ici 1))
    θ_star hD hK ha1 (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1))
    (fun k hk ↦ by
      rw [hlr_eq, diminishingLr_of_one_le hk, hβ2_eq, constLr_apply, one_mul]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
        (sqrt_one_sub_const_pow_succ_le_one hβ2_0 k))
    (by
      rw [hlr_eq, diminishingLr_of_one_le hK, hβ2_eq, constLr_apply, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sqrt_one_sub_le_sqrt_one_sub_pow_succ hβ2_0 hβ2_1 hK)
        (Real.rpow_nonneg (by positivity) _))
  refine h.trans_eq ?_
  have hcomm : 2 * Real.sqrt (1 - β₂) * β₁ = 2 * β₁ * Real.sqrt (1 - β₂) := by ring
  rw [hcomm]

/-- Theorem 3.7, gradient bound (`\label{d2}`, `arXiv:2206.13290v1` lines 828--847, proof
lines 1953--1954): Cesaro upper bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under Condition `\eqref{max_1}`
and schedule `\eqref{diminishing_lr_1}`. -/
theorem StochasticAdam.thm_d2_grad
    {σ G B D a β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLr a) (ha0 : 0 < a) (ha1 : a < 1)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) ^ (1 - a)) +
      1 / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ a) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ (fun k ω ↦ gradient f (adam.params k ω))
    (fun k ω ↦ adam.params k ω - θ) K]
  have h := adam.cesaro_grad_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_0)
    (fun j ↦ by rw [hβ2_eq, constLr_apply]; exact hβ2_1)
    hvStar hMono
    (fun k hk ↦ by rw [hlr_eq]; exact diminishingLr_pos_of_one_le hk)
    (by rw [hlr_eq]; exact (diminishingLr_antitone ha0.le).antitoneOn (Set.Ici 1))
    θ hD hK ha1 (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1))
    (fun k hk ↦ by
      rw [hlr_eq, diminishingLr_of_one_le hk, hβ2_eq, constLr_apply, one_mul]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
        (sqrt_one_sub_const_pow_succ_le_one hβ2_0 k))
    (by
      rw [hlr_eq, diminishingLr_of_one_le hK, hβ2_eq, constLr_apply, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sqrt_one_sub_le_sqrt_one_sub_pow_succ hβ2_0 hβ2_1 hK)
        (Real.rpow_nonneg (by positivity) _))
  refine h.trans_eq ?_
  have hcomm : 2 * Real.sqrt (1 - β₂) * β₁ = 2 * β₁ * Real.sqrt (1 - β₂) := by ring
  rw [hcomm]

/-- Theorem 3.7 (`\label{d2}`, `arXiv:2206.13290v1` lines 811--847): joint first-moment and
gradient Cesaro upper bounds under Condition `\eqref{max_1}` and schedule
`\eqref{diminishing_lr_1}`. -/
theorem StochasticAdam.thm_d2
    {σ G B a β₁ β₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLr a) (ha0 : 0 < a) (ha1 : a < 1)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hD : ∀ θ j ω, ‖adam.params j ω - θ‖ ≤ D θ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
          (2 * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) ^ (1 - a)) +
        1 / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ a) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ_star * G +
        (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (K : ℕ), 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
          (2 * β₁ * Real.sqrt (1 - β₂) * (K : ℝ) ^ (1 - a)) +
        1 / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ a) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun _ hK ↦ adam.thm_d2_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq ha0 ha1 hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono θ_star
      (hD θ_star) hK,
    fun θ _ hK ↦ adam.thm_d2_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq ha0 ha1 hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono θ (hD θ) hK⟩

/-- Optimal `a = 1 / 2` specialization of Theorem `\ref{d2}` (`arXiv:2206.13290v1`, Section 3.2.2,
lines 853--861): explicit `O(1 / √K + (1 - β₁) / β₁)` Cesaro upper bound. -/
theorem StochasticAdam.thm_d2_opt
    {σ G B D β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLr (1 / 2))
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = constLr β₂) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      ((d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
          (2 * β₁ * Real.sqrt (1 - β₂)) +
        1 / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2)) /
        Real.sqrt (K : ℝ) +
      (D * G + β₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) * ((1 - β₁) / β₁) := by
  have hd2 := adam.thm_d2_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hlr_eq (by norm_num) (by norm_num) hβ1_eq hβ1_0 hβ1_1 hβ2_eq hβ2_0 hβ2_1 hvStar hMono
    θ_star hD hK
  exact hd2.trans_eq (sqrt_rate_eq hβ1_0.ne' rfl K)

/-- Theorem 3.8, first-moment bound (`\label{d3}`, `arXiv:2206.13290v1` lines 874--889, proof
lines 1956--1959): Cesaro upper bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under Condition `\eqref{max_1}` and
schedule `\eqref{diminishing_lr_2}` (`α_0 = 0`, `α_k = k^{-a}`, `β_{1k} = β₁`,
`β_{2k} = (1 - k^{-b₂})^{1/(k+1)}`). Note `a < 1` and `b₂ < 2` follow automatically from `0 < a`,
`0 < b₂`, and `0 < 1 - a - b₂ / 2` (`diminishing_lr_2_params_iff`). -/
theorem StochasticAdam.thm_d3_firstMoment
    {σ G B D a β₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLrZero a) (ha0 : 0 < a)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂)
    (hab : 0 < 1 - a - b₂ / 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
        (2 * β₁ * (K : ℝ) ^ (1 - (a + b₂ / 2))) +
      (σ ^ 2 / b + G ^ 2) /
        (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (a + b₂ / 2)) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ adam.firstMoment (fun k ω ↦ adam.params k ω - θ_star) K]
  have h := adam.cesaro_firstMoment_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_nonneg hb2_0 j)
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_lt_one hb2_0 j)
    hvStar hMono
    (fun k hk ↦ by rw [hlr_eq]; exact diminishingLrZero_pos_of_one_le hk)
    (by rw [hlr_eq]; exact diminishingLrZero_antitoneOn ha0.le)
    θ_star hD hK (by linarith : a + b₂ / 2 < 1) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1)
    (fun k hk ↦ by rw [hlr_eq, hβ2_eq, diminishing_lr_2_prod hb2_0 hk])
    (by rw [hlr_eq, hβ2_eq, diminishing_lr_2_prod hb2_0 hK])
  refine h.trans_eq ?_
  ring

/-- Theorem 3.8, gradient bound (`\label{d3}`, `arXiv:2206.13290v1` lines 890--909, proof
lines 1956--1959): Cesaro upper bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under Condition `\eqref{max_1}`
and schedule `\eqref{diminishing_lr_2}`. -/
theorem StochasticAdam.thm_d3_grad
    {σ G B D a β₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLrZero a) (ha0 : 0 < a)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂)
    (hab : 0 < 1 - a - b₂ / 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * β₁ * (K : ℝ) ^ (1 - (a + b₂ / 2))) +
      (σ ^ 2 / b + G ^ 2) /
        (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (a + b₂ / 2)) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  rw [cesaro_inner_comm μ (fun k ω ↦ gradient f (adam.params k ω))
    (fun k ω ↦ adam.params k ω - θ) K]
  have h := adam.cesaro_grad_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_nonneg hb2_0 j)
    (fun j ↦ by rw [hβ2_eq]; exact diminishingBeta2_lt_one hb2_0 j)
    hvStar hMono
    (fun k hk ↦ by rw [hlr_eq]; exact diminishingLrZero_pos_of_one_le hk)
    (by rw [hlr_eq]; exact diminishingLrZero_antitoneOn ha0.le)
    θ hD hK (by linarith : a + b₂ / 2 < 1) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1)
    (fun k hk ↦ by rw [hlr_eq, hβ2_eq, diminishing_lr_2_prod hb2_0 hk])
    (by rw [hlr_eq, hβ2_eq, diminishing_lr_2_prod hb2_0 hK])
  refine h.trans_eq ?_
  ring

/-- Theorem 3.8 (`\label{d3}`, `arXiv:2206.13290v1` lines 874--909): joint first-moment and
gradient Cesaro upper bounds under Condition `\eqref{max_1}` and schedule
`\eqref{diminishing_lr_2}`. -/
theorem StochasticAdam.thm_d3
    {σ G B a β₁ b₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLrZero a) (ha0 : 0 < a)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂)
    (hab : 0 < 1 - a - b₂ / 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hD : ∀ θ j ω, ‖adam.params j ω - θ‖ ≤ D θ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup /
          (2 * β₁ * (K : ℝ) ^ (1 - (a + b₂ / 2))) +
        (σ ^ 2 / b + G ^ 2) /
          (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (a + b₂ / 2)) +
        (1 - β₁) / β₁ * D θ_star * G +
        (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (K : ℕ), 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
          (2 * β₁ * (K : ℝ) ^ (1 - (a + b₂ / 2))) +
        (σ ^ 2 / b + G ^ 2) /
          (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ (a + b₂ / 2)) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun _ hK ↦ adam.thm_d3_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq ha0 hβ1_eq hβ1_0 hβ1_1 hβ2_eq hb2_0 hab hvStar hMono θ_star
      (hD θ_star) hK,
    fun θ _ hK ↦ adam.thm_d3_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr_eq ha0 hβ1_eq hβ1_0 hβ1_1 hβ2_eq hb2_0 hab hvStar hMono θ (hD θ) hK⟩

/-- Optimal `a + b₂ / 2 = 1 / 2` specialization of Theorem `\ref{d3}` (`arXiv:2206.13290v1`,
Section 3.2.2, lines 915--923): explicit `O(1 / √K + (1 - β₁) / β₁)` Cesaro upper bound. -/
theorem StochasticAdam.thm_d3_opt
    {σ G B D a β₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr_eq : adam.lr = diminishingLrZero a) (ha0 : 0 < a)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_eq : adam.beta2 = diminishingBeta2 b₂) (hb2_0 : 0 < b₂)
    (hab : a + b₂ / 2 = 1 / 2)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      ((d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup / (2 * β₁) +
          (σ ^ 2 / b + G ^ 2) / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))) /
        Real.sqrt (K : ℝ) +
      (D * G + β₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) * ((1 - β₁) / β₁) := by
  have hd3 := adam.thm_d3_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hlr_eq ha0 hβ1_eq hβ1_0 hβ1_1 hβ2_eq hb2_0 (by linarith) hvStar hMono θ_star hD hK
  refine hd3.trans_eq ?_
  have heq := sqrt_rate_eq (A := (d : ℝ) * adam.coordDiffSqSup θ_star * Real.sqrt adam.gradSqSup)
    (c₁ := 2 * β₁) (κ := 1) (c₂ := Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁))
    (V := σ ^ 2 / b + G ^ 2) (D := D) (G := G) (B := B)
    (S := Real.sqrt (σ ^ 2 / b + G ^ 2)) hβ1_0.ne' hab K
  simpa only [one_div_mul_eq_div] using heq

end WithMonotoneCondition

end Papers.arxiv_2206_13290
