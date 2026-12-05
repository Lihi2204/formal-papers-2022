module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen, Nguyen The Vinh, "A Tseng
   type stochastic forward-backward algorithm for monotone inclusions", arXiv:2202.09759 (v1),
   https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09759.ConvergenceRates
public import Papers.arxiv_2202_09759.SaddlePoint

import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.PSeries

/-!
# Joint Intended-Domain Non-Vacuity Verification

Instantiates `StandingAssumptions`, `StochasticTsengFB`, `CompositeMinimization`,
`SaddlePointProblem` (`K = id ≠ 0`), and `StochasticPrimalDual` on a genuinely stochastic
two-point symmetric Bernoulli space (`Bool` with equal atom masses `1 / 2`) and nonzero
stochastic estimator noise at `n = 0`, verifying that all hypotheses of the weak, strong, `O(1/n)`
rate, and ergodic primal-dual gap convergence theorems hold jointly on non-degenerate domain
objects.

## Main declarations

* `nonvacuity_stochastic_composite_and_primal_dual`: joint inhabitation and verification of
  `ae_tendsto_toWeakSpace_zeroSet`, `ae_tendsto_unique_zeroSet_of_uniformlyMonotone`,
  `mean_sq_error_isBigO`, `best_rate_isBigO_inv_nat`, `composite_minimization_rate`,
  `composite_minimization_ae_weak_tendsto`, and `ergodic_primalDualGap_saddle_bound`.

## Source correspondence

* Intended-domain non-vacuity check for Sections 3–4 of `main.tex`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section Helpers1D

private lemma half_sq_hasGradientAt (x : ℝ) :
    HasGradientAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
    simpa [sq, two_mul] using ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
  exact hd.hasGradientAt'

private lemma half_sq_gradient : gradient (fun z : ℝ ↦ z ^ 2 / 2) = id :=
  funext fun x ↦ (half_sq_hasGradientAt x).gradient

private lemma half_sq_convex : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have hd : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by
      linear_combination (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) * hab.symm
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩

private lemma half_sq_diff : Differentiable ℝ (fun z : ℝ ↦ z ^ 2 / 2) := fun x ↦
  (half_sq_hasGradientAt x).differentiableAt

private lemma half_sq_inGamma0 :
    VariationalAnalysis.InGamma0 (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    EReal.continuous_coe_iff.2 half_sq_diff.continuous |>.lowerSemicontinuous,
    VariationalAnalysis.isStronglyConvexWith_zero_iff.1 <| by
      convert (VariationalAnalysis.isStronglyConvexWith_coe_iff (g := fun x : ℝ ↦ x ^ 2 / 2)).2
        (strongConvexOn_zero.2 half_sq_convex) using 1⟩

private lemma half_sq_mem_subdifferential (x : ℝ) :
    x ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) x :=
  (TauCeti.mem_subdifferential_iff (innerₗ ℝ)).2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ by
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (z - x)]⟩

private lemma proximalOp_half_sq {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    VariationalAnalysis.proximalOp (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal))
      ⟨lam, hlam.le⟩ u = u / (1 + lam) := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential half_sq_inGamma0.isProperPotential
    half_sq_inGamma0.convex_epigraph half_sq_inGamma0.lowerSemicontinuous
    (show (0 : ℝ≥0) < ⟨lam, hlam.le⟩ from hlam)]
  have h1p : (0 : ℝ) < 1 + lam := by linarith
  have heq : lam⁻¹ • (u - u / (1 + lam)) = u / (1 + lam) := by
    rw [smul_eq_mul]; field_simp [hlam.ne', h1p.ne']; ring
  change lam⁻¹ • (u - u / (1 + lam)) ∈
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) (u / (1 + lam))
  rw [heq]
  exact half_sq_mem_subdifferential (u / (1 + lam))

private lemma fenchelConjugate_half_sq (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) v =
      ((v ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.fenchelConjugate_le_iff]
    intro x
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - v)]
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) v v
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at h
    convert h using 2; ring

end Helpers1D

section NonVacuity

private noncomputable def boolProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolProb : IsProbabilityMeasure boolProb :=
  ⟨by
    simp only [boolProb, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩

private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' n := by
    split_ifs
    · exact bot_le
    · exact fun _ _ ↦ .of_discrete

private lemma condExp_boolFiltration_half_noise (c : ℝ) :
    let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
    boolProb[fun ω ↦ c + if ω then (1 : ℝ) else (-1 : ℝ) | boolFiltration 0] =ᵐ[boolProb]
      fun _ ↦ c := by
  let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
  refine EventuallyEq.of_eq ?_
  change boolProb[fun ω ↦ c + if ω then (1 : ℝ) else (-1 : ℝ) | ⊥] = fun _ ↦ c
  rw [MeasureTheory.condExp_bot]
  ext _
  have hint_c : Integrable (fun _ : Bool ↦ c) boolProb := integrable_const c
  have hint_n : Integrable (fun ω : Bool ↦ if ω then (1 : ℝ) else (-1 : ℝ)) boolProb :=
    Integrable.of_finite
  have hint_val : ∫ ω : Bool, (if ω then (1 : ℝ) else (-1 : ℝ)) ∂boolProb = 0 := by
    rw [boolProb, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
        (Integrable.of_finite.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv]
  rw [integral_add hint_c hint_n, hint_val, add_zero, integral_const, probReal_univ, one_smul]

private noncomputable def boolCompIter (lam eps : ℕ → ℝ) : ℕ → (Bool → ℝ) × (Bool → ℝ) :=
  Nat.rec (fun _ ↦ 1, fun _ ↦ 1) fun n st ↦
    let xn := st.1; let xPrev := st.2
    let wn : Bool → ℝ := fun ω ↦
      xn ω + inertialParam 1 (eps n) (xn ω) (xPrev ω) * (xn ω - xPrev ω)
    let yn : Bool → ℝ := fun ω ↦ (wn ω - lam n * wn ω) / (1 + lam n)
    let sn : Bool → ℝ := fun ω ↦ yn ω + if n = 0 then (if ω then 1 else -1) else 0
    (fun ω ↦ yn ω - lam n * (sn ω - wn ω), xn)

private lemma memLp_bool (f : Bool → ℝ) :
    let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
    MemLp f 2 boolProb := by
  let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
  refine MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖) (Eventually.of_forall fun ω ↦ ?_)
  cases ω
  · exact le_max_right _ _
  · exact le_max_left _ _

private noncomputable def mkBoolComposite (lam eps : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (heps_nn : ∀ n, 0 ≤ eps n) (heps_sum : Summable eps) :
    CompositeMinimization (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) (fun x : ℝ ↦ x ^ 2 / 2)
      (1 : ℝ≥0) boolFiltration boolProb (fun x ξ : ℝ ↦ x + ξ) :=
  let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
  let xSeq : ℕ → Bool → ℝ := fun n ↦ (boolCompIter lam eps n).1
  let wSeq : ℕ → Bool → ℝ := fun n ω ↦
    xSeq n ω + inertialParam 1 (eps n) (xSeq n ω) (if n = 0 then (1 : ℝ) else xSeq (n - 1) ω) *
      (xSeq n ω - (if n = 0 then (1 : ℝ) else xSeq (n - 1) ω))
  let ySeq : ℕ → Bool → ℝ := fun n ω ↦ (wSeq n ω - lam n * wSeq n ω) / (1 + lam n)
  let ξ'Seq : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then (if ω then 1 else -1) else 0
  have hprev : ∀ n ω, (if n = 0 then (1 : ℝ) else xSeq (n - 1) ω) = (boolCompIter lam eps n).2 ω :=
    fun n ω ↦ by cases n <;> rfl
  have hw_eq' : ∀ n ω, wSeq n ω = (boolCompIter lam eps n).1 ω +
      inertialParam 1 (eps n) ((boolCompIter lam eps n).1 ω) ((boolCompIter lam eps n).2 ω) *
        ((boolCompIter lam eps n).1 ω - (boolCompIter lam eps n).2 ω) := fun n ω ↦ by
    dsimp only [wSeq, xSeq]; rw [hprev n ω]
  have hw0_const : ∀ ω, wSeq 0 ω = 1 := fun ω ↦ by
    change (1 : ℝ) + inertialParam 1 (eps 0) 1 1 * (1 - 1) = 1
    rw [inertialParam_self]; norm_num
  have hy0_const : ∀ ω, ySeq 0 ω = (1 - lam 0) / (1 + lam 0) := fun ω ↦ by
    dsimp only [ySeq]; rw [hw0_const ω]; ring
  { f_inGamma0 := half_sq_inGamma0, h_convex := half_sq_convex, h_diff := half_sq_diff
    grad_h_lip := by rw [half_sq_gradient]; exact LipschitzWith.id
    sol_nonempty := ⟨0, by
      rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
      refine ⟨0, half_sq_mem_subdifferential 0, 0,
        MonotoneOperator.mem_ofFun_iff.2 (by simp [half_sq_gradient]), by simp⟩⟩
    θ := 1, θ_nonneg := zero_le_one, θ_le_one := le_rfl
    lam := lam, lam_pos := hlam, eps := eps, eps_nonneg := heps_nn, eps_summable := heps_sum
    xNeg1 := fun _ ↦ 1, x := xSeq, w := wSeq, y := ySeq, ξ := fun _ _ ↦ 0, ξ' := ξ'Seq
    w_eq := fun n ω ↦ rfl
    y_eq := fun n ω ↦ by
      simp only [add_zero, smul_eq_mul]
      rw [proximalOp_half_sq (hlam n) (wSeq n ω - lam n * wSeq n ω)]
    x_succ_eq := fun n ω ↦ by
      simp only [add_zero, smul_eq_mul]
      change (boolCompIter lam eps (n + 1)).1 ω =
        ySeq n ω - lam n * (ySeq n ω + ξ'Seq n ω - wSeq n ω)
      dsimp only [ySeq, ξ'Seq]; rw [hw_eq' n ω]; rfl
    x_adapted := fun n ↦ by
      cases n with
      | zero => exact stronglyMeasurable_const
      | succ m =>
        change StronglyMeasurable[⊤] (xSeq (m + 1))
        exact Measurable.stronglyMeasurable (measurable_of_finite _)
    w_adapted := fun n ↦ by
      cases n with
      | zero => convert stronglyMeasurable_const (b := (1 : ℝ)) using 1; ext ω; exact hw0_const ω
      | succ m =>
        change StronglyMeasurable[⊤] (wSeq (m + 1))
        exact Measurable.stronglyMeasurable (measurable_of_finite _)
    y_adapted := fun n ↦ by
      cases n with
      | zero =>
        convert stronglyMeasurable_const (b := (1 - lam 0) / (1 + lam 0)) using 1
        ext ω; exact hy0_const ω
      | succ m =>
        change StronglyMeasurable[⊤] (ySeq (m + 1))
        exact Measurable.stronglyMeasurable (measurable_of_finite _)
    r_adapted := fun n ↦ by
      cases n with
      | zero =>
        convert stronglyMeasurable_const (b := (1 : ℝ)) using 1
        ext ω; simp [hw0_const ω]
      | succ m =>
        change StronglyMeasurable[⊤] (fun ω ↦ wSeq (m + 1) ω + 0)
        exact Measurable.stronglyMeasurable (measurable_of_finite _)
    s_measurable := fun _ ↦ measurable_of_finite _
    x_memLp := fun _ ↦ memLp_bool _, w_memLp := fun _ ↦ memLp_bool _
    y_memLp := fun _ ↦ memLp_bool _, r_memLp := fun _ ↦ memLp_bool _
    s_memLp := fun _ ↦ memLp_bool _
    s_unbiased := fun n ↦ by
      cases n with
      | zero =>
        have hfn : (fun ω ↦ ySeq 0 ω + ξ'Seq 0 ω) =
            fun ω ↦ (1 - lam 0) / (1 + lam 0) + if ω then (1 : ℝ) else (-1 : ℝ) :=
          funext fun ω ↦ by simp only [ξ'Seq, ↓reduceIte, hy0_const ω]
        have hgrad : (fun ω ↦ gradient (fun x : ℝ ↦ x ^ 2 / 2) (ySeq 0 ω)) =
            fun _ ↦ (1 - lam 0) / (1 + lam 0) :=
          funext fun ω ↦ by rw [half_sq_gradient, id_eq, hy0_const ω]
        rw [hfn, hgrad]
        exact condExp_boolFiltration_half_noise ((1 - lam 0) / (1 + lam 0))
      | succ m =>
        simp only [ξ'Seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
          half_sq_gradient, id_eq]
        have htop : boolFiltration (m + 1) = ⊤ := by
          change (if m + 1 = 0 then ⊥ else (⊤ : MeasurableSpace Bool)) = ⊤
          simp
        have hm : StronglyMeasurable[boolFiltration (m + 1)] (ySeq (m + 1)) := by
          rw [htop]; exact (measurable_of_finite _).stronglyMeasurable
        exact EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (boolFiltration.le (m + 1)) hm Integrable.of_finite) }

private noncomputable def boolSpdIter :
    ℕ → (Bool → ℝ) × (Bool → ℝ) × (Bool → ℝ) × (Bool → ℝ) :=
  Nat.rec (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) fun n st ↦
    let xn := st.1; let vn := st.2.1; let xPrev := st.2.2.1; let vPrev := st.2.2.2
    let epsn : ℝ := if n = 0 then 1 else 0
    let α : Bool → ℝ := fun ω ↦ inertialParam 1 epsn
      (WithLp.toLp 2 (xn ω, vn ω)) (WithLp.toLp 2 (xPrev ω, vPrev ω))
    let wn : Bool → ℝ := fun ω ↦ xn ω + α ω * (xn ω - xPrev ω)
    let un : Bool → ℝ := fun ω ↦ vn ω + α ω * (vn ω - vPrev ω)
    let yn : Bool → ℝ := fun ω ↦ (3 * wn ω - un ω) / 5
    let zn : Bool → ℝ := fun ω ↦ (3 * un ω + wn ω) / 5
    let noise : Bool → ℝ := fun ω ↦ if n = 0 then (if ω then 1 else -1) else 0
    (fun ω ↦ yn ω - (1 / 4 : ℝ) * (yn ω + noise ω - wn ω) - (1 / 4 : ℝ) * (zn ω - un ω),
      fun ω ↦ zn ω - (1 / 4 : ℝ) * (zn ω + noise ω - un ω) + (1 / 4 : ℝ) * (yn ω - wn ω),
      xn, vn)

/-- **Joint intended-domain non-vacuity**: on a genuinely stochastic symmetric Bernoulli space
`(Ω, mΩ, P)` with distinct positive-probability atoms `ω₁ ≠ ω₂` (`0 < P.real {ω₁}`,
`0 < P.real {ω₂}`), we jointly instantiate `CompositeMinimization` (and its
`StandingAssumptions` and `StochasticTsengFB`) with nonzero random estimator noise at `n = 0`
(`gradH(y_0, ξ'_0 ω₁) ≠ ∇h(y_0 ω₁)`), nontrivial `SaddlePointProblem ℝ ℝ` (`K = id ≠ 0`), and
`StochasticPrimalDual` with nonzero primal and dual gradient noise at `n = 0`, verifying all
hypotheses of `ae_tendsto_toWeakSpace_zeroSet`, `ae_tendsto_unique_zeroSet_of_uniformlyMonotone`,
`mean_sq_error_isBigO`, `best_rate_isBigO_inv_nat`, `composite_minimization_rate`,
`composite_minimization_ae_weak_tendsto`, and `ergodic_primalDualGap_saddle_bound`. -/
theorem nonvacuity_stochastic_composite_and_primal_dual :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (data_const data_decay : CompositeMinimization (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal))
        (fun x : ℝ ↦ x ^ 2 / 2) (1 : ℝ≥0) ℱ P (fun x ξ : ℝ ↦ x + ξ))
      (prob_spd : SaddlePointProblem ℝ ℝ)
      (alg_spd : StochasticPrimalDual prob_spd ℱ P)
      (ω₁ ω₂ : Ω),
      ω₁ ≠ ω₂ ∧ 0 < P.real {ω₁} ∧ 0 < P.real {ω₂} ∧
      prob_spd.K ≠ 0 ∧
      data_const.y 0 ω₁ + data_const.ξ' 0 ω₁ ≠ gradient (fun x : ℝ ↦ x ^ 2 / 2)
        (data_const.y 0 ω₁) ∧
      data_decay.y 0 ω₁ + data_decay.ξ' 0 ω₁ ≠ gradient (fun x : ℝ ↦ x ^ 2 / 2)
        (data_decay.y 0 ω₁) ∧
      alg_spd.sH 0 ω₁ ≠ gradient prob_spd.h (alg_spd.y 0 ω₁) ∧
      alg_spd.sL 0 ω₁ ≠ gradient prob_spd.ℓ (alg_spd.z 0 ω₁) ∧
      (∃ xStar : Ω → ℝ, Measurable xStar ∧
        (∀ᵐ ω ∂P, xStar ω ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ ℝ)
              (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)))
            (MonotoneOperator.ofFun (gradient (fun x : ℝ ↦ x ^ 2 / 2))))) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (data_const.x n ω)) atTop
          (𝓝 (toWeakSpace ℝ ℝ (xStar ω)))) ∧
      (∃! p : ℝ, p ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ ℝ)
              (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)))
            (MonotoneOperator.ofFun (gradient (fun x : ℝ ↦ x ^ 2 / 2)))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ data_decay.x n ω) atTop (𝓝 p)) ∧
        (fun n ↦ ∫ ω, ‖data_decay.x n ω - p‖ ^ 2 ∂P) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) + (n : ℝ) ^ (1 - (2 : ℝ))) ∧
        (fun n ↦ ∫ ω, ‖data_decay.x n ω - p‖ ^ 2 ∂P) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹)) ∧
      (∀ N : ℕ,
        let C_err : ℝ := ∑' n, ((alg_spd.lam n) ^ 2 *
            (∫ ω, (‖alg_spd.sH n ω - gradient prob_spd.h (alg_spd.y n ω)‖ ^ 2 +
              ‖alg_spd.sL n ω - gradient prob_spd.ℓ (alg_spd.z n ω)‖ ^ 2) ∂P) +
          (1 + 1 / (1 : ℝ)) * (alg_spd.lam n) ^ 2 *
            (∫ ω, (‖alg_spd.rH n ω - gradient prob_spd.h (alg_spd.w n ω)‖ ^ 2 +
              ‖alg_spd.rL n ω - gradient prob_spd.ℓ (alg_spd.u n ω)‖ ^ 2) ∂P) +
          ((alg_spd.eps n) ^ 2 + alg_spd.eps n))
        let S : ℝ := ∑' n, alg_spd.eps n; let T : ℝ := ∏' n, (1 + alg_spd.eps n)
        ∫ ω, (primalDualGap prob_spd (ergodicPrimalAvg alg_spd N ω, prob_spd.vStar) -
            primalDualGap prob_spd (prob_spd.xStar, ergodicDualAvg alg_spd N ω)).toReal ∂P ≤
          ((1 / 2 : ℝ) * (1 + S * T) *
            (‖(1 : ℝ) - prob_spd.xStar‖ ^ 2 + ‖(1 : ℝ) - prob_spd.vStar‖ ^ 2 + C_err)) /
            (∑ n ∈ Finset.range (N + 1), alg_spd.lam n)) := by
  let : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
  let lam_const : ℕ → ℝ := fun _ ↦ 1 / 2
  let eps_const : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  let data_const := mkBoolComposite lam_const eps_const (fun _ ↦ by norm_num [lam_const])
    (fun n ↦ by dsimp only [eps_const]; split_ifs <;> norm_num) ⟨1, hasSum_ite_eq 0 1⟩
  let lam_decay : ℕ → ℝ := fun n ↦ if n = 0 then 8 else 8 / (n : ℝ)
  let eps_decay : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
  have hlam_decay_pos : ∀ n, 0 < lam_decay n := fun n ↦ by
    cases n with
    | zero => norm_num [lam_decay]
    | succ m => dsimp only [lam_decay]; positivity
  have heps_decay_sum : Summable eps_decay := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    rw [← summable_nat_add_iff 1] at hs
    refine hs.congr fun n ↦ ?_
    dsimp only [eps_decay]; push_cast; rfl
  let data_decay := mkBoolComposite lam_decay eps_decay hlam_decay_pos
    (fun n ↦ by dsimp only [eps_decay]; positivity) heps_decay_sum
  let prob_spd : SaddlePointProblem ℝ ℝ :=
    { f := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal), g := fun v ↦ ((v ^ 2 / 2 : ℝ) : EReal)
      h := fun x ↦ x ^ 2 / 2, ℓ := fun v ↦ v ^ 2 / 2
      K := ContinuousLinearMap.id ℝ ℝ, Lh := 1, Lℓ := 1
      f_gamma0 := half_sq_inGamma0, g_gamma0 := half_sq_inGamma0
      h_convex := half_sq_convex, h_diff := half_sq_diff
      h_grad_lip := by rw [half_sq_gradient]; exact LipschitzWith.id
      ℓ_convex := half_sq_convex, ℓ_diff := half_sq_diff
      ℓ_grad_lip := by rw [half_sq_gradient]; exact LipschitzWith.id
      xStar := 0, vStar := 0
      saddle := fun x v ↦ by
        simp only [fenchelConjugate_half_sq, zero_pow two_ne_zero, zero_div, EReal.coe_zero,
          ContinuousLinearMap.id_apply, inner_zero_left, inner_zero_right, add_zero, sub_zero,
          zero_sub]
        refine ⟨?_, ?_⟩
        · rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          nlinarith [sq_nonneg v]
        · rw [← EReal.coe_add, EReal.coe_nonneg]
          positivity }
  let xSpd : ℕ → Bool → ℝ := fun n ↦ (boolSpdIter n).1
  let vSpd : ℕ → Bool → ℝ := fun n ↦ (boolSpdIter n).2.1
  let wSpd : ℕ → Bool → ℝ := fun n ω ↦ xSpd n ω + inertialParam 1 (eps_const n)
    (WithLp.toLp 2 (xSpd n ω, vSpd n ω))
    (WithLp.toLp 2 (if n = 0 then (1 : ℝ) else xSpd (n - 1) ω,
      if n = 0 then (1 : ℝ) else vSpd (n - 1) ω)) *
    (xSpd n ω - (if n = 0 then (1 : ℝ) else xSpd (n - 1) ω))
  let uSpd : ℕ → Bool → ℝ := fun n ω ↦ vSpd n ω + inertialParam 1 (eps_const n)
    (WithLp.toLp 2 (xSpd n ω, vSpd n ω))
    (WithLp.toLp 2 (if n = 0 then (1 : ℝ) else xSpd (n - 1) ω,
      if n = 0 then (1 : ℝ) else vSpd (n - 1) ω)) *
    (vSpd n ω - (if n = 0 then (1 : ℝ) else vSpd (n - 1) ω))
  let ySpd : ℕ → Bool → ℝ := fun n ω ↦ (3 * wSpd n ω - uSpd n ω) / 5
  let zSpd : ℕ → Bool → ℝ := fun n ω ↦ (3 * uSpd n ω + wSpd n ω) / 5
  let noiseSpd : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then (if ω then 1 else -1) else 0
  have hprev_spd : ∀ n ω,
      ((if n = 0 then (1 : ℝ) else xSpd (n - 1) ω) = (boolSpdIter n).2.2.1 ω) ∧
      ((if n = 0 then (1 : ℝ) else vSpd (n - 1) ω) = (boolSpdIter n).2.2.2 ω) :=
    fun n ω ↦ by cases n <;> exact ⟨rfl, rfl⟩
  have hwSpd_eq' : ∀ n ω, wSpd n ω = (boolSpdIter n).1 ω + inertialParam 1 (eps_const n)
      (WithLp.toLp 2 ((boolSpdIter n).1 ω, (boolSpdIter n).2.1 ω))
      (WithLp.toLp 2 ((boolSpdIter n).2.2.1 ω, (boolSpdIter n).2.2.2 ω)) *
      ((boolSpdIter n).1 ω - (boolSpdIter n).2.2.1 ω) := fun n ω ↦ by
    dsimp only [wSpd, xSpd, vSpd]; rw [(hprev_spd n ω).1, (hprev_spd n ω).2]
  have huSpd_eq' : ∀ n ω, uSpd n ω = (boolSpdIter n).2.1 ω + inertialParam 1 (eps_const n)
      (WithLp.toLp 2 ((boolSpdIter n).1 ω, (boolSpdIter n).2.1 ω))
      (WithLp.toLp 2 ((boolSpdIter n).2.2.1 ω, (boolSpdIter n).2.2.2 ω)) *
      ((boolSpdIter n).2.1 ω - (boolSpdIter n).2.2.2 ω) := fun n ω ↦ by
    dsimp only [uSpd, xSpd, vSpd]; rw [(hprev_spd n ω).1, (hprev_spd n ω).2]
  have hw0_spd : ∀ ω, wSpd 0 ω = 1 := fun ω ↦ by
    change (1 : ℝ) + inertialParam 1 (eps_const 0)
        (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) * (1 - 1) = 1
    rw [inertialParam_self]; norm_num
  have hu0_spd : ∀ ω, uSpd 0 ω = 1 := fun ω ↦ by
    change (1 : ℝ) + inertialParam 1 (eps_const 0)
        (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) * (1 - 1) = 1
    rw [inertialParam_self]; norm_num
  have hy0_spd : ∀ ω, ySpd 0 ω = 2 / 5 := fun ω ↦ by
    dsimp only [ySpd]; rw [hw0_spd ω, hu0_spd ω]; norm_num
  have hz0_spd : ∀ ω, zSpd 0 ω = 4 / 5 := fun ω ↦ by
    dsimp only [zSpd]; rw [hw0_spd ω, hu0_spd ω]; norm_num
  let alg_spd : StochasticPrimalDual prob_spd boolFiltration boolProb :=
    { θ := 1, θ_nonneg := zero_le_one, θ_le_one := le_rfl
      lam := fun _ ↦ 1 / 4, lam_pos := fun _ ↦ by norm_num
      eps := eps_const, eps_nonneg := fun n ↦ by dsimp only [eps_const]; split_ifs <;> norm_num
      eps_summable := ⟨1, hasSum_ite_eq 0 1⟩
      xNeg1 := fun _ ↦ 1, vNeg1 := fun _ ↦ 1
      x := xSpd, v := vSpd, w := wSpd, u := uSpd, y := ySpd, z := zSpd
      rH := wSpd, sH := fun n ω ↦ ySpd n ω + noiseSpd n ω
      rL := uSpd, sL := fun n ω ↦ zSpd n ω + noiseSpd n ω
      w_eq := fun n ω ↦ rfl, u_eq := fun n ω ↦ rfl
      y_eq := fun n ω ↦ by
        simp only [prob_spd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          smul_eq_mul]
        rw [proximalOp_half_sq (lam := 1 / 4) (by norm_num)]
        dsimp only [ySpd]; ring
      z_eq := fun n ω ↦ by
        simp only [prob_spd, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [funext fenchelConjugate_half_sq, proximalOp_half_sq (lam := 1 / 4) (by norm_num)]
        dsimp only [zSpd]; ring
      v_succ_eq := fun n ω ↦ by
        simp only [prob_spd, ContinuousLinearMap.id_apply, smul_eq_mul]
        change (boolSpdIter (n + 1)).2.1 ω =
          zSpd n ω - (1 / 4 : ℝ) * (zSpd n ω + noiseSpd n ω - uSpd n ω) +
            (1 / 4 : ℝ) * (ySpd n ω - wSpd n ω)
        dsimp only [ySpd, zSpd, noiseSpd]; rw [hwSpd_eq' n ω, huSpd_eq' n ω]; rfl
      x_succ_eq := fun n ω ↦ by
        simp only [prob_spd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          smul_eq_mul]
        change (boolSpdIter (n + 1)).1 ω =
          ySpd n ω - (1 / 4 : ℝ) * (ySpd n ω + noiseSpd n ω - wSpd n ω) -
            (1 / 4 : ℝ) * (zSpd n ω - uSpd n ω)
        dsimp only [ySpd, zSpd, noiseSpd]; rw [hwSpd_eq' n ω, huSpd_eq' n ω]; rfl
      x_adapted := fun n ↦ by
        cases n with | zero => exact stronglyMeasurable_const | succ m =>
          change StronglyMeasurable[⊤] (xSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      v_adapted := fun n ↦ by
        cases n with | zero => exact stronglyMeasurable_const | succ m =>
          change StronglyMeasurable[⊤] (vSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      w_adapted := fun n ↦ by
        cases n with
        | zero => convert stronglyMeasurable_const (b := (1 : ℝ)) using 1; ext ω; exact hw0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (wSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      u_adapted := fun n ↦ by
        cases n with
        | zero => convert stronglyMeasurable_const (b := (1 : ℝ)) using 1; ext ω; exact hu0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (uSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      y_adapted := fun n ↦ by
        cases n with
        | zero =>
          convert stronglyMeasurable_const (b := (2 / 5 : ℝ)) using 1; ext ω; exact hy0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (ySpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      z_adapted := fun n ↦ by
        cases n with
        | zero =>
          convert stronglyMeasurable_const (b := (4 / 5 : ℝ)) using 1; ext ω; exact hz0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (zSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      rH_adapted := fun n ↦ by
        cases n with
        | zero => convert stronglyMeasurable_const (b := (1 : ℝ)) using 1; ext ω; exact hw0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (wSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      rL_adapted := fun n ↦ by
        cases n with
        | zero => convert stronglyMeasurable_const (b := (1 : ℝ)) using 1; ext ω; exact hu0_spd ω
        | succ m =>
          change StronglyMeasurable[⊤] (uSpd (m + 1))
          exact Measurable.stronglyMeasurable (measurable_of_finite _)
      sH_measurable := fun _ ↦ measurable_of_finite _
      sL_measurable := fun _ ↦ measurable_of_finite _
      x_memLp := fun _ ↦ memLp_bool _, v_memLp := fun _ ↦ memLp_bool _
      w_memLp := fun _ ↦ memLp_bool _, u_memLp := fun _ ↦ memLp_bool _
      y_memLp := fun _ ↦ memLp_bool _, z_memLp := fun _ ↦ memLp_bool _
      rH_memLp := fun _ ↦ memLp_bool _, rL_memLp := fun _ ↦ memLp_bool _
      sH_memLp := fun _ ↦ memLp_bool _, sL_memLp := fun _ ↦ memLp_bool _
      sH_unbiased := fun n ↦ by
        cases n with
        | zero =>
          have hfn : (fun ω ↦ ySpd 0 ω + noiseSpd 0 ω) =
              fun ω ↦ (2 / 5 : ℝ) + if ω then (1 : ℝ) else (-1 : ℝ) :=
            funext fun ω ↦ by simp only [noiseSpd, ↓reduceIte, hy0_spd ω]
          have hgrad : (fun ω ↦ gradient prob_spd.h (ySpd 0 ω)) = fun _ ↦ (2 / 5 : ℝ) :=
            funext fun ω ↦ by simp [prob_spd, half_sq_gradient, hy0_spd ω]
          rw [hfn, hgrad]; exact condExp_boolFiltration_half_noise (2 / 5)
        | succ m =>
          simp only [prob_spd, half_sq_gradient, id_eq, noiseSpd, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, add_zero]
          have htop : boolFiltration (m + 1) = ⊤ := by
            change (if m + 1 = 0 then ⊥ else (⊤ : MeasurableSpace Bool)) = ⊤
            simp
          have hm : StronglyMeasurable[boolFiltration (m + 1)] (ySpd (m + 1)) := by
            rw [htop]; exact (measurable_of_finite _).stronglyMeasurable
          exact EventuallyEq.of_eq
            (condExp_of_stronglyMeasurable (boolFiltration.le (m + 1)) hm Integrable.of_finite)
      sL_unbiased := fun n ↦ by
        cases n with
        | zero =>
          have hfn : (fun ω ↦ zSpd 0 ω + noiseSpd 0 ω) =
              fun ω ↦ (4 / 5 : ℝ) + if ω then (1 : ℝ) else (-1 : ℝ) :=
            funext fun ω ↦ by simp only [noiseSpd, ↓reduceIte, hz0_spd ω]
          have hgrad : (fun ω ↦ gradient prob_spd.ℓ (zSpd 0 ω)) = fun _ ↦ (4 / 5 : ℝ) :=
            funext fun ω ↦ by simp [prob_spd, half_sq_gradient, hz0_spd ω]
          rw [hfn, hgrad]; exact condExp_boolFiltration_half_noise (4 / 5)
        | succ m =>
          simp only [prob_spd, half_sq_gradient, id_eq, noiseSpd, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, add_zero]
          have htop : boolFiltration (m + 1) = ⊤ := by
            change (if m + 1 = 0 then ⊥ else (⊤ : MeasurableSpace Bool)) = ⊤
            simp
          have hm : StronglyMeasurable[boolFiltration (m + 1)] (zSpd (m + 1)) := by
            rw [htop]; exact (measurable_of_finite _).stronglyMeasurable
          exact EventuallyEq.of_eq
            (condExp_of_stronglyMeasurable (boolFiltration.le (m + 1)) hm Integrable.of_finite) }
  have htrue_pos : 0 < boolProb.real {true} := by
    have hmem : boolProb {true} = (1 / 2 : ℝ≥0∞) := by
      simp [boolProb, add_apply, smul_apply, Measure.dirac_apply' _ .of_discrete]
    rw [measureReal_def, hmem]; norm_num [ENNReal.toReal_inv]
  have hfalse_pos : 0 < boolProb.real {false} := by
    have hmem : boolProb {false} = (1 / 2 : ℝ≥0∞) := by
      simp [boolProb, add_apply, smul_apply, Measure.dirac_apply' _ .of_discrete]
    rw [measureReal_def, hmem]; norm_num [ENNReal.toReal_inv]
  have hK_ne0 : prob_spd.K ≠ 0 := by
    intro h0; have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h0; norm_num [prob_spd] at h1
  have hnoise_const :
      data_const.y 0 true + data_const.ξ' 0 true ≠
        gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.y 0 true) := by
    rw [half_sq_gradient, id_eq]
    dsimp only [data_const, mkBoolComposite]; simp only [↓reduceIte, ne_eq, add_eq_left]; norm_num
  have hnoise_decay :
      data_decay.y 0 true + data_decay.ξ' 0 true ≠
        gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.y 0 true) := by
    rw [half_sq_gradient, id_eq]
    dsimp only [data_decay, mkBoolComposite]; simp only [↓reduceIte, ne_eq, add_eq_left]; norm_num
  have hnoise_spdH : alg_spd.sH 0 true ≠ gradient prob_spd.h (alg_spd.y 0 true) := by
    dsimp only [alg_spd, prob_spd, noiseSpd]
    rw [half_sq_gradient, id_eq]
    simp only [↓reduceIte, ne_eq, add_eq_left]; norm_num
  have hnoise_spdL : alg_spd.sL 0 true ≠ gradient prob_spd.ℓ (alg_spd.z 0 true) := by
    dsimp only [alg_spd, prob_spd, noiseSpd]
    rw [half_sq_gradient, id_eq]
    simp only [↓reduceIte, ne_eq, add_eq_left]; norm_num
  have hconst_w_ce : ∀ᵐ ω ∂boolProb, Summable (fun n ↦
      boolProb[fun ω' ↦ ‖(data_const.w n ω' + data_const.ξ n ω') -
        gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.w n ω')‖ ^ 2 | boolFiltration n] ω) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have h0 : (fun n ↦ boolProb[fun ω' ↦ ‖(data_const.w n ω' + data_const.ξ n ω') -
          gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.w n ω')‖ ^ 2 | boolFiltration n] ω) =
        0 := by
      ext n
      simp only [data_const, mkBoolComposite, half_sq_gradient, id_eq, add_zero, sub_self,
        norm_zero, zero_pow two_ne_zero]
      rw [show (fun _ : Bool ↦ (0 : ℝ)) = (0 : Bool → ℝ) from rfl, condExp_zero]; rfl
    rw [h0]; exact summable_zero
  have hconst_y_ce : ∀ᵐ ω ∂boolProb, Summable (fun n ↦
      boolProb[fun ω' ↦ ‖(data_const.y n ω' + data_const.ξ' n ω') -
        gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.y n ω')‖ ^ 2 | boolFiltration n] ω) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have h0 : (fun n ↦ boolProb[fun ω' ↦ ‖(data_const.y n ω' + data_const.ξ' n ω') -
          gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.y n ω')‖ ^ 2 | boolFiltration n] ω) =
        fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n; cases n with
      | zero =>
        have hfn : (fun ω' : Bool ↦ ‖(data_const.y 0 ω' + data_const.ξ' 0 ω') -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.y 0 ω')‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := funext fun ω' ↦ by
          simp only [data_const, mkBoolComposite, half_sq_gradient, id_eq, add_sub_cancel_left]
          cases ω' <;> norm_num
        rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le 0)]
        simp
      | succ m =>
        have hfn : (fun ω' : Bool ↦ ‖(data_const.y (m + 1) ω' + data_const.ξ' (m + 1) ω') -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.y (m + 1) ω')‖ ^ 2) =
            fun _ ↦ (0 : ℝ) := funext fun ω' ↦ by
          simp [data_const, mkBoolComposite, half_sq_gradient]
        rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le (m + 1))]
        simp
    rw [h0]; exact ⟨1, hasSum_ite_eq 0 1⟩
  have hweak_cm := composite_minimization_ae_weak_tendsto data_const (by norm_num)
    (ε := 1 / 4) (by norm_num) (by norm_num) (fun _ ↦ by norm_num [data_const, mkBoolComposite])
    (fun _ ↦ by norm_num [data_const, mkBoolComposite]) hconst_w_ce hconst_y_ce
  have hconst_r_sum : ∀ᵐ ω ∂boolProb, Summable (fun n ↦
      ‖data_const.toStochasticTsengFB.r n ω -
        gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.toStochasticTsengFB.w n ω)‖ ^ 2) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have h0 : (fun n ↦ ‖data_const.toStochasticTsengFB.r n ω -
          gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_const.toStochasticTsengFB.w n ω)‖ ^ 2) =
        0 := funext fun n ↦ by
      rw [CompositeMinimization.toStochasticTsengFB_r, CompositeMinimization.toStochasticTsengFB_w]
      simp [data_const, mkBoolComposite, half_sq_gradient]
    rw [h0]; exact summable_zero
  have hweak_ts := ae_tendsto_toWeakSpace_zeroSet data_const.toStandingAssumptions (by norm_num)
    data_const.toStochasticTsengFB (ε := 1 / 4) (by norm_num) (by norm_num)
    (fun _ ↦ by
      rw [CompositeMinimization.toStochasticTsengFB_lam]; norm_num [data_const, mkBoolComposite])
    (fun _ ↦ by
      rw [CompositeMinimization.toStochasticTsengFB_lam]; norm_num [data_const, mkBoolComposite])
    hconst_y_ce hconst_r_sum
  have hweak : ∃ xStar : Bool → ℝ, Measurable xStar ∧
      (∀ᵐ ω ∂boolProb, xStar ω ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ ℝ)
            (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)))
          (MonotoneOperator.ofFun (gradient (fun x : ℝ ↦ x ^ 2 / 2))))) ∧
      ∀ᵐ ω ∂boolProb, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (data_const.x n ω)) atTop
        (𝓝 (toWeakSpace ℝ ℝ (xStar ω))) := by
    obtain ⟨xStar, hx_meas, hx_mem, hx_lim⟩ := hweak_cm
    obtain ⟨xStar', _, _, hx'_lim⟩ := hweak_ts
    refine ⟨xStar, hx_meas, hx_mem, ?_⟩
    filter_upwards [hx_lim, hx'_lim] with ω h1 _
    exact h1
  have hrate : ∃! p : ℝ, p ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ ℝ)
            (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)))
          (MonotoneOperator.ofFun (gradient (fun x : ℝ ↦ x ^ 2 / 2)))) ∧
      (∀ᵐ ω ∂boolProb, Tendsto (fun n ↦ data_decay.x n ω) atTop (𝓝 p)) ∧
      (fun n ↦ ∫ ω, ‖data_decay.x n ω - p‖ ^ 2 ∂boolProb) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) + (n : ℝ) ^ (1 - (2 : ℝ))) ∧
      (fun n ↦ ∫ ω, ‖data_decay.x n ω - p‖ ^ 2 ∂boolProb) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have hf_strong : VariationalAnalysis.IsStronglyConvexWith (1 : ℝ)
        (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) := by
      convert VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := ℝ) 1 using 2 with z
      rw [Real.norm_eq_abs, sq_abs, show (1 : ℝ) / 2 * z ^ 2 = z ^ 2 / 2 by ring]
    have heps_O : data_decay.eps =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨1, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      dsimp only [data_decay, mkBoolComposite, eps_decay]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hvar : ∀ n, ∀ᵐ ω ∂boolProb,
        boolProb[fun ω' ↦ ‖(data_decay.y n ω' + data_decay.ξ' n ω') -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.y n ω')‖ ^ 2 +
          ‖(data_decay.w n ω' + data_decay.ξ n ω') -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.w n ω')‖ ^ 2 |
          boolFiltration n] ω ≤ (1 : ℝ) := fun n ↦ by
      cases n with
      | zero =>
        have hfn : (fun ω' : Bool ↦
            ‖(data_decay.y 0 ω' + data_decay.ξ' 0 ω') -
                gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.y 0 ω')‖ ^ 2 +
              ‖(data_decay.w 0 ω' + data_decay.ξ 0 ω') -
                gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.w 0 ω')‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := funext fun ω' ↦ by
          simp only [data_decay, mkBoolComposite, half_sq_gradient, id_eq, add_sub_cancel_left,
            add_zero, sub_self, norm_zero, zero_pow two_ne_zero]
          cases ω' <;> norm_num
        rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le 0)]
        exact Eventually.of_forall fun _ ↦ le_rfl
      | succ m =>
        have hfn : (fun ω' : Bool ↦
            ‖(data_decay.y (m + 1) ω' + data_decay.ξ' (m + 1) ω') -
                gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.y (m + 1) ω')‖ ^ 2 +
              ‖(data_decay.w (m + 1) ω' + data_decay.ξ (m + 1) ω') -
                gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.w (m + 1) ω')‖ ^ 2) =
            fun _ ↦ (0 : ℝ) := funext fun ω' ↦ by
          simp [data_decay, mkBoolComposite, half_sq_gradient]
        rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le (m + 1))]
        exact Eventually.of_forall fun _ ↦ zero_le_one
    have hlam_decay_sq : Summable (fun n ↦ (data_decay.toStochasticTsengFB.lam n) ^ 2) := by
      have hs := ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)).mul_left (64 : ℝ)
      rw [← summable_nat_add_iff 1] at hs ⊢
      refine hs.congr fun n ↦ ?_
      change 64 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) = lam_decay (n + 1) ^ 2
      simp only [lam_decay, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      push_cast; field_simp [hpos.ne']; ring
    have hlam_decay_not_sum : ¬ Summable data_decay.toStochasticTsengFB.lam := by
      intro hs
      have hs1 := ((summable_nat_add_iff 1).2 hs).mul_left (1 / 8 : ℝ)
      have hinv : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := hs1.congr fun n ↦ by
        change (1 / 8 : ℝ) * lam_decay (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹
        simp only [lam_decay, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        push_cast; ring
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hinv)
    have hdecay_r_wsum : ∀ᵐ ω ∂boolProb, Summable (fun n ↦
        (data_decay.toStochasticTsengFB.lam n) ^ 2 *
          ‖data_decay.toStochasticTsengFB.r n ω -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.w n ω)‖ ^ 2) := by
      refine Eventually.of_forall fun ω ↦ ?_
      have h0 : (fun n ↦ (data_decay.toStochasticTsengFB.lam n) ^ 2 *
            ‖data_decay.toStochasticTsengFB.r n ω -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.w n ω)‖ ^ 2) =
          0 := funext fun n ↦ by
        rw [CompositeMinimization.toStochasticTsengFB_lam,
          CompositeMinimization.toStochasticTsengFB_r, CompositeMinimization.toStochasticTsengFB_w]
        simp [data_decay, mkBoolComposite, half_sq_gradient]
      rw [h0]; exact summable_zero
    have hdecay_s_wsum : ∀ᵐ ω ∂boolProb, Summable (fun n ↦
        (data_decay.toStochasticTsengFB.lam n) ^ 2 *
          boolProb[fun ω' ↦ ‖data_decay.toStochasticTsengFB.s n ω' -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.y n ω')‖ ^ 2 |
            boolFiltration n] ω) := by
      refine Eventually.of_forall fun ω ↦ ?_
      have h0 : (fun n ↦ (data_decay.toStochasticTsengFB.lam n) ^ 2 *
            boolProb[fun ω' ↦ ‖data_decay.toStochasticTsengFB.s n ω' -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.y n ω')‖ ^ 2 |
              boolFiltration n] ω) = fun n ↦ if n = 0 then (64 : ℝ) else 0 := by
        ext n; cases n with
        | zero =>
          have hfn : (fun ω' : Bool ↦ ‖data_decay.toStochasticTsengFB.s 0 ω' -
                gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.y 0 ω')‖ ^ 2) =
              fun _ ↦ (1 : ℝ) := funext fun ω' ↦ by
            simp only [CompositeMinimization.toStochasticTsengFB_s,
              CompositeMinimization.toStochasticTsengFB_y, data_decay, mkBoolComposite,
              half_sq_gradient, id_eq]
            cases ω' <;> norm_num
          rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le 0)]
          rw [CompositeMinimization.toStochasticTsengFB_lam]
          simp [data_decay, mkBoolComposite, lam_decay]
          norm_num
        | succ m =>
          have hfn : (fun ω' : Bool ↦ ‖data_decay.toStochasticTsengFB.s (m + 1) ω' -
                gradient (fun x : ℝ ↦ x ^ 2 / 2)
                  (data_decay.toStochasticTsengFB.y (m + 1) ω')‖ ^ 2) =
              fun _ ↦ (0 : ℝ) := funext fun ω' ↦ by
            rw [CompositeMinimization.toStochasticTsengFB_s,
              CompositeMinimization.toStochasticTsengFB_y]
            simp [data_decay, mkBoolComposite, half_sq_gradient]
          rw [hfn, condExp_const (μ := boolProb) (boolFiltration.le (m + 1))]
          simp
      rw [h0]; exact ⟨64, hasSum_ite_eq 0 64⟩
    have hA_str : MonotoneOperator.IsSetStronglyMonotone (1 : ℝ)
        (TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal))) :=
      hf_strong.isSetStronglyMonotone_subdifferential
    let φ₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 : ℝ) * t ^ 2)
    have hφ₁ : VariationalAnalysis.IsIncreasingModulus φ₁ :=
      ⟨⟨by simp [φ₁], fun t ht ↦ ENNReal.ofReal_pos.2 (by positivity)⟩,
        fun a (ha : 0 ≤ a) b _ hab ↦ ENNReal.ofReal_le_ofReal (by nlinarith)⟩
    have hA_mod : VariationalAnalysis.IsMonotoneWithModulus φ₁
        (TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal))) :=
      (VariationalAnalysis.isMonotoneWithModulus_quad_iff zero_le_one).2 hA_str
    obtain ⟨p, ⟨hp_mem, hp_tend⟩, hp_uniq⟩ :=
      ae_tendsto_unique_zeroSet_of_uniformlyMonotone data_decay.toStandingAssumptions
        data_decay.toStochasticTsengFB hφ₁ (Or.inl hA_mod)
        hlam_decay_sq hlam_decay_not_sum hdecay_r_wsum hdecay_s_wsum
    have hvar2 : ∀ n, ∀ᵐ ω ∂boolProb,
        boolProb[fun ω' ↦ 2 * ‖data_decay.toStochasticTsengFB.r n ω' -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.w n ω')‖ ^ 2 +
            ‖data_decay.toStochasticTsengFB.s n ω' -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.y n ω')‖ ^ 2 |
          boolFiltration n] ω ≤ (2 : ℝ) := fun n ↦ by
      filter_upwards [hvar n] with ω hω
      convert hω.trans (by norm_num : (1 : ℝ) ≤ 2) using 2
      have heq : (fun ω' : Bool ↦ 2 * ‖data_decay.toStochasticTsengFB.r n ω' -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.w n ω')‖ ^ 2 +
          ‖data_decay.toStochasticTsengFB.s n ω' -
            gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.toStochasticTsengFB.y n ω')‖ ^ 2) =
          fun ω' : Bool ↦ ‖(data_decay.y n ω' + data_decay.ξ' n ω') -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.y n ω')‖ ^ 2 +
            ‖(data_decay.w n ω' + data_decay.ξ n ω') -
              gradient (fun x : ℝ ↦ x ^ 2 / 2) (data_decay.w n ω')‖ ^ 2 := funext fun ω' ↦ by
        rw [CompositeMinimization.toStochasticTsengFB_r,
          CompositeMinimization.toStochasticTsengFB_w,
          CompositeMinimization.toStochasticTsengFB_s,
          CompositeMinimization.toStochasticTsengFB_y]
        simp [data_decay, mkBoolComposite, half_sq_gradient]
      rw [heq]
    have hlam' : ∃ N_step, ∀ n ≥ N_step,
        data_decay.toStochasticTsengFB.lam n = 4 * (2 : ℝ) / ((1 : ℝ) * (n : ℝ)) :=
      ⟨1, fun n hn ↦ by
        change lam_decay n = 4 * 2 / (1 * (n : ℝ))
        dsimp only [lam_decay]
        simp only [Nat.ne_of_gt hn, ↓reduceIte, one_mul]; ring⟩
    have hrate_mse := (mean_sq_error_isBigO data_decay.toStandingAssumptions
      data_decay.toStochasticTsengFB zero_lt_one (Or.inl hA_str) (α := 1) (by norm_num) le_rfl
      (by norm_num) (by simpa [Real.rpow_one] using hlam') (by norm_num) (by norm_num : (1 : ℝ) < 2)
      hvar2 heps_O (β := 2) (by norm_num) le_rfl hp_mem).2.1 ⟨rfl, by norm_num⟩
    have hrate_best := best_rate_isBigO_inv_nat data_decay.toStandingAssumptions
      data_decay.toStochasticTsengFB zero_lt_one (Or.inl hA_str) (by norm_num : (1 : ℝ) < 2)
      hlam' (by norm_num) le_rfl hvar2 heps_O le_rfl hp_mem
    obtain ⟨p', ⟨hp'_mem, hp'_rate⟩, _⟩ :=
      composite_minimization_rate data_decay zero_lt_one hf_strong
        (fun n hn ↦ by
          dsimp only [data_decay, mkBoolComposite, lam_decay]
          simp only [Nat.ne_of_gt hn, ↓reduceIte, one_mul])
        heps_O zero_le_one hvar
    have hp'_eq : p' = p := by
      by_contra hne
      have hpos : 0 < ‖p' - p‖ := norm_sub_pos_iff.2 hne
      have hAB_mod := opAdd_modulus_of_left_or_right
        data_decay.toStandingAssumptions.A_maxMono.isSetMonotone
        data_decay.toStandingAssumptions.B_mono (Or.inl hA_mod)
      have hle := hAB_mod (MonotoneOperator.mem_zeroSet_iff.1 hp'_mem)
        (MonotoneOperator.mem_zeroSet_iff.1 hp_mem)
      rw [sub_self, inner_zero_right, EReal.coe_zero] at hle
      dsimp only [φ₁] at hle
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_nonpos] at hle
      nlinarith [sq_pos_of_pos hpos]
    rw [hp'_eq] at hp'_rate
    exact ⟨p, ⟨hp_mem, hp_tend, hrate_mse,
        hp'_rate.congr_left fun _ ↦ rfl⟩,
      fun q ⟨hq_mem, hq_tend, _, _⟩ ↦ hp_uniq q ⟨hq_mem, hq_tend⟩⟩
  have hspd : ∀ N : ℕ,
      let C_err : ℝ := ∑' n, ((alg_spd.lam n) ^ 2 *
          (∫ ω, (‖alg_spd.sH n ω - gradient prob_spd.h (alg_spd.y n ω)‖ ^ 2 +
            ‖alg_spd.sL n ω - gradient prob_spd.ℓ (alg_spd.z n ω)‖ ^ 2) ∂boolProb) +
        (1 + 1 / (1 : ℝ)) * (alg_spd.lam n) ^ 2 *
          (∫ ω, (‖alg_spd.rH n ω - gradient prob_spd.h (alg_spd.w n ω)‖ ^ 2 +
            ‖alg_spd.rL n ω - gradient prob_spd.ℓ (alg_spd.u n ω)‖ ^ 2) ∂boolProb) +
        ((alg_spd.eps n) ^ 2 + alg_spd.eps n))
      let S : ℝ := ∑' n, alg_spd.eps n; let T : ℝ := ∏' n, (1 + alg_spd.eps n)
      ∫ ω, (primalDualGap prob_spd (ergodicPrimalAvg alg_spd N ω, prob_spd.vStar) -
          primalDualGap prob_spd (prob_spd.xStar, ergodicDualAvg alg_spd N ω)).toReal ∂boolProb ≤
        ((1 / 2 : ℝ) * (1 + S * T) *
          (‖(1 : ℝ) - prob_spd.xStar‖ ^ 2 + ‖(1 : ℝ) - prob_spd.vStar‖ ^ 2 + C_err)) /
          (∑ n ∈ Finset.range (N + 1), alg_spd.lam n) := by
    have hlam_spd : let μ : ℝ := max (prob_spd.Lh : ℝ) (prob_spd.Lℓ : ℝ)
        ∀ n, alg_spd.lam n * (Real.sqrt (1 + 1) * (μ + ‖prob_spd.K‖)) < 1 := by
      intro μ n
      have hK : ‖prob_spd.K‖ = 1 := by simp [prob_spd]
      have hμ : μ = 1 := by simp [μ, prob_spd]
      rw [hμ, hK]
      have hsq : Real.sqrt (1 + 1) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      dsimp only [alg_spd]
      have h4 : (1 / 4 : ℝ) * (Real.sqrt (1 + 1) * (1 + 1)) = Real.sqrt (1 + 1) / 2 := by ring
      rw [h4]
      exact (div_lt_one (by norm_num : (0 : ℝ) < 2)).2 hsq
    have hc_sum : Summable (fun n ↦ (alg_spd.lam n) ^ 2 *
        (∫ ω, (‖alg_spd.sH n ω - gradient prob_spd.h (alg_spd.y n ω)‖ ^ 2 +
          ‖alg_spd.sL n ω - gradient prob_spd.ℓ (alg_spd.z n ω)‖ ^ 2) ∂boolProb) +
        (1 + 1 / (1 : ℝ)) * (alg_spd.lam n) ^ 2 *
          (∫ ω, (‖alg_spd.rH n ω - gradient prob_spd.h (alg_spd.w n ω)‖ ^ 2 +
            ‖alg_spd.rL n ω - gradient prob_spd.ℓ (alg_spd.u n ω)‖ ^ 2) ∂boolProb)) := by
      have heq : (fun n ↦ (alg_spd.lam n) ^ 2 *
          (∫ ω, (‖alg_spd.sH n ω - gradient prob_spd.h (alg_spd.y n ω)‖ ^ 2 +
            ‖alg_spd.sL n ω - gradient prob_spd.ℓ (alg_spd.z n ω)‖ ^ 2) ∂boolProb) +
          (1 + 1 / (1 : ℝ)) * (alg_spd.lam n) ^ 2 *
            (∫ ω, (‖alg_spd.rH n ω - gradient prob_spd.h (alg_spd.w n ω)‖ ^ 2 +
              ‖alg_spd.rL n ω - gradient prob_spd.ℓ (alg_spd.u n ω)‖ ^ 2) ∂boolProb)) =
          fun n ↦ if n = 0 then (1 / 8 : ℝ) else 0 := by
        ext n; cases n with
        | zero =>
          simp only [↓reduceIte, alg_spd, prob_spd, half_sq_gradient, id_eq, sub_self, norm_zero,
            zero_pow two_ne_zero, add_zero, integral_zero, mul_zero]
          have hint : ∫ ω : Bool, (‖(ySpd 0 ω + noiseSpd 0 ω) - ySpd 0 ω‖ ^ 2 +
              ‖(zSpd 0 ω + noiseSpd 0 ω) - zSpd 0 ω‖ ^ 2) ∂boolProb = 2 := by
            have hfn : (fun ω : Bool ↦ ‖(ySpd 0 ω + noiseSpd 0 ω) - ySpd 0 ω‖ ^ 2 +
                ‖(zSpd 0 ω + noiseSpd 0 ω) - zSpd 0 ω‖ ^ 2) = fun _ ↦ (2 : ℝ) :=
              funext fun ω ↦ by
                simp only [add_sub_cancel_left, noiseSpd, ↓reduceIte]; cases ω <;> norm_num
            rw [hfn, integral_const, probReal_univ, one_smul]
          rw [hint]; norm_num
        | succ m =>
          simp [alg_spd, prob_spd, half_sq_gradient, noiseSpd]
      rw [heq]; exact ⟨1 / 8, hasSum_ite_eq 0 (1 / 8)⟩
    exact fun N ↦ ergodic_primalDualGap_saddle_bound alg_spd zero_lt_one hlam_spd hc_sum rfl rfl N
  exact ⟨Bool, inferInstance, boolProb, isProbabilityMeasure_boolProb, boolFiltration,
    data_const, data_decay, prob_spd, alg_spd, true, false, (by decide : (true : Bool) ≠ false),
    htrue_pos, hfalse_pos, hK_ne0, hnoise_const, hnoise_decay, hnoise_spdH, hnoise_spdL, hweak,
    hrate, hspd⟩

end NonVacuity

end Papers.arxiv_2202_09759
