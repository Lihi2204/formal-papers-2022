module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.AdmissiblePerturbation
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.Invariance

/-!
# Admissible Controller Output Operators, Weiss's Regularity Theorem, and Hurwitz Semigroups

Operator-theoretic foundations for Lemma 3.4 and Theorem 3.2 of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v2`):

1. **Admissible observation operators (`AdmissibleControllerOutput`) and $\Lambda$-extensions**:
   For an abstract controller `(\mathcal{G}_1, \mathcal{G}_2, K)` on a Hilbert space $Z$ and an
   output Hilbert space $V$, `AdmissibleControllerOutput ctrl V` consists of a domain-defined linear
   operator $Q : D(\mathcal{G}_1) \to V$ that is bounded with respect to the graph norm of
   $\mathcal{G}_1$ (`Q \in \mathcal{L}(D(\mathcal{G}_1), V)`) and satisfies the unit-horizon
   admissibility estimate $\int_0^1 \|Q(\mathcal{T}_1(t) z_0)\|_V^2\,dt \le C_{\mathrm{adm}}^2
   \|z_0\|_Z^2$ for all $z_0 \in D(\mathcal{G}_1)$. Its $\Lambda$-extension `Q.obsLambda` is
   defined by $Q_\Lambda z = \lim_{r \to +\infty,\, r \in \mathbb{R}} Q(r R(r, \mathcal{G}_1) z)$
   on the maximal domain $D(Q_\Lambda)$ where this limit exists.
2. **Weiss's regularity theorem (`[Wei94, Thm. 5.5]`, `Q.trajectory_obs_regular`)**:
   Because $\mathcal{G}_2 \in \mathcal{L}(Y, Z)$ is bounded, $(\mathcal{G}_1, \mathcal{G}_2, Q, 0)$
   is a regular linear system: for every mild controller trajectory $z$ driven by
   $e \in L^2_{\mathrm{loc}}(0, \infty; Y)$, $z(t) \in D(Q_\Lambda)$ for a.e. $t > 0$ and
   $Q_\Lambda z(\cdot) \in L^2_{\mathrm{loc}}(0, \infty; V)$, with
   $Q\left(\int_{Ioc\ 0\ t} z(s)\,ds\right) = \int_{Ioc\ 0\ t} Q_\Lambda z(s)\,ds$.
3. **Semigroup exponential stability criteria (`isExponentiallyStable_of_norm_lt_one` and
   `isExponentiallyStable_ofBounded_of_spectrum_re_neg`)**:
   Any $C_0$-semigroup satisfying $\|S(T)\| < 1$ at some $T > 0$ is exponentially stable, and any
   operator $M \in \mathcal{L}(E)$ on a finite-dimensional complex Hilbert space whose spectrum lies
   in $\{\lambda \in \mathbb{C} \mid \mathrm{Re}\,\lambda < 0\}$ generates an exponentially
   stable semigroup $t \mapsto \exp(t M)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Elementary Cauchy–Schwarz and Semigroup Stability Criteria -/

/-- Elementary Cauchy–Schwarz inequality for square-integrable real functions on any measure
space. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a b : α → ℝ} (ha_aesm : AEStronglyMeasurable a μ) (hb_aesm : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun s ↦ a s ^ 2) μ) (hb2 : Integrable (fun s ↦ b s ^ 2) μ) :
    (∫ s, a s * b s ∂μ) ^ 2 ≤ (∫ s, a s ^ 2 ∂μ) * ∫ s, b s ^ 2 ∂μ := by
  have hab : Integrable (fun s ↦ a s * b s) μ := by
    refine ((ha2.add hb2).div_const 2).mono' (ha_aesm.mul hb_aesm) ?_
    filter_upwards with s
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases abs_cases (a s * b s) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      nlinarith [sq_nonneg (a s - b s), sq_nonneg (a s + b s)]
  set A2 := ∫ s, a s ^ 2 ∂μ
  set B2 := ∫ s, b s ^ 2 ∂μ
  set Iab := ∫ s, a s * b s ∂μ
  have hquad : ∀ x : ℝ, 0 ≤ A2 - 2 * x * Iab + x ^ 2 * B2 := fun x ↦ by
    have h1 : Integrable (fun s ↦ a s ^ 2 - (2 * x) * (a s * b s)) μ :=
      ha2.sub (hab.const_mul (2 * x))
    have h2 : Integrable (fun s ↦ x ^ 2 * b s ^ 2) μ := hb2.const_mul (x ^ 2)
    have hnn : 0 ≤ ∫ s, ((a s ^ 2 - (2 * x) * (a s * b s)) + x ^ 2 * b s ^ 2) ∂μ :=
      integral_nonneg fun s ↦ by
        dsimp only [Pi.zero_apply]
        nlinarith [sq_nonneg (a s - x * b s)]
    rw [integral_add h1 h2, integral_sub ha2 (hab.const_mul (2 * x)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hB2_nn : 0 ≤ B2 := integral_nonneg fun s ↦ sq_nonneg (b s)
  by_cases hB0 : B2 = 0
  · by_cases hI0 : Iab = 0
    · simp [hI0, hB0]
    · exfalso
      have hq := hquad ((A2 + 1) / (2 * Iab))
      rw [hB0, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A2 + 1) / (2 * Iab)) * Iab = A2 + 1 := by field_simp
      linarith
  · have hB_pos : 0 < B2 := lt_of_le_of_ne hB2_nn (Ne.symm hB0)
    have hq := hquad (Iab / B2)
    have hmul := mul_le_mul_of_nonneg_right hq hB_pos.le
    have hsimp : (A2 - 2 * (Iab / B2) * Iab + (Iab / B2) ^ 2 * B2) * B2 =
        A2 * B2 - Iab ^ 2 := by field_simp; ring
    linarith

/-- Any $C_0$-semigroup $S$ on a Banach space satisfying $\|S(T)\| < 1$ at some positive time
$T > 0$ is exponentially stable. -/
theorem isExponentiallyStable_of_norm_lt_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 < T) (hnorm : ‖S.realOperator T‖ < 1) :
    IsExponentiallyStable S := by
  obtain ⟨ω0, M0, hb0⟩ := S.existsGrowthBound
  let r : ℝ := max ‖S.realOperator T‖ (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt hnorm (by norm_num)
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  let BT : ℝ := M0 * Real.exp (max ω0 0 * T)
  have hBT_ge1 : 1 ≤ BT := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M0 * Real.exp (max ω0 0 * T) :=
        mul_le_mul hb0.one_le (Real.one_le_exp (by positivity)) zero_le_one
          (zero_le_one.trans hb0.one_le)
  let ω : ℝ := Real.log r / T
  have hω_neg : ω < 0 := div_neg_of_neg_of_pos hlog_neg hT
  have hM_ge1 : 1 ≤ BT / r := by
    rw [le_div_iff₀ hr_pos]
    nlinarith [hBT_ge1, hr_lt]
  refine ⟨BT / r, ω, hM_ge1, hω_neg,
    TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM_ge1 fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t / T⌋₊
  have hn_le : (n : ℝ) * T ≤ t := by
    have h := Nat.floor_le (div_nonneg ht hT.le)
    exact (le_div_iff₀ hT).mp h
  have ht_lt : t < ((n : ℝ) + 1) * T := by
    have h := Nat.lt_floor_add_one (t / T)
    exact (div_lt_iff₀ hT).mp h
  have hrem_nn : 0 ≤ t - (n : ℝ) * T := sub_nonneg.mpr hn_le
  have hrem_le : t - (n : ℝ) * T ≤ T := by linarith
  have hpow_n : ‖S.realOperator ((n : ℝ) * T)‖ ≤ r ^ n := by
    have hT_nn : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
    have h1 : ‖S T.toNNReal‖ ≤ r := by
      have heq : S T.toNNReal = S.realOperator T := (S.realOperator_def T).symm
      rw [heq]
      exact le_max_left _ _
    have hnsmul := S.norm_map_nsmul_le_pow T.toNNReal h1 n
    have hmul_coe : (((n • T.toNNReal : ℝ≥0) : ℝ)) = (n : ℝ) * T := by
      rw [NNReal.coe_nsmul, hT_nn, nsmul_eq_mul]
    rw [← hmul_coe, S.realOperator_coe]
    exact hnsmul
  calc ‖S.realOperator t‖
      = ‖S.realOperator ((t - (n : ℝ) * T) + (n : ℝ) * T)‖ := by rw [sub_add_cancel]
    _ ≤ ‖S.realOperator (t - (n : ℝ) * T)‖ * ‖S.realOperator ((n : ℝ) * T)‖ :=
        S.norm_realOperator_add_le _ _ hrem_nn (mul_nonneg (Nat.cast_nonneg n) hT.le)
    _ ≤ BT * r ^ n :=
        mul_le_mul (hb0.norm_le_mul_exp_max_zero_mul_of_le hrem_nn hrem_le) hpow_n
          (norm_nonneg _) (zero_le_one.trans hBT_ge1)
    _ = BT * Real.exp ((n : ℝ) * Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_log hr_pos]
    _ ≤ BT * Real.exp ((t / T - 1) * Real.log r) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hBT_ge1)
        have hn_gt : t / T - 1 < (n : ℝ) := by
          have h := (div_lt_iff₀ hT).mpr ht_lt
          linarith
        exact mul_le_mul_of_nonpos_right hn_gt.le hlog_neg.le
    _ = (BT / r) * Real.exp (ω * t) := by
        have hexp : Real.exp ((t / T - 1) * Real.log r) =
            Real.exp (ω * t) * (Real.exp (Real.log r))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]
          congr 1
          dsimp [ω]
          ring
        rw [hexp, Real.exp_log hr_pos, div_eq_mul_inv]
        ring

/-- For a bounded complex-linear operator $M : E \toL[\mathbb{C}] E$, the real restriction
semigroup `ofBounded (M.restrictScalars ℝ)` is complex-linear with generator `M.toLinearMap.toPMap
⊤`. -/
theorem ofBounded_complexLinear_and_generator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (M : E →L[ℂ] E) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (M.restrictScalars ℝ)).IsComplexLinear ∧
      ∀ hM : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (M.restrictScalars ℝ)).IsComplexLinear,
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
          (M.restrictScalars ℝ)).complexGenerator hM = M.toLinearMap.toPMap ⊤ := by
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (M.restrictScalars ℝ)
  have hgenR : S.generator = (M.toLinearMap.toPMap ⊤).restrictScalars ℝ := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]
    refine LinearPMap.ext ?_ ?_
    · ext x; simp
    · intro x _ _
      simp [LinearPMap.restrictScalars_apply]
  have hS : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hgenR
  exact ⟨hS, fun hM ↦ S.complexGenerator_eq_of_generator_eq_restrictScalars hM hgenR⟩

/-- At every $t \ge 0$, `ofBounded (M.restrictScalars ℝ)` acts by the complex operator exponential
`NormedSpace.exp (t • M)`. -/
theorem ofBounded_restrictScalars_realOperator_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (M : E →L[ℂ] E)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (M.restrictScalars ℝ)).realOperator t x = (exp ((t : ℂ) • M)) x := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg
    (M.restrictScalars ℝ) ht x]
  have hrestrict : (exp ((t : ℂ) • M)).restrictScalars ℝ = exp (t • M.restrictScalars ℝ) := by
    let f : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
      { toFun := fun A ↦ A.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := Isometry.continuous fun _ _ ↦ rfl }
    have hpow : ∀ n : ℕ, f (((t : ℂ) • M) ^ n) = (t • M.restrictScalars ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => ext y; rfl
      | succ k ih =>
        ext y
        rw [pow_succ', pow_succ']
        have hk : (((t : ℂ) • M) ^ k) y = ((t • M.restrictScalars ℝ) ^ k) y :=
          congrArg (fun T : E →L[ℝ] E ↦ T y) ih
        change (((t : ℂ) • M) * ((t : ℂ) • M) ^ k) y =
          ((t • M.restrictScalars ℝ) * (t • M.restrictScalars ℝ) ^ k) y
        simp only [mul_apply_eq_comp, hk]
        simp
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) • M)).mapL f
    have h2 := exp_series_hasSum_exp' (𝕂 := ℝ) (t • M.restrictScalars ℝ)
    have heq : (fun n : ℕ ↦ f (((n.factorial : ℝ)⁻¹) • ((t : ℂ) • M) ^ n)) =
        fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • M.restrictScalars ℝ) ^ n := by
      ext n y
      rw [f.map_smul, hpow n]
    rw [heq] at h1
    exact h1.unique h2
  exact (congrArg (fun T : E →L[ℝ] E ↦ T x) hrestrict).symm

/-- **Hurwitz exponential stability**: if every spectral value of $M \in \mathcal{L}(E)$ on a
finite-dimensional complex normed space $E$ has strictly negative real part, then the semigroup
`ofBounded (M.restrictScalars ℝ)` is exponentially stable. -/
theorem isExponentiallyStable_ofBounded_of_spectrum_re_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (M : E →L[ℂ] E) (hspec : ∀ lambda ∈ spectrum ℂ M, lambda.re < 0) :
    IsExponentiallyStable
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (M.restrictScalars ℝ)) := by
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (M.restrictScalars ℝ)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine isExponentiallyStable_of_norm_lt_one S zero_lt_one ?_
    have h0 : S.realOperator 1 = 0 := ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact zero_lt_one
  · have hrad : spectralRadius ℂ (exp M) < (1 : ℝ≥0) := by
      refine spectrum.spectralRadius_lt_of_forall_lt (exp M) (r := 1) fun z hz ↦ ?_
      rw [ContinuousLinearMap.spectrum_exp] at hz
      obtain ⟨μ, hμ, rfl⟩ := hz
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, ← Complex.exp_eq_exp_ℂ,
        Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (hspec μ hμ)
    have hrad1 : (spectralRadius ℂ (exp M) : ℝ≥0∞) < ENNReal.ofReal 1 := by
      simpa using hrad
    have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (exp M)).eventually
      (gt_mem_nhds hrad1)
    obtain ⟨n, hn_lt, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hpow_lt : ‖(exp M) ^ n‖ < 1 := by
      have h1 : ‖(exp M) ^ n‖ ^ (1 / (n : ℝ)) < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hn_lt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 hn_pos
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.one_rpow] at hpow
      exact hpow
    have hSn : ‖S.realOperator (n : ℝ)‖ < 1 := by
      have hpow_all : ∀ m : ℕ, (exp M) ^ m = exp ((m : ℂ) • M) := fun m ↦ by
        induction m with
        | zero => simp [ContinuousLinearMap.one_def]
        | succ k ih =>
          rw [pow_succ', ih, Nat.cast_succ, add_comm, ContinuousLinearMap.exp_add_smul, one_smul]
          rfl
      have hpow_exp : (exp M) ^ n = exp ((n : ℂ) • M) := hpow_all n
      have heq_op : S.realOperator (n : ℝ) = (exp ((n : ℂ) • M)).restrictScalars ℝ := by
        ext x
        exact ofBounded_restrictScalars_realOperator_apply M (Nat.cast_nonneg n) x
      rw [heq_op, ContinuousLinearMap.norm_restrictScalars, ← hpow_exp]
      exact hpow_lt
    exact isExponentiallyStable_of_norm_lt_one S
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hSn

/-! ### 2. Domain Invariance and Yosida Identity Approximations for `AbstractController` -/

namespace AbstractController

variable {Z U Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (ctrl : AbstractController Z U Y)

/-- Every semigroup operator $\mathcal{T}_1(t)$ preserves $D(\mathcal{G}_1)$. -/
theorem domain_invariant (t : ℝ) (z0 : ctrl.generator.domain) :
    ctrl.semigroup.realOperator t (z0 : Z) ∈ ctrl.generator.domain := by
  have hz0' : (z0 : Z) ∈ (ctrl.semigroup.complexGenerator ctrl.isComplexLinear).domain := z0.2
  rw [ctrl.semigroup.complexGenerator_domain, ctrl.semigroup.mem_complexDomain_iff] at hz0'
  change ctrl.semigroup.realOperator t (z0 : Z) ∈
    (ctrl.semigroup.complexGenerator ctrl.isComplexLinear).domain
  rw [ctrl.semigroup.complexGenerator_domain, ctrl.semigroup.mem_complexDomain_iff]
  exact ctrl.semigroup.realOperator_mem_domain hz0'

/-- $\mathcal{G}_1$ commutes with $\mathcal{T}_1(t)$ on $D(\mathcal{G}_1)$. -/
theorem generator_realOperator_comm (t : ℝ) (z0 : ctrl.generator.domain) :
    ctrl.generator ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩ =
      ctrl.semigroup.realOperator t (ctrl.generator z0) := by
  have hz0' : (z0 : Z) ∈ (ctrl.semigroup.complexGenerator ctrl.isComplexLinear).domain := z0.2
  rw [ctrl.semigroup.complexGenerator_domain, ctrl.semigroup.mem_complexDomain_iff] at hz0'
  change (ctrl.semigroup.complexGenerator ctrl.isComplexLinear)
      ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩ =
    ctrl.semigroup.realOperator t ((ctrl.semigroup.complexGenerator ctrl.isComplexLinear) z0)
  rw [ctrl.semigroup.complexGenerator_apply,
    ctrl.semigroup.complexGenerator_apply ctrl.isComplexLinear z0]
  exact ctrl.semigroup.realOperator_generator_map (s := t) ⟨(z0 : Z), hz0'⟩

/-- The resolvent $R(\lambda, \mathcal{G}_1)$ commutes with $\mathcal{T}_1(t)$ for all $t \ge 0$
and $\lambda \in \rho(\mathcal{G}_1)$. -/
theorem resolvent_realOperator_comm {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet ctrl.generator) (t : ℝ) (z : Z) :
    LinearPMap.resolvent ctrl.generator lambda (ctrl.semigroup.realOperator t z) =
      ctrl.semigroup.realOperator t (LinearPMap.resolvent ctrl.generator lambda z) := by
  let Tt : Z →L[ℂ] Z := ctrl.semigroup.complexLinearOperator ctrl.isComplexLinear t.toNNReal
  have hTt_eq : ∀ w : Z, Tt w = ctrl.semigroup.realOperator t w := fun w ↦ by
    rw [ctrl.semigroup.complexLinearOperator_apply, ctrl.semigroup.realOperator_def]
  rw [← hTt_eq z, ← hTt_eq (LinearPMap.resolvent ctrl.generator lambda z)]
  have hcomm : ∀ (s : ℝ≥0) (y : Z), ctrl.semigroup s (Tt y) = Tt (ctrl.semigroup s y) :=
    fun s y ↦ by
      simp only [Tt, ctrl.semigroup.complexLinearOperator_apply, ← ctrl.semigroup.map_add_apply,
        add_comm]
  let u : ctrl.generator.domain :=
    ⟨LinearPMap.resolvent ctrl.generator lambda z, LinearPMap.resolvent_mem_domain hlambda z⟩
  obtain ⟨hmem, hgen_comm⟩ :=
    ctrl.semigroup.complexGenerator_commute ctrl.isComplexLinear Tt hcomm u
  have hsmul_sub : Tt z = lambda • Tt (u : Z) - ctrl.generator ⟨Tt (u : Z), hmem⟩ := by
    have h1 := congrArg Tt (LinearPMap.smul_sub_apply_resolvent hlambda z)
    rw [map_sub, map_smul] at h1
    change lambda • Tt (u : Z) -
      Tt ((ctrl.semigroup.complexGenerator ctrl.isComplexLinear) u) = Tt z at h1
    rw [← hgen_comm] at h1
    exact h1.symm
  rw [hsmul_sub]
  exact LinearPMap.resolvent_smul_sub_apply hlambda ⟨Tt (u : Z), hmem⟩

/-- Yosida identity approximation $J_r = r R(r, \mathcal{G}_1) \in \mathcal{L}(Z)$ for $r \in
\mathbb{R}$. -/
@[expose] def yosidaId (r : ℝ) : Z →L[ℂ] Z :=
  (r : ℂ) • LinearPMap.resolvent ctrl.generator (r : ℂ)

theorem yosidaId_def (r : ℝ) :
    ctrl.yosidaId r = (r : ℂ) • LinearPMap.resolvent ctrl.generator (r : ℂ) := by
  unfold yosidaId; rfl

theorem yosidaId_mem_domain {r : ℝ} (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator)
    (z : Z) : ctrl.yosidaId r z ∈ ctrl.generator.domain :=
  ctrl.generator.domain.smul_mem (r : ℂ) (LinearPMap.resolvent_mem_domain hr z)

theorem generator_yosidaId_apply {r : ℝ} (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator)
    (z : Z) :
    ctrl.generator ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩ =
      (r : ℂ) • (ctrl.yosidaId r z - z) := by
  have h1 : (⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩ : ctrl.generator.domain) =
      (r : ℂ) • ⟨LinearPMap.resolvent ctrl.generator (r : ℂ) z,
        LinearPMap.resolvent_mem_domain hr z⟩ := Subtype.ext rfl
  rw [h1, ctrl.generator.map_smul, LinearPMap.apply_resolvent hr z]
  simp only [yosidaId, smul_apply]

theorem generator_yosidaId_comm {r : ℝ} (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator)
    (z : ctrl.generator.domain) :
    ctrl.generator ⟨ctrl.yosidaId r (z : Z), ctrl.yosidaId_mem_domain hr (z : Z)⟩ =
      ctrl.yosidaId r (ctrl.generator z) := by
  have h1 : (⟨ctrl.yosidaId r (z : Z), ctrl.yosidaId_mem_domain hr (z : Z)⟩ :
      ctrl.generator.domain) =
      (r : ℂ) • ⟨LinearPMap.resolvent ctrl.generator (r : ℂ) (z : Z),
        LinearPMap.resolvent_mem_domain hr (z : Z)⟩ := Subtype.ext rfl
  rw [h1, ctrl.generator.map_smul, ← LinearPMap.resolvent_apply_comm hr z]
  rfl

theorem yosidaId_sub_self_on_domain {r : ℝ}
    (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator) (z : ctrl.generator.domain) :
    ctrl.yosidaId r (z : Z) - (z : Z) =
      LinearPMap.resolvent ctrl.generator (r : ℂ) (ctrl.generator z) := by
  have h := LinearPMap.resolvent_smul_sub_apply hr z
  rw [map_sub, map_smul] at h
  calc ctrl.yosidaId r (z : Z) - (z : Z)
      = (r : ℂ) • LinearPMap.resolvent ctrl.generator (r : ℂ) (z : Z) -
          ((r : ℂ) • LinearPMap.resolvent ctrl.generator (r : ℂ) (z : Z) -
            LinearPMap.resolvent ctrl.generator (r : ℂ) (ctrl.generator z)) := by
        simp only [yosidaId, smul_apply]
        congr 1
        exact h.symm
    _ = LinearPMap.resolvent ctrl.generator (r : ℂ) (ctrl.generator z) := by abel

theorem yosidaId_realOperator_comm {r : ℝ}
    (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator) (t : ℝ) (z : Z) :
    ctrl.yosidaId r (ctrl.semigroup.realOperator t z) =
      ctrl.semigroup.realOperator t (ctrl.yosidaId r z) := by
  simp only [yosidaId, smul_apply]
  rw [ctrl.resolvent_realOperator_comm hr t z,
    ctrl.isComplexLinear.realOperator_map_smul t (r : ℂ)]

theorem norm_yosidaId_le_of_growthBound {ω0 M0 r : ℝ}
    (hb : ctrl.semigroup.HasGrowthBound ω0 M0) (hr : 2 * (max ω0 0 + 1) ≤ r) :
    (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator ∧ ‖ctrl.yosidaId r‖ ≤ 2 * M0 := by
  have hr_pos : 0 < r := by linarith [le_max_right ω0 0]
  have hω_lt : ω0 < ((r : ℂ)).re := by
    simp only [ofReal_re]
    linarith [le_max_left ω0 0, le_max_right ω0 0]
  have hmem : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator :=
    ctrl.semigroup.mem_resolventSet_complexGenerator ctrl.isComplexLinear hb hω_lt
  refine ⟨hmem, ?_⟩
  have hnorm_res := ctrl.semigroup.norm_resolvent_complexGenerator_le ctrl.isComplexLinear hb hω_lt
  simp only [ofReal_re] at hnorm_res
  simp only [yosidaId, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hden_pos : 0 < r - ω0 := by linarith [le_max_left ω0 0, le_max_right ω0 0]
  have hhalf : r ≤ 2 * (r - ω0) := by linarith [le_max_left ω0 0, le_max_right ω0 0]
  calc r * ‖LinearPMap.resolvent ctrl.generator (r : ℂ)‖
      ≤ r * (M0 / (r - ω0)) := mul_le_mul_of_nonneg_left hnorm_res hr_pos.le
    _ = (r * M0) / (r - ω0) := by ring
    _ ≤ (2 * (r - ω0) * M0) / (r - ω0) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        exact mul_le_mul_of_nonneg_right hhalf (zero_le_one.trans hb.one_le)
    _ = 2 * M0 := by field_simp

/-- Strong convergence $\lim_{r \to +\infty} r R(r, \mathcal{G}_1) z = z$ for every $z \in Z$. -/
theorem tendsto_yosidaId (z : Z) :
    Tendsto (fun r : ℝ ↦ ctrl.yosidaId r z) atTop (nhds z) := by
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hb.one_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense : Dense (ctrl.generator.domain : Set Z) := by
    change Dense ((ctrl.semigroup.complexGenerator ctrl.isComplexLinear).domain : Set Z)
    rw [ctrl.semigroup.complexGenerator_domain]
    exact ctrl.semigroup.dense_complexDomain ctrl.isComplexLinear
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp (hdense z)
    (ε / (2 * (2 * M0 + 1))) (by positivity)
  rw [dist_eq_norm] at hw_dist
  let R0 : ℝ := max (2 * (max ω0 0 + 1)) (ω0 + 2 * M0 * (‖ctrl.generator ⟨w, hw_mem⟩‖ + 1) / ε)
  filter_upwards [eventually_gt_atTop R0] with r hr
  have hr1 : 2 * (max ω0 0 + 1) ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr)
  obtain ⟨hmem, hJ_norm⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr1
  have hr2 : ω0 + 2 * M0 * (‖ctrl.generator ⟨w, hw_mem⟩‖ + 1) / ε < r :=
    lt_of_le_of_lt (le_max_right _ _) hr
  have hω_lt : ω0 < ((r : ℂ)).re := by
    simp only [ofReal_re]; linarith [le_max_left ω0 0, le_max_right ω0 0]
  have hnorm_res := ctrl.semigroup.norm_resolvent_complexGenerator_le ctrl.isComplexLinear hb hω_lt
  simp only [ofReal_re] at hnorm_res
  have hdiff_w : ‖ctrl.yosidaId r w - w‖ < ε / 2 := by
    rw [ctrl.yosidaId_sub_self_on_domain hmem ⟨w, hw_mem⟩]
    have hden_pos : 0 < r - ω0 := by linarith [le_max_left ω0 0, le_max_right ω0 0]
    calc ‖LinearPMap.resolvent ctrl.generator (r : ℂ) (ctrl.generator ⟨w, hw_mem⟩)‖
        ≤ ‖LinearPMap.resolvent ctrl.generator (r : ℂ)‖ * ‖ctrl.generator ⟨w, hw_mem⟩‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M0 / (r - ω0)) * ‖ctrl.generator ⟨w, hw_mem⟩‖ :=
          mul_le_mul_of_nonneg_right hnorm_res (norm_nonneg _)
      _ < (M0 / (r - ω0)) * (‖ctrl.generator ⟨w, hw_mem⟩‖ + 1) := by
          refine mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hM0_pos hden_pos)
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
          have hmul_lt := (div_lt_iff₀ hε).mp (by linarith : 2 * M0 *
            (‖ctrl.generator ⟨w, hw_mem⟩‖ + 1) / ε < r - ω0)
          linarith
  have hdiff_zw : ‖(ctrl.yosidaId r (z - w)) - (z - w)‖ < ε / 2 := by
    calc ‖ctrl.yosidaId r (z - w) - (z - w)‖
        ≤ ‖ctrl.yosidaId r (z - w)‖ + ‖z - w‖ := norm_sub_le _ _
      _ ≤ ‖ctrl.yosidaId r‖ * ‖z - w‖ + ‖z - w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      _ ≤ (2 * M0 + 1) * ‖z - w‖ := by nlinarith [norm_nonneg (z - w)]
      _ < (2 * M0 + 1) * (ε / (2 * (2 * M0 + 1))) :=
          mul_lt_mul_of_pos_left hw_dist (by positivity)
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm]
  have hsplit : ctrl.yosidaId r z - z =
      (ctrl.yosidaId r (z - w) - (z - w)) + (ctrl.yosidaId r w - w) := by
    rw [map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

end AbstractController

/-! ### 3. Admissible Controller Output Operators and Weiss's Regularity Theorem -/

/-- Genuine operator-theoretic admissible output operator $Q \in \mathcal{L}(D(\mathcal{G}_1), V)$
for the controller semigroup $\mathcal{T}_1(t)$ (`Lemma 3.4`,
`[Wei94, Thm. 5.5]`, `[TW09, Def. 4.3.1]`). -/
structure AdmissibleControllerOutput {Z U Y : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ctrl : AbstractController Z U Y) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] where
  /-- Domain-defined output operator $Q : D(\mathcal{G}_1) \subset Z \to V$. -/
  obsOp : ctrl.generator.domain →ₗ[ℂ] V
  /-- Boundedness with respect to the graph norm of $\mathcal{G}_1$:
  $\|Q z\|_V \le C_{\mathrm{gr}} (\|z\|_Z + \|\mathcal{G}_1 z\|_Z)$. -/
  graph_bound : ∃ C_gr : ℝ, 0 ≤ C_gr ∧ ∀ z : ctrl.generator.domain,
    ‖obsOp z‖ ≤ C_gr * (‖(z : Z)‖ + ‖ctrl.generator z‖)
  /-- Unit-horizon observation admissibility on classical orbits $z_0 \in D(\mathcal{G}_1)$:
  $\int_0^1 \|Q(\mathcal{T}_1(t) z_0)\|_V^2\,dt \le C_{\mathrm{adm}}^2 \|z_0\|_Z^2$. -/
  admissible_unit : ∃ C_adm : ℝ, 0 ≤ C_adm ∧ ∀ z0 : ctrl.generator.domain,
    ∫ t in Ioc 0 1,
      ‖obsOp ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩‖ ^ 2 ≤
      C_adm ^ 2 * ‖(z0 : Z)‖ ^ 2

namespace AdmissibleControllerOutput

variable {Z U Y V : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {ctrl : AbstractController Z U Y} (Q : AdmissibleControllerOutput ctrl V)

/-- Classical output trajectory $t \mapsto Q(\mathcal{T}_1(t) z_0)$ for $z_0 \in
D(\mathcal{G}_1)$. -/
@[expose] def classicalOrbit (z0 : ctrl.generator.domain) (t : ℝ) : V :=
  Q.obsOp ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩

theorem classicalOrbit_def (z0 : ctrl.generator.domain) (t : ℝ) :
    Q.classicalOrbit z0 t =
      Q.obsOp ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩ := by
  unfold classicalOrbit; rfl

/-- Joint continuity of $(t, z) \mapsto Q(\mathcal{T}_1(t) (L z))$ when $L \in \mathcal{L}(Z)$ maps
into $D(\mathcal{G}_1)$ with bounded $\mathcal{G}_1 \circ L$. -/
theorem continuous_classicalOrbit_comp (L G_L : Z →L[ℂ] Z)
    (hL_dom : ∀ w : Z, L w ∈ ctrl.generator.domain)
    (hGL : ∀ w : Z, ctrl.generator ⟨L w, hL_dom w⟩ = G_L w) :
    Continuous (fun p : ℝ × Z ↦ Q.classicalOrbit ⟨L p.2, hL_dom p.2⟩ p.1) := by
  obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
  have hc1 : Continuous (fun p : ℝ × Z ↦ ctrl.semigroup.realOperator p.1 (L p.2)) :=
    continuousOn_univ.mp (ctrl.semigroup.continuousOn_realOperator_apply
      continuous_fst.continuousOn (L.continuous.comp continuous_snd).continuousOn)
  have hc2 : Continuous (fun p : ℝ × Z ↦ ctrl.semigroup.realOperator p.1 (G_L p.2)) :=
    continuousOn_univ.mp (ctrl.semigroup.continuousOn_realOperator_apply
      continuous_fst.continuousOn (G_L.continuous.comp continuous_snd).continuousOn)
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuous_iff.mp hc1 p (ε / (2 * (C_gr + 1))) (by positivity)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuous_iff.mp hc2 p (ε / (2 * (C_gr + 1))) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun q hq ↦ ?_⟩
  have hq1 := hδ1 q (lt_of_lt_of_le hq (min_le_left _ _))
  have hq2 := hδ2 q (lt_of_lt_of_le hq (min_le_right _ _))
  rw [dist_eq_norm] at hq1 hq2 ⊢
  let d : ctrl.generator.domain :=
    ⟨ctrl.semigroup.realOperator q.1 (L q.2), ctrl.domain_invariant q.1 ⟨L q.2, hL_dom q.2⟩⟩ -
      ⟨ctrl.semigroup.realOperator p.1 (L p.2), ctrl.domain_invariant p.1 ⟨L p.2, hL_dom p.2⟩⟩
  have hdiff : Q.classicalOrbit ⟨L q.2, hL_dom q.2⟩ q.1 -
      Q.classicalOrbit ⟨L p.2, hL_dom p.2⟩ p.1 = Q.obsOp d :=
    (Q.obsOp.map_sub _ _).symm
  have hd_gen : ctrl.generator d =
      ctrl.semigroup.realOperator q.1 (G_L q.2) - ctrl.semigroup.realOperator p.1 (G_L p.2) := by
    rw [ctrl.generator.map_sub,
      ctrl.generator_realOperator_comm q.1 ⟨L q.2, hL_dom q.2⟩,
      ctrl.generator_realOperator_comm p.1 ⟨L p.2, hL_dom p.2⟩,
      hGL q.2, hGL p.2]
  rw [hdiff]
  calc ‖Q.obsOp d‖
      ≤ C_gr * (‖(d : Z)‖ + ‖ctrl.generator d‖) := hgr d
    _ ≤ (C_gr + 1) * (‖ctrl.semigroup.realOperator q.1 (L q.2) -
          ctrl.semigroup.realOperator p.1 (L p.2)‖ +
          ‖ctrl.semigroup.realOperator q.1 (G_L q.2) -
          ctrl.semigroup.realOperator p.1 (G_L p.2)‖) := by
        rw [hd_gen]
        change C_gr * (‖ctrl.semigroup.realOperator q.1 (L q.2) -
            ctrl.semigroup.realOperator p.1 (L p.2)‖ + _) ≤ _
        nlinarith [norm_nonneg (ctrl.semigroup.realOperator q.1 (L q.2) -
            ctrl.semigroup.realOperator p.1 (L p.2)),
          norm_nonneg (ctrl.semigroup.realOperator q.1 (G_L q.2) -
            ctrl.semigroup.realOperator p.1 (G_L p.2))]
    _ < (C_gr + 1) * (ε / (2 * (C_gr + 1)) + ε / (2 * (C_gr + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hq1 hq2) (by positivity)
    _ = ε := by field_simp; ring

/-- Every classical output orbit $t \mapsto Q(\mathcal{T}_1(t) z_0)$ ($z_0 \in D(\mathcal{G}_1)$)
is continuous on $\mathbb{R}$. -/
theorem continuous_classicalOrbit (z0 : ctrl.generator.domain) :
    Continuous (Q.classicalOrbit z0) := by
  obtain ⟨C_gr, _, hgr⟩ := Q.graph_bound
  have hc1 : Continuous (fun t : ℝ ↦ ctrl.semigroup.realOperator t (z0 : Z)) :=
    ctrl.semigroup.continuous_realOperator_apply (z0 : Z)
  have hc2 : Continuous (fun t : ℝ ↦ ctrl.semigroup.realOperator t (ctrl.generator z0)) :=
    ctrl.semigroup.continuous_realOperator_apply (ctrl.generator z0)
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuous_iff.mp hc1 t (ε / (2 * (C_gr + 1))) (by positivity)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuous_iff.mp hc2 t (ε / (2 * (C_gr + 1))) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun s hs ↦ ?_⟩
  have hs1 := hδ1 s (lt_of_lt_of_le hs (min_le_left _ _))
  have hs2 := hδ2 s (lt_of_lt_of_le hs (min_le_right _ _))
  rw [dist_eq_norm] at hs1 hs2 ⊢
  let d : ctrl.generator.domain :=
    ⟨ctrl.semigroup.realOperator s (z0 : Z), ctrl.domain_invariant s z0⟩ -
      ⟨ctrl.semigroup.realOperator t (z0 : Z), ctrl.domain_invariant t z0⟩
  have hdiff : Q.classicalOrbit z0 s - Q.classicalOrbit z0 t = Q.obsOp d :=
    (Q.obsOp.map_sub _ _).symm
  have hd_gen : ctrl.generator d =
      ctrl.semigroup.realOperator s (ctrl.generator z0) -
        ctrl.semigroup.realOperator t (ctrl.generator z0) := by
    rw [ctrl.generator.map_sub, ctrl.generator_realOperator_comm, ctrl.generator_realOperator_comm]
  rw [hdiff]
  calc ‖Q.obsOp d‖
      ≤ C_gr * (‖(d : Z)‖ + ‖ctrl.generator d‖) := hgr d
    _ ≤ (C_gr + 1) * (‖ctrl.semigroup.realOperator s (z0 : Z) -
          ctrl.semigroup.realOperator t (z0 : Z)‖ +
          ‖ctrl.semigroup.realOperator s (ctrl.generator z0) -
          ctrl.semigroup.realOperator t (ctrl.generator z0)‖) := by
        rw [hd_gen]
        change C_gr * (‖ctrl.semigroup.realOperator s (z0 : Z) -
            ctrl.semigroup.realOperator t (z0 : Z)‖ + _) ≤ _
        nlinarith [norm_nonneg (ctrl.semigroup.realOperator s (z0 : Z) -
            ctrl.semigroup.realOperator t (z0 : Z)),
          norm_nonneg (ctrl.semigroup.realOperator s (ctrl.generator z0) -
            ctrl.semigroup.realOperator t (ctrl.generator z0))]
    _ < (C_gr + 1) * (ε / (2 * (C_gr + 1)) + ε / (2 * (C_gr + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hs1 hs2) (by positivity)
    _ = ε := by field_simp; ring

/-- Multi-step $L^2(0, N; V)$ admissibility bound on classical orbits $z_0 \in
D(\mathcal{G}_1)$. -/
theorem admissible_nat (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ z0 : ctrl.generator.domain,
      ∫ t in Ioc 0 (N : ℝ), ‖Q.classicalOrbit z0 t‖ ^ 2 ≤ C_N ^ 2 * ‖(z0 : Z)‖ ^ 2 := by
  obtain ⟨C_adm, _, hadm⟩ := Q.admissible_unit
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Cn, _, hbound_n⟩ := ih
    let Mn : ℝ := M0 * Real.exp (max ω0 0 * (n : ℝ))
    refine ⟨Real.sqrt (Cn ^ 2 + (C_adm * Mn) ^ 2), Real.sqrt_nonneg _, fun z0 ↦ ?_⟩
    have hsq : Real.sqrt (Cn ^ 2 + (C_adm * Mn) ^ 2) ^ 2 = Cn ^ 2 + (C_adm * Mn) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hsq]
    have hcont : Continuous (fun t : ℝ ↦ ‖Q.classicalOrbit z0 t‖ ^ 2) :=
      (Q.continuous_classicalOrbit z0).norm.pow 2
    have hsplit : (∫ t in Ioc 0 ((n + 1 : ℕ) : ℝ), ‖Q.classicalOrbit z0 t‖ ^ 2) =
        (∫ t in Ioc 0 (n : ℝ), ‖Q.classicalOrbit z0 t‖ ^ 2) +
          ∫ s in Ioc 0 1, ‖Q.classicalOrbit z0 (s + (n : ℝ))‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg (n + 1)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (n : ℝ))
          (hcont.intervalIntegrable (n : ℝ) ((n + 1 : ℕ) : ℝ)),
        intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
      congr 1
      have hsh := intervalIntegral.integral_comp_add_right
        (fun t ↦ ‖Q.classicalOrbit z0 t‖ ^ 2) (n : ℝ) (a := 0) (b := 1)
      have hn1 : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [zero_add, hn1] at hsh
      rw [← hsh, intervalIntegral.integral_of_le zero_le_one]
    let zn : ctrl.generator.domain :=
      ⟨ctrl.semigroup.realOperator (n : ℝ) (z0 : Z), ctrl.domain_invariant (n : ℝ) z0⟩
    have hshift_eq : (∫ s in Ioc 0 1, ‖Q.classicalOrbit z0 (s + (n : ℝ))‖ ^ 2) =
        ∫ s in Ioc 0 1, ‖Q.classicalOrbit zn s‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsemi := ctrl.semigroup.realOperator_add_apply s (n : ℝ) hs.1.le (Nat.cast_nonneg n)
        (z0 : Z)
      have hsub : (⟨ctrl.semigroup.realOperator (s + (n : ℝ)) (z0 : Z),
          ctrl.domain_invariant (s + (n : ℝ)) z0⟩ : ctrl.generator.domain) =
          ⟨ctrl.semigroup.realOperator s (zn : Z), ctrl.domain_invariant s zn⟩ :=
        Subtype.ext hsemi
      dsimp only [classicalOrbit]
      rw [hsub]
    have hzn_norm : ‖(zn : Z)‖ ^ 2 ≤ Mn ^ 2 * ‖(z0 : Z)‖ ^ 2 := by
      have hop : ‖(zn : Z)‖ ≤ Mn * ‖(z0 : Z)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le (Nat.cast_nonneg n) le_rfl) (norm_nonneg _))
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
    have hp1 := hbound_n z0
    have hp2 : (∫ s in Ioc 0 1, ‖Q.classicalOrbit zn s‖ ^ 2) ≤
        (C_adm * Mn) ^ 2 * ‖(z0 : Z)‖ ^ 2 := by
      calc ∫ s in Ioc 0 1, ‖Q.classicalOrbit zn s‖ ^ 2
          ≤ C_adm ^ 2 * ‖(zn : Z)‖ ^ 2 := hadm zn
        _ ≤ C_adm ^ 2 * (Mn ^ 2 * ‖(z0 : Z)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hzn_norm (sq_nonneg C_adm)
        _ = (C_adm * Mn) ^ 2 * ‖(z0 : Z)‖ ^ 2 := by ring
    rw [hsplit, hshift_eq]
    linarith

theorem exists_yosidaApprox (r : ℝ) :
    ∃ Qr : Z →L[ℂ] V,
      ∀ hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator,
        ∀ z : Z, Qr z = Q.obsOp ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩ := by
  by_cases hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator
  · obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
    let L : Z →ₗ[ℂ] V :=
      { toFun := fun z ↦ Q.obsOp ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩
        map_add' := fun x y ↦ by
          have h : (⟨ctrl.yosidaId r (x + y), ctrl.yosidaId_mem_domain hr (x + y)⟩ :
              ctrl.generator.domain) =
              ⟨ctrl.yosidaId r x, ctrl.yosidaId_mem_domain hr x⟩ +
                ⟨ctrl.yosidaId r y, ctrl.yosidaId_mem_domain hr y⟩ :=
            Subtype.ext (map_add _ x y)
          rw [h, Q.obsOp.map_add]
        map_smul' := fun c x ↦ by
          have h : (⟨ctrl.yosidaId r (c • x), ctrl.yosidaId_mem_domain hr (c • x)⟩ :
              ctrl.generator.domain) =
              c • ⟨ctrl.yosidaId r x, ctrl.yosidaId_mem_domain hr x⟩ :=
            Subtype.ext (map_smul _ c x)
          rw [h, Q.obsOp.map_smul]; rfl }
    let B : ℝ := C_gr * (‖ctrl.yosidaId r‖ + |r| * (‖ctrl.yosidaId r‖ + 1))
    refine ⟨LinearMap.mkContinuous L B (fun z ↦ ?_), fun _ _ ↦ rfl⟩
    calc ‖L z‖
        ≤ C_gr * (‖ctrl.yosidaId r z‖ +
            ‖ctrl.generator ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩‖) := hgr _
      _ = C_gr * (‖ctrl.yosidaId r z‖ + ‖(r : ℂ) • (ctrl.yosidaId r z - z)‖) := by
          rw [ctrl.generator_yosidaId_apply hr z]
      _ ≤ C_gr * (‖ctrl.yosidaId r‖ * ‖z‖ + |r| * (‖ctrl.yosidaId r‖ * ‖z‖ + ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_) hC_nn
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg r)
          exact add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      _ = B * ‖z‖ := by dsimp [B]; ring
  · exact ⟨0, fun h' ↦ absurd h' hr⟩

/-- Bounded Yosida output approximation $Q_r = Q(r R(r, \mathcal{G}_1) \cdot) \in \mathcal{L}(Z,
V)$ for $r \in \mathbb{R}$. -/
@[expose] def yosidaApprox (r : ℝ) : Z →L[ℂ] V :=
  (Q.exists_yosidaApprox r).choose

theorem yosidaApprox_apply_of_mem {r : ℝ}
    (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator) (z : Z) :
    Q.yosidaApprox r z = Q.obsOp ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩ :=
  (Q.exists_yosidaApprox r).choose_spec hr z

theorem yosidaApprox_realOperator_eq_classicalOrbit {r : ℝ}
    (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator) (t : ℝ) (z : Z) :
    Q.yosidaApprox r (ctrl.semigroup.realOperator t z) =
      Q.classicalOrbit ⟨ctrl.yosidaId r z, ctrl.yosidaId_mem_domain hr z⟩ t := by
  rw [Q.yosidaApprox_apply_of_mem hr]
  dsimp [classicalOrbit]
  congr 1
  exact Subtype.ext (ctrl.yosidaId_realOperator_comm hr t z)

/-- The $\Lambda$-extension $Q_\Lambda : D(Q_\Lambda) \subset Z \to V$ defined by
$Q_\Lambda z = \lim_{r \to +\infty,\, r \in \mathbb{R}} Q(r R(r, \mathcal{G}_1) z)$
(`Lemma 3.4`, line 500). -/
def obsLambda : Z →ₗ.[ℂ] V where
  domain :=
    { carrier := {z : Z | ∃ v : V, Tendsto (fun r : ℝ ↦ Q.yosidaApprox r z) atTop (nhds v)}
      zero_mem' := ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
      add_mem' := fun {x y} ⟨vx, hx⟩ ⟨vy, hy⟩ ↦
        ⟨vx + vy, by simpa only [map_add] using hx.add hy⟩
      smul_mem' := fun c {x} ⟨vx, hx⟩ ↦
        ⟨c • vx, by simpa only [map_smul] using hx.const_smul c⟩ }
  toFun :=
    { toFun := fun z ↦ z.2.choose
      map_add' := fun x y ↦
        tendsto_nhds_unique ((x + y).2.choose_spec)
          (by simpa only [Submodule.coe_add, map_add] using x.2.choose_spec.add y.2.choose_spec)
      map_smul' := fun c x ↦
        tendsto_nhds_unique ((c • x).2.choose_spec)
          (by simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
            x.2.choose_spec.const_smul c) }

/-- Characterization of $Q_\Lambda$ by its real-ray Yosida limit as $r \to +\infty$. -/
theorem obsLambda_spec {z : Z} {v : V}
    (h : Tendsto (fun r : ℝ ↦ Q.yosidaApprox r z) atTop (nhds v)) :
    ∃ hz : z ∈ Q.obsLambda.domain, Q.obsLambda ⟨z, hz⟩ = v :=
  ⟨⟨v, h⟩, tendsto_nhds_unique (⟨v, h⟩ : z ∈ Q.obsLambda.domain).choose_spec h⟩

/-- Every $z \in D(Q_\Lambda)$ satisfies $\lim_{r \to +\infty} Q_r z = Q_\Lambda z$. -/
theorem tendsto_yosidaApprox (z : Q.obsLambda.domain) :
    Tendsto (fun r : ℝ ↦ Q.yosidaApprox r (z : Z)) atTop (nhds (Q.obsLambda z)) :=
  z.2.choose_spec

/-- On $D(\mathcal{G}_1)$, $\lim_{r \to +\infty} Q_r z = Q z$. -/
theorem tendsto_yosidaApprox_on_domain (z : ctrl.generator.domain) :
    Tendsto (fun r : ℝ ↦ Q.yosidaApprox r (z : Z)) atTop (nhds (Q.obsOp z)) := by
  obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  have ht1 := ctrl.tendsto_yosidaId (z : Z)
  have ht2 := ctrl.tendsto_yosidaId (ctrl.generator z)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev1 := (Metric.tendsto_nhds.mp ht1) (ε / (2 * (C_gr + 1))) (by positivity)
  have hev2 := (Metric.tendsto_nhds.mp ht2) (ε / (2 * (C_gr + 1))) (by positivity)
  filter_upwards [hev1, hev2, eventually_ge_atTop (2 * (max ω0 0 + 1))] with r hr1 hr2 hr_ge
  obtain ⟨hmem, _⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr_ge
  rw [dist_eq_norm, Q.yosidaApprox_apply_of_mem hmem (z : Z)]
  rw [dist_eq_norm] at hr1 hr2
  let d : ctrl.generator.domain :=
    ⟨ctrl.yosidaId r (z : Z), ctrl.yosidaId_mem_domain hmem (z : Z)⟩ - z
  have hdiff : Q.obsOp ⟨ctrl.yosidaId r (z : Z), ctrl.yosidaId_mem_domain hmem (z : Z)⟩ -
      Q.obsOp z = Q.obsOp d := (Q.obsOp.map_sub _ _).symm
  have hd_gen : ctrl.generator d = ctrl.yosidaId r (ctrl.generator z) - ctrl.generator z := by
    rw [ctrl.generator.map_sub, ctrl.generator_yosidaId_comm hmem z]
  rw [hdiff]
  calc ‖Q.obsOp d‖
      ≤ C_gr * (‖(d : Z)‖ + ‖ctrl.generator d‖) := hgr d
    _ ≤ (C_gr + 1) * (‖ctrl.yosidaId r (z : Z) - (z : Z)‖ +
          ‖ctrl.yosidaId r (ctrl.generator z) - ctrl.generator z‖) := by
        rw [hd_gen]
        change C_gr * (‖ctrl.yosidaId r (z : Z) - (z : Z)‖ + _) ≤ _
        nlinarith [norm_nonneg (ctrl.yosidaId r (z : Z) - (z : Z)),
          norm_nonneg (ctrl.yosidaId r (ctrl.generator z) - ctrl.generator z)]
    _ < (C_gr + 1) * (ε / (2 * (C_gr + 1)) + ε / (2 * (C_gr + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hr1 hr2) (by positivity)
    _ = ε := by field_simp; ring

/-- Domain inclusion $D(\mathcal{G}_1) \subseteq D(Q_\Lambda)$. -/
theorem domain_le : ctrl.generator.domain ≤ Q.obsLambda.domain :=
  fun z hz ↦ ⟨Q.obsOp ⟨z, hz⟩, Q.tendsto_yosidaApprox_on_domain ⟨z, hz⟩⟩

/-- $Q_\Lambda$ extends $Q$ on $D(\mathcal{G}_1)$. -/
theorem obsLambda_eq_obsOp (z : ctrl.generator.domain) :
    Q.obsLambda ⟨(z : Z), Q.domain_le z.2⟩ = Q.obsOp z :=
  (Q.obsLambda_spec (Q.tendsto_yosidaApprox_on_domain z)).2

/-- Uniform graph-norm bound $\|Q_r w\|_V \le C_{\mathrm{gr}} \|J_r\| (\|w\| + \|\mathcal{G}_1 w\|)$
for $w \in D(\mathcal{G}_1)$. -/
theorem norm_yosidaApprox_le_on_domain {r : ℝ}
    (hr : (r : ℂ) ∈ LinearPMap.resolventSet ctrl.generator) (w : ctrl.generator.domain) :
    ∃ C_gr : ℝ, 0 ≤ C_gr ∧
      ‖Q.yosidaApprox r (w : Z)‖ ≤ C_gr * ‖ctrl.yosidaId r‖ * (‖(w : Z)‖ + ‖ctrl.generator w‖) := by
  obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
  refine ⟨C_gr, hC_nn, ?_⟩
  rw [Q.yosidaApprox_apply_of_mem hr (w : Z)]
  calc ‖Q.obsOp ⟨ctrl.yosidaId r (w : Z), ctrl.yosidaId_mem_domain hr (w : Z)⟩‖
      ≤ C_gr * (‖ctrl.yosidaId r (w : Z)‖ +
          ‖ctrl.generator ⟨ctrl.yosidaId r (w : Z), ctrl.yosidaId_mem_domain hr (w : Z)⟩‖) :=
        hgr _
    _ = C_gr * (‖ctrl.yosidaId r (w : Z)‖ + ‖ctrl.yosidaId r (ctrl.generator w)‖) := by
        rw [ctrl.generator_yosidaId_comm hr w]
    _ ≤ C_gr * (‖ctrl.yosidaId r‖ * ‖(w : Z)‖ + ‖ctrl.yosidaId r‖ * ‖ctrl.generator w‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
          hC_nn
    _ = C_gr * ‖ctrl.yosidaId r‖ * (‖(w : Z)‖ + ‖ctrl.generator w‖) := by ring

/-- Fubini + Cauchy–Schwarz $L^2(0, N; V)$ bound on $Q_L(\text{duhamelIntegral } \mathcal{T}_1\ f)$
for any bounded operator $L : Z \toL[\mathbb{C}] Z$ mapping into $D(\mathcal{G}_1)$ and
intertwining $Q_L(\mathcal{T}_1(t) w) = Q(\mathcal{T}_1(t)(L w))$. -/
theorem classicalOrbit_duhamel_l2_bound
    (L G_L : Z →L[ℂ] Z) (hL_dom : ∀ w : Z, L w ∈ ctrl.generator.domain)
    (hGL : ∀ w : Z, ctrl.generator ⟨L w, hL_dom w⟩ = G_L w)
    (QL : Z →L[ℂ] V)
    (hQL : ∀ (t : ℝ) (w : Z), QL (ctrl.semigroup.realOperator t w) =
      Q.classicalOrbit ⟨L w, hL_dom w⟩ t)
    (N : ℕ) {C_N : ℝ} (hCN : ∀ z0 : ctrl.generator.domain,
      ∫ t in Ioc 0 (N : ℝ), ‖Q.classicalOrbit z0 t‖ ^ 2 ≤ C_N ^ 2 * ‖(z0 : Z)‖ ^ 2)
    {f : ℝ → Z} (hf : MemL2Loc f) :
    ∫ t in Ioc 0 (N : ℝ), ‖QL (duhamelIntegral ctrl.semigroup f t)‖ ^ 2 ≤
      (N : ℝ) * C_N ^ 2 * ∫ s in Ioc 0 (N : ℝ), ‖L (f s)‖ ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let μN : Measure ℝ := volume.restrict (Ioc 0 (N : ℝ))
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  let K0 : ℝ × ℝ → ℝ := fun p ↦ ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ^ 2
  let K2 : ℝ → ℝ → ℝ := fun t s ↦ tri.indicator K0 (t, s)
  have hjoint := Q.continuous_classicalOrbit_comp L G_L hL_dom hGL
  have hK0_aesm : AEStronglyMeasurable K0 (μN.prod μN) := by
    have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μN.prod μN) :=
      (hf.1.mono_set Ioc_subset_Ioi_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hpair : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, f p.2)) (μN.prod μN) :=
      ((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hf2
    exact (hjoint.norm.pow 2).comp_aestronglyMeasurable hpair
  obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  let B0 : ℝ := M0 * Real.exp (max ω0 0 * (N : ℝ))
  let K_dom : ℝ := (C_gr * B0 * (‖L‖ + ‖G_L‖)) ^ 2
  have hK_int : Integrable (Function.uncurry K2) (μN.prod μN) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ K_dom * ‖f p.2‖ ^ 2) (μN.prod μN) := by
      have h1 : Integrable (fun _ : ℝ ↦ K_dom) μN :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact h1.mul_prod (hf.integrableOn_norm_sq hN_pos.le)
    refine hdom_prod.mono' (hK0_aesm.indicator htri_meas) ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(μN.prod μN), p.1 ∈ Ioc 0 (N : ℝ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioc)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(μN.prod μN), p.2 ∈ Ioc 0 (N : ℝ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp1, hp2] with p hp_fst hp_snd
    change ‖tri.indicator K0 p‖ ≤ _
    by_cases hle : p ∈ tri
    · rw [Set.indicator_of_mem hle K0, Real.norm_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hle
      have hle_N : p.1 - p.2 ≤ (N : ℝ) := by linarith [hp_fst.2, hp_snd.1]
      have hop_le : ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ≤
          (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f p.2‖ := by
        calc ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖
            ≤ C_gr * (‖ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2))‖ +
                ‖ctrl.generator ⟨ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2)),
                  ctrl.domain_invariant (p.1 - p.2) ⟨L (f p.2), hL_dom (f p.2)⟩⟩‖) := hgr _
          _ = C_gr * (‖ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2))‖ +
                ‖ctrl.semigroup.realOperator (p.1 - p.2) (G_L (f p.2))‖) := by
              rw [ctrl.generator_realOperator_comm (p.1 - p.2) ⟨L (f p.2), hL_dom (f p.2)⟩,
                hGL (f p.2)]
          _ ≤ C_gr * (B0 * ‖L (f p.2)‖ + B0 * ‖G_L (f p.2)‖) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_N) (norm_nonneg _))
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_N) (norm_nonneg _))
          _ ≤ C_gr * (B0 * (‖L‖ * ‖f p.2‖) + B0 * (‖G_L‖ * ‖f p.2‖)) := by
              have hB0_nn : 0 ≤ B0 := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
              · exact mul_le_mul_of_nonneg_left (L.le_opNorm _) hB0_nn
              · exact mul_le_mul_of_nonneg_left (G_L.le_opNorm _) hB0_nn
          _ = (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f p.2‖ := by ring
      simpa only [K_dom, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop_le 2
    · rw [Set.indicator_of_notMem hle K0, norm_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := K2) hK_int
  have hpt_le : ∀ t ∈ Ioc (0 : ℝ) (N : ℝ),
      ‖QL (duhamelIntegral ctrl.semigroup f t)‖ ^ 2 ≤
        (N : ℝ) * ∫ s, K2 t s ∂μN := by
    intro t ht
    have hcomm_int : QL (duhamelIntegral ctrl.semigroup f t) =
        ∫ s in Ioc 0 t, Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s) := by
      rw [duhamelIntegral_def,
        ← QL.integral_comp_comm (integrableOn_duhamel_integrand ctrl.semigroup hf ht.1.le)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hQL (t - s) (f s)
    have hint_orb : IntegrableOn
        (fun s ↦ Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)) (Ioc 0 t) volume := by
      have h := QL.integrable_comp
        (integrableOn_duhamel_integrand ctrl.semigroup hf ht.1.le)
      refine h.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      exact hQL (t - s) (f s)
    have hind_t : (∫ s, K2 t s ∂μN) =
        ∫ s in Ioc 0 t, ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2 := by
      have hset : Ioc 0 (N : ℝ) ∩ Iic t = Ioc 0 t := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨hs0, _⟩, hst⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.trans ht.2⟩, hst⟩⟩
      have h_eq : ∀ s : ℝ, K2 t s = (Iic t).indicator (fun s ↦ K0 (t, s)) s := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, hset]
    have hint_sq : IntegrableOn
        (fun s ↦ ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2) (Ioc 0 t) volume := by
      refine ((hf.integrableOn_norm_sq ht.1.le).const_mul K_dom).mono'
        (hint_orb.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hle_N : t - s ≤ (N : ℝ) := by linarith [ht.2, hs.1]
      have hB0_nn : 0 ≤ B0 := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
      have hop_le : ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ≤
          (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f s‖ := by
        calc ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖
            ≤ C_gr * (‖ctrl.semigroup.realOperator (t - s) (L (f s))‖ +
                ‖ctrl.generator ⟨ctrl.semigroup.realOperator (t - s) (L (f s)),
                  ctrl.domain_invariant (t - s) ⟨L (f s), hL_dom (f s)⟩⟩‖) := hgr _
          _ = C_gr * (‖ctrl.semigroup.realOperator (t - s) (L (f s))‖ +
                ‖ctrl.semigroup.realOperator (t - s) (G_L (f s))‖) := by
              rw [ctrl.generator_realOperator_comm (t - s) ⟨L (f s), hL_dom (f s)⟩, hGL (f s)]
          _ ≤ C_gr * (B0 * (‖L‖ * ‖f s‖) + B0 * (‖G_L‖ * ‖f s‖)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_N) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (L.le_opNorm _) hB0_nn))
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_N) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (G_L.le_opNorm _) hB0_nn))
          _ = (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f s‖ := by ring
      simpa only [K_dom, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop_le 2
    have hcs := sq_integral_mul_le (volume.restrict (Ioc 0 t))
      (a := fun _ ↦ (1 : ℝ))
      (b := fun s ↦ ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖)
      aestronglyMeasurable_const hint_orb.norm.aestronglyMeasurable
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_sq
    simp only [one_mul, one_pow] at hcs
    have hconst : (∫ _ in Ioc 0 t, (1 : ℝ)) = t := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht.1.le, smul_eq_mul, mul_one]
    rw [hconst] at hcs
    have hnorm_int := norm_integral_le_integral_norm
      (f := fun s ↦ Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s))
      (μ := volume.restrict (Ioc 0 t))
    rw [hcomm_int, hind_t]
    calc ‖∫ s in Ioc 0 t, Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2
        ≤ (∫ s in Ioc 0 t, ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
      _ ≤ t * ∫ s in Ioc 0 t, ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2 := hcs
      _ ≤ (N : ℝ) * ∫ s in Ioc 0 t, ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht.2 (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_lhs : IntegrableOn
      (fun t ↦ ‖QL (duhamelIntegral ctrl.semigroup f t)‖ ^ 2) (Ioc 0 (N : ℝ)) volume :=
    ((((QL.continuous.comp_continuousOn (duhamelIntegral_continuousOn ctrl.semigroup hf)).mono
      Icc_subset_Ici_self).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_rhs : Integrable (fun t ↦ (N : ℝ) * ∫ s, K2 t s ∂μN) μN :=
    hK_int.integral_prod_left.const_mul (N : ℝ)
  have hm := integral_mono_ae hint_lhs hint_rhs
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hpt_le t ht)
  rw [integral_const_mul, hswap] at hm
  have hinner_le : ∀ s ∈ Ioc (0 : ℝ) (N : ℝ),
      (∫ t, K2 t s ∂μN) ≤ C_N ^ 2 * ‖L (f s)‖ ^ 2 := by
    intro s hs
    have hset : Ioc 0 (N : ℝ) ∩ Ici s = Icc s (N : ℝ) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, htN⟩, hst⟩ ↦ ⟨hst, htN⟩,
        fun ⟨hst, htN⟩ ↦ ⟨⟨lt_of_lt_of_le hs.1 hst, htN⟩, hst⟩⟩
    have h_eq : ∀ t : ℝ, K2 t s = (Ici s).indicator (fun t ↦ K0 (t, s)) t := fun _ ↦ rfl
    simp_rw [h_eq]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun t ↦ ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (t - s)‖ ^ 2) s
      (a := 0) (b := (N : ℝ) - s)
    rw [zero_add, sub_add_cancel] at hsh
    rw [← hsh, intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    have hcongr : (∫ u in Ioc 0 ((N : ℝ) - s),
          ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ (u + s - s)‖ ^ 2) =
        ∫ u in Ioc 0 ((N : ℝ) - s),
          ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ u‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [add_sub_cancel_right]
    rw [hcongr]
    have hmono : (∫ u in Ioc 0 ((N : ℝ) - s),
          ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ u‖ ^ 2) ≤
        ∫ u in Ioc 0 (N : ℝ),
          ‖Q.classicalOrbit ⟨L (f s), hL_dom (f s)⟩ u‖ ^ 2 :=
      setIntegral_mono_set
        ((((Q.continuous_classicalOrbit _).norm.pow 2).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun u hu ↦ ⟨hu.1, by linarith [hu.2, hs.1]⟩)
    exact hmono.trans (hCN ⟨L (f s), hL_dom (f s)⟩)
  have hm2 := integral_mono_ae hK_int.integral_prod_right
    (((hf.comp_clm L).integrableOn_norm_sq hN_pos.le).const_mul (C_N ^ 2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hinner_le s hs)
  rw [integral_const_mul] at hm2
  calc ∫ t in Ioc 0 (N : ℝ), ‖QL (duhamelIntegral ctrl.semigroup f t)‖ ^ 2
      ≤ (N : ℝ) * ∫ s, (∫ t, K2 t s ∂μN) ∂μN := hm
    _ ≤ (N : ℝ) * (C_N ^ 2 * ∫ s in Ioc 0 (N : ℝ), ‖L (f s)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hm2 hN_pos.le
    _ = (N : ℝ) * C_N ^ 2 * ∫ s in Ioc 0 (N : ℝ), ‖L (f s)‖ ^ 2 := by ring

/-- Weighted Laplace bound on $\int_0^1 r e^{-r \tau} Q_L(\text{duhamelIntegral } \mathcal{T}_1\ f\
\tau)\,d\tau$ for $r > 0$. -/
theorem classicalOrbit_duhamel_laplace_bound
    (L G_L : Z →L[ℂ] Z) (hL_dom : ∀ w : Z, L w ∈ ctrl.generator.domain)
    (hGL : ∀ w : Z, ctrl.generator ⟨L w, hL_dom w⟩ = G_L w)
    (QL : Z →L[ℂ] V)
    (hQL : ∀ (t : ℝ) (w : Z), QL (ctrl.semigroup.realOperator t w) =
      Q.classicalOrbit ⟨L w, hL_dom w⟩ t)
    {C_adm : ℝ} (hadm : ∀ z0 : ctrl.generator.domain,
      ∫ t in Ioc 0 1, ‖Q.classicalOrbit z0 t‖ ^ 2 ≤ C_adm ^ 2 * ‖(z0 : Z)‖ ^ 2)
    {r : ℝ} (hr_pos : 0 < r) {f : ℝ → Z} (hf : MemL2Loc f) :
    ‖∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ≤
      2 * C_adm ^ 2 * ‖L‖ ^ 2 * ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖f u‖ ^ 2 := by
  let μ1 : Measure ℝ := volume.restrict (Ioc 0 1)
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  let K0 : ℝ × ℝ → ℝ := fun p ↦
    2 * Real.exp (-(r * p.2 / 2)) * ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ^ 2
  let K2 : ℝ → ℝ → ℝ := fun τ u ↦ tri.indicator K0 (τ, u)
  have hjoint := Q.continuous_classicalOrbit_comp L G_L hL_dom hGL
  have hK0_aesm : AEStronglyMeasurable K0 (μ1.prod μ1) := by
    have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μ1.prod μ1) :=
      (hf.1.mono_set Ioc_subset_Ioi_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hpair : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, f p.2)) (μ1.prod μ1) :=
      ((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hf2
    have hexp_aesm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ 2 * Real.exp (-(r * p.2 / 2))) (μ1.prod μ1) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_snd).div_const 2).neg)).aestronglyMeasurable
    exact hexp_aesm.mul ((hjoint.norm.pow 2).comp_aestronglyMeasurable hpair)
  obtain ⟨C_gr, hC_nn, hgr⟩ := Q.graph_bound
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  let B0 : ℝ := M0 * Real.exp (max ω0 0 * 1)
  let K_dom : ℝ := 2 * (C_gr * B0 * (‖L‖ + ‖G_L‖)) ^ 2
  have hK_int : Integrable (Function.uncurry K2) (μ1.prod μ1) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ K_dom * ‖f p.2‖ ^ 2) (μ1.prod μ1) := by
      have h1 : Integrable (fun _ : ℝ ↦ K_dom) μ1 :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact h1.mul_prod (hf.integrableOn_norm_sq zero_le_one)
    refine hdom_prod.mono' (hK0_aesm.indicator htri_meas) ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Ioc 0 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioc)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.2 ∈ Ioc 0 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp1, hp2] with p hp_fst hp_snd
    change ‖tri.indicator K0 p‖ ≤ _
    by_cases hle : p ∈ tri
    · rw [Set.indicator_of_mem hle K0, Real.norm_of_nonneg (by positivity)]
      have hnn : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hle
      have hle_1 : p.1 - p.2 ≤ 1 := by linarith [hp_fst.2, hp_snd.1]
      have hexp_le1 : Real.exp (-(r * p.2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_pos hr_pos hp_snd.1])
      have hop_le : ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ≤
          (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f p.2‖ := by
        calc ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖
            ≤ C_gr * (‖ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2))‖ +
                ‖ctrl.generator ⟨ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2)),
                  ctrl.domain_invariant (p.1 - p.2) ⟨L (f p.2), hL_dom (f p.2)⟩⟩‖) := hgr _
          _ = C_gr * (‖ctrl.semigroup.realOperator (p.1 - p.2) (L (f p.2))‖ +
                ‖ctrl.semigroup.realOperator (p.1 - p.2) (G_L (f p.2))‖) := by
              rw [ctrl.generator_realOperator_comm (p.1 - p.2) ⟨L (f p.2), hL_dom (f p.2)⟩,
                hGL (f p.2)]
          _ ≤ C_gr * (B0 * (‖L‖ * ‖f p.2‖) + B0 * (‖G_L‖ * ‖f p.2‖)) := by
              have hB0_nn : 0 ≤ B0 := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_1) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (L.le_opNorm _) hB0_nn))
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_1) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (G_L.le_opNorm _) hB0_nn))
          _ = (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f p.2‖ := by ring
      have hsq_le : ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ^ 2 ≤
          (C_gr * B0 * (‖L‖ + ‖G_L‖)) ^ 2 * ‖f p.2‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop_le 2
      calc 2 * Real.exp (-(r * p.2 / 2)) *
            ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖ ^ 2
          ≤ 2 * 1 * ((C_gr * B0 * (‖L‖ + ‖G_L‖)) ^ 2 * ‖f p.2‖ ^ 2) := by
            nlinarith [sq_nonneg ‖Q.classicalOrbit ⟨L (f p.2), hL_dom (f p.2)⟩ (p.1 - p.2)‖,
              Real.exp_pos (-(r * p.2 / 2))]
        _ = K_dom * ‖f p.2‖ ^ 2 := by dsimp [K_dom]; ring
    · rw [Set.indicator_of_notMem hle K0, norm_zero]
      exact mul_nonneg (by dsimp [K_dom]; positivity) (sq_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := K2) hK_int
  have hcs_lap : ‖∫ τ in Ioc 0 1,
        (r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ≤
      ∫ τ in Ioc 0 1, r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 := by
    have hcont_QL : ContinuousOn (fun τ ↦ QL (duhamelIntegral ctrl.semigroup f τ)) (Icc 0 1) :=
      (QL.continuous.comp_continuousOn (duhamelIntegral_continuousOn ctrl.semigroup hf)).mono
        Icc_subset_Ici_self
    have hw_cont : Continuous (fun τ : ℝ ↦ Real.sqrt (r * Real.exp (-r * τ))) :=
      Real.continuous_sqrt.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have ha2 : Integrable (fun τ ↦ Real.sqrt (r * Real.exp (-r * τ)) ^ 2) μ1 :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun τ _ ↦ (Real.sq_sqrt (mul_nonneg hr_pos.le (Real.exp_nonneg (-r * τ)))).symm)
        measurableSet_Ioc
    have hb2 : Integrable (fun τ ↦ (Real.sqrt (r * Real.exp (-r * τ)) *
        ‖QL (duhamelIntegral ctrl.semigroup f τ)‖) ^ 2) μ1 :=
      (((hw_cont.continuousOn.mul hcont_QL.norm).pow 2).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hcs := sq_integral_mul_le μ1
      hw_cont.aestronglyMeasurable
      (((hw_cont.continuousOn.mul hcont_QL.norm).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      ha2 hb2
    have hnorm1 := norm_integral_le_integral_norm
      (f := fun τ ↦ (r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)) (μ := μ1)
    have hnorm_eq : (∫ τ, ‖(r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)‖ ∂μ1) =
        ∫ τ, Real.sqrt (r * Real.exp (-r * τ)) *
          (Real.sqrt (r * Real.exp (-r * τ)) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖) ∂μ1 := by
      refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
        Real.mul_self_sqrt (by positivity)]
    have hw_int_le1 : (∫ τ, Real.sqrt (r * Real.exp (-r * τ)) ^ 2 ∂μ1) ≤ 1 := by
      have heq_w : (∫ τ, Real.sqrt (r * Real.exp (-r * τ)) ^ 2 ∂μ1) =
          ∫ τ in (0 : ℝ)..1, r * Real.exp (-r * τ) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
          dsimp only
          exact Real.sq_sqrt (mul_nonneg hr_pos.le (Real.exp_nonneg (-r * τ))))
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-r * x)) (r * Real.exp (-r * τ)) τ := fun τ _ ↦ by
        have h := ((Real.hasDerivAt_exp (-r * τ)).comp τ
          ((hasDerivAt_id τ).const_mul (-r))).neg
        exact h.congr_deriv (by ring)
      rw [heq_w, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero, sub_neg_eq_add]
      linarith [Real.exp_pos (-r)]
    have hb2_eq : (∫ τ, (Real.sqrt (r * Real.exp (-r * τ)) *
          ‖QL (duhamelIntegral ctrl.semigroup f τ)‖) ^ 2 ∂μ1) =
        ∫ τ, r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ∂μ1 := by
      refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hr_pos.le (Real.exp_nonneg (-r * τ)))]
    calc ‖∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2
        ≤ (∫ τ, ‖(r * Real.exp (-r * τ)) • QL (duhamelIntegral ctrl.semigroup f τ)‖ ∂μ1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      _ ≤ (∫ τ, Real.sqrt (r * Real.exp (-r * τ)) ^ 2 ∂μ1) *
            ∫ τ, r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ∂μ1 := by
          rw [hnorm_eq, ← hb2_eq]; exact hcs
      _ ≤ 1 * ∫ τ, r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ∂μ1 :=
          mul_le_mul_of_nonneg_right hw_int_le1 (integral_nonneg fun _ ↦ by positivity)
      _ = ∫ τ in Ioc 0 1, r * Real.exp (-r * τ) *
            ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 := one_mul _
  have hpt_le : ∀ τ ∈ Ioc (0 : ℝ) 1,
      r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ≤
        ∫ u, K2 τ u ∂μ1 := by
    intro τ hτ
    have hcomm_int : QL (duhamelIntegral ctrl.semigroup f τ) =
        ∫ u in Ioc 0 τ, Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u) := by
      rw [duhamelIntegral_def,
        ← QL.integral_comp_comm (integrableOn_duhamel_integrand ctrl.semigroup hf hτ.1.le)]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hQL (τ - u) (f u)
    have hint_orb : IntegrableOn
        (fun u ↦ Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)) (Ioc 0 τ) volume := by
      refine (QL.integrable_comp
        (integrableOn_duhamel_integrand ctrl.semigroup hf hτ.1.le)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      exact hQL (τ - u) (f u)
    have hint_sq_dom : IntegrableOn
        (fun u ↦ ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ^ 2) (Ioc 0 τ) volume := by
      refine ((hf.integrableOn_norm_sq hτ.1.le).const_mul
        ((C_gr * B0 * (‖L‖ + ‖G_L‖)) ^ 2)).mono' (hint_orb.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ τ - u := sub_nonneg.mpr hu.2
      have hle_1 : τ - u ≤ 1 := by linarith [hτ.2, hu.1]
      have hop_le : ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ≤
          (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f u‖ := by
        have hB0_nn : 0 ≤ B0 := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
        calc ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖
            ≤ C_gr * (‖ctrl.semigroup.realOperator (τ - u) (L (f u))‖ +
                ‖ctrl.generator ⟨ctrl.semigroup.realOperator (τ - u) (L (f u)),
                  ctrl.domain_invariant (τ - u) ⟨L (f u), hL_dom (f u)⟩⟩‖) := hgr _
          _ = C_gr * (‖ctrl.semigroup.realOperator (τ - u) (L (f u))‖ +
                ‖ctrl.semigroup.realOperator (τ - u) (G_L (f u))‖) := by
              rw [ctrl.generator_realOperator_comm (τ - u) ⟨L (f u), hL_dom (f u)⟩, hGL (f u)]
          _ ≤ C_gr * (B0 * (‖L‖ * ‖f u‖) + B0 * (‖G_L‖ * ‖f u‖)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_1) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (L.le_opNorm _) hB0_nn))
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  ((mul_le_mul_of_nonneg_right
                    (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_1) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (G_L.le_opNorm _) hB0_nn))
          _ = (C_gr * B0 * (‖L‖ + ‖G_L‖)) * ‖f u‖ := by ring
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop_le 2
    have hcs := sq_integral_mul_le (volume.restrict (Ioc 0 τ))
      (a := fun _ ↦ (1 : ℝ))
      (b := fun u ↦ ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖)
      aestronglyMeasurable_const hint_orb.norm.aestronglyMeasurable
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_sq_dom
    simp only [one_mul, one_pow] at hcs
    have hconst : (∫ _ in Ioc 0 τ, (1 : ℝ)) = τ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hτ.1.le, smul_eq_mul, mul_one]
    rw [hconst] at hcs
    have hnorm_int := norm_integral_le_integral_norm
      (f := fun u ↦ Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u))
      (μ := volume.restrict (Ioc 0 τ))
    have hdu_sq : ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2 ≤
        τ * ∫ u in Ioc 0 τ, ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ^ 2 := by
      rw [hcomm_int]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans hcs
    have hind_τ : (∫ u, K2 τ u ∂μ1) = ∫ u in Ioc 0 τ, K0 (τ, u) := by
      have hset : Ioc 0 1 ∩ Iic τ = Ioc 0 τ := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨hu0, _⟩, huτ⟩ ↦ ⟨hu0, huτ⟩, fun ⟨hu0, huτ⟩ ↦ ⟨⟨hu0, huτ.trans hτ.2⟩, huτ⟩⟩
      have h_eq : ∀ u : ℝ, K2 τ u = (Iic τ).indicator (fun u ↦ K0 (τ, u)) u := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, hset]
    have hrt_exp : r * τ * Real.exp (-r * τ) ≤ 2 * Real.exp (-(r * τ / 2)) := by
      have h1 : r * τ / 2 ≤ Real.exp (r * τ / 2) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp (r * τ / 2))
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-r * τ))
      have hexp_split : Real.exp (r * τ / 2) * Real.exp (-r * τ) = Real.exp (-(r * τ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split] at hmul
      linarith
    rw [hind_τ]
    calc r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2
        ≤ r * Real.exp (-r * τ) *
            (τ * ∫ u in Ioc 0 τ, ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdu_sq (by positivity)
      _ = ∫ u in Ioc 0 τ,
            (r * τ * Real.exp (-r * τ)) *
              ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ^ 2 := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
      _ ≤ ∫ u in Ioc 0 τ, K0 (τ, u) := by
          refine integral_mono_ae (hint_sq_dom.const_mul _)
            (by
              refine (hint_sq_dom.const_mul 2).mono' ?_ ?_
              · have hexp_m : AEStronglyMeasurable
                    (fun u : ℝ ↦ 2 * Real.exp (-(r * u / 2))) (volume.restrict (Ioc 0 τ)) :=
                  (continuous_const.mul (Real.continuous_exp.comp
                    ((continuous_const.mul continuous_id).div_const 2).neg)).aestronglyMeasurable
                exact hexp_m.mul (hint_orb.aestronglyMeasurable.norm.pow 2)
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                rw [Real.norm_of_nonneg (by positivity)]
                have hexp1 : Real.exp (-(r * u / 2)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by linarith [mul_pos hr_pos hu.1])
                nlinarith [sq_nonneg ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖])
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              dsimp only [K0]
              have hexp_u : Real.exp (-(r * τ / 2)) ≤ Real.exp (-(r * u / 2)) :=
                Real.exp_le_exp.mpr (by nlinarith [hu.2, hr_pos])
              have hcoef : r * τ * Real.exp (-r * τ) ≤ 2 * Real.exp (-(r * u / 2)) :=
                hrt_exp.trans (by linarith)
              exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hint_lhs : Integrable
      (fun τ ↦ r * Real.exp (-r * τ) * ‖QL (duhamelIntegral ctrl.semigroup f τ)‖ ^ 2) μ1 := by
    have hcont_QL : ContinuousOn (fun τ ↦ QL (duhamelIntegral ctrl.semigroup f τ)) (Icc 0 1) :=
      (QL.continuous.comp_continuousOn (duhamelIntegral_continuousOn ctrl.semigroup hf)).mono
        Icc_subset_Ici_self
    exact ((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.mul
      (hcont_QL.norm.pow 2)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hm := integral_mono_ae hint_lhs hK_int.integral_prod_left
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hpt_le τ hτ)
  dsimp only [Function.uncurry] at hm
  rw [hswap] at hm
  have hinner_le : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫ τ, K2 τ u ∂μ1) ≤ 2 * C_adm ^ 2 * ‖L‖ ^ 2 * (Real.exp (-(r * u / 2)) * ‖f u‖ ^ 2) := by
    intro u hu
    have hset : Ioc 0 1 ∩ Ici u = Icc u 1 := by
      ext τ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hτ1⟩, huτ⟩ ↦ ⟨huτ, hτ1⟩,
        fun ⟨huτ, hτ1⟩ ↦ ⟨⟨lt_of_lt_of_le hu.1 huτ, hτ1⟩, huτ⟩⟩
    have h_eq : ∀ τ : ℝ, K2 τ u = (Ici u).indicator (fun τ ↦ K0 (τ, u)) τ := fun _ ↦ rfl
    simp_rw [h_eq]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, hset, MeasureTheory.integral_Icc_eq_integral_Ioc]
    dsimp only [K0]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hu.2]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun τ ↦ ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (τ - u)‖ ^ 2) u (a := 0) (b := 1 - u)
    rw [zero_add, sub_add_cancel] at hsh
    rw [← hsh, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]
    have hcongr : (∫ s in Ioc 0 (1 - u),
          ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ (s + u - u)‖ ^ 2) =
        ∫ s in Ioc 0 (1 - u), ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ s‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [add_sub_cancel_right]
    rw [hcongr]
    have hmono : (∫ s in Ioc 0 (1 - u), ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ s‖ ^ 2) ≤
        ∫ s in Ioc 0 1, ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ s‖ ^ 2 :=
      setIntegral_mono_set
        ((((Q.continuous_classicalOrbit _).norm.pow 2).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨hs.1, by linarith [hs.2, hu.1]⟩)
    have hadm_u : (∫ s in Ioc 0 1, ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ s‖ ^ 2) ≤
        C_adm ^ 2 * (‖L‖ ^ 2 * ‖f u‖ ^ 2) :=
      (hadm ⟨L (f u), hL_dom (f u)⟩).trans (mul_le_mul_of_nonneg_left
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (f u)) 2)
        (sq_nonneg C_adm))
    calc 2 * Real.exp (-(r * u / 2)) *
          ∫ s in Ioc 0 (1 - u), ‖Q.classicalOrbit ⟨L (f u), hL_dom (f u)⟩ s‖ ^ 2
        ≤ 2 * Real.exp (-(r * u / 2)) * (C_adm ^ 2 * (‖L‖ ^ 2 * ‖f u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hmono.trans hadm_u) (by positivity)
      _ = 2 * C_adm ^ 2 * ‖L‖ ^ 2 * (Real.exp (-(r * u / 2)) * ‖f u‖ ^ 2) := by ring
  have hint_exp_f : Integrable (fun u ↦ Real.exp (-(r * u / 2)) * ‖f u‖ ^ 2) μ1 := by
    refine (hf.integrableOn_norm_sq zero_le_one).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const 2).neg).aestronglyMeasurable).mul
        (hf.integrableOn_norm_sq zero_le_one).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-(r * u / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_pos hr_pos hu.1])
      nlinarith [sq_nonneg ‖f u‖]
  have hm2 := integral_mono_ae hK_int.integral_prod_right
    (hint_exp_f.const_mul (2 * C_adm ^ 2 * ‖L‖ ^ 2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hinner_le u hu)
  rw [integral_const_mul] at hm2
  exact hcs_lap.trans (hm.trans hm2)

end AdmissibleControllerOutput

end Papers.arxiv_2203_09871
