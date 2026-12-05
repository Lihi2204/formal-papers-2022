module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Actor-Critic Returns, Policy Gradient Theorem, and Joint Actor-Critic Gradients

This module formalizes the discounted-return recursion, policy-gradient theorem, advantage
unbiasedness, joint actor-critic gradient pairs, and critic squared-TD gradient from Section 8.1
and the A2C/HSA2C algorithms of Mohamad, Alamri, and Bouchachia
(`arXiv:2210.02882v1`, `DPSGD_main.tex`, lines 826–950) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.discountedReturn`, `Papers.arxiv_2210_02882.bootstrapReturn`,
  `Papers.arxiv_2210_02882.backwardReturnFold`: discounted return
  $R_t = \sum_{i=0}^\infty \gamma^i r_{t+i}$ and backward $k$-step TD return accumulator with
  Bellman unrolling, closed form, and terminal/infinite-horizon consistency.
- `Papers.arxiv_2210_02882.stateValue`, `Papers.arxiv_2210_02882.advantageFn`,
  `Papers.arxiv_2210_02882.policyMeasure`,
  `Papers.arxiv_2210_02882.gradient_stateValue_policyMeasure`,
  `Papers.arxiv_2210_02882.gradient_stateWeightedValue_policyMeasure`,
  `Papers.arxiv_2210_02882.gradient_stateValue_policyMeasure_count`,
  `Papers.arxiv_2210_02882.policyGrad_advantage_eq_q`: state value $V^\pi$, advantage $A^\pi$,
  score-function policy-gradient theorems, baseline invariance, and advantage unbiasedness.
- `Papers.arxiv_2210_02882.actorCriticGradPair`,
  `Papers.arxiv_2210_02882.actorCriticGradPair_fst_advantage_eq_gradient_stateValue`,
  `Papers.arxiv_2210_02882.actorCriticGradPair_snd_eq_gradient_stateValue`,
  `Papers.arxiv_2210_02882.actorCriticGradPair_snd_td_eq_neg_gradient_vApprox`,
  `Papers.arxiv_2210_02882.gradient_criticSqError`: joint actor-critic gradients and critic
  squared-TD gradient.

## Source correspondence

- `DPSGD_main.tex`, Section 8.1 (lines 839–864): `discountedReturn`, `stateValue`, `advantageFn`,
  `policyMeasure`, `gradient_log_polDensity_smul`, `integral_score_eq_zero`,
  `integral_score_count_eq_zero`, `gradient_stateValue_policyMeasure`,
  `gradient_stateValue_policyMeasure_eq_advantage`, `gradient_stateWeightedValue_policyMeasure`,
  `gradient_stateValue_policyMeasure_count`,
  `gradient_stateValue_policyMeasure_count_eq_advantage`, `policyGrad_sub_baseline_eq`,
  `policyGrad_advantage_eq_q`, `actorCriticGradPair`, `actorCriticGradPair_fst_sub_baseline`,
  `actorCriticGradPair_fst_advantage_eq_gradient_stateValue`,
  `actorCriticGradPair_snd_eq_gradient_stateValue`,
  `actorCriticGradPair_snd_td_eq_neg_gradient_vApprox`.
- `DPSGD_main.tex`, Section 8 A2C/HSA2C algorithms (lines 873–950, 984–1036):
  `bootstrapReturn`, `backwardReturnFold`, `backwardReturnFold_eq_sum_add`,
  `discountedReturn_eq_backwardReturnFold`, `gradient_criticSqError`.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology

/-! ### Discounted cumulative return and multi-step bootstrapped TD return -/

/-- Infinite-horizon discounted return $\sum_{i=0}^\infty \gamma^i r_{t+i}$ from step $t$. -/
noncomputable def discountedReturn (γ : ℝ) (r : ℕ → ℝ) (t : ℕ) : ℝ := ∑' i : ℕ, γ ^ i * r (t + i)

theorem discountedReturn_def (γ : ℝ) (r : ℕ → ℝ) :
    discountedReturn γ r = fun t ↦ ∑' i : ℕ, γ ^ i * r (t + i) := by rfl

@[simp] theorem discountedReturn_apply (γ : ℝ) (r : ℕ → ℝ) (t : ℕ) :
    discountedReturn γ r t = ∑' i : ℕ, γ ^ i * r (t + i) := by rfl

/-- Under $|\gamma| < 1$ and $|r_k| \le R_{\max}$, the discounted reward series is summable. -/
theorem summable_discountedReturn {γ Rmax : ℝ} {r : ℕ → ℝ}
    (hγ : |γ| < 1) (hr : ∀ k : ℕ, |r k| ≤ Rmax) (t : ℕ) :
    Summable (fun i : ℕ ↦ γ ^ i * r (t + i)) := by
  have hgeom : Summable (fun i : ℕ ↦ Rmax * |γ| ^ i) :=
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hγ)).mul_left Rmax
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hr (t + i)) (pow_nonneg (abs_nonneg γ) i)

/-- Under $|\gamma| < 1$ and $|r_k| \le R_{\max}$, $|R_t| \le R_{\max} / (1 - |\gamma|)$. -/
theorem abs_discountedReturn_le {γ Rmax : ℝ} {r : ℕ → ℝ}
    (hγ : |γ| < 1) (hr : ∀ k : ℕ, |r k| ≤ Rmax) (t : ℕ) :
    |discountedReturn γ r t| ≤ Rmax / (1 - |γ|) := by
  rw [discountedReturn_apply, ← Real.norm_eq_abs]
  have hgeom : Summable (fun i : ℕ ↦ Rmax * |γ| ^ i) :=
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hγ)).mul_left Rmax
  have hns := (summable_discountedReturn hγ hr t).norm
  have hterm : ∀ i : ℕ, ‖γ ^ i * r (t + i)‖ ≤ Rmax * |γ| ^ i := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr (t + i)) (pow_nonneg (abs_nonneg γ) i)
  calc ‖∑' i : ℕ, γ ^ i * r (t + i)‖ ≤ ∑' i : ℕ, ‖γ ^ i * r (t + i)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' i : ℕ, Rmax * |γ| ^ i := hns.tsum_le_tsum hterm hgeom
    _ = Rmax / (1 - |γ|) := by
          rw [tsum_mul_left, (hasSum_geometric_of_lt_one (abs_nonneg γ) hγ).tsum_eq]; ring

private lemma summable_discountedReturn_shift_one {γ : ℝ} {r : ℕ → ℝ} {t : ℕ}
    (hsum : Summable (fun i : ℕ ↦ γ ^ i * r (t + i))) :
    Summable (fun i : ℕ ↦ γ ^ i * r (t + 1 + i)) := by
  by_cases hγ : γ = 0
  · subst hγ; exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hi)]
  · refine (((summable_nat_add_iff 1).mpr hsum).mul_left γ⁻¹).congr fun i ↦ ?_
    have hidx : t + (i + 1) = t + 1 + i := by omega
    rw [hidx, pow_succ']; field_simp [hγ]

/-- One-step Bellman unrolling $R_t = r_t + \gamma R_{t+1}$ for summable discounted rewards. -/
theorem discountedReturn_eq_add_mul_succ {γ : ℝ} {r : ℕ → ℝ} {t : ℕ}
    (hsum : Summable (fun i : ℕ ↦ γ ^ i * r (t + i))) :
    discountedReturn γ r t = r t + γ * discountedReturn γ r (t + 1) := by
  rw [discountedReturn_apply, discountedReturn_apply, hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.add_zero, one_mul]
  have hrew : (fun i : ℕ ↦ γ ^ (i + 1) * r (t + (i + 1))) =
      fun i : ℕ ↦ γ * (γ ^ i * r (t + 1 + i)) := funext fun i ↦ by
    have hidx : t + (i + 1) = t + 1 + i := by omega
    rw [hidx, pow_succ', mul_assoc]
  rw [hrew, tsum_mul_left]

/-- Terminal-masked bootstrap equal to $0$ at terminal states and $v_{\mathrm{est}}$ otherwise. -/
def bootstrapReturn (isTerminal : Bool) (vEst : ℝ) : ℝ := if isTerminal then 0 else vEst

theorem bootstrapReturn_def :
    bootstrapReturn = fun isTerminal vEst ↦ if isTerminal then 0 else vEst := by rfl

@[simp] theorem bootstrapReturn_true (vEst : ℝ) : bootstrapReturn true vEst = 0 := by rfl
@[simp] theorem bootstrapReturn_false (vEst : ℝ) : bootstrapReturn false vEst = vEst := by rfl

/-- Backward $k$-step TD return accumulator executing $R \leftarrow r_i + \gamma R$ for
$i = t_{\mathrm{start}} + k - 1$ down to $t_{\mathrm{start}}$ from $R_{\mathrm{boot}}$. -/
def backwardReturnFold (γ : ℝ) (r : ℕ → ℝ) (tStart k : ℕ) (Rboot : ℝ) : ℝ :=
  (List.range k).foldr (fun j acc ↦ r (tStart + j) + γ * acc) Rboot

theorem backwardReturnFold_def (γ : ℝ) (r : ℕ → ℝ) (tStart k : ℕ) (Rboot : ℝ) :
    backwardReturnFold γ r tStart k Rboot =
      (List.range k).foldr (fun j acc ↦ r (tStart + j) + γ * acc) Rboot := by rfl

@[simp] theorem backwardReturnFold_zero (γ : ℝ) (r : ℕ → ℝ) (tStart : ℕ) (Rboot : ℝ) :
    backwardReturnFold γ r tStart 0 Rboot = Rboot := by rfl

/-- Peeling the initial backward step $i = t_{\mathrm{start}} + k$ updates $R_{\mathrm{boot}}$ to
$r_{t_{\mathrm{start}} + k} + \gamma R_{\mathrm{boot}}$. -/
theorem backwardReturnFold_succ_right (γ : ℝ) (r : ℕ → ℝ) (tStart k : ℕ) (Rboot : ℝ) :
    backwardReturnFold γ r tStart (k + 1) Rboot =
      backwardReturnFold γ r tStart k (r (tStart + k) + γ * Rboot) := by
  rw [backwardReturnFold_def, List.range_succ, List.foldr_append]; rfl

/-- Peeling the final backward step $i = t_{\mathrm{start}}$ yields the Bellman recursion. -/
theorem backwardReturnFold_succ_left (γ : ℝ) (r : ℕ → ℝ) (tStart k : ℕ) (Rboot : ℝ) :
    backwardReturnFold γ r tStart (k + 1) Rboot =
      r tStart + γ * backwardReturnFold γ r (tStart + 1) k Rboot := by
  have hfun : (fun j acc ↦ r (tStart + (j + 1)) + γ * acc) =
      fun j acc ↦ r (tStart + 1 + j) + γ * acc := funext fun j ↦ funext fun acc ↦ by
    have hidx : tStart + (j + 1) = tStart + 1 + j := by omega
    rw [hidx]
  rw [backwardReturnFold_def, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
    Nat.add_zero, backwardReturnFold_def]; simp_rw [Nat.succ_eq_add_one, hfun]

/-- Closed-form $k$-step TD target $\sum_{j=0}^{k-1} \gamma^j r_{t_{\mathrm{start}} + j} +
\gamma^k R_{\mathrm{boot}}$. -/
theorem backwardReturnFold_eq_sum_add (γ : ℝ) (r : ℕ → ℝ) (tStart k : ℕ) (Rboot : ℝ) :
    backwardReturnFold γ r tStart k Rboot =
      (∑ j ∈ Finset.range k, γ ^ j * r (tStart + j)) + γ ^ k * Rboot := by
  induction k generalizing Rboot with
  | zero => simp
  | succ k ih => rw [backwardReturnFold_succ_right, ih, Finset.sum_range_succ]; ring

/-- Consistency of `backwardReturnFold` with `discountedReturn` when bootstrapped with
$R_{t_{\mathrm{start}} + k}$. -/
theorem discountedReturn_eq_backwardReturnFold {γ : ℝ} {r : ℕ → ℝ} {tStart : ℕ} (k : ℕ)
    (hsum : Summable (fun i : ℕ ↦ γ ^ i * r (tStart + i))) :
    discountedReturn γ r tStart =
      backwardReturnFold γ r tStart k (discountedReturn γ r (tStart + k)) := by
  induction k generalizing tStart with
  | zero => simp
  | succ k ih =>
    have hidx : tStart + (k + 1) = tStart + 1 + k := by omega
    rw [discountedReturn_eq_add_mul_succ hsum, backwardReturnFold_succ_left, hidx,
      ih (summable_discountedReturn_shift_one hsum)]

/-- When rewards vanish from terminal step $t_{\mathrm{start}} + k$ onward, folding from
`bootstrapReturn true vEst` equals the exact infinite-horizon `discountedReturn`. -/
theorem discountedReturn_eq_backwardReturnFold_terminal {γ : ℝ} {r : ℕ → ℝ} {tStart k : ℕ}
    (hterm : ∀ i ≥ tStart + k, r i = 0) (vEst : ℝ) :
    discountedReturn γ r tStart =
      backwardReturnFold γ r tStart k (bootstrapReturn true vEst) := by
  have hsum : Summable (fun i : ℕ ↦ γ ^ i * r (tStart + i)) :=
    summable_of_ne_finset_zero (s := Finset.range k) fun i hi ↦ by
      have hik : k ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      rw [hterm (tStart + i) (by omega), mul_zero]
  have htail : discountedReturn γ r (tStart + k) = 0 := by
    rw [discountedReturn_apply]; simp [fun i : ℕ ↦ hterm (tStart + k + i) (by omega)]
  rw [discountedReturn_eq_backwardReturnFold k hsum, htail, bootstrapReturn_true]

/-! ### Value functions, advantage baseline invariance, and policy gradient unbiasedness -/

/-- Score log-derivative identity $\pi_\theta(a \mid s)\nabla_\theta \log \pi_\theta(a \mid s) =
\nabla_\theta \pi_\theta(a \mid s)$ for positive differentiable policy densities. -/
theorem gradient_log_polDensity_smul {d : ℕ} {S A : Type*}
    {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {s : S} {a : A} (hpos : 0 < polDensity θ s a)
    (hdiff : DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ) :
    polDensity θ s a • gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ =
      gradient (fun θ' ↦ polDensity θ' s a) θ := by
  have hlog : HasFDerivAt (fun θ' ↦ Real.log (polDensity θ' s a))
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((polDensity θ s a)⁻¹ • gradient (fun θ' ↦ polDensity θ' s a) θ)) θ := by
    rw [map_smul]; exact hdiff.hasGradientAt.hasFDerivAt.log hpos.ne'
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hlog).gradient, smul_smul, mul_inv_cancel₀ hpos.ne',
    one_smul]

section ValueAndPolicyMeasure

variable {S A : Type*} [MeasurableSpace A]

/-- State-value function $V^\pi(s) = \int_A Q(s, a)\,d\pi_s(a)$. -/
noncomputable def stateValue (π : S → Measure A) (qVal : S → A → ℝ) (s : S) : ℝ :=
  ∫ a, qVal s a ∂(π s)

theorem stateValue_def (π : S → Measure A) (qVal : S → A → ℝ) :
    stateValue π qVal = fun s ↦ ∫ a, qVal s a ∂(π s) := by rfl

@[simp] theorem stateValue_apply (π : S → Measure A) (qVal : S → A → ℝ) (s : S) :
    stateValue π qVal s = ∫ a, qVal s a ∂(π s) := by rfl

/-- Advantage function $A^\pi(s, a) = Q(s, a) - V^\pi(s)$ relative to policy $\pi$. -/
noncomputable def advantageFn (π : S → Measure A) (qVal : S → A → ℝ) (s : S) (a : A) : ℝ :=
  qVal s a - stateValue π qVal s

theorem advantageFn_def (π : S → Measure A) (qVal : S → A → ℝ) :
    advantageFn π qVal = fun s a ↦ qVal s a - stateValue π qVal s := by rfl

@[simp] theorem advantageFn_apply (π : S → Measure A) (qVal : S → A → ℝ) (s : S) (a : A) :
    advantageFn π qVal s a = qVal s a - stateValue π qVal s := by rfl

/-- Expected advantage vanishes under any probability policy $\pi(s)$ when $Q(s, \cdot)$ is
integrable: $\int_A A^\pi(s, a)\,d\pi_s(a) = 0$. -/
theorem integral_advantageFn_eq_zero (π : S → Measure A) (qVal : S → A → ℝ) (s : S)
    [IsProbabilityMeasure (π s)] (hq : Integrable (qVal s) (π s)) :
    ∫ a, advantageFn π qVal s a ∂(π s) = 0 := by
  simp_rw [advantageFn_apply]
  rw [integral_sub hq (integrable_const _), integral_const]; simp [stateValue_apply]

/-- Stochastic policy measure $d\pi_{\theta,s}(a) = \pi_\theta(a \mid s)\,d\nu_A(a)$. -/
noncomputable def policyMeasure {d : ℕ} (νA : Measure A)
    (polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) : Measure A :=
  νA.withDensity (fun a ↦ ENNReal.ofReal (polDensity θ s a))

theorem policyMeasure_def {d : ℕ} (νA : Measure A)
    (polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ) :
    policyMeasure νA polDensity =
      fun θ s ↦ νA.withDensity (fun a ↦ ENNReal.ofReal (polDensity θ s a)) := by rfl

@[simp] theorem policyMeasure_apply {d : ℕ} (νA : Measure A)
    (polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    policyMeasure νA polDensity θ s =
      νA.withDensity (fun a ↦ ENNReal.ofReal (polDensity θ s a)) := by rfl

/-- A nonnegative integrable policy density normalizing to $1$ induces a probability measure. -/
theorem isProbabilityMeasure_policyMeasure {d : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ} {θ : EuclideanSpace ℝ (Fin d)} {s : S}
    (hnonneg : 0 ≤ᵐ[νA] polDensity θ s) (hint : Integrable (polDensity θ s) νA)
    (hnorm : ∫ a, polDensity θ s a ∂νA = 1) :
    IsProbabilityMeasure (policyMeasure νA polDensity θ s) :=
  ⟨by rw [policyMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hnorm, ENNReal.ofReal_one]⟩

/-- State value under `policyMeasure` equals the density-weighted integral over $\nu_A$. -/
theorem stateValue_policyMeasure {d : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ} {θ : EuclideanSpace ℝ (Fin d)} {s : S}
    (hmeas : AEMeasurable (polDensity θ s) νA) (hnonneg : 0 ≤ᵐ[νA] polDensity θ s)
    (qVal : S → A → ℝ) :
    stateValue (policyMeasure νA polDensity θ) qVal s =
      ∫ a, polDensity θ s a * qVal s a ∂νA := by
  rw [stateValue_apply, policyMeasure_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnonneg] with a ha; rw [ENNReal.toReal_ofReal ha, smul_eq_mul]

end ValueAndPolicyMeasure

section DominatedPolicyGrad

variable {S A : Type*} [MeasurableSpace A] {d : ℕ} {νA : Measure A}
  {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ}
  {θ : EuclideanSpace ℝ (Fin d)} {s : S} {ε : ℝ} {bound : A → ℝ} (hε : 0 < ε)
  (hmeas : ∀ θ' ∈ Metric.ball θ ε, AEStronglyMeasurable (polDensity θ' s) νA)
  (hint : Integrable (polDensity θ s) νA)
  (hgrad_meas : AEStronglyMeasurable (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) θ) νA)
  (hlip : ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball θ ε,
    |polDensity θ' s a - polDensity θ s a| ≤ bound a * ‖θ' - θ‖)
  (hbound : Integrable bound νA) (hpos : ∀ᵐ a ∂νA, 0 < polDensity θ s a)
  (hdiff : ∀ᵐ a ∂νA, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ)
  (hnorm : ∀ θ' ∈ Metric.ball θ ε, ∫ a, polDensity θ' s a ∂νA = 1)

include hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm

private lemma integrable_and_integral_score_eq_zero :
    Integrable (fun a ↦ polDensity θ s a •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) νA ∧
      ∫ a, polDensity θ s a •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA = 0 := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin d))
  let F' : A → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun a ↦ L (gradient (fun θ' ↦ polDensity θ' s a) θ)
  have hball : Metric.ball θ ε ∈ 𝓝 θ := Metric.ball_mem_nhds θ hε
  have h_lip : ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball θ ε,
      ‖polDensity θ' s a - polDensity θ s a‖ ≤ bound a * ‖θ' - θ‖ := by
    filter_upwards [hlip] with a ha θ' hθ'; simpa [Real.norm_eq_abs] using ha θ' hθ'
  have h_fd : ∀ᵐ a ∂νA, HasFDerivAt (fun θ' ↦ polDensity θ' s a) (F' a) θ := by
    filter_upwards [hdiff] with a ha; exact ha.hasGradientAt.hasFDerivAt
  obtain ⟨hF'_int, hIntDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hball hmeas hint
    (L.continuous.comp_aestronglyMeasurable hgrad_meas) h_lip hbound h_fd
  have hConst : HasFDerivAt (fun θ' ↦ ∫ a, polDensity θ' s a ∂νA) 0 θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq
      (Filter.eventually_of_mem hball hnorm)
  have hgrad_int : Integrable (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) θ) νA :=
    (L.symm.toContinuousLinearMap.integrable_comp hF'_int).congr
      (Filter.Eventually.of_forall fun _ ↦ L.symm_apply_apply _)
  have hgrad_zero : ∫ a, gradient (fun θ' ↦ polDensity θ' s a) θ ∂νA = 0 := by
    have hcomm := (L.symm.toLinearIsometry.integral_comp_comm (μ := νA) F').symm
    have hp : (fun a ↦ L.symm.toLinearIsometry (F' a)) =
        fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) θ := funext fun _ ↦ L.symm_apply_apply _
    rw [← hp, ← hcomm, hIntDeriv.unique hConst, map_zero]
  have hae : (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) θ) =ᵐ[νA]
      fun a ↦ polDensity θ s a • gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ := by
    filter_upwards [hpos, hdiff] with a hp hd; exact (gradient_log_polDensity_smul hp hd).symm
  exact ⟨hgrad_int.congr hae, (integral_congr_ae hae.symm).trans hgrad_zero⟩

/-- Expected policy score vanishes under local Lipschitz domination and normalization
$\int_A \pi_{\theta'}(a \mid s)\,d\nu_A(a) = 1$ on a ball around $\theta$. -/
theorem integral_score_eq_zero :
    ∫ a, polDensity θ s a • gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA = 0 :=
  (integrable_and_integral_score_eq_zero hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm).2

/-- Control-variate baseline invariance: subtracting any state-only baseline $b(s)$ from $Q(s, a)$
leaves the expected score-weighted policy gradient unchanged. -/
theorem policyGrad_sub_baseline_eq {qVal : S → A → ℝ} (b : S → ℝ)
    (hq_int : Integrable (fun a ↦ (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) νA) :
    ∫ a, (polDensity θ s a * (qVal s a - b s)) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA =
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA := by
  obtain ⟨hscore_int, hscore_zero⟩ :=
    integrable_and_integral_score_eq_zero hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm
  have hsplit : (fun a ↦ (polDensity θ s a * (qVal s a - b s)) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) =
      fun a ↦ (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ -
        b s • (polDensity θ s a • gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) := by
    funext a; rw [mul_sub, sub_smul, mul_comm (polDensity θ s a) (b s), mul_smul (b s)]
  have hb_int : Integrable (fun a ↦ b s • (polDensity θ s a •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ)) νA := hscore_int.smul (b s)
  rw [hsplit, integral_sub hq_int hb_int, integral_smul, hscore_zero, smul_zero, sub_zero]

/-- Unbiasedness of the A2C advantage policy gradient: replacing $Q(s, a)$ by the advantage
$A^{\pi_\theta}(s, a) = Q(s, a) - V^{\pi_\theta}(s)$ preserves the exact policy gradient. -/
theorem policyGrad_advantage_eq_q {qVal : S → A → ℝ}
    (hq_int : Integrable (fun a ↦ (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) νA) :
    ∫ a, (polDensity θ s a * advantageFn (policyMeasure νA polDensity θ) qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA =
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA :=
  policyGrad_sub_baseline_eq hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm
    (stateValue (policyMeasure νA polDensity θ) qVal) hq_int

omit hint hbound hnorm in
private lemma hasFDerivAt_stateValue_policyMeasure {qVal : S → A → ℝ}
    (hnonneg : ∀ θ' ∈ Metric.ball θ ε, 0 ≤ᵐ[νA] polDensity θ' s)
    (hq_meas : AEStronglyMeasurable (qVal s) νA)
    (hq_int : Integrable (fun a ↦ polDensity θ s a * qVal s a) νA)
    (hq_bound : Integrable (fun a ↦ bound a * |qVal s a|) νA) :
    Integrable (fun a ↦ (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) νA ∧
      HasFDerivAt (fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s)
        (toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∫ a, (polDensity θ s a * qVal s a) •
            gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA)) θ := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin d))
  let F' : A → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun a ↦ L (qVal s a • gradient (fun θ' ↦ polDensity θ' s a) θ)
  have hball : Metric.ball θ ε ∈ 𝓝 θ := Metric.ball_mem_nhds θ hε
  have hF_meas : ∀ θ' ∈ Metric.ball θ ε,
      AEStronglyMeasurable (fun a ↦ polDensity θ' s a * qVal s a) νA :=
    fun θ' hθ' ↦ (hmeas θ' hθ').mul hq_meas
  have hF'_meas : AEStronglyMeasurable F' νA :=
    L.continuous.comp_aestronglyMeasurable (hq_meas.smul hgrad_meas)
  have h_lip : ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball θ ε,
      ‖polDensity θ' s a * qVal s a - polDensity θ s a * qVal s a‖ ≤
        (bound a * |qVal s a|) * ‖θ' - θ‖ := by
    filter_upwards [hlip] with a ha θ' hθ'
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_assoc, mul_comm |qVal s a| ‖θ' - θ‖,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha θ' hθ') (abs_nonneg _)
  have h_fd : ∀ᵐ a ∂νA, HasFDerivAt (fun θ' ↦ polDensity θ' s a * qVal s a) (F' a) θ := by
    filter_upwards [hdiff] with a ha
    have h1 := ha.hasGradientAt.hasFDerivAt.const_mul (qVal s a)
    have hfn : (fun θ' ↦ qVal s a * polDensity θ' s a) =
        fun θ' ↦ polDensity θ' s a * qVal s a := funext fun θ' ↦ mul_comm _ _
    rw [hfn, ← map_smul] at h1; exact h1
  obtain ⟨hF'_int, hIntDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hball hF_meas hq_int
    hF'_meas h_lip hq_bound h_fd
  have hae : (fun a ↦ qVal s a • gradient (fun θ' ↦ polDensity θ' s a) θ) =ᵐ[νA]
      fun a ↦ (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ := by
    filter_upwards [hpos, hdiff] with a hp hd
    rw [← gradient_log_polDensity_smul hp hd, smul_smul, mul_comm (qVal s a)]
  have hscore_int : Integrable (fun a ↦ (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) νA :=
    ((L.symm.toContinuousLinearMap.integrable_comp hF'_int).congr
      (Filter.Eventually.of_forall fun _ ↦ L.symm_apply_apply _)).congr hae
  have hcomm : ∫ a, F' a ∂νA = L (∫ a, (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA) := by
    have h1 := L.toLinearIsometry.integral_comp_comm (μ := νA)
      (fun a ↦ qVal s a • gradient (fun θ' ↦ polDensity θ' s a) θ)
    rw [integral_congr_ae hae] at h1; exact h1
  have hev : (fun θ' ↦ ∫ a, polDensity θ' s a * qVal s a ∂νA) =ᶠ[𝓝 θ]
      fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s :=
    Filter.eventually_of_mem hball fun θ' hθ' ↦
      (stateValue_policyMeasure (hmeas θ' hθ').aemeasurable (hnonneg θ' hθ') qVal).symm
  rw [hcomm] at hIntDeriv
  exact ⟨hscore_int, hIntDeriv.congr_of_eventuallyEq hev.symm⟩

omit hint hbound hnorm in
/-- **Policy gradient theorem** (`DPSGD_main.tex`, Section 8.1, Eq. `\label{Equ3}`):
$\nabla_\theta V^{\pi_\theta}(s) = \int_A \pi_\theta(a \mid s) Q(s, a)
\nabla_\theta \log \pi_\theta(a \mid s)\,d\nu_A(a)$. -/
theorem gradient_stateValue_policyMeasure {qVal : S → A → ℝ}
    (hnonneg : ∀ θ' ∈ Metric.ball θ ε, 0 ≤ᵐ[νA] polDensity θ' s)
    (hq_meas : AEStronglyMeasurable (qVal s) νA)
    (hq_int : Integrable (fun a ↦ polDensity θ s a * qVal s a) νA)
    (hq_bound : Integrable (fun a ↦ bound a * |qVal s a|) νA) :
    gradient (fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s) θ =
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_stateValue_policyMeasure hε hmeas hgrad_meas hlip hpos hdiff
      hnonneg hq_meas hq_int hq_bound).2).gradient

/-- Advantage form of the policy gradient theorem (`DPSGD_main.tex`, Section 8.1,
Eq. `\label{Equ3}`): $\nabla_\theta V^{\pi_\theta}(s) =
\int_A \pi_\theta(a \mid s) A^{\pi_\theta}(s, a)\nabla_\theta \log \pi_\theta(a \mid s)\,d\nu_A$. -/
theorem gradient_stateValue_policyMeasure_eq_advantage {qVal : S → A → ℝ}
    (hnonneg : ∀ θ' ∈ Metric.ball θ ε, 0 ≤ᵐ[νA] polDensity θ' s)
    (hq_meas : AEStronglyMeasurable (qVal s) νA)
    (hq_int : Integrable (fun a ↦ polDensity θ s a * qVal s a) νA)
    (hq_bound : Integrable (fun a ↦ bound a * |qVal s a|) νA) :
    gradient (fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s) θ =
      ∫ a, (polDensity θ s a * advantageFn (policyMeasure νA polDensity θ) qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA := by
  have hf := hasFDerivAt_stateValue_policyMeasure hε hmeas hgrad_meas hlip hpos hdiff
    hnonneg hq_meas hq_int hq_bound
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hf.2).gradient]
  exact (policyGrad_advantage_eq_q hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm hf.1).symm

end DominatedPolicyGrad

/-- Policy gradient theorem over a state distribution $\mu_S$ (`DPSGD_main.tex`, Section 8.1,
Eq. `\label{Equ3}`): differentiating $L(\theta) = \int_S V^{\pi_\theta}(s)\,d\mu_S(s)$ yields
$\nabla_\theta L(\theta) = \int_S \int_A \pi_\theta(a \mid s) Q(s, a)
\nabla_\theta \log \pi_\theta(a \mid s)\,d\nu_A(a)\,d\mu_S(s)$. -/
theorem gradient_stateWeightedValue_policyMeasure {S A : Type*} [MeasurableSpace A]
    [MeasurableSpace S] {d : ℕ} {μS : Measure S} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ}
    {qVal : S → A → ℝ} {θ : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {boundA : S → A → ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ θ' ∈ Metric.ball θ ε, ∀ s, AEStronglyMeasurable (polDensity θ' s) νA)
    (hnonneg : ∀ θ' ∈ Metric.ball θ ε, ∀ s, 0 ≤ᵐ[νA] polDensity θ' s)
    (hgrad_meas : ∀ s, AEStronglyMeasurable (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) θ) νA)
    (hlip : ∀ s, ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball θ ε,
      |polDensity θ' s a - polDensity θ s a| ≤ boundA s a * ‖θ' - θ‖)
    (hpos : ∀ s, ∀ᵐ a ∂νA, 0 < polDensity θ s a)
    (hdiff : ∀ s, ∀ᵐ a ∂νA, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ)
    (hq_meas : ∀ s, AEStronglyMeasurable (qVal s) νA)
    (hq_int : ∀ s, Integrable (fun a ↦ polDensity θ s a * qVal s a) νA)
    (hq_boundA : ∀ s, Integrable (fun a ↦ boundA s a * |qVal s a|) νA)
    (hV_meas : ∀ θ' ∈ Metric.ball θ ε,
      AEStronglyMeasurable (fun s ↦ stateValue (policyMeasure νA polDensity θ') qVal s) μS)
    (hV_int : Integrable (fun s ↦ stateValue (policyMeasure νA polDensity θ) qVal s) μS)
    (hG_meas : AEStronglyMeasurable (fun s ↦
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA) μS)
    (hboundS : Integrable (fun s ↦ ∫ a, boundA s a * |qVal s a| ∂νA) μS) :
    gradient (fun θ' ↦ ∫ s, stateValue (policyMeasure νA polDensity θ') qVal s ∂μS) θ =
      ∫ s, ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA ∂μS := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin d))
  let F' : S → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun s ↦
    L (∫ a, (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA)
  have hball : Metric.ball θ ε ∈ 𝓝 θ := Metric.ball_mem_nhds θ hε
  have hθ : θ ∈ Metric.ball θ ε := Metric.mem_ball_self hε
  have hF'_meas : AEStronglyMeasurable F' μS := L.continuous.comp_aestronglyMeasurable hG_meas
  have h_lip : ∀ᵐ s ∂μS, ∀ θ' ∈ Metric.ball θ ε,
      ‖stateValue (policyMeasure νA polDensity θ') qVal s -
          stateValue (policyMeasure νA polDensity θ) qVal s‖ ≤
        (∫ a, boundA s a * |qVal s a| ∂νA) * ‖θ' - θ‖ := by
    refine Filter.Eventually.of_forall fun s θ' hθ' ↦ ?_
    have hint_θ' : Integrable (fun a ↦ polDensity θ' s a * qVal s a) νA := by
      refine Integrable.mono' (((hq_boundA s).mul_const ‖θ' - θ‖).add (hq_int s).norm)
        ((hmeas θ' hθ' s).mul (hq_meas s)) ?_
      filter_upwards [hlip s] with a ha
      have hsub : |polDensity θ' s a * qVal s a - polDensity θ s a * qVal s a| ≤
          boundA s a * |qVal s a| * ‖θ' - θ‖ := by
        rw [← sub_mul, abs_mul, mul_assoc, mul_comm |qVal s a| ‖θ' - θ‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha θ' hθ') (abs_nonneg _)
      have htri : |polDensity θ' s a * qVal s a| ≤
          |polDensity θ' s a * qVal s a - polDensity θ s a * qVal s a| +
            |polDensity θ s a * qVal s a| := by
        simpa [sub_add_cancel] using abs_add_le
          (polDensity θ' s a * qVal s a - polDensity θ s a * qVal s a)
          (polDensity θ s a * qVal s a)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact htri.trans (add_le_add hsub le_rfl)
    rw [stateValue_policyMeasure (hmeas θ' hθ' s).aemeasurable (hnonneg θ' hθ' s),
      stateValue_policyMeasure (hmeas θ hθ s).aemeasurable (hnonneg θ hθ s),
      ← integral_sub hint_θ' (hq_int s)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hint_θ'.sub (hq_int s)).norm
      ((hq_boundA s).mul_const ‖θ' - θ‖) ?_).trans_eq (integral_mul_const _ _)
    filter_upwards [hlip s] with a ha
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_assoc, mul_comm |qVal s a| ‖θ' - θ‖,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha θ' hθ') (abs_nonneg _)
  have h_fd : ∀ᵐ s ∂μS,
      HasFDerivAt (fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s) (F' s) θ :=
    Filter.Eventually.of_forall fun s ↦
      (hasFDerivAt_stateValue_policyMeasure hε (fun θ' hθ' ↦ hmeas θ' hθ' s) (hgrad_meas s)
        (hlip s) (hpos s) (hdiff s) (fun θ' hθ' ↦ hnonneg θ' hθ' s)
        (hq_meas s) (hq_int s) (hq_boundA s)).2
  obtain ⟨_, hIntDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hball hV_meas hV_int
    hF'_meas h_lip hboundS h_fd
  have hcomm : ∫ s, F' s ∂μS = L (∫ s, ∫ a, (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA ∂μS) :=
    L.toLinearIsometry.integral_comp_comm (μ := μS) fun s ↦ ∫ a, (polDensity θ s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂νA
  rw [hcomm] at hIntDeriv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hIntDeriv).gradient

private lemma hasFDerivAt_finset_sum_euclid {d : ℕ} {ι : Type*} (u : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i ∈ u, DifferentiableAt ℝ (g i) θ) :
    HasFDerivAt (fun θ' ↦ ∑ i ∈ u, g i θ')
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (∑ i ∈ u, gradient (g i) θ)) θ := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) θ
  | @insert a u hau ih =>
    have ha := (hdiff a (Finset.mem_insert_self a u)).hasGradientAt.hasFDerivAt
    have hadd := ha.fun_add (ih fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hau]; rw [map_add]; exact hadd

/-- Finite action-space specialization with counting measure: expected score vanishes without any
auxiliary domination bound when $\sum_a \pi_{\theta'}(a \mid s) = 1$ near $\theta$. -/
theorem integral_score_count_eq_zero {S A : Type*} [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] {d : ℕ} {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {s : S} (hpos : ∀ a : A, 0 < polDensity θ s a)
    (hdiff : ∀ a : A, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ)
    (hnorm : ∀ᶠ θ' in 𝓝 θ, ∑ a : A, polDensity θ' s a = 1) :
    ∫ a, polDensity θ s a •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂Measure.count = 0 := by
  rw [MeasureTheory.integral_count,
    Finset.sum_congr rfl fun a _ ↦ gradient_log_polDensity_smul (hpos a) (hdiff a)]
  have hfderiv := hasFDerivAt_finset_sum_euclid Finset.univ fun a _ ↦ hdiff a
  have hconst : HasFDerivAt (fun θ' ↦ ∑ a : A, polDensity θ' s a) 0 θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq hnorm
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    ((hfderiv.unique hconst).trans (map_zero _).symm)

/-- Finite action-space policy gradient theorem (Eq. `\label{Equ3}`) with counting measure:
differentiating $V^{\pi_\theta}(s)$ yields
$\sum_a \pi_\theta(a \mid s) Q(s, a) \nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem gradient_stateValue_policyMeasure_count {S A : Type*} [MeasurableSpace A] [Finite A]
    [MeasurableSingletonClass A] {d : ℕ} {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ}
    (qVal : S → A → ℝ) {θ : EuclideanSpace ℝ (Fin d)} {s : S}
    (hpos : ∀ a : A, 0 < polDensity θ s a)
    (hdiff : ∀ a : A, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ) :
    gradient (fun θ' ↦ stateValue (policyMeasure Measure.count polDensity θ') qVal s) θ =
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂Measure.count := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hev_pos : ∀ᶠ θ' in 𝓝 θ, ∀ a : A, 0 < polDensity θ' s a :=
    Filter.eventually_all.mpr fun a ↦
      (hdiff a).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hpos a))
  have hev_eq : (fun θ' ↦ stateValue (policyMeasure Measure.count polDensity θ') qVal s) =ᶠ[𝓝 θ]
      fun θ' ↦ ∑ a : A, polDensity θ' s a * qVal s a := by
    filter_upwards [hev_pos] with θ' hθ'
    rw [stateValue_policyMeasure Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun a ↦ (hθ' a).le), MeasureTheory.integral_count]
  have hfderiv := hasFDerivAt_finset_sum_euclid Finset.univ
    fun a _ ↦ (hdiff a).mul_const (qVal s a)
  have hgrad_sum : ∑ a : A, gradient (fun θ' ↦ polDensity θ' s a * qVal s a) θ =
      ∫ a, (polDensity θ s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂Measure.count := by
    rw [MeasureTheory.integral_count]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := (hdiff a).hasGradientAt.hasFDerivAt.const_mul (qVal s a)
    have hfn : (fun θ' ↦ qVal s a * polDensity θ' s a) =
        fun θ' ↦ polDensity θ' s a * qVal s a := funext fun θ' ↦ mul_comm _ _
    rw [hfn, ← map_smul] at h1
    rw [(hasGradientAt_iff_hasFDerivAt.mpr h1).gradient, ← gradient_log_polDensity_smul
      (hpos a) (hdiff a), smul_smul, mul_comm (qVal s a)]
  rw [(hasGradientAt_iff_hasFDerivAt.mpr (hfderiv.congr_of_eventuallyEq hev_eq)).gradient,
    hgrad_sum]

/-- Finite action-space advantage policy gradient theorem (Eq. `\label{Equ3}`):
$\nabla_\theta V^{\pi_\theta}(s) =
\sum_a \pi_\theta(a \mid s) A^{\pi_\theta}(s, a) \nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem gradient_stateValue_policyMeasure_count_eq_advantage {S A : Type*} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] {d : ℕ}
    {polDensity : EuclideanSpace ℝ (Fin d) → S → A → ℝ} (qVal : S → A → ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} {s : S} (hpos : ∀ a : A, 0 < polDensity θ s a)
    (hdiff : ∀ a : A, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) θ)
    (hnorm : ∀ᶠ θ' in 𝓝 θ, ∑ a : A, polDensity θ' s a = 1) :
    gradient (fun θ' ↦ stateValue (policyMeasure Measure.count polDensity θ') qVal s) θ =
      ∫ a, (polDensity θ s a *
          advantageFn (policyMeasure Measure.count polDensity θ) qVal s a) •
          gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ ∂Measure.count := by
  rw [gradient_stateValue_policyMeasure_count qVal hpos hdiff]
  have hzero := integral_score_count_eq_zero hpos hdiff hnorm
  rw [MeasureTheory.integral_count] at hzero
  rw [MeasureTheory.integral_count, MeasureTheory.integral_count]
  simp_rw [advantageFn_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]
  have hconst : ∑ a : A, (polDensity θ s a *
        stateValue (policyMeasure Measure.count polDensity θ) qVal s) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ = 0 := by
    have hrew : (fun a : A ↦ (polDensity θ s a *
          stateValue (policyMeasure Measure.count polDensity θ) qVal s) •
          gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) =
        fun a : A ↦ stateValue (policyMeasure Measure.count polDensity θ) qVal s •
          (polDensity θ s a • gradient (fun θ' ↦ Real.log (polDensity θ' s a)) θ) :=
      funext fun a ↦ by rw [mul_comm (polDensity θ s a), mul_smul]
    simp_rw [hrew, ← Finset.smul_sum, hzero, smul_zero]
  rw [hconst, sub_zero]

/-! ### Joint actor-critic gradients, critic squared-TD loss, and HSA2C update-vector coupling -/

/-- Joint actor-critic expected gradient pair on
$\mathbb{R}^{d_{\mathrm{actor}}} \times \mathbb{R}^{d_{\mathrm{critic}}}$. -/
noncomputable def actorCriticGradPair {S A : Type*} [MeasurableSpace A] {dActor dCritic : ℕ}
    (νA : Measure A) (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ) (s : S)
    (p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)) :
    EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic) :=
  (∫ a, (polDensity p.1 s a * advApprox p.2 s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) p.1 ∂νA,
    ∫ a, polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2 ∂νA)

theorem actorCriticGradPair_def {S A : Type*} [MeasurableSpace A] {dActor dCritic : ℕ}
    (νA : Measure A) (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ) (s : S) :
    actorCriticGradPair νA polDensity advApprox s = fun p ↦
      (∫ a, (polDensity p.1 s a * advApprox p.2 s a) •
          gradient (fun θ' ↦ Real.log (polDensity θ' s a)) p.1 ∂νA,
        ∫ a, polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2 ∂νA) := by rfl

@[simp] theorem actorCriticGradPair_apply {S A : Type*} [MeasurableSpace A] {dActor dCritic : ℕ}
    (νA : Measure A) (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ) (s : S)
    (p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)) :
    actorCriticGradPair νA polDensity advApprox s p =
      (∫ a, (polDensity p.1 s a * advApprox p.2 s a) •
          gradient (fun θ' ↦ Real.log (polDensity θ' s a)) p.1 ∂νA,
        ∫ a, polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2 ∂νA) := by rfl

/-- When the critic equals $Q(s, a) - b(s)$, the actor coordinate of `actorCriticGradPair` equals
the expected score-weighted Q policy gradient (`DPSGD_main.tex`, Eq. `\label{Equ333}`). -/
theorem actorCriticGradPair_fst_sub_baseline {S A : Type*} [MeasurableSpace A]
    {dActor dCritic : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ}
    {advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ}
    {qVal : S → A → ℝ} (b : S → ℝ) {s : S}
    {p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)}
    {ε : ℝ} {bound : A → ℝ} (hε : 0 < ε)
    (hmeas : ∀ θ' ∈ Metric.ball p.1 ε, AEStronglyMeasurable (polDensity θ' s) νA)
    (hint : Integrable (polDensity p.1 s) νA)
    (hgrad_meas : AEStronglyMeasurable (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) p.1) νA)
    (hlip : ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball p.1 ε,
      |polDensity θ' s a - polDensity p.1 s a| ≤ bound a * ‖θ' - p.1‖)
    (hbound : Integrable bound νA) (hpos : ∀ᵐ a ∂νA, 0 < polDensity p.1 s a)
    (hdiff : ∀ᵐ a ∂νA, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) p.1)
    (hnorm : ∀ θ' ∈ Metric.ball p.1 ε, ∫ a, polDensity θ' s a ∂νA = 1)
    (hadv : ∀ a : A, advApprox p.2 s a = qVal s a - b s)
    (hq_int : Integrable (fun a ↦ (polDensity p.1 s a * qVal s a) •
      gradient (fun θ' ↦ Real.log (polDensity θ' s a)) p.1) νA) :
    (actorCriticGradPair νA polDensity advApprox s p).1 =
      ∫ a, (polDensity p.1 s a * qVal s a) •
        gradient (fun θ' ↦ Real.log (polDensity θ' s a)) p.1 ∂νA := by
  simp_rw [actorCriticGradPair_apply, hadv]
  exact policyGrad_sub_baseline_eq hε hmeas hint hgrad_meas hlip hbound hpos hdiff hnorm b hq_int

/-- When `advApprox p.2` matches the advantage $A^{\pi_{p.1}}$, the actor coordinate of
`actorCriticGradPair` equals $\nabla_{\theta} V^{\pi_\theta}(s)$
(`DPSGD_main.tex`, Eqs. `\label{Equ3}` and `\label{Equ333}`). -/
theorem actorCriticGradPair_fst_advantage_eq_gradient_stateValue {S A : Type*} [MeasurableSpace A]
    {dActor dCritic : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ}
    {advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ}
    {qVal : S → A → ℝ} {s : S}
    {p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)}
    {ε : ℝ} {bound : A → ℝ} (hε : 0 < ε)
    (hmeas : ∀ θ' ∈ Metric.ball p.1 ε, AEStronglyMeasurable (polDensity θ' s) νA)
    (hint : Integrable (polDensity p.1 s) νA)
    (hgrad_meas : AEStronglyMeasurable (fun a ↦ gradient (fun θ' ↦ polDensity θ' s a) p.1) νA)
    (hlip : ∀ᵐ a ∂νA, ∀ θ' ∈ Metric.ball p.1 ε,
      |polDensity θ' s a - polDensity p.1 s a| ≤ bound a * ‖θ' - p.1‖)
    (hbound : Integrable bound νA) (hpos : ∀ᵐ a ∂νA, 0 < polDensity p.1 s a)
    (hdiff : ∀ᵐ a ∂νA, DifferentiableAt ℝ (fun θ' ↦ polDensity θ' s a) p.1)
    (hnorm : ∀ θ' ∈ Metric.ball p.1 ε, ∫ a, polDensity θ' s a ∂νA = 1)
    (hnonneg : ∀ θ' ∈ Metric.ball p.1 ε, 0 ≤ᵐ[νA] polDensity θ' s)
    (hq_meas : AEStronglyMeasurable (qVal s) νA)
    (hq_int : Integrable (fun a ↦ polDensity p.1 s a * qVal s a) νA)
    (hq_bound : Integrable (fun a ↦ bound a * |qVal s a|) νA)
    (hadv : ∀ a : A, advApprox p.2 s a = advantageFn (policyMeasure νA polDensity p.1) qVal s a) :
    (actorCriticGradPair νA polDensity advApprox s p).1 =
      gradient (fun θ' ↦ stateValue (policyMeasure νA polDensity θ') qVal s) p.1 := by
  simp_rw [actorCriticGradPair_apply, hadv]
  exact (gradient_stateValue_policyMeasure_eq_advantage hε hmeas hint hgrad_meas hlip hbound
    hpos hdiff hnorm hnonneg hq_meas hq_int hq_bound).symm

/-- The critic coordinate of `actorCriticGradPair` equals
$\nabla_{\theta_v} \int_A A^{\theta_v}(s, a)\,d\pi_{p.1,s}(a)$ under dominated convergence
(`DPSGD_main.tex`, Eq. `\label{Equ333}`). -/
theorem actorCriticGradPair_snd_eq_gradient_stateValue {S A : Type*} [MeasurableSpace A]
    {dActor dCritic : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ}
    {advApprox : EuclideanSpace ℝ (Fin dCritic) → S → A → ℝ} {s : S}
    {p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)}
    {ε : ℝ} {bound : A → ℝ} (hε : 0 < ε)
    (hp_meas : AEMeasurable (polDensity p.1 s) νA)
    (hp_nonneg : 0 ≤ᵐ[νA] polDensity p.1 s)
    (ha_meas : ∀ θv' ∈ Metric.ball p.2 ε,
      AEStronglyMeasurable (fun a ↦ polDensity p.1 s a * advApprox θv' s a) νA)
    (ha_int : Integrable (fun a ↦ polDensity p.1 s a * advApprox p.2 s a) νA)
    (hgrad_meas : AEStronglyMeasurable
      (fun a ↦ polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2) νA)
    (hlip : ∀ᵐ a ∂νA, ∀ θv' ∈ Metric.ball p.2 ε,
      |advApprox θv' s a - advApprox p.2 s a| ≤ bound a * ‖θv' - p.2‖)
    (hbound : Integrable (fun a ↦ polDensity p.1 s a * bound a) νA)
    (hdiff : ∀ᵐ a ∂νA, DifferentiableAt ℝ (fun θv' ↦ advApprox θv' s a) p.2) :
    (actorCriticGradPair νA polDensity advApprox s p).2 =
      gradient (fun θv' ↦ stateValue (policyMeasure νA polDensity p.1) (advApprox θv') s) p.2 := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin dCritic))
  let F' : A → (EuclideanSpace ℝ (Fin dCritic) →L[ℝ] ℝ) :=
    fun a ↦ L (polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2)
  have hball : Metric.ball p.2 ε ∈ 𝓝 p.2 := Metric.ball_mem_nhds p.2 hε
  have hF'_meas : AEStronglyMeasurable F' νA := L.continuous.comp_aestronglyMeasurable hgrad_meas
  have h_lip : ∀ᵐ a ∂νA, ∀ θv' ∈ Metric.ball p.2 ε,
      ‖polDensity p.1 s a * advApprox θv' s a - polDensity p.1 s a * advApprox p.2 s a‖ ≤
        (polDensity p.1 s a * bound a) * ‖θv' - p.2‖ := by
    filter_upwards [hp_nonneg, hlip] with a ha0 ha θv' hθv'
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ha0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha θv' hθv') ha0
  have h_fd : ∀ᵐ a ∂νA,
      HasFDerivAt (fun θv' ↦ polDensity p.1 s a * advApprox θv' s a) (F' a) p.2 := by
    filter_upwards [hdiff] with a ha
    have h1 := ha.hasGradientAt.hasFDerivAt.const_mul (polDensity p.1 s a)
    rwa [← map_smul] at h1
  obtain ⟨_, hIntDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hball ha_meas ha_int
    hF'_meas h_lip hbound h_fd
  have hcomm : ∫ a, F' a ∂νA =
      L (∫ a, polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2 ∂νA) :=
    L.toLinearIsometry.integral_comp_comm (μ := νA)
      (fun a ↦ polDensity p.1 s a • gradient (fun θv' ↦ advApprox θv' s a) p.2)
  have heq : (fun θv' ↦ ∫ a, polDensity p.1 s a * advApprox θv' s a ∂νA) =
      fun θv' ↦ stateValue (policyMeasure νA polDensity p.1) (advApprox θv') s :=
    funext fun θv' ↦ (stateValue_policyMeasure hp_meas hp_nonneg (advApprox θv')).symm
  rw [hcomm, heq] at hIntDeriv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hIntDeriv).gradient.symm

/-- For the TD advantage approximator $A^{\theta_v}(s, a) = Q_{\mathrm{est}}(s, a) -
V(s; \theta_v)$ under a normalized policy density, the critic coordinate of `actorCriticGradPair`
equals $-\nabla_{\theta_v} V(s; \theta_v)$. -/
theorem actorCriticGradPair_snd_td_eq_neg_gradient_vApprox {S A : Type*} [MeasurableSpace A]
    {dActor dCritic : ℕ} {νA : Measure A}
    {polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ}
    {qEst : S → A → ℝ} {vApprox : S → EuclideanSpace ℝ (Fin dCritic) → ℝ} {s : S}
    {p : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)}
    (hdiff : DifferentiableAt ℝ (vApprox s) p.2)
    (hnorm : ∫ a, polDensity p.1 s a ∂νA = 1) :
    (actorCriticGradPair νA polDensity (fun θv s a ↦ qEst s a - vApprox s θv) s p).2 =
      -gradient (vApprox s) p.2 := by
  have hg : ∀ a : A, gradient (fun θv' ↦ qEst s a - vApprox s θv') p.2 =
      -gradient (vApprox s) p.2 := fun a ↦ by
    have hsub : HasFDerivAt (fun θv' ↦ qEst s a - vApprox s θv')
        (toDual ℝ (EuclideanSpace ℝ (Fin dCritic)) (-gradient (vApprox s) p.2)) p.2 := by
      simpa [zero_sub, map_neg] using
        (hasFDerivAt_const (𝕜 := ℝ) (qEst s a) p.2).fun_sub hdiff.hasGradientAt.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hsub).gradient
  rw [actorCriticGradPair_apply]
  simp_rw [hg, integral_smul_const, hnorm, one_smul]

/-- Exact gradient of the critic squared TD error:
$\nabla_{\theta_v} (R - V(s; \theta_v))^2 =
-2(R - V(s; \theta_v))\nabla_{\theta_v} V(s; \theta_v)$. -/
theorem gradient_criticSqError {S : Type*} {dCritic : ℕ} (R : ℝ)
    {vApprox : S → EuclideanSpace ℝ (Fin dCritic) → ℝ}
    {s : S} {θv : EuclideanSpace ℝ (Fin dCritic)}
    (hdiff : DifferentiableAt ℝ (vApprox s) θv) :
    gradient (fun θv' ↦ (R - vApprox s θv') ^ 2) θv =
      -(2 * (R - vApprox s θv)) • gradient (vApprox s) θv := by
  have hsub : HasFDerivAt (fun θv' ↦ R - vApprox s θv')
      (-toDual ℝ (EuclideanSpace ℝ (Fin dCritic)) (gradient (vApprox s) θv)) θv := by
    simpa [zero_sub] using
      (hasFDerivAt_const (𝕜 := ℝ) R θv).fun_sub hdiff.hasGradientAt.hasFDerivAt
  have hmul := hsub.mul hsub
  have hsq : (fun θv' ↦ (R - vApprox s θv') ^ 2) =
      fun θv' ↦ (R - vApprox s θv') * (R - vApprox s θv') := funext fun x ↦ sq (R - vApprox s x)
  have hlin : (R - vApprox s θv) •
        (-toDual ℝ (EuclideanSpace ℝ (Fin dCritic)) (gradient (vApprox s) θv)) +
      (R - vApprox s θv) •
        (-toDual ℝ (EuclideanSpace ℝ (Fin dCritic)) (gradient (vApprox s) θv)) =
      toDual ℝ (EuclideanSpace ℝ (Fin dCritic))
        (-(2 * (R - vApprox s θv)) • gradient (vApprox s) θv) := by
    rw [map_smul]; ext v; simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]; ring
  rw [hsq]; rw [hlin] at hmul; exact (hasGradientAt_iff_hasFDerivAt.mpr hmul).gradient

end Papers.arxiv_2210_02882
