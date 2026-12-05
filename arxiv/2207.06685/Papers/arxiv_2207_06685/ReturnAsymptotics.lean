module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Probability.Renewal.KestenSubordination
public import Papers.arxiv_2207_06685.MainTheorems

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Even-Step Return Probability Asymptotics on Regular Trees

Formalization of the return probability equation `\eqref{p_regular_tree}` in Theorem 1.1 and
Section 2 (lines 413–433) of Song He, *Spectral Radius of Biased Random
Walks on Regular Trees* (`arXiv:2207.06685v1`, `Spectral.tex`):

- **Critical case (`\lambda = d - 1`)**: closed-form Green function
  $\mathbb{G}_{d-1}(o, o \mid r) = (1 - r^2)^{-1/2}$, exact return probabilities
  $p_{d-1}^{(2n)}(o, o) = \frac{(2n)!}{2^{2n}(n!)^2} = \binom{2n}{n} 4^{-n}$ via analytic
  power-series uniqueness, and the Stirling limit $p_{d-1}^{(2n)}(o, o) \sim (\pi n)^{-1/2}$.
- **Transient case (`0 < \lambda < d - 1`, repaired prefactor)**: reduction of normalized return
  probabilities $u(n) = p_\lambda^{(2n)}(o, o) / \rho_{\mathbb{T}_d}(\lambda)^{2n}$ to
  shifted-geometric compound subordination with step distribution `catalanStepWeight` and the
  repaired asymptotic equivalence via Kesten's power-law subordination theorem:
  $$p_\lambda^{(2n)}(o, o) \sim \frac{(d - 1)(d - 1 + \lambda)}{(d - 1 - \lambda)^2 \sqrt{\pi}}\,
    \rho_{\mathbb{T}_d}(\lambda)^{2n}\,n^{-3/2}.$$
- **Intended-domain witness**: joint verification of all main theorems on
  `SimpleGraph.regularTreeGraph 3` across transient (`\lambda = 1`), critical (`\lambda = 2`),
  and supercritical (`\lambda = 3`) regimes.

## Main declarations

- `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_critical`
- `Papers.arxiv_2207_06685.transProbPow_biasedWalkKernel_critical_two_mul`
- `Papers.arxiv_2207_06685.transProbPow_biasedWalkKernel_critical_two_mul_factorial`
- `Papers.arxiv_2207_06685.isEquivalent_transProbPow_biasedWalkKernel_critical_two_mul`
- `Papers.arxiv_2207_06685.catalanStepWeight`,
  `Papers.arxiv_2207_06685.isProbWeightSeq_catalanStepWeight`,
  `Papers.arxiv_2207_06685.isEquivalent_catalanStepWeight`
- `Papers.arxiv_2207_06685.transProbPow_biasedWalkKernel_two_mul_div_rhoTree_eq_subord`
- `Papers.arxiv_2207_06685.isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt`
- `Papers.arxiv_2207_06685.greenGenFun_biasedWalkKernel_eq_div_param_of_lt`
- `Papers.arxiv_2207_06685.theorem_1_1`
- `Papers.arxiv_2207_06685.biasedWalkKernel_regularTreeGraph_three_main_witness`

## Source correspondence

Corresponds to Theorem 1.1 (`\label{thm1.1}`, `\eqref{p_regular_tree}`, lines 194–230) and
Section 2 (lines 352–358 and 413–433) of `Spectral.tex`
(`arXiv:2207.06685v1`).

## Formalization Notes

- **Equation `\eqref{p_regular_tree}` (`Spectral.tex`, lines 215 & 413–420,
  $\lambda \in (0, d - 1)$)**: the text states the prefactor
  $\frac{(d - 1 - \lambda)^2}{16(\pi\lambda)^{1/2}(d - 1)^{3/2}}$
  by applying Bender's Darboux theorem (1974, Theorem 5) with inverted ratio $c_1 / c_2$ instead of
  $c_2 / c_1$ and omitting the factor of $2$ from the symmetric dominant singularities
  $\pm \rho_{\mathbb{T}_d}(\lambda)^{-1}$. The true asymptotic prefactor is
  $\frac{(d - 1)(d - 1 + \lambda)}{(d - 1 - \lambda)^2 \sqrt{\pi}}$, proved in
  `Papers.arxiv_2207_06685.isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt` and
  packaged in `Papers.arxiv_2207_06685.theorem_1_1`.
- A compiling counterexample on `SimpleGraph.regularTreeGraph 3` (`d = 3`, `lam = 1`) is
  provided in `Papers.arxiv_2207_06685.ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators Asymptotics

/-! ### 1. Critical Even-Step Return Formula and Asymptotic (`λ = d - 1`) -/

section CriticalReturn

private lemma hasSum_even_centralBinom_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦
        (if Even n then (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) else 0) * r ^ n)
      (√(1 - r ^ 2))⁻¹ := by
  let a : ℕ → ℝ := fun n ↦
    if Even n then (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) else 0
  have hsq : r ^ 2 < 1 := by
    have habs : |r| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hr (abs_nonneg r) (by norm_num)
    simpa only [sq_abs, one_pow] using habs
  have hr4 : |r ^ 2 / 4| < 4⁻¹ := by
    rw [abs_div, abs_of_nonneg (sq_nonneg r), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hcb := tsum_centralBinom_mul_pow_eq_real hr4
  have harg : 1 - 4 * (r ^ 2 / 4) = 1 - r ^ 2 := by ring
  rw [harg] at hcb
  have hsumm_cb : Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (r ^ 2 / 4) ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (r ^ 2) ^ k)
      (summable_geometric_of_lt_one (sq_nonneg r) hsq) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_div, abs_of_nonneg (sq_nonneg r), abs_of_pos (by norm_num : (0 : ℝ) < 4), div_pow]
    have hcb_le : (Nat.centralBinom k : ℝ) / 4 ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.centralBinom_le_four_pow k
    calc (Nat.centralBinom k : ℝ) * ((r ^ 2) ^ k / 4 ^ k)
        = ((Nat.centralBinom k : ℝ) / 4 ^ k) * (r ^ 2) ^ k := by ring
      _ ≤ 1 * (r ^ 2) ^ k := mul_le_mul_of_nonneg_right hcb_le (pow_nonneg (sq_nonneg r) k)
      _ = (r ^ 2) ^ k := one_mul _
  have heven : HasSum (fun k : ℕ ↦ a (2 * k) * r ^ (2 * k)) (√(1 - r ^ 2))⁻¹ := by
    rw [← hcb]
    have hcongr : (fun k : ℕ ↦ a (2 * k) * r ^ (2 * k)) =
        fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (r ^ 2 / 4) ^ k := by
      ext k
      dsimp only [a]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h,
        Nat.mul_div_right k two_pos, div_pow, pow_mul]
      ring
    rw [hcongr]
    exact hsumm_cb.hasSum
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1) * r ^ (2 * k + 1)) 0 := by
    have hz : (fun k : ℕ ↦ a (2 * k + 1) * r ^ (2 * k + 1)) = fun _ ↦ 0 := by
      ext k
      dsimp only [a]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one k), zero_mul]
    rw [hz]
    exact hasSum_zero
  simpa only [add_zero] using HasSum.even_add_odd (f := fun n : ℕ ↦ a n * r ^ n) heven hodd

private lemma hasFPowerSeriesAt_ofScalars_of_summable {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n)) :
    HasFPowerSeriesAt (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨(r₀ : ℝ≥0∞), ?_⟩
  refine
    { r_le := by
        refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
        change Summable (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * r ^ n)
        simpa only [FormalMultilinearSeries.ofScalars_norm] using hs
      r_pos := ENNReal.coe_pos.mpr hr
      hasSum := by
        intro y hy
        rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
        have hsum_y : Summable (fun n : ℕ ↦ c n * y ^ n) := by
          refine Summable.of_norm_bounded hs fun n ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le n)
            (norm_nonneg _)
        rw [zero_add]
        simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum_y.hasSum }

/-- Critical-parameter real Green generating function ($\lambda = d - 1$): for `2 ≤ d` and
`|r| < 1`,
$$\mathbb{G}_{d-1}(o, o \mid r) = \frac{1}{\sqrt{1 - r^2}}.$$ -/
theorem greenGenFunReal_biasedWalkKernel_critical {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {r : ℝ} (hr : |r| < 1) :
    greenGenFunReal (biasedWalkKernel T o ((d : ℝ) - 1)) o o r = (√(1 - r ^ 2))⁻¹ := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr' : |r| < (rhoTree d ((d : ℝ) - 1))⁻¹ := by
    rw [rhoTree_sub_one hd, inv_one]
    exact hr
  rw [greenGenFunReal_biasedWalkKernel_eq hTree hReg hd o hd1 le_rfl hr']
  have hdisc : ((d : ℝ) - 1 + ((d : ℝ) - 1)) ^ 2 - 4 * ((d : ℝ) - 1) * ((d : ℝ) - 1) * r ^ 2 =
      (2 * ((d : ℝ) - 1)) ^ 2 * (1 - r ^ 2) := by ring
  have hlin : 2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + ((d : ℝ) - 1)) = 0 := by ring
  rw [hlin, zero_add, hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos two_pos hd1).le]
  have h2d_ne : 2 * ((d : ℝ) - 1) ≠ 0 := (mul_pos two_pos hd1).ne'
  rw [mul_comm (2 * ((d : ℝ) - 1)) (√(1 - r ^ 2)), div_mul_cancel_right₀ h2d_ne]

/-- Exact central-binomial formula for critical return probabilities ($\lambda = d - 1$,
`Spectral.tex` lines 427–430):
$$p_{d-1}^{(2n)}(o, o) = \binom{2n}{n} 4^{-n}.$$ -/
theorem transProbPow_biasedWalkKernel_critical_two_mul {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) (n : ℕ) :
    (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow (2 * n) o o =
      (Nat.centralBinom n : ℝ) / 4 ^ n := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let p : ℕ → ℝ := fun k ↦ (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow k o o
  let a : ℕ → ℝ := fun k ↦
    if Even k then (Nat.centralBinom (k / 2) : ℝ) / 4 ^ (k / 2) else 0
  have hp_sum : Summable (fun k : ℕ ↦ ‖p k‖ * (1 / 2 : ℝ) ^ k) := by
    have hr : |(1 / 2 : ℝ)| < (rhoTree d ((d : ℝ) - 1))⁻¹ := by
      rw [rhoTree_sub_one hd, inv_one, abs_of_pos (by norm_num)]
      norm_num
    have hs := summable_greenGenFunReal_biasedWalkKernel hTree hReg hd o hd1 le_rfl hr
    refine hs.congr fun k ↦ ?_
    dsimp only [p]
    rw [Real.norm_of_nonneg (Kernel.transProbPow_nonneg _ k o o)]
  have ha_sum : Summable (fun k : ℕ ↦ ‖a k‖ * (1 / 2 : ℝ) ^ k) := by
    have h12 : |(1 / 2 : ℝ)| < 1 := by
      rw [abs_of_pos (by norm_num)]
      norm_num
    refine (hasSum_even_centralBinom_mul_pow h12).summable.congr fun k ↦ ?_
    dsimp only [a]
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
  have hfp_p := hasFPowerSeriesAt_ofScalars_of_summable (by norm_num : (0 : ℝ) < 1 / 2) hp_sum
  have hfp_a := hasFPowerSeriesAt_ofScalars_of_summable (by norm_num : (0 : ℝ) < 1 / 2) ha_sum
  have hev_eq : (fun x : ℝ ↦ ∑' k : ℕ, p k * x ^ k) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ ∑' k : ℕ, a k * x ^ k := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hG : (∑' k : ℕ, p k * x ^ k) = (√(1 - x ^ 2))⁻¹ := by
      rw [← greenGenFunReal_def]
      exact greenGenFunReal_biasedWalkKernel_critical hTree hReg hd o hx
    rw [hG, (hasSum_even_centralBinom_mul_pow hx).tsum_eq]
  have hser_eq := hfp_p.eq_formalMultilinearSeries_of_eventually hfp_a hev_eq
  have hcoeff_eq : p = a := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ hser_eq
  have h2n := congrArg (fun f : ℕ → ℝ ↦ f (2 * n)) hcoeff_eq
  dsimp only [p, a] at h2n
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul n) h, Nat.mul_div_right n two_pos] at h2n
  exact h2n

/-- Factorial form of the critical return probability (`Spectral.tex`, lines 427–430):
$$p_{d-1}^{(2n)}(o, o) = \frac{(2n)!}{2^{2n} (n!)^2}.$$ -/
theorem transProbPow_biasedWalkKernel_critical_two_mul_factorial {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) (n : ℕ) :
    (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow (2 * n) o o =
      ((2 * n).factorial : ℝ) / (2 ^ (2 * n) * (n.factorial : ℝ) ^ 2) := by
  rw [transProbPow_biasedWalkKernel_critical_two_mul hTree hReg hd o n]
  have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hnat
  have hcb : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
    have hreal := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hreal
    simpa only [Nat.centralBinom, sq, mul_assoc] using hreal
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h4, ← hcb]
  field_simp [hfac_ne, (by positivity : (2 : ℝ) ^ (2 * n) ≠ 0)]

/-- **Critical return asymptotic in `\eqref{p_regular_tree}`**: for `2 ≤ d` and `λ = d - 1`,
$$p_{d-1}^{(2n)}(o, o) \sim \frac{1}{\sqrt{\pi n}} \qquad (n \to \infty).$$ -/
theorem isEquivalent_transProbPow_biasedWalkKernel_critical_two_mul {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) :
    (fun n : ℕ ↦ (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow (2 * n) o o) ~[atTop]
      fun n : ℕ ↦ 1 / √(Real.pi * (n : ℝ)) := by
  have hfun : (fun n : ℕ ↦ (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow (2 * n) o o) =
      fun n : ℕ ↦ (Nat.centralBinom n : ℝ) / 4 ^ n :=
    funext (transProbPow_biasedWalkKernel_critical_two_mul hTree hReg hd o)
  rw [hfun]
  exact isEquivalent_centralBinom_div_four_pow

end CriticalReturn

/-! ### 2. Transient Even-Step Return Asymptotic via Shifted-Geometric Subordination -/

section TransientReturn

/-- Catalan step probability distribution on $\mathbb{N}$: $q(0) = 0$ and
$q(n) = 2\,C_{n-1}\,4^{-n}$ for $n \ge 1$. -/
noncomputable def catalanStepWeight : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * (catalan k : ℝ) / 4 ^ (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2207_06685.catalanStepWeight`. -/
lemma catalanStepWeight_def (n : ℕ) :
    catalanStepWeight n = match n with
      | 0 => 0
      | k + 1 => 2 * (catalan k : ℝ) / 4 ^ (k + 1) := by
  cases n <;> rfl

/-- At `0`, `catalanStepWeight 0 = 0`. -/
@[simp, grind =]
lemma catalanStepWeight_zero : catalanStepWeight 0 = 0 := rfl

/-- At `k + 1`, `catalanStepWeight (k + 1) = 2 * (catalan k : ℝ) / 4 ^ (k + 1)`. -/
@[simp, grind =]
lemma catalanStepWeight_succ (k : ℕ) :
    catalanStepWeight (k + 1) = 2 * (catalan k : ℝ) / 4 ^ (k + 1) := rfl

/-- `catalanStepWeight` is a proper probability weight sequence on `ℕ`. -/
theorem isProbWeightSeq_catalanStepWeight : IsProbWeightSeq catalanStepWeight := by
  have hsucc_eq : (fun k : ℕ ↦ catalanStepWeight (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * ((catalan k : ℝ) / 4 ^ k) := by
    ext k
    rw [catalanStepWeight_succ, pow_succ']
    ring
  have hhas_succ : HasSum (fun k : ℕ ↦ catalanStepWeight (k + 1)) 1 := by
    rw [hsucc_eq]
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
      hasSum_catalan_div_four_pow.mul_left (1 / 2 : ℝ)
  have hsum : Summable catalanStepWeight :=
    (_root_.summable_nat_add_iff 1).mp hhas_succ.summable
  have htsum : ∑' n : ℕ, catalanStepWeight n = 1 := by
    rw [hsum.tsum_eq_zero_add, catalanStepWeight_zero, zero_add, hhas_succ.tsum_eq]
  refine isProbWeightSeq_iff_tsum_eq_one.mpr ⟨fun n ↦ ?_, hsum, htsum⟩
  cases n with
  | zero => exact le_rfl
  | succ k => rw [catalanStepWeight_succ]; positivity

/-- Power-law tail equivalence for `catalanStepWeight`:
$q(n) \sim \frac{1}{2\sqrt{\pi}}\,n^{-3/2}$ as $n \to \infty$. -/
theorem isEquivalent_catalanStepWeight :
    catalanStepWeight ~[atTop]
      fun n : ℕ ↦ (2 * √Real.pi)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ) - 1) := by
  have hev : catalanStepWeight =ᶠ[atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * ((catalan (n - 1) : ℝ) / 4 ^ (n - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
    rw [Nat.add_sub_cancel, catalanStepWeight_succ, pow_succ']
    ring
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 2 : ℝ))).mul
    isEquivalent_catalan_pred_div_four_pow
  refine (hmul.congr_left hev.symm).trans ?_
  refine Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma transProbPow_biasedWalkKernel_two_mul_succ_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (biasedWalkKernel T o lam).transProbPow (2 * (m + 1)) o o =
      ∑ j ∈ Finset.range (m + 1),
        firstReturnProb (biasedWalkKernel T o lam) o (2 * (j + 1)) *
          (biasedWalkKernel T o lam).transProbPow (2 * (m - j)) o o := by
  let κ := biasedWalkKernel T o lam
  change κ.transProbPow (2 * (m + 1)) o o =
    ∑ j ∈ Finset.range (m + 1), firstReturnProb κ o (2 * (j + 1)) * κ.transProbPow (2 * (m - j)) o o
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
    transProbPow_succ_self_eq_sum_firstReturnProb κ o]
  have hsplit : (∑ k ∈ Finset.range (2 * m + 2),
        firstReturnProb κ o (k + 1) * κ.transProbPow (2 * m + 1 - k) o o) =
      (∑ k ∈ (Finset.range (2 * m + 2)).filter Even,
        firstReturnProb κ o (k + 1) * κ.transProbPow (2 * m + 1 - k) o o) +
      (∑ k ∈ (Finset.range (2 * m + 2)).filter (fun k ↦ ¬ Even k),
        firstReturnProb κ o (k + 1) * κ.transProbPow (2 * m + 1 - k) o o) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 2)) Even _).symm
  have heven0 : (∑ k ∈ (Finset.range (2 * m + 2)).filter Even,
      firstReturnProb κ o (k + 1) * κ.transProbPow (2 * m + 1 - k) o o) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hk).2
    rw [show j + j + 1 = 2 * j + 1 by omega,
      firstReturnProb_biasedWalkKernel_two_mul_add_one hTree hReg hd o hlam j, zero_mul]
  rw [hsplit, heven0, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k / 2)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega)
    (fun k₁ h₁ k₂ h₂ heq ↦ by
      simp only [Finset.mem_filter, Nat.not_even_iff_odd] at h₁ h₂
      obtain ⟨j₁, rfl⟩ := h₁.2
      obtain ⟨j₂, rfl⟩ := h₂.2
      omega)
    (fun j hj ↦ ⟨2 * j + 1, by
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hj ⊢
      exact ⟨by omega, ⟨j, rfl⟩⟩, by omega⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hk
      obtain ⟨j, rfl⟩ := hk.2
      rw [show (2 * j + 1) / 2 = j by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega])

private lemma firstReturnProb_biasedWalkKernel_two_mul_div_rhoTree {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    firstReturnProb (biasedWalkKernel T o lam) o (2 * n) / (rhoTree d lam) ^ (2 * n) =
      ((d : ℝ) - 1 + lam) / (2 * ((d : ℝ) - 1)) * catalanStepWeight n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  rw [firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o hlam (Nat.succ_pos k)]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [catalanStepWeight_succ]
  have hρ_pow : (rhoTree d lam) ^ (2 * (k + 1)) =
      4 ^ (k + 1) * (((d : ℝ) - 1) ^ (k + 1) * lam ^ (k + 1)) /
        ((d : ℝ) - 1 + lam) ^ (2 * (k + 1)) := by
    rw [pow_mul, rhoTree_sq hd hlam, div_pow, mul_pow, mul_pow, ← pow_mul]
  rw [hρ_pow]
  have hpow_d : ((d : ℝ) - 1) ^ (k + 1) = ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ k := pow_succ' _ _
  have hpow_den : ((d : ℝ) - 1 + lam) ^ (2 * (k + 1)) =
      ((d : ℝ) - 1 + lam) * ((d : ℝ) - 1 + lam) ^ k * ((d : ℝ) - 1 + lam) ^ (k + 1) := by
    rw [show 2 * (k + 1) = (1 + k) + (k + 1) by ring, pow_add, pow_add, pow_one]
  rw [div_pow, div_pow, hpow_d, hpow_den]
  have h4_ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hd_ne : ((d : ℝ) - 1) ^ k ≠ 0 := pow_ne_zero _ hd1.ne'
  have hlam_ne : lam ^ (k + 1) ≠ 0 := pow_ne_zero _ hlam.ne'
  have hden1_ne : ((d : ℝ) - 1 + lam) ^ k ≠ 0 := pow_ne_zero _ hden.ne'
  have hden2_ne : ((d : ℝ) - 1 + lam) ^ (k + 1) ≠ 0 := pow_ne_zero _ hden.ne'
  field_simp [hd1.ne', hden.ne', h4_ne, hd_ne, hlam_ne, hden1_ne, hden2_ne]

private lemma natSeqConvPow_eq_zero_of_lt {q : ℕ → ℝ} (hq0 : q 0 = 0) :
    ∀ k t : ℕ, t < k → natSeqConvPow q k t = 0 := by
  intro k
  induction k with
  | zero => intro t hlt; omega
  | succ k ih =>
    intro t hlt
    rw [natSeqConvPow_succ, natSeqConv_comm_apply, natSeqConv_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases j.eq_zero_or_pos with rfl | hj_pos
    · rw [hq0, zero_mul]
    · have htj : t - j < k := by
        have := Finset.mem_range.mp hj
        omega
      rw [ih (t - j) htj, mul_zero]

private lemma compoundSubordSeq_shiftedGeometricSeq_zero {p : ℝ} (q : ℕ → ℝ) (hq0 : q 0 = 0) :
    compoundSubordSeq (shiftedGeometricSeq p) q 0 = 0 := by
  rw [compoundSubordSeq_apply, tsum_congr fun k ↦ ?_, tsum_zero]
  cases k with
  | zero => rw [shiftedGeometricSeq_zero, zero_mul]
  | succ k => rw [natSeqConvPow_eq_zero_of_lt hq0 (k + 1) 0 (Nat.succ_pos k), mul_zero]

private lemma compoundSubordSeq_shiftedGeometricSeq_succ {p : ℝ} (q : ℕ → ℝ) (hq0 : q 0 = 0)
    (m : ℕ) :
    compoundSubordSeq (shiftedGeometricSeq p) q (m + 1) =
      p * q (m + 1) + (1 - p) * ∑ j ∈ Finset.range (m + 1),
        q (j + 1) * compoundSubordSeq (shiftedGeometricSeq p) q (m - j) := by
  have htsum_fin : ∀ t : ℕ, compoundSubordSeq (shiftedGeometricSeq p) q t =
      ∑ k ∈ Finset.range (t + 1), shiftedGeometricSeq p k * natSeqConvPow q k t := fun t ↦ by
    rw [compoundSubordSeq_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [natSeqConvPow_eq_zero_of_lt hq0 k t hk, mul_zero]
  rw [htsum_fin (m + 1), Finset.sum_range_succ', shiftedGeometricSeq_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (fun k ↦ shiftedGeometricSeq p (k + 1) *
    natSeqConvPow q (k + 1) (m + 1)) m]
  rw [zero_add, shiftedGeometricSeq_succ, pow_zero, mul_one, natSeqConvPow_one, add_comm]
  congr 1
  have hstep : ∀ k ∈ Finset.range m,
      shiftedGeometricSeq p (k + 1 + 1) * natSeqConvPow q (k + 1 + 1) (m + 1) =
        (1 - p) * ∑ j ∈ Finset.range (m + 1),
          q (j + 1) * (shiftedGeometricSeq p (k + 1) * natSeqConvPow q (k + 1) (m - j)) := by
    intro k _
    calc shiftedGeometricSeq p (k + 1 + 1) * natSeqConvPow q (k + 1 + 1) (m + 1)
        = ((1 - p) * shiftedGeometricSeq p (k + 1)) *
            ∑ j ∈ Finset.range (m + 1), q (j + 1) * natSeqConvPow q (k + 1) (m - j) := by
          rw [shiftedGeometricSeq_succ, shiftedGeometricSeq_succ, pow_succ']
          congr 1
          · ring
          · rw [natSeqConvPow_succ, natSeqConv_comm_apply, natSeqConv_apply,
              Finset.sum_range_succ' (fun j ↦ q j * natSeqConvPow q (k + 1) (m + 1 - j)) (m + 1),
              hq0, zero_mul, add_zero]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
      _ = (1 - p) * ∑ j ∈ Finset.range (m + 1),
            q (j + 1) * (shiftedGeometricSeq p (k + 1) * natSeqConvPow q (k + 1) (m - j)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hsub : compoundSubordSeq (shiftedGeometricSeq p) q (m - j) =
      ∑ k ∈ Finset.range m, shiftedGeometricSeq p (k + 1) * natSeqConvPow q (k + 1) (m - j) := by
    rw [htsum_fin (m - j)]
    have hm_j : m - j ≤ m := Nat.sub_le m j
    have hsplit : ∑ k ∈ Finset.range (m + 1),
        shiftedGeometricSeq p k * natSeqConvPow q k (m - j) =
        ∑ k ∈ Finset.range (m - j + 1),
          shiftedGeometricSeq p k * natSeqConvPow q k (m - j) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_).symm
      rw [Finset.mem_range] at hnot
      rw [not_lt] at hnot
      rw [natSeqConvPow_eq_zero_of_lt hq0 k (m - j) hnot, mul_zero]
    rw [← hsplit, Finset.sum_range_succ', shiftedGeometricSeq_zero, zero_mul, add_zero]
  exact hsub.symm

/-- Exact shifted-geometric subordination identity for normalized transient return probabilities:
for `2 ≤ d`, `0 < lam < d - 1`, and `1 ≤ n`,
$$\frac{p_\lambda^{(2n)}(o, o)}{\rho_{\mathbb{T}_d}(\lambda)^{2n}} =
\frac{d - 1 + \lambda}{d - 1 - \lambda}\,(g_p \star_{\mathrm{sub}} q)(n)$$
with $p = \frac{d - 1 - \lambda}{2(d - 1)}$ and $q = \mathrm{catalanStepWeight}$. -/
theorem transProbPow_biasedWalkKernel_two_mul_div_rhoTree_eq_subord {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) {n : ℕ} (hn : 1 ≤ n) :
    (biasedWalkKernel T o lam).transProbPow (2 * n) o o / (rhoTree d lam) ^ (2 * n) =
      ((d : ℝ) - 1 + lam) / ((d : ℝ) - 1 - lam) *
        compoundSubordSeq (shiftedGeometricSeq (((d : ℝ) - 1 - lam) / (2 * ((d : ℝ) - 1))))
          catalanStepWeight n := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsub_pos : 0 < (d : ℝ) - 1 - lam := sub_pos.mpr hlt
  have hρ_pos : 0 < rhoTree d lam := rhoTree_pos hd hlam
  let α : ℝ := ((d : ℝ) - 1 + lam) / (2 * ((d : ℝ) - 1))
  let p : ℝ := ((d : ℝ) - 1 - lam) / (2 * ((d : ℝ) - 1))
  let u : ℕ → ℝ := fun k ↦
    (biasedWalkKernel T o lam).transProbPow (2 * k) o o / (rhoTree d lam) ^ (2 * k)
  let S : ℕ → ℝ := compoundSubordSeq (shiftedGeometricSeq p) catalanStepWeight
  have h1p : 1 - p = α := by
    dsimp only [p, α]
    field_simp [hd1.ne']
    ring
  have hαp : α / p = ((d : ℝ) - 1 + lam) / ((d : ℝ) - 1 - lam) := by
    dsimp only [α, p]
    field_simp [hd1.ne', hsub_pos.ne']
  have hu0 : u 0 = 1 := by
    classical
    simp [u, Kernel.transProbPow_zero]
  have hu_step : ∀ m : ℕ, u (m + 1) =
      ∑ j ∈ Finset.range (m + 1), α * catalanStepWeight (j + 1) * u (m - j) := by
    intro m
    dsimp only [u]
    rw [transProbPow_biasedWalkKernel_two_mul_succ_eq hTree hReg hd o hlam m, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hρ_split : (rhoTree d lam) ^ (2 * (m + 1)) =
        (rhoTree d lam) ^ (2 * (j + 1)) * (rhoTree d lam) ^ (2 * (m - j)) := by
      rw [← pow_add, show 2 * (j + 1) + 2 * (m - j) = 2 * (m + 1) by omega]
    rw [hρ_split, ← div_mul_div_comm,
      firstReturnProb_biasedWalkKernel_two_mul_div_rhoTree hTree hReg hd o hlam (Nat.succ_pos j)]
  have hstrong : ∀ k : ℕ, 1 ≤ k → u k = (α / p) * S k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
      rw [hu_step m]
      dsimp only [S]
      rw [compoundSubordSeq_shiftedGeometricSeq_succ catalanStepWeight catalanStepWeight_zero m,
        h1p]
      have hS0 : S 0 = 0 :=
        compoundSubordSeq_shiftedGeometricSeq_zero catalanStepWeight catalanStepWeight_zero
      have hp_ne : p ≠ 0 := by dsimp only [p]; positivity
      have hsum_eq : (∑ j ∈ Finset.range (m + 1), α * catalanStepWeight (j + 1) * u (m - j)) =
          α * catalanStepWeight (m + 1) +
            α * (α / p) * ∑ j ∈ Finset.range (m + 1), catalanStepWeight (j + 1) * S (m - j) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hu0, mul_one]
        conv_rhs =>
          rw [Finset.sum_range_succ (fun j ↦ catalanStepWeight (j + 1) * S (m - j)) m,
            Nat.sub_self, hS0, mul_zero, add_zero, Finset.mul_sum]
        have hterms : ∀ j ∈ Finset.range m,
            α * catalanStepWeight (j + 1) * u (m - j) =
              α * (α / p) * (catalanStepWeight (j + 1) * S (m - j)) := fun j hj ↦ by
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hmj_lt : m - j < m + 1 := by omega
          have hmj_ge : 1 ≤ m - j := by omega
          rw [ih (m - j) hmj_lt hmj_ge]
          ring
        rw [Finset.sum_congr rfl hterms]
        ring
      rw [hsum_eq]
      change α * catalanStepWeight (m + 1) +
          α * (α / p) * ∑ j ∈ Finset.range (m + 1), catalanStepWeight (j + 1) * S (m - j) =
        (α / p) * (p * catalanStepWeight (m + 1) +
          α * ∑ j ∈ Finset.range (m + 1), catalanStepWeight (j + 1) * S (m - j))
      field_simp [hp_ne]
  rw [← hαp]
  exact hstrong n hn

/-- **Repaired transient return asymptotic `\eqref{p_regular_tree}`**: for any locally finite
`d`-regular tree (`2 ≤ d`) and `0 < lam < d - 1`, as $n \to \infty$,
$$p_\lambda^{(2n)}(o, o) \sim
\frac{(d - 1)(d - 1 + \lambda)}{(d - 1 - \lambda)^2 \sqrt{\pi}}\,
\rho_{\mathbb{T}_d}(\lambda)^{2n}\,n^{-3/2}.$$ -/
theorem isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) :
    (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow (2 * n) o o) ~[atTop]
      fun n : ℕ ↦
        (((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) / (((d : ℝ) - 1 - lam) ^ 2 * √Real.pi)) *
          (rhoTree d lam) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hsub_pos : 0 < (d : ℝ) - 1 - lam := sub_pos.mpr hlt
  let p : ℝ := ((d : ℝ) - 1 - lam) / (2 * ((d : ℝ) - 1))
  have hp_mem : p ∈ Set.Ioo 0 1 := by
    dsimp only [p]
    refine ⟨div_pos hsub_pos (mul_pos two_pos hd1), ?_⟩
    rw [div_lt_one (mul_pos two_pos hd1)]
    linarith
  have hsubord :=
    isProbWeightSeq_catalanStepWeight.isEquivalent_compoundSubordSeq_shiftedGeometricSeq
      hp_mem (by norm_num : (0 : ℝ) < 1 / 2)
      (inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)))
      isEquivalent_catalanStepWeight
  have hscaled := (Asymptotics.IsEquivalent.refl
    (u := fun _ : ℕ ↦ ((d : ℝ) - 1 + lam) / ((d : ℝ) - 1 - lam))).mul hsubord
  have hev_lhs : (fun n : ℕ ↦
      (biasedWalkKernel T o lam).transProbPow (2 * n) o o / (rhoTree d lam) ^ (2 * n)) =ᶠ[atTop]
      fun n : ℕ ↦ ((d : ℝ) - 1 + lam) / ((d : ℝ) - 1 - lam) *
        compoundSubordSeq (shiftedGeometricSeq p) catalanStepWeight n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact transProbPow_biasedWalkKernel_two_mul_div_rhoTree_eq_subord hTree hReg hd o hlam hlt hn
  have hnorm_eq : (fun n : ℕ ↦
      (biasedWalkKernel T o lam).transProbPow (2 * n) o o / (rhoTree d lam) ^ (2 * n)) ~[atTop]
      fun n : ℕ ↦
        (((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) / (((d : ℝ) - 1 - lam) ^ 2 * √Real.pi)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (hscaled.congr_left hev_lhs.symm).trans ?_
    refine Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.mul_apply, p]
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
    have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hd1.ne', hsub_pos.ne', hpi_ne]
  have hmul :=
    hnorm_eq.mul (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (rhoTree d lam) ^ (2 * n)))
  have hρ_pos : 0 < rhoTree d lam := rhoTree_pos hd hlam
  have hev_final : (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow (2 * n) o o) =ᶠ[atTop]
      fun n : ℕ ↦
        ((biasedWalkKernel T o lam).transProbPow (2 * n) o o / (rhoTree d lam) ^ (2 * n)) *
          (rhoTree d lam) ^ (2 * n) := by
    filter_upwards with n
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hρ_pos.ne')]
  refine (hmul.congr_left hev_final.symm).trans ?_
  refine Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]
  ring

end TransientReturn

/-! ### 3. Complex Parameterized Green Function and Bundled Theorem 1.1 -/

section Theorem11Summary

private lemma complex_sqrt_ofReal_sq_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Complex.sqrt (((c ^ 2 : ℝ) : ℂ) * w) = (c : ℂ) * Complex.sqrt w := by
  have hnorm : ‖((c ^ 2 : ℝ) : ℂ) * w‖ = c ^ 2 * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
  have hmul_re : (((c ^ 2 : ℝ) : ℂ) * w).re = c ^ 2 * w.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmul_im : (((c ^ 2 : ℝ) : ℂ) * w).im = c ^ 2 * w.im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him_iff : 0 ≤ c ^ 2 * w.im ↔ 0 ≤ w.im :=
    mul_nonneg_iff_of_pos_left (sq_pos_of_pos hc)
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite, hnorm, hmul_re, hmul_im]
  simp only [him_iff]
  have hsgn : (if 0 ≤ w.im then (1 : ℂ) else -1) =
      ((if 0 ≤ w.im then (1 : ℝ) else -1 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hsgn]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, sub_zero, Complex.I_im, zero_mul, Complex.mul_im]
    rw [show (c ^ 2 * ‖w‖ + c ^ 2 * w.re) / 2 = c ^ 2 * ((‖w‖ + w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      mul_zero, add_zero, Complex.I_im, mul_one, Complex.I_re, zero_add, Complex.mul_re, sub_zero]
    rw [show (c ^ 2 * ‖w‖ - c ^ 2 * w.re) / 2 = c ^ 2 * ((‖w‖ - w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring

/-- Complex-variable parameterized `\eqref{G_regular_tree}` on the closed disk
`‖z‖ ≤ (rhoTree d lam)⁻¹` for `0 < lam < d - 1` (`Spectral.tex`, lines 352–358):
$$\mathbb{G}_\lambda(o, o \mid z) =
  \frac{a(\lambda)}{b(\lambda) + \sqrt{1 - \rho(\lambda)^2 z^2}}.$$ -/
theorem greenGenFun_biasedWalkKernel_eq_div_param_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹) :
    greenGenFun (biasedWalkKernel T o lam) o o z =
      (rhoParamA d lam : ℂ) /
        ((rhoParamB d lam : ℂ) + Complex.sqrt (1 - ((rhoTree d lam : ℂ) ^ 2) * z ^ 2)) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hden_ne : (((d : ℝ) - 1 + lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hden_ne' : ((d : ℂ) - 1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
  rw [greenGenFun_biasedWalkKernel_eq_of_lt hTree hReg hd o hlam hlt hz,
    rhoParamA_def, rhoParamB_def]
  have hdisc_eq : ((d : ℂ) - 1 + (lam : ℂ)) ^ 2 - 4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2 =
      ((((d : ℝ) - 1 + lam) ^ 2 : ℝ) : ℂ) * (1 - ((rhoTree d lam : ℂ) ^ 2) * z ^ 2) := by
    rw [← Complex.ofReal_pow, rhoTree_sq hd hlam]
    push_cast
    field_simp [hden_ne']
  rw [hdisc_eq, complex_sqrt_ofReal_sq_mul hden]
  have hden_eq : 2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) +
      (((d : ℝ) - 1 + lam : ℝ) : ℂ) * Complex.sqrt (1 - ((rhoTree d lam : ℂ) ^ 2) * z ^ 2) =
      (((d : ℝ) - 1 + lam : ℝ) : ℂ) *
        (((((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) +
          Complex.sqrt (1 - ((rhoTree d lam : ℂ) ^ 2) * z ^ 2)) := by
    push_cast
    field_simp [hden_ne']
    ring
  have hnum_eq : 2 * ((d : ℂ) - 1) =
      (((d : ℝ) - 1 + lam : ℝ) : ℂ) * (((2 * ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam) : ℝ) : ℂ)) := by
    push_cast
    field_simp [hden_ne']
  rw [hden_eq]
  conv_lhs => rw [hnum_eq]
  rw [mul_div_mul_left _ _ hden_ne]

/-- **Theorem 1.1 (`\label{thm1.1}`, repaired asymptotics)**: for any locally finite `d`-regular
tree (`2 ≤ d`) rooted at `o`, collects the exact critical parameter
$\lambda_c(\mathbb{T}_d) = d - 1$, the spectral radius $\rho_{\mathbb{T}_d}(\lambda)$ on
$(0, d - 1]$, the repaired first-return asymptotic `\eqref{f_regular_tree}` on $(0, \infty)$, and
both branches of the even-step return asymptotic `\eqref{p_regular_tree}` (repaired transient
branch on $(0, d - 1)$ and critical branch at $\lambda = d - 1$). -/
theorem theorem_1_1 {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {T : SimpleGraph V} [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ}
    (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) :
    biasedCriticalParam T o = ENNReal.ofReal ((d : ℝ) - 1) ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ (d : ℝ) - 1 →
        spectralRadius (biasedWalkKernel T o lam) o = rhoTree d lam) ∧
      (∀ lam : ℝ, 0 < lam →
        (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n)) ~[atTop]
          fun n : ℕ ↦ (((d : ℝ) - 1 + lam) / (4 * ((d : ℝ) - 1) * √Real.pi)) *
            (2 * √(((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam)) ^ (2 * n) *
            (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∀ lam : ℝ, 0 < lam → lam < (d : ℝ) - 1 →
        (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow (2 * n) o o) ~[atTop]
          fun n : ℕ ↦
            (((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) /
              (((d : ℝ) - 1 - lam) ^ 2 * √Real.pi)) *
            (rhoTree d lam) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun n : ℕ ↦ (biasedWalkKernel T o ((d : ℝ) - 1)).transProbPow (2 * n) o o) ~[atTop]
        fun n : ℕ ↦ 1 / √(Real.pi * (n : ℝ))) :=
  ⟨biasedCriticalParam_eq_of_isTree_isRegularOfDegree hTree hReg hd o,
    fun _ hlam hle ↦ spectralRadius_biasedWalkKernel_of_le hTree hReg hd o hlam hle o,
    fun _ hlam ↦ isEquivalent_firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o hlam,
    fun _ hlam hlt ↦
      isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt hTree hReg hd o hlam hlt,
    isEquivalent_transProbPow_biasedWalkKernel_critical_two_mul hTree hReg hd o⟩

end Theorem11Summary

/-! ### 4. Concrete Intended-Domain Witness on `SimpleGraph.regularTreeGraph 3` -/

section ConcreteMainWitness

/-- Joint intended-domain non-vacuity witness on `SimpleGraph.regularTreeGraph 3` (`d = 3`):
verifies critical parameter `λ_c = 2`, transient (`λ = 1`) spectral radius `2√2 / 3`,
convergence radius `3 / (2√2)`, return probability `1 / 2`, first-return asymptotic prefactor
`3 / (8 √π)`, repaired `n`-step return asymptotic prefactor `6 / √π`, critical (`λ = 2`)
recurrence, spectral radius `1`, exact central-binomial law, and supercritical (`λ = 3`)
recurrence with spectral radius `1`. -/
theorem biasedWalkKernel_regularTreeGraph_three_main_witness :
    let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
    let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    biasedCriticalParam T o = ENNReal.ofReal 2 ∧
      (spectralRadius (biasedWalkKernel T o 1) o = 2 * √2 / 3 ∧
        greenConvRadius (biasedWalkKernel T o 1) o o = ENNReal.ofReal (3 / (2 * √2)) ∧
        (markovChainLaw (Measure.dirac o) (biasedWalkKernel T o 1)).real
            {ω | hittingAfter (fun k ω ↦ ω k) {o} 1 ω ≠ ⊤} = 1 / 2 ∧
        ((fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o 1) o (2 * n)) ~[atTop]
          fun n : ℕ ↦ (3 / (8 * √Real.pi)) * (2 * √2 / 3) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
        ((fun n : ℕ ↦ (biasedWalkKernel T o 1).transProbPow (2 * n) o o) ~[atTop]
          fun n : ℕ ↦ (6 / √Real.pi) * (2 * √2 / 3) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) ∧
      ((biasedWalkKernel T o 2).IsRecurrent o ∧
        spectralRadius (biasedWalkKernel T o 2) o = 1 ∧
        (∀ n : ℕ, (biasedWalkKernel T o 2).transProbPow (2 * n) o o =
          (Nat.centralBinom n : ℝ) / 4 ^ n) ∧
        ((fun n : ℕ ↦ (biasedWalkKernel T o 2).transProbPow (2 * n) o o) ~[atTop]
          fun n : ℕ ↦ 1 / √(Real.pi * (n : ℝ)))) ∧
      ((biasedWalkKernel T o 3).IsRecurrent o ∧
        spectralRadius (biasedWalkKernel T o 3) o = 1) := by
  let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
  let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
  have hTree : (regularTreeGraph 3).IsTree := isTree_regularTreeGraph 3
  have hReg : (regularTreeGraph 3).IsRegularOfDegree 3 := isRegularOfDegree_regularTreeGraph 3
  have hd : 2 ≤ 3 := by decide
  let o := regularTreeRoot 3
  have hcrit : biasedCriticalParam (regularTreeGraph 3) o = ENNReal.ofReal 2 := by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
      biasedCriticalParam_eq_of_isTree_isRegularOfDegree hTree hReg hd o
  have hrho1 : rhoTree 3 1 = 2 * √2 / 3 := by
    rw [rhoTree_def]
    norm_num
  have hspec1 :=
    spectralRadiusAt_biasedWalkKernel_of_le hTree hReg hd o zero_lt_one (by norm_num) o o
  rw [hrho1, inv_div] at hspec1
  have hprob1 := prob_return_biasedWalkKernel_eq hTree hReg hd o zero_lt_one
  norm_num at hprob1
  have hf1 := isEquivalent_firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o zero_lt_one
  have hf1_eq : (fun n : ℕ ↦ (((3 : ℕ) : ℝ) - 1 + 1) / (4 * (((3 : ℕ) : ℝ) - 1) * √Real.pi) *
      (2 * √((((3 : ℕ) : ℝ) - 1) * 1) / (((3 : ℕ) : ℝ) - 1 + 1)) ^ (2 * n) *
      (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      fun n : ℕ ↦ (3 / (8 * √Real.pi)) * (2 * √2 / 3) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    ext n; norm_num
  rw [hf1_eq] at hf1
  have hp1 := isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt hTree hReg hd o
    zero_lt_one (by norm_num)
  have hp1_eq : (fun n : ℕ ↦
      ((((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 1 + 1) /
        ((((3 : ℕ) : ℝ) - 1 - 1) ^ 2 * √Real.pi)) *
        (rhoTree 3 1) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      fun n : ℕ ↦ (6 / √Real.pi) * (2 * √2 / 3) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    ext n
    rw [hrho1]
    norm_num
  rw [hp1_eq] at hp1
  have hrec2 : (biasedWalkKernel (regularTreeGraph 3) o 2).IsRecurrent o :=
    isRecurrent_biasedWalkKernel_of_sub_one_le hTree hReg hd o (by norm_num) o
  have hspec2 : spectralRadius (biasedWalkKernel (regularTreeGraph 3) o 2) o = 1 :=
    spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o (by norm_num) o
  have hcb2 : ∀ n : ℕ, (biasedWalkKernel (regularTreeGraph 3) o 2).transProbPow (2 * n) o o =
      (Nat.centralBinom n : ℝ) / 4 ^ n := fun n ↦ by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
      transProbPow_biasedWalkKernel_critical_two_mul hTree hReg hd o n
  have hp2 :
      (fun n : ℕ ↦ (biasedWalkKernel (regularTreeGraph 3) o 2).transProbPow (2 * n) o o) ~[atTop]
        fun n : ℕ ↦ 1 / √(Real.pi * (n : ℝ)) := by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
      isEquivalent_transProbPow_biasedWalkKernel_critical_two_mul hTree hReg hd o
  have hrec3 : (biasedWalkKernel (regularTreeGraph 3) o 3).IsRecurrent o :=
    isRecurrent_biasedWalkKernel_of_sub_one_le hTree hReg hd o (by norm_num) o
  have hspec3 : spectralRadius (biasedWalkKernel (regularTreeGraph 3) o 3) o = 1 :=
    spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o (by norm_num) o
  exact ⟨hcrit, ⟨hspec1.1, hspec1.2, hprob1, hf1, hp1⟩, ⟨hrec2, hspec2, hcb2, hp2⟩,
    ⟨hrec3, hspec3⟩⟩

end ConcreteMainWitness

end Papers.arxiv_2207_06685

end
