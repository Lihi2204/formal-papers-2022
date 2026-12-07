module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v2), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05498.SpecialCases

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Power-Law Tunable Rates, Accelerated Proximal Point, and Halpern Iteration

Formalization under standard Lean axioms of the power-law relaxation schedule
$\lambda_n = (1 - \gamma\hat{\beta}/4)^e (1 + n)^e$, its tunable convergence rate guarantees,
the accelerated forward--backward algorithm ($e = 1$), the accelerated proximal point method
($C = 0$), and the preconditioned Halpern iteration ($A = 0$, $\gamma\beta = 2$) from
Sadeghi--Banert--Giselsson (*Incorporating History and Deviations in Forward--Backward
Splitting*, `arXiv:2208.05498v2`).

## Main declarations

Unless prefixed by a root namespace, all declarations live in `Papers.arxiv_2208_05498`:

- **Power-law relaxation schedule and tunable convergence**: `rpowLam₀`, `rpowLam`,
  `gamma_hbeta_lt_four_of_rpowLam₀_pos`, `rpowLam₀_pos_and_bound_of_lt_two`,
  `rpowLam₀_one_pos_and_bound`, `cor_convergence_tunable_FB_exp_e_i`,
  `cor_convergence_tunable_FB_exp_e_ii`, `cor_convergence_tunable_FB_exp_e_iii`,
  `cor_convergence_tunable_FB_exp_e`.
- **Accelerated forward--backward and proximal point methods**: `accelFBState`, `accelFBY`,
  `accelFBYPrev`, `accelFBPPrev`, `accelFBP`, `accelFB_eq_tunableFB`, `accelFB_residual_bound`,
  `accelPPM_updates`, `accelPPM_residual_bound`.
- **Preconditioned Halpern iteration**: `halpernOp`, `precondFBStep_zero_eq_halpernOp`,
  `isMetricNonexpansive_halpernOp`, `accelFB_halpern_two_step`, `accelFB_halpern_eq_halpernIter`,
  `accelFB_halpern_residual_bound`, `erratum_halpern_raw_operator_counterexample`.

## Source correspondence

Anchored to `ms_revision1.tex`:
- `\label{eq:lambda_n-exp-e}` and `\label{prop:convergence-tunable-FB-exp-e}`: `rpowLam₀`,
  `rpowLam`, `cor_convergence_tunable_FB_exp_e_i`, `cor_convergence_tunable_FB_exp_e_ii`,
  `cor_convergence_tunable_FB_exp_e_iii`, `cor_convergence_tunable_FB_exp_e`.
- `\label{sec:accelerated_ppm_Halpern}` and `\label{eq:accelerated_fb}`: `accelFBState`,
  `accelFB_eq_tunableFB`, `accelFB_residual_bound`, `accelPPM_updates`,
  `accelPPM_residual_bound`, `halpernOp`, `precondFBStep_zero_eq_halpernOp`,
  `isMetricNonexpansive_halpernOp`, `accelFB_halpern_two_step`,
  `accelFB_halpern_eq_halpernIter`, `accelFB_halpern_residual_bound`.
-/

public section

namespace Papers.arxiv_2208_05498

open Filter MonotoneOperator Topology
open scoped InnerProductSpace

/-! ### Power-Law Relaxation Schedule and Tunable Rate Corollary -/

section PowerLawTunableFB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Initial relaxation parameter $\lambda_0 = (1 - \gamma\hat{\beta}/4)^e$ for the power-law
schedule. -/
noncomputable def rpowLam₀ (γ hbeta e : ℝ) : ℝ :=
  (1 - γ * hbeta / 4) ^ e

/-- Definitional unfolding of `rpowLam₀`. -/
theorem rpowLam₀_def (γ hbeta e : ℝ) :
    rpowLam₀ γ hbeta e = (1 - γ * hbeta / 4) ^ e := by rfl

/-- Pointwise evaluation of `rpowLam₀`. -/
@[grind =]
theorem rpowLam₀_apply (γ hbeta e : ℝ) :
    rpowLam₀ γ hbeta e = (1 - γ * hbeta / 4) ^ e := by rfl

/-- At exponent $e = 0$, the initial relaxation parameter equals $1$. -/
@[simp, grind =]
theorem rpowLam₀_exp_zero (γ hbeta : ℝ) : rpowLam₀ γ hbeta 0 = 1 := by
  simp [rpowLam₀_def]

/-- At exponent $e = 1$, the initial relaxation parameter equals $1 - \gamma\hat{\beta}/4$. -/
theorem rpowLam₀_exp_one (γ hbeta : ℝ) :
    rpowLam₀ γ hbeta 1 = 1 - γ * hbeta / 4 := by
  simp [rpowLam₀_def]

/-- Power-law relaxation sequence $\lambda_n = (1 + n)^e \lambda_0$ with
$\lambda_0 = (1 - \gamma\hat{\beta}/4)^e$. -/
noncomputable def rpowLam (γ hbeta e : ℝ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ)) ^ e * rpowLam₀ γ hbeta e

/-- Unapplied definitional unfolding of `rpowLam`. -/
theorem rpowLam_def (γ hbeta e : ℝ) :
    rpowLam γ hbeta e = fun n : ℕ ↦ (1 + (n : ℝ)) ^ e * rpowLam₀ γ hbeta e := by rfl

/-- Pointwise evaluation of `rpowLam`. -/
@[grind =]
theorem rpowLam_apply (γ hbeta e : ℝ) (n : ℕ) :
    rpowLam γ hbeta e n = (1 + (n : ℝ)) ^ e * rpowLam₀ γ hbeta e := by rfl

/-- Initial value $\lambda_0$ of `rpowLam`. -/
@[simp, grind =]
theorem rpowLam_zero (γ hbeta e : ℝ) :
    rpowLam γ hbeta e 0 = rpowLam₀ γ hbeta e := by
  simp [rpowLam_apply]

/-- Factored form $\lambda_n = (1 - \gamma\hat{\beta}/4)^e (1 + n)^e$ of `rpowLam`. -/
theorem rpowLam_eq_mul (γ hbeta e : ℝ) (n : ℕ) :
    rpowLam γ hbeta e n = (1 - γ * hbeta / 4) ^ e * (1 + (n : ℝ)) ^ e := by
  rw [rpowLam_apply, rpowLam₀_def, mul_comm]

/-- Positivity of $\varepsilon$ and $\lambda_0$ together with
$\gamma\hat{\beta} \le 4 - 2\lambda_0 - \varepsilon$ force $\gamma\hat{\beta} < 4$ and
$1 - \gamma\hat{\beta}/4 > 0$, ensuring `rpowLam₀` is evaluated strictly on a positive base. -/
theorem gamma_hbeta_lt_four_of_rpowLam₀_pos {γ hbeta e ε : ℝ} (hε : 0 < ε)
    (hlam₀ : 0 < rpowLam₀ γ hbeta e) (hγhb : γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε) :
    γ * hbeta < 4 ∧ 0 < 1 - γ * hbeta / 4 := by
  exact ⟨by linarith, by linarith⟩

/-- Any unrelaxed step-size product satisfying
$\varepsilon \le \gamma\hat{\beta} \le 2 - \varepsilon$ ($\varepsilon > 0$) automatically
satisfies $0 < \lambda_0$ and $\varepsilon \le \gamma\hat{\beta} \le 4 - 2\lambda_0 - \varepsilon$
for every $e \in [0, 1]$. -/
theorem rpowLam₀_pos_and_bound_of_lt_two {γ hbeta e ε : ℝ} (hε : 0 < ε)
    (hlo : ε ≤ γ * hbeta) (hhi : γ * hbeta ≤ 2 - ε) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    0 < rpowLam₀ γ hbeta e ∧
      (ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε) := by
  have hbase_pos : 0 < 1 - γ * hbeta / 4 := by linarith
  have hbase_le : 1 - γ * hbeta / 4 ≤ 1 := by linarith
  have hlam_pos : 0 < rpowLam₀ γ hbeta e := by
    rw [rpowLam₀_def]
    exact Real.rpow_pos_of_pos hbase_pos e
  have hlam_le : rpowLam₀ γ hbeta e ≤ 1 := by
    rw [rpowLam₀_def]
    exact Real.rpow_le_one hbase_pos.le hbase_le he.1
  exact ⟨hlam_pos, hlo, by linarith⟩

/-- At $e = 1$, every step-size product $\gamma\hat{\beta} \in (0, 4)$ yields $0 < \lambda_0$ and
admits a margin $\varepsilon > 0$ satisfying
$\varepsilon \le \gamma\hat{\beta} \le 4 - 2\lambda_0 - \varepsilon$. -/
theorem rpowLam₀_one_pos_and_bound {γ hbeta : ℝ} (hlo : 0 < γ * hbeta) (hhi : γ * hbeta < 4) :
    0 < rpowLam₀ γ hbeta 1 ∧
      ∃ ε > 0, ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta 1 - ε := by
  rw [rpowLam₀_exp_one]
  refine ⟨by linarith, min (γ * hbeta) ((4 - γ * hbeta) / 2), lt_min hlo (by linarith),
    min_le_left _ _, ?_⟩
  have hmin : min (γ * hbeta) ((4 - γ * hbeta) / 2) ≤ (4 - γ * hbeta) / 2 := min_le_right _ _
  linarith

/-- Power-law tunable forward--backward convergence part (i): for $e \in (0, 1]$, the squared
$M$-norm of $\frac{1}{\gamma}(p_n - y_n)$ decays as $O(1 / (1 + n)^{2e})$ and converges to $0$. -/
theorem cor_convergence_tunable_FB_exp_e_i (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε γ e : ℝ} (hε : 0 < ε) (hlam₀ : 0 < rpowLam₀ γ hbeta e)
    (hβ : 0 ≤ β) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε) (hβhb : β ≤ hbeta)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (he_pos : 0 < e) :
    (∀ n : ℕ,
      metricNorm M
          ((1 / γ) •
            (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
              tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) ^ 2 ≤
        2 * metricNorm M (tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta 0 - xs) ^ 2 /
          (γ ^ 2 * (4 - γ * hbeta - 2 * rpowLam₀ γ hbeta e) *
            rpowLam₀ γ hbeta e * (1 + (n : ℝ)) ^ (2 * e))) ∧
      Tendsto (fun n : ℕ ↦
        metricNorm M
          ((1 / γ) •
            (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
              tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) ^ 2) atTop (𝓝 0) := by
  rw [rpowLam_def]
  have hf := lambdaSeqAssum_rpow_of_le he.1 he.2
  have htop : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he_pos).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨hbd, htend⟩ :=
    prop_convergence_tunable_FB_i hM hA hC x₀ hε hlam₀ hβ hf hγhb hβhb hxs htop
  refine ⟨fun n ↦ (hbd n).trans_eq ?_, htend⟩
  have hpow : ((1 + (n : ℝ)) ^ e) ^ 2 = (1 + (n : ℝ)) ^ (2 * e) := by
    rw [← Real.rpow_natCast ((1 + (n : ℝ)) ^ e) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hpow]

/-- Power-law tunable forward--backward convergence part (ii): when $\beta < \hat{\beta}$ and
$e \in [0, 1)$, both $\|p_n - y_n\|_M^2$ and $\|p_n - y_n\|^2$ are summable. -/
theorem cor_convergence_tunable_FB_exp_e_ii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε γ e : ℝ} (hε : 0 < ε) (hlam₀ : 0 < rpowLam₀ γ hbeta e)
    (hβ : 0 ≤ β) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hβ_lt : β < hbeta) (he_lt : e < 1) :
    Summable (fun n : ℕ ↦
        metricNorm M
          (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
            tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n) ^ 2) ∧
      Summable (fun n : ℕ ↦
        ‖tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
          tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n‖ ^ 2) := by
  rw [rpowLam_def]
  have hf := lambdaSeqAssum_rpow_of_le he.1 he.2
  have hres := prop_convergence_tunable_FB_ii hM hA hC x₀ hε hlam₀ hβ hf hγhb hZero hβ_lt
    (deriv_rpow_one_add_zero_lt_one he_lt)
  exact hres

/-- Power-law tunable forward--backward convergence part (iii): when $e = 0$, the algorithm
reduces to unrelaxed preconditioned forward--backward splitting ($y_{n+1} = p_n$) and $p_n$
converges weakly to a zero of $A + C$. -/
theorem cor_convergence_tunable_FB_exp_e_iii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε γ e : ℝ} (hε : 0 < ε) (hlam₀ : 0 < rpowLam₀ γ hbeta e)
    (hβ : 0 ≤ β) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε) (hβhb : β ≤ hbeta)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (he0 : e = 0) :
    (∀ n : ℕ,
      tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta (n + 1) =
          tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n ∧
        tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n =
          (precondFBStep hM A C γ)^[n + 1] x₀) ∧
      ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
        Tendsto (fun n : ℕ ↦
          toWeakSpace ℝ H (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) atTop
          (𝓝 (toWeakSpace ℝ H xBar)) := by
  rw [rpowLam_def]
  have hconst : ∀ n : ℕ, (1 + (n : ℝ)) ^ e = 1 := fun n ↦ by simp [he0]
  obtain ⟨hstep, hweak⟩ := prop_convergence_tunable_FB_iii hM hA hC x₀ hε hlam₀ hβ
    (lambdaSeqAssum_rpow_of_le he.1 he.2) hγhb hβhb hZero hconst
  have hlam0_one : rpowLam₀ γ hbeta e = 1 := by simp [he0]
  let lam : ℕ → ℝ := fun k : ℕ ↦ (1 + (k : ℝ)) ^ e * rpowLam₀ γ hbeta e
  have hy_eq_p : ∀ n : ℕ,
      tunableFBY hM A C x₀ γ lam hbeta (n + 1) = tunableFBP hM A C x₀ γ lam hbeta n := fun n ↦
    calc tunableFBY hM A C x₀ γ lam hbeta (n + 1)
        = tunableFBY hM A C x₀ γ lam hbeta n +
            rpowLam₀ γ hbeta e •
              (tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n) := hstep n
      _ = tunableFBY hM A C x₀ γ lam hbeta n +
            (1 : ℝ) •
              (tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n) := by
          rw [hlam0_one]
      _ = tunableFBP hM A C x₀ γ lam hbeta n := by rw [one_smul, add_sub_cancel]
  have hy_iter : ∀ k : ℕ,
      tunableFBY hM A C x₀ γ lam hbeta k = (precondFBStep hM A C γ)^[k] x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [hy_eq_p m, tunableFBP_eq, ih, ← precondFBStep_apply, Function.iterate_succ_apply']
  refine ⟨fun n ↦ ⟨hy_eq_p n, ?_⟩, hweak⟩
  rw [← hy_eq_p n, hy_iter (n + 1)]

/-- Combined three-part convergence corollary for tunable forward--backward splitting with the
power-law relaxation sequence $\lambda_n = (1 - \gamma\hat{\beta}/4)^e (1 + n)^e$. -/
theorem cor_convergence_tunable_FB_exp_e (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε γ e : ℝ} (hε : 0 < ε) (hlam₀ : 0 < rpowLam₀ γ hbeta e)
    (hβ : 0 ≤ β) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * rpowLam₀ γ hbeta e - ε) (hβhb : β ≤ hbeta)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) :
    (0 < e →
      (∀ n : ℕ,
        metricNorm M
            ((1 / γ) •
              (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
                tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) ^ 2 ≤
          2 * metricNorm M (tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta 0 - xs) ^ 2 /
            (γ ^ 2 * (4 - γ * hbeta - 2 * rpowLam₀ γ hbeta e) *
              rpowLam₀ γ hbeta e * (1 + (n : ℝ)) ^ (2 * e))) ∧
        Tendsto (fun n : ℕ ↦
          metricNorm M
            ((1 / γ) •
              (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
                tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) ^ 2) atTop (𝓝 0)) ∧
      (β < hbeta → e < 1 →
        Summable (fun n : ℕ ↦
            metricNorm M
              (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
                tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n) ^ 2) ∧
          Summable (fun n : ℕ ↦
            ‖tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n -
              tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta n‖ ^ 2)) ∧
      (e = 0 →
        (∀ n : ℕ,
          tunableFBY hM A C x₀ γ (rpowLam γ hbeta e) hbeta (n + 1) =
              tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n ∧
            tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n =
              (precondFBStep hM A C γ)^[n + 1] x₀) ∧
          ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
            Tendsto (fun n : ℕ ↦
              toWeakSpace ℝ H (tunableFBP hM A C x₀ γ (rpowLam γ hbeta e) hbeta n)) atTop
              (𝓝 (toWeakSpace ℝ H xBar))) :=
  ⟨fun he_pos ↦
      cor_convergence_tunable_FB_exp_e_i hM hA hC x₀ hε hlam₀ hβ he hγhb hβhb hxs he_pos,
    fun hβ_lt he_lt ↦
      cor_convergence_tunable_FB_exp_e_ii hM hA hC x₀ hε hlam₀ hβ he hγhb ⟨xs, hxs⟩ hβ_lt he_lt,
    fun he0 ↦
      cor_convergence_tunable_FB_exp_e_iii hM hA hC x₀ hε hlam₀ hβ he hγhb hβhb ⟨xs, hxs⟩ he0⟩

end PowerLawTunableFB

/-! ### Accelerated Forward--Backward Splitting and Accelerated Proximal Point Method -/

section AcceleratedFBAndPPM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Three-tuple state `(y_n, y_{n-1}, p_{n-1})` of the accelerated forward--backward algorithm
($e = 1$), initialized at `(x₀, x₀, x₀)`. -/
noncomputable def accelFBState (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | n + 1 =>
      let s := accelFBState hM A C x₀ γ hbeta n
      let yn := s.1
      let yPrev := s.2.1
      let pPrev := s.2.2
      let pn := precondResolvent M A γ (yn - γ • metricInv hM (C yn))
      let yn1 :=
        (γ * hbeta * (1 + (n : ℝ)) / (4 + 2 * (n : ℝ))) • yn +
          ((n : ℝ) * (2 - γ * hbeta) / (4 + 2 * (n : ℝ))) • yPrev +
          ((1 + (n : ℝ)) * (4 - γ * hbeta) / (4 + 2 * (n : ℝ))) • pn -
          ((n : ℝ) * (4 - γ * hbeta) / (4 + 2 * (n : ℝ))) • pPrev
      (yn1, yn, pn)

/-- Recursive unfolding of `accelFBState`. -/
theorem accelFBState_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) :
    ∀ n : ℕ, accelFBState hM A C x₀ γ hbeta n =
      match n with
      | 0 => (x₀, x₀, x₀)
      | m + 1 =>
          let s := accelFBState hM A C x₀ γ hbeta m
          let yn := s.1
          let yPrev := s.2.1
          let pPrev := s.2.2
          let pn := precondResolvent M A γ (yn - γ • metricInv hM (C yn))
          let yn1 :=
            (γ * hbeta * (1 + (m : ℝ)) / (4 + 2 * (m : ℝ))) • yn +
              ((m : ℝ) * (2 - γ * hbeta) / (4 + 2 * (m : ℝ))) • yPrev +
              ((1 + (m : ℝ)) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ))) • pn -
              ((m : ℝ) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ))) • pPrev
          (yn1, yn, pn) := by
  intro n
  cases n <;> rfl

/-- Extrapolated sequence $y_n$ of `accelFBState`. -/
noncomputable def accelFBY (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) : H :=
  (accelFBState hM A C x₀ γ hbeta n).1

/-- Shifted sequence $y_{n-1}$ of `accelFBState` (with $y_{-1} = x_0$). -/
noncomputable def accelFBYPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) : H :=
  (accelFBState hM A C x₀ γ hbeta n).2.1

/-- Shifted resolvent sequence $p_{n-1}$ of `accelFBState` (with $p_{-1} = x_0$). -/
noncomputable def accelFBPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) : H :=
  (accelFBState hM A C x₀ γ hbeta n).2.2

/-- Resolvent iterate sequence $p_n$ of `accelFBState`. -/
noncomputable def accelFBP (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) : H :=
  (accelFBState hM A C x₀ γ hbeta (n + 1)).2.2

/-- Definitional unfolding of `accelFBY`. -/
theorem accelFBY_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBY hM A C x₀ γ hbeta n = (accelFBState hM A C x₀ γ hbeta n).1 := by rfl

/-- Definitional unfolding of `accelFBYPrev`. -/
theorem accelFBYPrev_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBYPrev hM A C x₀ γ hbeta n = (accelFBState hM A C x₀ γ hbeta n).2.1 := by rfl

/-- Definitional unfolding of `accelFBPPrev`. -/
theorem accelFBPPrev_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBPPrev hM A C x₀ γ hbeta n = (accelFBState hM A C x₀ γ hbeta n).2.2 := by rfl

/-- Definitional unfolding of `accelFBP`. -/
theorem accelFBP_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBP hM A C x₀ γ hbeta n = (accelFBState hM A C x₀ γ hbeta (n + 1)).2.2 := by rfl

/-- Initial value $y_0 = x_0$ of `accelFBY`. -/
@[simp, grind =]
theorem accelFBY_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) :
    accelFBY hM A C x₀ γ hbeta 0 = x₀ := by rfl

/-- Initial value $y_{-1} = x_0$ of `accelFBYPrev`. -/
@[simp, grind =]
theorem accelFBYPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) :
    accelFBYPrev hM A C x₀ γ hbeta 0 = x₀ := by rfl

/-- Initial value $p_{-1} = x_0$ of `accelFBPPrev`. -/
@[simp, grind =]
theorem accelFBPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) :
    accelFBPPrev hM A C x₀ γ hbeta 0 = x₀ := by rfl

/-- Shift relation $y_{(n+1)-1} = y_n$ for `accelFBYPrev`. -/
@[simp, grind =]
theorem accelFBYPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBYPrev hM A C x₀ γ hbeta (n + 1) = accelFBY hM A C x₀ γ hbeta n := by rfl

/-- Shift relation $p_{(n+1)-1} = p_n$ for `accelFBPPrev`. -/
@[simp, grind =]
theorem accelFBPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBPPrev hM A C x₀ γ hbeta (n + 1) = accelFBP hM A C x₀ γ hbeta n := by rfl

/-- Explicit preconditioned forward--backward step defining $p_n$ in `accelFBState`. -/
theorem accelFBP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBP hM A C x₀ γ hbeta n = precondResolvent M A γ
      (accelFBY hM A C x₀ γ hbeta n - γ • metricInv hM (C (accelFBY hM A C x₀ γ hbeta n))) := by
  rfl

/-- Explicit extrapolation update for $y_{n+1}$ in `accelFBState`. -/
theorem accelFBY_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    accelFBY hM A C x₀ γ hbeta (n + 1) =
      (γ * hbeta * (1 + (n : ℝ)) / (4 + 2 * (n : ℝ))) • accelFBY hM A C x₀ γ hbeta n +
        ((n : ℝ) * (2 - γ * hbeta) / (4 + 2 * (n : ℝ))) • accelFBYPrev hM A C x₀ γ hbeta n +
        ((1 + (n : ℝ)) * (4 - γ * hbeta) / (4 + 2 * (n : ℝ))) • accelFBP hM A C x₀ γ hbeta n -
        ((n : ℝ) * (4 - γ * hbeta) / (4 + 2 * (n : ℝ))) • accelFBPPrev hM A C x₀ γ hbeta n := by
  rfl

private lemma linComb4_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {c₁ c₂ c₃ c₄ : ℝ}
    (h₁ : c₁ = 0) (h₂ : c₂ = 0) (h₃ : c₃ = 0) (h₄ : c₄ = 0) (v₁ v₂ v₃ v₄ : E) :
    c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ = 0 := by
  rw [h₁, h₂, h₃, h₄, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

/-- When $\gamma\hat{\beta} < 4$, the accelerated forward--backward iteration coincides identically
with tunable forward--backward splitting at exponent $e = 1$. -/
theorem accelFB_eq_tunableFB (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {γ hbeta : ℝ} (hγhb : γ * hbeta < 4) (n : ℕ) :
    accelFBY hM A C x₀ γ hbeta n = tunableFBY hM A C x₀ γ (rpowLam γ hbeta 1) hbeta n ∧
      accelFBP hM A C x₀ γ hbeta n = tunableFBP hM A C x₀ γ (rpowLam γ hbeta 1) hbeta n := by
  let lam := rpowLam γ hbeta 1
  have hlam0_ne : rpowLam₀ γ hbeta 1 ≠ 0 := by
    rw [rpowLam₀_exp_one]; linarith
  have hlam_eq : ∀ k : ℕ, lam k = (1 + (k : ℝ)) * rpowLam₀ γ hbeta 1 := fun k ↦ by
    simp [lam, rpowLam_apply]
  have hinv : ∀ k : ℕ,
      accelFBY hM A C x₀ γ hbeta k = tunableFBY hM A C x₀ γ lam hbeta k ∧
        accelFBYPrev hM A C x₀ γ hbeta k = tunableFBYPrev hM A C x₀ γ lam hbeta k ∧
        accelFBPPrev hM A C x₀ γ hbeta k = tunableFBPPrev hM A C x₀ γ lam hbeta k := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      have hp : accelFBP hM A C x₀ γ hbeta m = tunableFBP hM A C x₀ γ lam hbeta m := by
        rw [accelFBP_eq, tunableFBP_eq, ih.1]
      refine ⟨?_, ih.1, hp⟩
      rw [accelFBY_succ, tunableFBY_succ, ih.1, ih.2.1, ih.2.2, hp, ← sub_eq_zero]
      set y := tunableFBY hM A C x₀ γ lam hbeta m
      set yp := tunableFBYPrev hM A C x₀ γ lam hbeta m
      set p := tunableFBP hM A C x₀ γ lam hbeta m
      set pp := tunableFBPPrev hM A C x₀ γ lam hbeta m
      have hden_ne : (4 : ℝ) + 2 * (m : ℝ) ≠ 0 := by positivity
      have hsucc_ne : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show ((γ * hbeta * (1 + (m : ℝ)) / (4 + 2 * (m : ℝ))) • y +
            ((m : ℝ) * (2 - γ * hbeta) / (4 + 2 * (m : ℝ))) • yp +
            ((1 + (m : ℝ)) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ))) • p -
            ((m : ℝ) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ))) • pp) -
          (y + (lam 0 * lam m / lam (m + 1) +
              (lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
              (p - y) +
            ((lam m - lam 0) / lam (m + 1)) • ((y - yp) + ((4 - γ * hbeta) / 2) • (yp - pp))) =
          (γ * hbeta * (1 + (m : ℝ)) / (4 + 2 * (m : ℝ)) - 1 +
              (lam 0 * lam m / lam (m + 1) +
                (lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) -
              (lam m - lam 0) / lam (m + 1)) • y +
            ((m : ℝ) * (2 - γ * hbeta) / (4 + 2 * (m : ℝ)) +
              (lam m - lam 0) / lam (m + 1) -
              (lam m - lam 0) / lam (m + 1) * ((4 - γ * hbeta) / 2)) • yp +
            ((1 + (m : ℝ)) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ)) -
              (lam 0 * lam m / lam (m + 1) +
                (lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2))) • p +
            (-((m : ℝ) * (4 - γ * hbeta) / (4 + 2 * (m : ℝ))) +
              (lam m - lam 0) / lam (m + 1) * ((4 - γ * hbeta) / 2)) • pp by module]
      refine linComb4_zero ?_ ?_ ?_ ?_ y yp p pp <;>
        (rw [hlam_eq 0, hlam_eq m, hlam_eq (m + 1), rpowLam₀_exp_one, Nat.cast_add,
          Nat.cast_one, Nat.cast_zero]
         field_simp [hden_ne, hsucc_ne, hlam0_ne]
         ring)
  have hn := hinv n
  exact ⟨hn.1, by rw [accelFBP_eq, tunableFBP_eq, hn.1]⟩

private lemma continuous_accelFBState (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} (hC : Continuous C) (x₀ : H) {γ : ℝ} (hγ : 0 < γ) :
    ∀ n : ℕ, Continuous (fun δ : ℝ ↦ accelFBState hM A C x₀ γ δ n) := by
  have hres_ne : IsMetricNonexpansive M (precondResolvent M A γ) :=
    (isMetricFirmlyNonexpansive_precondResolvent hM hA hγ).isMetricNonexpansive hM.isPositive
  have hres_cont : Continuous (precondResolvent M A γ) :=
    (isMetricLipschitz_one_iff_isMetricNonexpansive.mpr hres_ne).continuous hM
  intro n
  induction n with
  | zero => exact continuous_const
  | succ m ih =>
    have hyn : Continuous (fun δ : ℝ ↦ (accelFBState hM A C x₀ γ δ m).1) :=
      continuous_fst.comp ih
    have hyPrev : Continuous (fun δ : ℝ ↦ (accelFBState hM A C x₀ γ δ m).2.1) :=
      continuous_fst.comp (continuous_snd.comp ih)
    have hpPrev : Continuous (fun δ : ℝ ↦ (accelFBState hM A C x₀ γ δ m).2.2) :=
      continuous_snd.comp (continuous_snd.comp ih)
    have hpn : Continuous (fun δ : ℝ ↦ precondResolvent M A γ
        ((accelFBState hM A C x₀ γ δ m).1 -
          γ • metricInv hM (C (accelFBState hM A C x₀ γ δ m).1))) :=
      hres_cont.comp
        (hyn.sub (continuous_const.smul ((metricInv hM).continuous.comp (hC.comp hyn))))
    have hc1 : Continuous (fun δ : ℝ ↦ γ * δ * (1 + (m : ℝ)) / (4 + 2 * (m : ℝ))) :=
      ((continuous_const.mul continuous_id).mul continuous_const).div_const _
    have hc2 : Continuous (fun δ : ℝ ↦ (m : ℝ) * (2 - γ * δ) / (4 + 2 * (m : ℝ))) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).div_const _
    have hc3 : Continuous (fun δ : ℝ ↦ (1 + (m : ℝ)) * (4 - γ * δ) / (4 + 2 * (m : ℝ))) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).div_const _
    have hc4 : Continuous (fun δ : ℝ ↦ (m : ℝ) * (4 - γ * δ) / (4 + 2 * (m : ℝ))) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).div_const _
    have hyn1 :=
      ((hc1.smul hyn).add (hc2.smul hyPrev)).add (hc3.smul hpn) |>.sub (hc4.smul hpPrev)
    exact hyn1.prodMk (hyn.prodMk hpn)

private lemma accelFB_residual_bound_pos (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hγβ : γ * β < 4)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    metricNorm M
        ((1 / γ) • (accelFBP hM A C x₀ γ β n - accelFBY hM A C x₀ γ β n)) ^ 2 ≤
      16 * metricNorm M (accelFBY hM A C x₀ γ β 0 - xs) ^ 2 /
        (γ ^ 2 * (4 - γ * β) ^ 2 * (1 + (n : ℝ)) ^ 2) := by
  obtain ⟨hlam₀, ε, hε, hγhb⟩ := rpowLam₀_one_pos_and_bound (mul_pos hγ hβ) hγβ
  have hbd := (cor_convergence_tunable_FB_exp_e_i hM hA hC x₀ hε hlam₀ hβ.le
    ⟨zero_le_one, le_rfl⟩ hγhb le_rfl hxs zero_lt_one).1 n
  have heq := accelFB_eq_tunableFB hM A C x₀ hγβ n
  have heq0 := (accelFB_eq_tunableFB hM A C x₀ hγβ 0).1
  rw [← heq.1, ← heq.2, ← heq0, rpowLam₀_exp_one, mul_one, Real.rpow_two] at hbd
  have hsub_ne : 4 - γ * β ≠ 0 := by linarith
  have h1n_ne : (1 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  refine hbd.trans_eq ?_
  field_simp [hγ.ne', hsub_ne, h1n_ne]
  ring

/-- Non-asymptotic $O(1 / (1 + n)^2)$ squared residual bound for the accelerated forward--backward
algorithm with $\hat{\beta} = \beta \ge 0$ and $\gamma\beta < 4$. -/
theorem accelFB_residual_bound (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ * β < 4)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    metricNorm M
        ((1 / γ) • (accelFBP hM A C x₀ γ β n - accelFBY hM A C x₀ γ β n)) ^ 2 ≤
      16 * metricNorm M (accelFBY hM A C x₀ γ β 0 - xs) ^ 2 /
        (γ ^ 2 * (4 - γ * β) ^ 2 * (1 + (n : ℝ)) ^ 2) := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hC_const : ∀ x y : H, C x = C y := hC.eq_of_zero rfl
    have hC_δ : ∀ δ : ℝ, IsDualMetricCocoercive hM δ C := fun δ x y ↦ by
      rw [hC_const x y, sub_self, metricNorm_zero, zero_pow two_ne_zero, inner_zero_left, mul_zero]
    let δ : ℕ → ℝ := fun k ↦ min (2 / γ) (1 / ((k : ℝ) + 1))
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ lt_min (by positivity) (by positivity)
    have hγδ_lt : ∀ k : ℕ, γ * δ k < 4 := fun k ↦ by
      have hle : δ k ≤ 2 / γ := min_le_left _ _
      have hmul : γ * δ k ≤ γ * (2 / γ) := mul_le_mul_of_nonneg_left hle hγ.le
      rw [mul_div_cancel₀ _ hγ.ne'] at hmul
      linarith
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have hmin0 : min (2 / γ) 0 = 0 := min_eq_right (by positivity)
      rw [← hmin0]
      exact tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat
    have hC_cont : Continuous C := (hC.lipschitzWith le_rfl).continuous
    have hy_cont : Continuous (fun t : ℝ ↦ accelFBY hM A C x₀ γ t n) :=
      continuous_fst.comp (continuous_accelFBState hM hA hC_cont x₀ hγ n)
    have hp_cont : Continuous (fun t : ℝ ↦ accelFBP hM A C x₀ γ t n) :=
      continuous_snd.comp (continuous_snd.comp
        (continuous_accelFBState hM hA hC_cont x₀ hγ (n + 1)))
    have hlhs_cont : Continuous (fun t : ℝ ↦
        metricNorm M ((1 / γ) • (accelFBP hM A C x₀ γ t n - accelFBY hM A C x₀ γ t n)) ^ 2) :=
      ((continuous_metricNorm M).comp (continuous_const.smul (hp_cont.sub hy_cont))).pow 2
    have hrhs_tend : Tendsto (fun k : ℕ ↦
        16 * metricNorm M (x₀ - xs) ^ 2 /
          (γ ^ 2 * (4 - γ * δ k) ^ 2 * (1 + (n : ℝ)) ^ 2)) atTop
        (𝓝 (16 * metricNorm M (x₀ - xs) ^ 2 /
          (γ ^ 2 * (4 - γ * 0) ^ 2 * (1 + (n : ℝ)) ^ 2))) := by
      have hden_tend : Tendsto (fun k : ℕ ↦ γ ^ 2 * (4 - γ * δ k) ^ 2 * (1 + (n : ℝ)) ^ 2) atTop
          (𝓝 (γ ^ 2 * (4 - γ * 0) ^ 2 * (1 + (n : ℝ)) ^ 2)) :=
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
          (tendsto_const_nhds.mul hδ_tend)).pow 2)).mul tendsto_const_nhds)
      have hden0_ne : γ ^ 2 * (4 - γ * 0) ^ 2 * (1 + (n : ℝ)) ^ 2 ≠ 0 := by positivity
      exact tendsto_const_nhds.div hden_tend hden0_ne
    rw [accelFBY_zero]
    refine le_of_tendsto_of_tendsto (hlhs_cont.tendsto 0 |>.comp hδ_tend) hrhs_tend
      (Filter.Eventually.of_forall fun k ↦ ?_)
    simpa only [Function.comp_def, accelFBY_zero] using
      accelFB_residual_bound_pos hM hA (hC_δ (δ k)) x₀ hγ (hδ_pos k) (hγδ_lt k) hxs n
  · exact accelFB_residual_bound_pos hM hA hC x₀ hγ hβ_pos hγβ hxs n

/-- When $C = 0$ and $\hat{\beta} = 0$, the accelerated forward--backward iteration reduces to the
accelerated proximal point method. -/
theorem accelPPM_updates (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (x₀ : H) (γ : ℝ)
    (n : ℕ) :
    accelFBP hM A 0 x₀ γ 0 n = precondResolvent M A γ (accelFBY hM A 0 x₀ γ 0 n) ∧
      accelFBY hM A 0 x₀ γ 0 (n + 1) =
        ((n : ℝ) / ((n : ℝ) + 2)) • accelFBYPrev hM A 0 x₀ γ 0 n +
          (2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) • accelFBP hM A 0 x₀ γ 0 n -
          (2 * (n : ℝ) / ((n : ℝ) + 2)) • accelFBPPrev hM A 0 x₀ γ 0 n := by
  refine ⟨by simp [accelFBP_eq], ?_⟩
  rw [accelFBY_succ]
  have hden1 : (4 : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
  have hden2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hc0 : γ * 0 * (1 + (n : ℝ)) / (4 + 2 * (n : ℝ)) = 0 := by ring
  have hc1 : (n : ℝ) * (2 - γ * 0) / (4 + 2 * (n : ℝ)) = (n : ℝ) / ((n : ℝ) + 2) := by
    field_simp [hden1, hden2]; ring
  have hc2 : (1 + (n : ℝ)) * (4 - γ * 0) / (4 + 2 * (n : ℝ)) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    field_simp [hden1, hden2]; ring
  have hc3 : (n : ℝ) * (4 - γ * 0) / (4 + 2 * (n : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + 2) := by
    field_simp [hden1, hden2]; ring
  rw [hc0, hc1, hc2, hc3, zero_smul, zero_add]

/-- Non-asymptotic $O(1 / (1 + n)^2)$ squared residual bound for the accelerated proximal point
method ($C = 0$, $\beta = 0$). -/
theorem accelPPM_residual_bound (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) (x₀ : H) {γ : ℝ} (hγ : 0 < γ)
    {xs : H} (hxs : xs ∈ zeroSet A) (n : ℕ) :
    metricNorm M
        ((1 / γ) • (accelFBP hM A 0 x₀ γ 0 n - accelFBY hM A 0 x₀ γ 0 n)) ^ 2 ≤
      metricNorm M (accelFBY hM A 0 x₀ γ 0 0 - xs) ^ 2 / (γ ^ 2 * (1 + (n : ℝ)) ^ 2) := by
  have hC0 : IsDualMetricCocoercive hM 0 (0 : H → H) := by simp [isDualMetricCocoercive_iff]
  have hxs' : xs ∈ zeroSet (opAdd A (ofFun (0 : H → H))) := ⟨0, hxs, 0, rfl, add_zero 0⟩
  have hbd := accelFB_residual_bound hM hA hC0 x₀ hγ le_rfl (by norm_num : γ * 0 < 4) hxs' n
  have h1n_ne : (1 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  refine hbd.trans_eq ?_
  field_simp [hγ.ne', h1n_ne]
  ring

end AcceleratedFBAndPPM

/-! ### Preconditioned Halpern Iteration and Erratum Counterexample -/

section HalpernReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Preconditioned nonexpansive Halpern operator $N(y) = y - \frac{2}{\beta} M^{-1} C(y)$ arising
from $p_n = (M + \gamma A)^{-1}(M - \gamma C) y_n$ when $A = 0$ and $\gamma\beta = 2$. -/
noncomputable def halpernOp (hM : IsMetricOperator M lMin lMax) (β : ℝ) (C : H → H) (y : H) : H :=
  y - (2 / β) • metricInv hM (C y)

/-- Unapplied definitional unfolding of `halpernOp`. -/
theorem halpernOp_def (hM : IsMetricOperator M lMin lMax) (β : ℝ) (C : H → H) :
    halpernOp hM β C = fun y ↦ y - (2 / β) • metricInv hM (C y) := by rfl

/-- Pointwise evaluation of `halpernOp`. -/
@[simp, grind =]
theorem halpernOp_apply (hM : IsMetricOperator M lMin lMax) (β : ℝ) (C : H → H) (y : H) :
    halpernOp hM β C y = y - (2 / β) • metricInv hM (C y) := by rfl

/-- For the identity metric $M = I$, `halpernOp` reduces to $y - \frac{2}{\beta} C(y)$. -/
theorem halpernOp_id_eq (β : ℝ) (C : H → H) (y : H) :
    halpernOp (isMetricOperator_id (H := H)) β C y = y - (2 / β) • C y := by
  rw [halpernOp_apply, metricInv_id]
  rfl

private lemma precondResolvent_ofFun_zero (hM : IsMetricOperator M lMin lMax) {γ : ℝ}
    (hγ : 0 < γ) (z : H) :
    precondResolvent M (ofFun (0 : H → H)) γ z = z :=
  ((isMaximalMonotone_zero.eq_precondResolvent_iff hM hγ).mpr (by simp)).symm

/-- When $A = 0$, $\beta > 0$, $\gamma > 0$, and $\gamma\beta = 2$, the preconditioned
forward--backward step equals `halpernOp` and its fixed-point set coincides with
$\mathrm{zer}(0 + C)$. -/
theorem precondFBStep_zero_eq_halpernOp (hM : IsMetricOperator M lMin lMax) (C : H → H)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ * β = 2) :
    (∀ y : H, precondFBStep hM (ofFun 0) C γ y = halpernOp hM β C y) ∧
      Function.fixedPoints (halpernOp hM β C) = zeroSet (opAdd (ofFun 0) (ofFun C)) := by
  have hγ_eq : γ = 2 / β := eq_div_of_mul_eq hβ.ne' hγβ
  have hfun : ∀ y : H, precondFBStep hM (ofFun 0) C γ y = halpernOp hM β C y := fun y ↦ by
    rw [precondFBStep_apply, precondResolvent_ofFun_zero hM hγ, halpernOp_apply, hγ_eq]
  refine ⟨hfun, ?_⟩
  rw [← funext hfun, isMaximalMonotone_zero.fixedPoints_precondFBStep hM C hγ]

/-- When $\beta > 0$ and $C$ is $\frac{1}{\beta}$-cocoercive with respect to $\|\cdot\|_M$,
`halpernOp hM β C` is nonexpansive in $\|\cdot\|_M$. -/
theorem isMetricNonexpansive_halpernOp (hM : IsMetricOperator M lMin lMax) {β : ℝ} (hβ : 0 < β)
    {C : H → H} (hC : IsDualMetricCocoercive hM β C) :
    IsMetricNonexpansive M (halpernOp hM β C) := by
  rw [isMetricNonexpansive_iff]
  intro x y
  have hdiff : halpernOp hM β C x - halpernOp hM β C y =
      (x - y) - (2 / β) • metricInv hM (C x - C y) := by
    rw [halpernOp_apply, halpernOp_apply, map_sub, smul_sub]
    abel
  have hsq : metricNorm M (halpernOp hM β C x - halpernOp hM β C y) ^ 2 ≤
      metricNorm M (x - y) ^ 2 := by
    rw [hdiff, metricNorm_sub_sq hM, map_smul, apply_metricInv hM, real_inner_smul_right,
      real_inner_comm (C x - C y) (x - y), metricNorm_smul, mul_pow, sq_abs,
      ← metricNorm_metricInv_eq_metricNorm_apply hM]
    have hcoc := hC x y
    have hmul := mul_le_mul_of_nonneg_left hcoc (sq_nonneg (2 / β))
    have hcancel : (2 / β) ^ 2 * (β * ⟪C x - C y, x - y⟫_ℝ) =
        2 * (2 / β * ⟪C x - C y, x - y⟫_ℝ) := by
      field_simp [hβ.ne']
    linarith
  nlinarith [metricNorm_nonneg M (halpernOp hM β C x - halpernOp hM β C y),
    metricNorm_nonneg M (x - y)]

/-- Two-step recursion of `accelFBState` in the Halpern regime ($A = 0$, $\hat{\beta} = \beta > 0$,
$\gamma\beta = 2$). -/
theorem accelFB_halpern_two_step (hM : IsMetricOperator M lMin lMax) (C : H → H) (x₀ : H)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ * β = 2) (n : ℕ) :
    accelFBP hM (ofFun 0) C x₀ γ β n = halpernOp hM β C (accelFBY hM (ofFun 0) C x₀ γ β n) ∧
      accelFBY hM (ofFun 0) C x₀ γ β (n + 1) =
        ((1 + (n : ℝ)) / (2 + (n : ℝ))) • accelFBY hM (ofFun 0) C x₀ γ β n +
          ((1 + (n : ℝ)) / (2 + (n : ℝ))) • accelFBP hM (ofFun 0) C x₀ γ β n -
          ((n : ℝ) / (2 + (n : ℝ))) • accelFBPPrev hM (ofFun 0) C x₀ γ β n := by
  have hp : accelFBP hM (ofFun 0) C x₀ γ β n =
      halpernOp hM β C (accelFBY hM (ofFun 0) C x₀ γ β n) := by
    rw [accelFBP_eq, ← precondFBStep_apply,
      (precondFBStep_zero_eq_halpernOp hM C hβ hγ hγβ).1]
  refine ⟨hp, ?_⟩
  rw [accelFBY_succ]
  have hden1 : (4 : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hc1 : γ * β * (1 + (n : ℝ)) / (4 + 2 * (n : ℝ)) = (1 + (n : ℝ)) / (2 + (n : ℝ)) := by
    rw [hγβ]; field_simp [hden1, hden2]; ring
  have hc2 : (n : ℝ) * (2 - γ * β) / (4 + 2 * (n : ℝ)) = 0 := by
    rw [hγβ, sub_self, mul_zero, zero_div]
  have hc3 : (1 + (n : ℝ)) * (4 - γ * β) / (4 + 2 * (n : ℝ)) =
      (1 + (n : ℝ)) / (2 + (n : ℝ)) := by
    rw [hγβ]; field_simp [hden1, hden2]; ring
  have hc4 : (n : ℝ) * (4 - γ * β) / (4 + 2 * (n : ℝ)) = (n : ℝ) / (2 + (n : ℝ)) := by
    rw [hγβ]; field_simp [hden1, hden2]; ring
  rw [hc1, hc2, hc3, hc4, zero_smul, add_zero]

/-- Equivalence between `accelFBY` in the Halpern regime ($A = 0$, $\hat{\beta} = \beta > 0$,
$\gamma\beta = 2$) and the canonical anchored Halpern iteration `MonotoneOperator.halpernIter`. -/
theorem accelFB_halpern_eq_halpernIter (hM : IsMetricOperator M lMin lMax) (C : H → H) (x₀ : H)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ * β = 2) (n : ℕ) :
    accelFBY hM (ofFun 0) C x₀ γ β n = MonotoneOperator.halpernIter (halpernOp hM β C) x₀ n ∧
      accelFBY hM (ofFun 0) C x₀ γ β (n + 1) =
        (1 / ((n : ℝ) + 2)) • accelFBY hM (ofFun 0) C x₀ γ β 0 +
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) •
            halpernOp hM β C (accelFBY hM (ofFun 0) C x₀ γ β n) := by
  have htwo := accelFB_halpern_two_step hM C x₀ hβ hγ hγβ
  have heq : ∀ k : ℕ,
      accelFBY hM (ofFun 0) C x₀ γ β k = halpernIter (halpernOp hM β C) x₀ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | j
      · rfl
      · rw [(htwo 0).2, (htwo 0).1, accelFBY_zero, halpernIter_succ, halpernIter_zero,
          Nat.cast_zero, zero_div, zero_smul, sub_zero,
          show (1 + (0 : ℝ)) / (2 + (0 : ℝ)) = 1 / 2 by norm_num,
          show ((0 : ℝ) + 1) / ((0 : ℝ) + 2) = 1 / 2 by norm_num,
          show (1 : ℝ) / ((0 : ℝ) + 2) = 1 / 2 by norm_num, add_comm]
      · have hm1 := ih (j + 1) (Nat.lt_succ_self _)
        have hm0 := ih j (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
        let u := halpernOp hM β C (halpernIter (halpernOp hM β C) x₀ (j + 1))
        let v := halpernOp hM β C (halpernIter (halpernOp hM β C) x₀ j)
        have hy1 : accelFBY hM (ofFun 0) C x₀ γ β (j + 1) =
            (((j : ℝ) + 1) / ((j : ℝ) + 2)) • v + (1 / ((j : ℝ) + 2)) • x₀ := by
          rw [hm1, halpernIter_succ]
        have hp1 : accelFBP hM (ofFun 0) C x₀ γ β (j + 1) = u := by
          rw [(htwo (j + 1)).1, hm1]
        have hp0 : accelFBPPrev hM (ofFun 0) C x₀ γ β (j + 1) = v := by
          rw [accelFBPPrev_succ, (htwo j).1, hm0]
        have hrhs : halpernIter (halpernOp hM β C) x₀ (j + 1 + 1) =
            ((((j + 1 : ℕ) : ℝ) + 1) / (((j + 1 : ℕ) : ℝ) + 2)) • u +
              (1 / (((j + 1 : ℕ) : ℝ) + 2)) • x₀ :=
          halpernIter_succ _ x₀ (j + 1)
        have hd1 : (2 : ℝ) + ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd2 : (j : ℝ) + 2 ≠ 0 := by positivity
        have hd3 : ((j + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
        rw [(htwo (j + 1)).2, hy1, hp1, hp0, hrhs, ← sub_eq_zero,
          show (((1 + ((j + 1 : ℕ) : ℝ)) / (2 + ((j + 1 : ℕ) : ℝ))) •
                ((((j : ℝ) + 1) / ((j : ℝ) + 2)) • v + (1 / ((j : ℝ) + 2)) • x₀) +
              ((1 + ((j + 1 : ℕ) : ℝ)) / (2 + ((j + 1 : ℕ) : ℝ))) • u -
              (((j + 1 : ℕ) : ℝ) / (2 + ((j + 1 : ℕ) : ℝ))) • v) -
            (((((j + 1 : ℕ) : ℝ) + 1) / (((j + 1 : ℕ) : ℝ) + 2)) • u +
              (1 / (((j + 1 : ℕ) : ℝ) + 2)) • x₀) =
            ((1 + ((j + 1 : ℕ) : ℝ)) / (2 + ((j + 1 : ℕ) : ℝ)) -
                (((j + 1 : ℕ) : ℝ) + 1) / (((j + 1 : ℕ) : ℝ) + 2)) • u +
              (((1 + ((j + 1 : ℕ) : ℝ)) / (2 + ((j + 1 : ℕ) : ℝ))) *
                  (((j : ℝ) + 1) / ((j : ℝ) + 2)) -
                ((j + 1 : ℕ) : ℝ) / (2 + ((j + 1 : ℕ) : ℝ))) • v +
              (((1 + ((j + 1 : ℕ) : ℝ)) / (2 + ((j + 1 : ℕ) : ℝ))) * (1 / ((j : ℝ) + 2)) -
                1 / (((j + 1 : ℕ) : ℝ) + 2)) • x₀ +
              (0 : ℝ) • x₀ by module]
        refine linComb4_zero ?_ ?_ ?_ rfl u v x₀ x₀ <;>
          (push_cast; field_simp [hd1, hd2, hd3]; ring)
  refine ⟨heq n, ?_⟩
  rw [heq (n + 1), halpernIter_succ, ← heq n, accelFBY_zero, add_comm]

/-- Non-asymptotic squared residual bound $\|p_n - y_n\|_M^2 \le 4 \|y_0 - x^*\|_M^2 / (1 + n)^2$
for the Halpern iteration ($A = 0$, $\hat{\beta} = \beta > 0$, $\gamma\beta = 2$), recovering
Lieder's tight rate in the $M$-metric. -/
theorem accelFB_halpern_residual_bound (hM : IsMetricOperator M lMin lMax) {C : H → H} {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ * β = 2) (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {xs : H} (hxs : xs ∈ zeroSet (opAdd (ofFun 0) (ofFun C))) (n : ℕ) :
    metricNorm M
        (accelFBP hM (ofFun 0) C x₀ γ β n - accelFBY hM (ofFun 0) C x₀ γ β n) ^ 2 ≤
      4 * metricNorm M (accelFBY hM (ofFun 0) C x₀ γ β 0 - xs) ^ 2 / (1 + (n : ℝ)) ^ 2 := by
  have hbd := accelFB_residual_bound hM isMaximalMonotone_zero hC x₀ hγ hβ.le
    (by linarith : γ * β < 4) hxs n
  rw [metricNorm_smul, mul_pow, sq_abs] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg γ)
  have hlhs : γ ^ 2 * ((1 / γ) ^ 2 *
      metricNorm M (accelFBP hM (ofFun 0) C x₀ γ β n - accelFBY hM (ofFun 0) C x₀ γ β n) ^ 2) =
      metricNorm M (accelFBP hM (ofFun 0) C x₀ γ β n - accelFBY hM (ofFun 0) C x₀ γ β n) ^ 2 := by
    field_simp [hγ.ne']
  have h1n_ne : (1 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hrhs : γ ^ 2 * (16 * metricNorm M (accelFBY hM (ofFun 0) C x₀ γ β 0 - xs) ^ 2 /
      (γ ^ 2 * (4 - γ * β) ^ 2 * (1 + (n : ℝ)) ^ 2)) =
      4 * metricNorm M (accelFBY hM (ofFun 0) C x₀ γ β 0 - xs) ^ 2 / (1 + (n : ℝ)) ^ 2 := by
    rw [hγβ]
    field_simp [hγ.ne', h1n_ne]
    ring
  linarith

/-- Genuine-carrier counterexample on $H = \mathbb{R}$ showing that when $M = 4 I \neq I$,
$C = \mathrm{id}$, $\beta = 4$, and $\gamma = 1/2$ ($\gamma\beta = 2$), all standing Halpern
hypotheses hold, yet the literal source expression $y \mapsto M y - \frac{2}{\beta} C y$ neither
equals the forward--backward step $(M + 0)^{-1}(M - \gamma C) y = y - \frac{2}{\beta} M^{-1} C y$
nor is nonexpansive in $\|\cdot\|_M$. -/
theorem erratum_halpern_raw_operator_counterexample :
    ∃ (M : ℝ →L[ℝ] ℝ) (hM : IsMetricOperator M 4 4) (C : ℝ → ℝ) (β γ : ℝ),
      M = (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧ C = id ∧ β = 4 ∧ γ = 1 / 2 ∧
      0 < β ∧ 0 < γ ∧ γ * β = 2 ∧
      IsMaximalMonotone (ofFun (0 : ℝ → ℝ)) ∧ IsDualMetricCocoercive hM β C ∧
      (0 : ℝ) ∈ zeroSet (opAdd (ofFun 0) (ofFun C)) ∧
      (fun y : ℝ ↦ M y - (2 / β) • C y) 1 ≠ precondFBStep hM (ofFun 0) C γ 1 ∧
      ¬ IsMetricNonexpansive M (fun y : ℝ ↦ M y - (2 / β) • C y) := by
  let M : ℝ →L[ℝ] ℝ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hM : IsMetricOperator M 4 4 := by
    refine ⟨?_, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
    · intro x y
      simp [M]
      ring
    · simp [M, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl
    · simp [M, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl
  have hMinv : ∀ x : ℝ, metricInv hM x = (1 / 4 : ℝ) * x := fun x ↦ by
    have h1 : M ((1 / 4 : ℝ) * x) = x := by simp [M]
    have h2 := metricInv_apply_metric hM ((1 / 4 : ℝ) * x)
    rwa [h1] at h2
  have hC : IsDualMetricCocoercive hM 4 (id : ℝ → ℝ) := by
    intro x y
    rw [metricNorm_metricInv_sq_eq hM, hMinv]
    simp only [id_eq]
    have hinner1 : ⟪x - y, (1 / 4 : ℝ) * (x - y)⟫_ℝ = (1 / 4 : ℝ) * (x - y) ^ 2 := by
      rw [show (1 / 4 : ℝ) * (x - y) = (1 / 4 : ℝ) • (x - y) by rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hinner2 : ⟪x - y, x - y⟫_ℝ = (x - y) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hinner1, hinner2]
    nlinarith [sq_nonneg (x - y)]
  refine ⟨M, hM, id, 4, 1 / 2, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num,
    isMaximalMonotone_zero, hC, ⟨0, rfl, 0, rfl, add_zero 0⟩, ?_, ?_⟩
  · have hstep := (precondFBStep_zero_eq_halpernOp hM (id : ℝ → ℝ) (β := 4) (γ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).1 1
    rw [hstep, halpernOp_apply, id_eq, hMinv 1]
    simp [M]
    norm_num
  · let R : ℝ → ℝ := fun y ↦ M y - (2 / 4 : ℝ) • id y
    intro hNE
    have h10 : metricNorm M (R 1 - R 0) ≤ metricNorm M (1 - 0) :=
      isMetricNonexpansive_iff.mp hNE 1 0
    have hpow : metricNorm M (R 1 - R 0) ^ 2 ≤ metricNorm M (1 - 0) ^ 2 :=
      pow_le_pow_left₀ (metricNorm_nonneg M _) h10 2
    have hsq1 : metricNorm M (R 1 - R 0) ^ 2 = 49 := by
      rw [metricNorm_sq hM]
      simp [R, M]
      norm_num
    have hsq2 : metricNorm M (1 - 0) ^ 2 = 4 := by
      rw [metricNorm_sq hM]
      simp [M]
    rw [hsq1, hsq2] at hpow
    norm_num at hpow

end HalpernReduction

end Papers.arxiv_2208_05498
