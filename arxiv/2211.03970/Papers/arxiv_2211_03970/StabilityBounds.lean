module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2211_03970.StepRecurrence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unrolled Stability Bounds, Sublinear Adagrad Stability, Generalization, and Non-Vacuity

Unrolled two-dimensional matrix recurrence bounds, finite harmonic and inverse-power sum estimates,
constant-momentum and decaying-momentum algorithmic stability bounds, continuous and discrete
trade-off optimization, expected generalization bounds, and a smooth non-constant intended-domain
witness for `arXiv:2211.03970v1` (*On the Algorithmic Stability and Generalization of Adaptive
Optimization Methods*, Nguyen, Pham, Reddi, and Póczos), proved under standard Lean axioms.

## Main declarations

- **Norm & sum bounds**: `stateVecNorm`, `stateVecNorm_def`, `fst_le_stateVecNorm`,
  `snd_le_stateVecNorm`, `stateVecNorm_zero_zero`, `stateVecNorm_zero_left`,
  `norm_toLp_le_toEuclideanCLM_add`, `sum_Ioc_inv_le_log`, `sum_Ioc_inv_sq_le_zetaTwoConst`,
  `sum_Ioc_rpow_neg_succ_le`.
- **Unrolled parameter deviation**: `cond_stateVecNorm_le_prod_add_sum`,
  `stateCondParamDist_le_sum`, `noHitCondParamDist_le_sum`, `condParamDist_le_init_add_sum`,
  `condParamDist_zero_le_sum`, `condParamDist_one_le_sum`.
- **Loss stability, trade-off optimization & generalization**:
  `integral_abs_loss_sub_le_adam_const_beta`, `noHitCondParamDist_le_decaying_alpha`,
  `integral_abs_loss_sub_le_decaying_alpha`, `adagradConstA`, `adagradConstA_def`, `adagradConstB`,
  `adagradConstB_def`, `adagradConstB_pos`, `adagrad_tradeoff_eq_at_opt`, `adagrad_tradeoff_min_le`,
  `integral_abs_loss_sub_le_adagrad_sublinear`, `integral_abs_loss_sub_le_adagrad_sublinear_pure`,
  `isUniformlyStableInExpectation_aomTraj_adagrad`, `abs_expectedGenError_aomTraj_adagrad_le`,
  `abs_expectedGenError_aomTraj_adagrad_le_of_isBoundedLoss`, `exists_adagrad_stability_witness`,
  `exists_adagrad_generalization_witness`.

## Source correspondence (`main.tex`, `arXiv:2211.03970v1`)

- Section 4 Theorem 4 (`\label{theorem4}`, lines 784–796) & Appendix F (lines 2249–2280):
  `cond_stateVecNorm_le_prod_add_sum`, `stateCondParamDist_le_sum`, `noHitCondParamDist_le_sum`,
  `condParamDist_le_init_add_sum`, `condParamDist_zero_le_sum`, `condParamDist_one_le_sum`.
- Section 4 Corollary 1 (`\label{coro}`, lines 847–862): `integral_abs_loss_sub_le_adam_const_beta`.
- Section 4 Corollary 2 (`\label{corollary1}`, lines 867–873) & Appendix G (lines 2288–2300):
  `noHitCondParamDist_le_decaying_alpha`, `integral_abs_loss_sub_le_decaying_alpha`.
- Section 4 Corollary 3 (`\label{corollary2}`, lines 882–896) & Appendix H (lines 2306–2331):
  `adagradConstA`, `adagradConstB`, `adagrad_tradeoff_eq_at_opt`, `adagrad_tradeoff_min_le`,
  `integral_abs_loss_sub_le_adagrad_sublinear`, `integral_abs_loss_sub_le_adagrad_sublinear_pure`,
  `isUniformlyStableInExpectation_aomTraj_adagrad`, `abs_expectedGenError_aomTraj_adagrad_le`.

## Formalization Notes

- Theorem 4 (`main.tex` line 791) and Appendix F (lines 2264–2275) print $\sum_{k=t+1}^T \alpha_t$
  for $\sum_{k=t+1}^T \alpha_k$; for $t_0 \ge 2$, $\{\delta_{t_0}=0\}$ need not force
  $\Sigma_{t_0}=0$ (`condParamDist_le_init_add_sum` vs. `stateCondParamDist_le_sum`).
- Corollary 3 (`main.tex` line 893) omits the factor $\mu$ in $B$ present in Appendix H (line 2319),
  prints $(AB/(2M))^{A^2/(A+1)}$ for $(AB/(2M))^{A/(A+1)}$ (lines 886, 2330), and optimizes over
  real $x > 0$ rather than $t_0 \in \mathbb{N}$ (`t₀ = ⌈x*⌉` adds $2M/n$ for all $T \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators
open scoped Matrix

/-! ### Two-vector Euclidean norm and elementary sum estimates -/

section NormAndSums

/-- Euclidean norm $\sqrt{d^2 + s^2}$ of the state-distance pair $(d, s) \in \mathbb{R}^2$. -/
noncomputable def stateVecNorm (d s : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ![d, s] : EuclideanSpace ℝ (Fin 2))‖

/-- Unfolding identity for `stateVecNorm`. -/
theorem stateVecNorm_def (d s : ℝ) :
    stateVecNorm d s = ‖(WithLp.toLp 2 ![d, s] : EuclideanSpace ℝ (Fin 2))‖ := rfl

/-- Nonnegativity of `stateVecNorm`. -/
theorem stateVecNorm_nonneg (d s : ℝ) : 0 ≤ stateVecNorm d s := norm_nonneg _

/-- First-coordinate domination $d \le \mathrm{stateVecNorm}(d, s)$. -/
theorem fst_le_stateVecNorm (d s : ℝ) : d ≤ stateVecNorm d s :=
  (le_abs_self d).trans <| by
    simpa [stateVecNorm_def] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![d, s] : EuclideanSpace ℝ (Fin 2)) 0

/-- Second-coordinate domination $s \le \mathrm{stateVecNorm}(d, s)$. -/
theorem snd_le_stateVecNorm (d s : ℝ) : s ≤ stateVecNorm d s :=
  (le_abs_self s).trans <| by
    simpa [stateVecNorm_def] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![d, s] : EuclideanSpace ℝ (Fin 2)) 1

/-- Vanishing of `stateVecNorm` at `(0, 0)`. -/
@[simp, grind =]
theorem stateVecNorm_zero_zero : stateVecNorm 0 0 = 0 := by
  have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [stateVecNorm_def, h0, norm_zero]

/-- Evaluation `stateVecNorm 0 s = s` for nonnegative `s`. -/
theorem stateVecNorm_zero_left {s : ℝ} (hs : 0 ≤ s) : stateVecNorm 0 s = s :=
  (sq_eq_sq₀ (stateVecNorm_nonneg 0 s) hs).mp <| by
    rw [stateVecNorm_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Componentwise nonnegativity comparison on $\mathbb{R}^2$: if $0 \le u_i \le (A v)_i + b_i$ and
$0 \le b_i$ for $i \in \{0, 1\}$, then $\|u\|_2 \le \|A v\|_2 + (b_0 + b_1)$. -/
theorem norm_toLp_le_toEuclideanCLM_add (A : Matrix (Fin 2) (Fin 2) ℝ) (u v b : Fin 2 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, u i ≤ (A *ᵥ v) i + b i) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A (WithLp.toLp 2 v)‖ + (b 0 + b 1) := by
  let Av : EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A (WithLp.toLp 2 v)
  let bLp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 b
  have hu_le : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖Av + bLp‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine sum_le_sum fun i _ ↦ ?_
    have hi : u i ≤ (Av + bLp).ofLp i := by
      simpa [Av, bLp, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM] using hle i
    exact (sq_le_sq₀ (hu i) ((hu i).trans hi)).mpr hi
  have hb_le : ‖bLp‖ ≤ b 0 + b 1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (hb 0) (hb 1))).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [bLp]; nlinarith [hb 0, hb 1]
  exact hu_le.trans ((norm_add_le Av bLp).trans (add_le_add le_rfl hb_le))

/-- Upper bound $\sum_{k=t+1}^T \frac{1}{k} \le \log(T / t)$ for integers $1 \le t \le T$. -/
theorem sum_Ioc_inv_le_log {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    (∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ)) ≤ Real.log ((T : ℝ) / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  induction T, htT using Nat.le_induction with
  | base => simp [div_self ht_pos.ne']
  | succ m htm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (ht.trans htm)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    rw [Finset.sum_Ioc_succ_top htm]
    refine (add_le_add ih hlog_step).trans_eq ?_
    rw [Real.log_div hm_pos.ne' ht_pos.ne', Real.log_div hm1_pos.ne' ht_pos.ne']; ring

/-- Upper bound $\sum_{k=t+1}^T \frac{1}{k^2} \le \gamma$ for all $t, T \in \mathbb{N}$. -/
theorem sum_Ioc_inv_sq_le_zetaTwoConst (t T : ℕ) :
    (∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ) ^ 2) ≤ zetaTwoConst := by
  have hshift : (∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ) ^ 2) =
      ∑ m ∈ Finset.Ico t T, 1 / ((m + 1 : ℝ) ^ 2) := by
    symm
    exact Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Ioc.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
        by have := Finset.mem_Ico.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ioc.mp hk; omega,
        by have := Finset.mem_Ioc.mp hk; omega⟩, by have := Finset.mem_Ioc.mp hk; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  rw [hshift, zetaTwoConst_def]
  exact summable_inv_succ_sq.sum_le_tsum (Finset.Ico t T) fun _ _ ↦ by positivity

/-- Upper bound $\sum_{t=t_0+1}^T t^{-p-1} \le \frac{1}{p t_0^p}$ for $p > 0$ and $t_0 \ge 1$. -/
theorem sum_Ioc_rpow_neg_succ_le {p : ℝ} (hp : 0 < p) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (T : ℕ) :
    (∑ t ∈ Finset.Ioc t₀ T, (t : ℝ) ^ (-p - 1)) ≤ 1 / (p * (t₀ : ℝ) ^ p) := by
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀
  by_cases ht₀T : t₀ < T
  · have hstep : ∀ m : ℕ, 1 ≤ m →
        ((m + 1 : ℕ) : ℝ) ^ (-p - 1) ≤ ((m : ℝ) ^ (-p) - ((m + 1 : ℕ) : ℝ) ^ (-p)) / p := by
      intro m hm
      let a : ℝ := (m : ℝ); let b : ℝ := ((m + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hab : a < b := by dsimp [a, b]; push_cast; linarith
      let g : ℝ → ℝ := fun x ↦ -(x ^ (-p)) / p
      have hg_deriv : ∀ x > 0, HasDerivAt g (x ^ (-p - 1)) x := fun x hx ↦
        (((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx.ne')).neg).div_const p).congr_deriv
          (by field_simp [hp.ne'])
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-p - 1)) hab
        (fun x hx ↦ (hg_deriv x (ha_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hg_deriv x (ha_pos.trans hx.1))
      have hb_le_c : b ^ (-p - 1) ≤ c ^ (-p - 1) :=
        Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc_mem.1) hc_mem.2.le (by linarith)
      have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
      exact hb_le_c.trans (hc_eq.trans (by rw [hba, div_one]; dsimp [g]; ring)).le
    have hle : t₀ ≤ T := ht₀T.le; clear ht₀T
    have htel : (∑ t ∈ Finset.Ioc t₀ T, (t : ℝ) ^ (-p - 1)) ≤
        ((t₀ : ℝ) ^ (-p) - (T : ℝ) ^ (-p)) / p := by
      induction T, hle using Nat.le_induction with
      | base => simp
      | succ m htm ih =>
        rw [Finset.sum_Ioc_succ_top htm]
        exact (add_le_add ih (hstep m (ht₀.trans htm))).trans_eq (by ring)
    refine (htel.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg T) (-p))) hp.le)).trans_eq ?_
    rw [Real.rpow_neg ht₀_pos.le]; field_simp [hp.ne', (Real.rpow_pos_of_pos ht₀_pos p).ne']
  · rw [Finset.Ioc_eq_empty ht₀T, Finset.sum_empty]; positivity

end NormAndSums

/-! ### Unrolled matrix recurrence and parameter-deviation bounds (Theorem 4 & Appendix F) -/

section UnrolledRecurrence

variable {Z : Type*} {d : ℕ}

private lemma constD1_nonneg (n : ℕ) (L μ lam1 ε : ℝ) : 0 ≤ constD1 n L μ lam1 ε :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma constD2_pos (n : ℕ) (L μ : ℝ) : 0 < constD2 n L μ :=
  add_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)

private lemma constZ_nonneg (μ : ℝ) : 0 ≤ constZ μ := mul_nonneg zero_le_two (sq_nonneg μ)

private lemma constZ_pos {μ : ℝ} (hμ : 0 < μ) : 0 < constZ μ :=
  mul_pos zero_lt_two (sq_pos_of_pos hμ)

private lemma unroll_linear_recurrence_Ioc {t₀ T : ℕ} (ht₀T : t₀ ≤ T) (H a q : ℕ → ℝ)
    (ha : ∀ k, t₀ < k → 0 ≤ a k)
    (hstep : ∀ m, t₀ ≤ m → m < T → H (m + 1) ≤ a (m + 1) * H m + q (m + 1)) :
    H T ≤ (∏ k ∈ Finset.Ioc t₀ T, a k) * H t₀ +
      ∑ t ∈ Finset.Ioc t₀ T, (∏ k ∈ Finset.Ioc t T, a k) * q t := by
  induction T, ht₀T using Nat.le_induction with
  | base => simp
  | succ m htm ih =>
    have ih' := ih fun j h1 h2 ↦ hstep j h1 (Nat.lt_succ_of_lt h2)
    have h1 := hstep m htm (Nat.lt_succ_self m)
    have h2 := mul_le_mul_of_nonneg_left ih' (ha (m + 1) (Nat.lt_succ_of_le htm))
    rw [Finset.prod_Ioc_succ_top htm, Finset.sum_Ioc_succ_top htm]
    simp only [Finset.Ioc_self, Finset.prod_empty, one_mul]
    have hsum_eq : (∑ t ∈ Finset.Ioc t₀ m, (∏ k ∈ Finset.Ioc t (m + 1), a k) * q t) =
        a (m + 1) * ∑ t ∈ Finset.Ioc t₀ m, (∏ k ∈ Finset.Ioc t m, a k) * q t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.prod_Ioc_succ_top (Finset.mem_Ioc.mp ht).2]; ring
    rw [hsum_eq]; linarith

private lemma prod_exp_step_le (n : ℕ) (L μ lam1 ε : ℝ) {c : ℝ} (hc : 0 ≤ c) (α_sched : ℕ → ℝ)
    {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    (∏ k ∈ Finset.Ioc t T,
        Real.exp (c / (k : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
          c ^ 2 / (k : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) + α_sched k * constD2 n L μ)) ≤
      Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
        ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) := by
  let D1 := constD1 n L μ lam1 ε; let D2 := constD2 n L μ
  have hD1_nn : 0 ≤ D1 := constD1_nonneg n L μ lam1 ε
  rw [← Real.exp_sum]
  have hsum_eq : (∑ k ∈ Finset.Ioc t T,
        (c / (k : ℝ) * Real.sqrt D1 + c ^ 2 / (k : ℝ) ^ 2 * (D1 / 2) + α_sched k * D2)) =
      (c * Real.sqrt D1) * (∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ)) +
        (c ^ 2 * D1 / 2) * (∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ) ^ 2) +
        D2 * (∑ k ∈ Finset.Ioc t T, α_sched k) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_le : (∑ k ∈ Finset.Ioc t T,
        (c / (k : ℝ) * Real.sqrt D1 + c ^ 2 / (k : ℝ) ^ 2 * (D1 / 2) + α_sched k * D2)) ≤
      zetaTwoConst * (c ^ 2 * D1 / 2) + D2 * (∑ k ∈ Finset.Ioc t T, α_sched k) +
        (c * Real.sqrt D1) * Real.log ((T : ℝ) / (t : ℝ)) := by
    rw [hsum_eq]
    linarith [mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log ht htT) (by positivity :
        0 ≤ c * Real.sqrt D1),
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_zetaTwoConst t T) (by positivity :
        0 ≤ c ^ 2 * D1 / 2)]
  have hdiv_pos : 0 < (T : ℝ) / (t : ℝ) :=
    div_pos (by exact_mod_cast (ht.trans htT)) (by exact_mod_cast ht)
  refine (Real.exp_le_exp.mpr hexp_le).trans_eq ?_
  rw [Real.exp_add, Real.exp_add, mul_comm (c * Real.sqrt D1), Real.rpow_def_of_pos hdiv_pos]

/-- General unrolled bound on `stateVecNorm` of conditional parameter and second-moment distances
given any prefix-`t₀` conditioning event `E` (`t₀ ≤ T`), retaining the homogeneous initial-state
contribution at `t₀`. -/
theorem cond_stateVecNorm_le_prod_add_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ}
    {ε c : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ))
    (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) {t₀ T : ℕ} (ht₀T : t₀ ≤ T)
    {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) :
    let traj := aomTraj η β_sched ε f init S; let traj' := aomTraj η β_sched ε f init S'
    stateVecNorm (∫ ω, paramDist traj traj' ω T ∂(aomIndexMeasure n)[|E])
        (∫ ω, secondMomentDist traj traj' ω T ∂(aomIndexMeasure n)[|E]) ≤
      (∏ k ∈ Finset.Ioc t₀ T, Real.exp (c / (k : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
          c ^ 2 / (k : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) + α_sched k * constD2 n L μ)) *
        stateVecNorm (∫ ω, paramDist traj traj' ω t₀ ∂(aomIndexMeasure n)[|E])
          (∫ ω, secondMomentDist traj traj' ω t₀ ∂(aomIndexMeasure n)[|E]) +
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc t₀ T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  intro traj traj'
  let dSeq : ℕ → ℝ := fun t ↦ ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]
  let sSeq : ℕ → ℝ := fun t ↦ ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]
  let H : ℕ → ℝ := fun t ↦ stateVecNorm (dSeq t) (sSeq t)
  let a : ℕ → ℝ := fun k ↦ Real.exp (c / (k : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
    c ^ 2 / (k : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) + α_sched k * constD2 n L μ)
  let q : ℕ → ℝ := fun k ↦
    (1 / (n : ℝ)) * (1 / (k : ℝ) * (c * constY μ lam1 ε) + α_sched k * constZ μ)
  have hd_nn : ∀ t, 0 ≤ dSeq t := fun t ↦
    integral_nonneg fun ω ↦ paramDist_def traj traj' ω t ▸ norm_nonneg _
  have hs_nn : ∀ t, 0 ≤ sSeq t := fun t ↦
    integral_nonneg fun ω ↦ secondMomentDist_def traj traj' ω t ▸ norm_nonneg _
  have hY_nn : 0 ≤ constY μ lam1 ε := div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_nonneg _)
  have hZ_nn : 0 ≤ constZ μ := constZ_nonneg μ
  have hstep : ∀ m, t₀ ≤ m → m < T → H (m + 1) ≤ a (m + 1) * H m + q (m + 1) := by
    intro m hm _
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    obtain ⟨hα0, hα1⟩ := hα (m + 1) hm1
    have hη_eq := hη (m + 1) hm1; have hβ_eq := hβ (m + 1) hm1
    have hη_nn : 0 ≤ η (m + 1) := hη_eq ▸ div_nonneg hc (by positivity)
    have hβ0 : 0 ≤ β_sched (m + 1) := hβ_eq ▸ sub_nonneg.mpr hα1
    have hβ1 : β_sched (m + 1) ≤ 1 := hβ_eq ▸ by linarith
    have hd_rec := cond_paramDist_aomTraj_succ_le hn η β_sched ε hf hS hbnd hlam hm hE hη_nn
      hβ0 hβ1
    have hs_rec := cond_secondMomentDist_succ_le_of_step hn β_sched hf hS hm hE
      (dependsOnPrefix_aomTraj η β_sched ε f init S m)
      (dependsOnPrefix_aomTraj η β_sched ε f init S' m)
      (dependsOnPrefix_aomTraj η β_sched ε f init S (m + 1))
      (dependsOnPrefix_aomTraj η β_sched ε f init S' (m + 1))
      (fun ω ↦ by simp [aomTraj_succ, aomStep_def])
      (fun ω ↦ by simp [aomTraj_succ, aomStep_def]) hβ0 hβ1
    let bVec : Fin 2 → ℝ := ![(1 / (n : ℝ)) * (η (m + 1) * constY μ lam1 ε),
      (1 / (n : ℝ)) * ((1 - β_sched (m + 1)) * constZ μ)]
    have hvec : ∀ i : Fin 2, ![dSeq (m + 1), sSeq (m + 1)] i ≤
        (aomMatrix n L μ lam1 ε (η (m + 1)) (β_sched (m + 1)) *ᵥ ![dSeq m, sSeq m]) i +
          bVec i := fun i ↦ by
      fin_cases i
      · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, aomMatrix_00, aomMatrix_01, bVec,
          dSeq, sSeq] using hd_rec
      · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, aomMatrix_10, aomMatrix_11, bVec,
          dSeq, sSeq] using hs_rec
    have hnorm := norm_toLp_le_toEuclideanCLM_add
      (aomMatrix n L μ lam1 ε (η (m + 1)) (β_sched (m + 1)))
      ![dSeq (m + 1), sSeq (m + 1)] ![dSeq m, sSeq m] bVec
      (fun i ↦ by fin_cases i <;> simp [hd_nn, hs_nn])
      (fun i ↦ by
        fin_cases i
        · dsimp [bVec]; positivity
        · dsimp [bVec]; exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hβ1) hZ_nn))
      hvec
    have hmat : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (aomMatrix n L μ lam1 ε (η (m + 1)) (β_sched (m + 1)))
        (WithLp.toLp 2 ![dSeq m, sSeq m])‖ ≤ a (m + 1) * H m := by
      rw [hη_eq, hβ_eq]
      exact norm_aomMatrix_mulVec_le hn hf.2.1 hf.1 hlam hc hm1 hα0 hα1
        (WithLp.toLp 2 ![dSeq m, sSeq m])
    have hb_sum : bVec 0 + bVec 1 = q (m + 1) := by dsimp [bVec, q]; rw [hη_eq, hβ_eq]; ring
    dsimp [H, stateVecNorm] at hnorm hmat ⊢; linarith
  refine (unroll_linear_recurrence_Ioc ht₀T H a q (fun _ _ ↦ (Real.exp_pos _).le) hstep).trans
    (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  obtain ⟨ht₀_lt, ht_le⟩ := Finset.mem_Ioc.mp ht
  have ht1 : 1 ≤ t := Nat.succ_le_of_lt (Nat.zero_le t₀ |>.trans_lt ht₀_lt)
  have hαt0 : 0 ≤ α_sched t := (hα t ht1).1
  exact (mul_le_mul_of_nonneg_right (prod_exp_step_le n L μ lam1 ε hc α_sched ht1 ht_le)
    (by dsimp [q]; positivity)).trans_eq (by dsimp [q]; ring)

/-- Unrolled conditional parameter-deviation bound given `zeroStateDistEvent` for all `t₀ ≤ T`. -/
theorem stateCondParamDist_le_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ))
    (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) {t₀ T : ℕ} (ht₀T : t₀ ≤ T) :
    stateCondParamDist (aomTraj η β_sched ε f init S) (aomTraj η β_sched ε f init S') t₀ T ≤
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc t₀ T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  have hdep1 := dependsOnPrefix_aomTraj η β_sched ε f init S t₀
  have hdep2 := dependsOnPrefix_aomTraj η β_sched ε f init S' t₀
  have hmain := cond_stateVecNorm_le_prod_add_sum hn hf init hS hbnd hlam hc hη hβ hα ht₀T
    (hdep1.mem_zeroStateDistEvent hdep2)
  dsimp only at hmain
  rw [← stateCondParamDist_def, ← stateCondSecondMomentDist_def, ← stateCondParamDist_def,
    ← stateCondSecondMomentDist_def, stateCondParamDist_self hdep1 hdep2,
    stateCondSecondMomentDist_self hdep1 hdep2, stateVecNorm_zero_zero, mul_zero,
    zero_add] at hmain
  exact (fst_le_stateVecNorm _ _).trans hmain

/-- Unrolled conditional parameter-deviation bound given `noHitEvent iStar t₀` for all `t₀ ≤ T`. -/
theorem noHitCondParamDist_le_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ))
    (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) {t₀ T : ℕ} (ht₀T : t₀ ≤ T) :
    noHitCondParamDist (aomTraj η β_sched ε f init S) (aomTraj η β_sched ε f init S')
        iStar t₀ T ≤
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc t₀ T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  have heq : ∀ ω ∈ noHitEvent iStar t₀,
      aomTraj η β_sched ε f init S ω t₀ = aomTraj η β_sched ε f init S' ω t₀ :=
    fun ω hω ↦ aomTraj_eq_of_mem_noHitEvent η β_sched ε f init hS hω t₀ le_rfl
  have hmain := cond_stateVecNorm_le_prod_add_sum hn hf init hS hbnd hlam hc hη hβ hα ht₀T
    (dependsOnPrefix_mem_noHitEvent iStar t₀)
  dsimp only at hmain
  rw [← noHitCondParamDist_def, ← noHitCondSecondMomentDist_def, ← noHitCondParamDist_def,
    ← noHitCondSecondMomentDist_def, noHitCondParamDist_self heq,
    noHitCondSecondMomentDist_self heq, stateVecNorm_zero_zero, mul_zero, zero_add] at hmain
  exact (fst_le_stateVecNorm _ _).trans hmain

/-- Unrolled bound on `condParamDist` given `zeroParamDistEvent` for general `t₀ ≤ T`, retaining
the exact initial second-moment discrepancy `condSecondMomentDist ... t₀ t₀`. -/
theorem condParamDist_le_init_add_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ))
    (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) {t₀ T : ℕ} (ht₀T : t₀ ≤ T) :
    let traj := aomTraj η β_sched ε f init S; let traj' := aomTraj η β_sched ε f init S'
    condParamDist traj traj' t₀ T ≤
      (∏ k ∈ Finset.Ioc t₀ T, Real.exp (c / (k : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
          c ^ 2 / (k : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) + α_sched k * constD2 n L μ)) *
        condSecondMomentDist traj traj' t₀ t₀ +
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc t₀ T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  intro traj traj'
  have hdep1 := dependsOnPrefix_aomTraj η β_sched ε f init S t₀
  have hdep2 := dependsOnPrefix_aomTraj η β_sched ε f init S' t₀
  have hmain := cond_stateVecNorm_le_prod_add_sum hn hf init hS hbnd hlam hc hη hβ hα ht₀T
    (hdep1.mem_zeroParamDistEvent hdep2)
  dsimp only [traj, traj'] at hmain ⊢
  rw [← condParamDist_def, ← condSecondMomentDist_def, ← condParamDist_def,
    ← condSecondMomentDist_def, condParamDist_self hdep1 hdep2,
    stateVecNorm_zero_left (condSecondMomentDist_nonneg _ _ t₀ t₀)] at hmain
  exact (fst_le_stateVecNorm _ _).trans hmain

/-- Unrolled bound on `condParamDist` at `t₀ = 0` for all horizons `T : ℕ`. -/
theorem condParamDist_zero_le_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ))
    (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) (T : ℕ) :
    condParamDist (aomTraj η β_sched ε f init S) (aomTraj η β_sched ε f init S') 0 T ≤
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc 0 T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  rw [condParamDist_def, zeroParamDistEvent_zero_eq_zeroStateDistEvent, ← stateCondParamDist_def]
  exact stateCondParamDist_le_sum hn hf init hS hbnd hlam hc hη hβ hα (Nat.zero_le T)

/-- Unrolled bound on `condParamDist` at `t₀ = 1` for `1 ≤ T` when `0 < c`, `0 ≤ init.2`, and
`0 < ε`. -/
theorem condParamDist_one_le_sum {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) (hc : 0 < c) (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 < ε)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    condParamDist (aomTraj η β_sched ε f init S) (aomTraj η β_sched ε f init S') 1 T ≤
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ∑ t ∈ Finset.Ioc 1 T, Real.exp (constD2 n L μ * ∑ k ∈ Finset.Ioc t T, α_sched k) *
          ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (1 / (t : ℝ) * (c * constY μ lam1 ε) + α_sched t * constZ μ) := by
  obtain ⟨hα0, hα1⟩ := hα 1 le_rfl
  have hev := zeroParamDistEvent_one_eq_zeroStateDistEvent η β_sched f init S S'
    (by rw [hη 1 le_rfl]; simp [hc.ne']) (by rw [hβ 1 le_rfl]; linarith)
    (by rw [hβ 1 le_rfl]; linarith) hinit hε
  rw [condParamDist_def, hev, ← stateCondParamDist_def]
  exact stateCondParamDist_le_sum hn hf init hS hbnd hlam hc.le hη hβ hα hT

end UnrolledRecurrence

/-! ### Constant-momentum loss-stability bound (Corollary 1) -/

section ConstBetaCorollary

variable {Z : Type*} {d : ℕ}

/-- Loss-stability bound for adaptive optimization without first-moment momentum (`α_t = 0`) under
step size $\eta_t = c / t$ and constant second-moment parameter $\beta_t = \beta \in [0, 1]$. -/
theorem integral_abs_loss_sub_le_adam_const_beta {n : ℕ} (hn : 0 < n) {η β_sched : ℕ → ℝ}
    {ε c β : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ T : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) (hc : 0 < c)
    (hD1 : 0 < constD1 n L μ lam1 ε) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ_sched : ∀ t, 1 ≤ t → β_sched t = β) (z : Z) :
    (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
        f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        (μ / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2) +
            (1 - β) * constD2 n L μ * (T : ℝ)) *
          (T : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
          (constY μ lam1 ε / Real.sqrt (constD1 n L μ lam1 ε) + (1 - β) * constZ μ *
            ∑ t ∈ Finset.Ioc t₀ T, 1 / (t : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε))) := by
  let D1 := constD1 n L μ lam1 ε; let D2 := constD2 n L μ
  let Y := constY μ lam1 ε; let Zc := constZ μ; let p := c * Real.sqrt D1
  have hsqD1_pos : 0 < Real.sqrt D1 := Real.sqrt_pos.mpr hD1
  have hp_pos : 0 < p := mul_pos hc hsqD1_pos
  have hD2_nn : 0 ≤ D2 := (constD2_pos n L μ).le
  have hY_nn : 0 ≤ Y := div_nonneg (mul_nonneg zero_le_two hf_lip.1) (Real.sqrt_nonneg _)
  have hZ_nn : 0 ≤ Zc := constZ_nonneg μ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (ht₀.trans ht₀T)
  have hlem2 := integral_abs_loss_sub_le_stateCondParamDist hn η β_sched ε hf_lip hf_bdd
    init hS t₀ T z
  have hthm4 := stateCondParamDist_le_sum (α_sched := fun _ ↦ 1 - β) hn hf_lip init hS hbnd
    hlam hc.le hη (fun t ht ↦ by rw [hβ_sched t ht]; ring)
    (fun _ _ ↦ ⟨sub_nonneg.mpr hβ1, by linarith⟩) ht₀T
  have hpt : ∀ t ∈ Finset.Ioc t₀ T, Real.exp (D2 * ∑ _k ∈ Finset.Ioc t T, (1 - β)) *
        ((T : ℝ) / (t : ℝ)) ^ p * (1 / (t : ℝ) * (c * Y) + (1 - β) * Zc) ≤
      Real.exp ((1 - β) * D2 * (T : ℝ)) * (T : ℝ) ^ p *
        (c * Y * (t : ℝ) ^ (-p - 1) + (1 - β) * Zc * (1 / (t : ℝ) ^ p)) := by
    intro t ht
    obtain ⟨ht₀_lt, _⟩ := Finset.mem_Ioc.mp ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht₀_lt
    have hcard : ((Finset.Ioc t T).card : ℝ) ≤ (T : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le T t
    have hexp_le : Real.exp (D2 * ∑ _k ∈ Finset.Ioc t T, (1 - β)) ≤
        Real.exp ((1 - β) * D2 * (T : ℝ)) := Real.exp_le_exp.mpr <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hcard (mul_nonneg (sub_nonneg.mpr hβ1) hD2_nn)]
    have hrpow_t : (1 / (t : ℝ) ^ p) * (1 / (t : ℝ)) = (t : ℝ) ^ (-p - 1) := by
      have h1 : (t : ℝ) ^ p * (t : ℝ) = (t : ℝ) ^ (p + 1) := by
        rw [Real.rpow_add ht_pos p 1, Real.rpow_one]
      rw [one_div_mul_one_div_rev, mul_comm (t : ℝ), h1, one_div, ← Real.rpow_neg ht_pos.le,
        show -(p + 1) = -p - 1 by ring]
    have hfac_nn : 0 ≤ ((T : ℝ) / (t : ℝ)) ^ p * (1 / (t : ℝ) * (c * Y) + (1 - β) * Zc) :=
      mul_nonneg (by positivity) (add_nonneg (by positivity)
        (mul_nonneg (sub_nonneg.mpr hβ1) hZ_nn))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right hexp_le hfac_nn).trans_eq ?_
    rw [Real.div_rpow hT_pos.le ht_pos.le, div_eq_mul_one_div, ← hrpow_t]; ring
  have hsum1 := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  have ht₀_ge1 : (1 : ℝ) ≤ (t₀ : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast ht₀) hp_pos.le
  have hrpow_sum : c * Y * (∑ t ∈ Finset.Ioc t₀ T, (t : ℝ) ^ (-p - 1)) ≤ Y / Real.sqrt D1 := by
    have h1 := (sum_Ioc_rpow_neg_succ_le hp_pos ht₀ T).trans
      (div_le_div_of_nonneg_left zero_le_one hp_pos (by nlinarith) : _ ≤ 1 / p)
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le hY_nn)).trans_eq
      (by dsimp [p]; field_simp [hc.ne', hsqD1_pos.ne'])
  have hsum_bound := hsum1.trans
    (mul_le_mul_of_nonneg_left (add_le_add hrpow_sum le_rfl) (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hthm4 hf_lip.1
  have h2 := mul_le_mul_of_nonneg_left hsum_bound
    (mul_nonneg hf_lip.1 (mul_nonneg (by positivity) (Real.exp_pos _).le) :
      0 ≤ μ * ((1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2))))
  have hrew : μ * ((1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2))) *
        (Real.exp ((1 - β) * D2 * (T : ℝ)) * (T : ℝ) ^ p *
          (Y / Real.sqrt D1 + (1 - β) * Zc * ∑ t ∈ Finset.Ioc t₀ T, 1 / (t : ℝ) ^ p)) =
      (μ / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2) + (1 - β) * D2 * (T : ℝ)) *
        (T : ℝ) ^ p *
        (Y / Real.sqrt D1 + (1 - β) * Zc * ∑ t ∈ Finset.Ioc t₀ T, 1 / (t : ℝ) ^ p) := by
    rw [Real.exp_add]; ring
  linarith

end ConstBetaCorollary

/-! ### Decaying-momentum parameter and loss stability bounds (Corollary 2 & Appendix G) -/

section DecayingAlphaCorollary

variable {Z : Type*} {d : ℕ}

/-- Polynomial conditional parameter-deviation bound given `noHitEvent iStar t₀` under step size
$\eta_t = c / t$ and decaying second-moment weight $\alpha_t \le \alpha / t$ (`1 ≤ t₀ ≤ T`). -/
theorem noHitCondParamDist_le_decaying_alpha {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ}
    {ε c α : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ T : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) :
    noHitCondParamDist (aomTraj η β_sched ε f init S) (aomTraj η β_sched ε f init S')
        iStar t₀ T ≤
      (1 / (n : ℝ)) * (c * constY μ lam1 ε + α * constZ μ) *
        Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
        ((T : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ) /
          (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)) *
        (1 / (t₀ : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)) := by
  let D1 := constD1 n L μ lam1 ε; let D2 := constD2 n L μ
  let Y := constY μ lam1 ε; let Zc := constZ μ; let A := c * Real.sqrt D1 + α * D2
  have hD2_nn : 0 ≤ D2 := (constD2_pos n L μ).le
  have hY_nn : 0 ≤ Y := div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_pos.mpr hlam).le
  have hZ_nn : 0 ≤ Zc := constZ_nonneg μ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (ht₀.trans ht₀T)
  have hthm4 := noHitCondParamDist_le_sum hn hf init hS hbnd hlam hc hη hβ
    (fun t ht ↦ ⟨(hα t ht).1, (hα t ht).2.1⟩) ht₀T
  have hpt : ∀ t ∈ Finset.Ioc t₀ T, Real.exp (D2 * ∑ k ∈ Finset.Ioc t T, α_sched k) *
        ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt D1) * (1 / (t : ℝ) * (c * Y) + α_sched t * Zc) ≤
      (c * Y + α * Zc) * (T : ℝ) ^ A * (t : ℝ) ^ (-A - 1) := by
    intro t ht
    obtain ⟨ht₀_lt, ht_le⟩ := Finset.mem_Ioc.mp ht
    have ht1 : 1 ≤ t := ht₀.trans (Nat.le_of_lt ht₀_lt)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hdiv_pos : 0 < (T : ℝ) / (t : ℝ) := div_pos hT_pos ht_pos
    have hαt_nn : 0 ≤ α_sched t := (hα t ht1).1
    have hsum_α : (∑ k ∈ Finset.Ioc t T, α_sched k) ≤ α * Real.log ((T : ℝ) / (t : ℝ)) :=
      calc (∑ k ∈ Finset.Ioc t T, α_sched k)
        _ ≤ ∑ k ∈ Finset.Ioc t T, α * (1 / (k : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
            rw [mul_one_div]; exact (hα k (ht1.trans (Nat.le_of_lt (Finset.mem_Ioc.mp hk).1))).2.2
        _ = α * ∑ k ∈ Finset.Ioc t T, 1 / (k : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ α * Real.log ((T : ℝ) / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log ht1 ht_le) hα_nn
    have hexp_le : Real.exp (D2 * ∑ k ∈ Finset.Ioc t T, α_sched k) ≤
        ((T : ℝ) / (t : ℝ)) ^ (α * D2) := by
      rw [Real.rpow_def_of_pos hdiv_pos]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsum_α hD2_nn])
    have hnoise : 1 / (t : ℝ) * (c * Y) + α_sched t * Zc ≤ (c * Y + α * Zc) * (1 / (t : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right (hα t ht1).2.2 hZ_nn
      linarith [show α / (t : ℝ) * Zc = α * Zc * (1 / (t : ℝ)) by ring]
    have hrpow_id : ((T : ℝ) / (t : ℝ)) ^ A * (1 / (t : ℝ)) =
        (T : ℝ) ^ A * (t : ℝ) ^ (-A - 1) := by
      have h1 : (t : ℝ) ^ A * (t : ℝ) = (t : ℝ) ^ (A + 1) := by
        rw [Real.rpow_add ht_pos A 1, Real.rpow_one]
      rw [Real.div_rpow hT_pos.le ht_pos.le, div_eq_mul_inv, one_div, mul_assoc, ← mul_inv, h1,
        ← Real.rpow_neg ht_pos.le, show -(A + 1) = -A - 1 by ring]
    have hfac1 := mul_le_mul_of_nonneg_right hexp_le
      (Real.rpow_nonneg hdiv_pos.le (c * Real.sqrt D1))
    refine (mul_le_mul hfac1 hnoise (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hdiv_pos, add_comm (α * D2),
      show ((T : ℝ) / (t : ℝ)) ^ A * ((c * Y + α * Zc) * (1 / (t : ℝ))) =
        (c * Y + α * Zc) * (((T : ℝ) / (t : ℝ)) ^ A * (1 / (t : ℝ))) by ring, hrpow_id]; ring
  have hA' : 0 < A := hA
  have hsum : (∑ t ∈ Finset.Ioc t₀ T, Real.exp (D2 * ∑ k ∈ Finset.Ioc t T, α_sched k) *
        ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt D1) * (1 / (t : ℝ) * (c * Y) + α_sched t * Zc)) ≤
      (c * Y + α * Zc) * ((T : ℝ) ^ A / A) * (1 / (t₀ : ℝ) ^ A) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_succ_le hA' ht₀ T)
      (by positivity)).trans_eq ?_
    rw [one_div (A * (t₀ : ℝ) ^ A), mul_inv]; ring
  exact hthm4.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

/-- Polynomial loss-stability bound under step size $\eta_t = c / t$ and decaying second-moment
weight $\alpha_t \le \alpha / t$, valid for every horizon $T \in \mathbb{N}$ and any integer
threshold $t_0 \ge 1$ without requiring $t_0 \le T$. -/
theorem integral_abs_loss_sub_le_decaying_alpha {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ}
    {ε c α : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (T : ℕ) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) (z : Z) :
    (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
        f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n) ≤
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
        (μ / (n : ℝ)) * (c * constY μ lam1 ε + α * constZ μ) *
          Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
          ((T : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ) /
            (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)) *
          (1 / (t₀ : ℝ) ^ (c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ)) := by
  have hlem2 := integral_abs_loss_sub_le_noHitCondParamDist hn η β_sched ε hf_lip hf_bdd
    init S S' iStar t₀ T z
  by_cases hTt₀ : T ≤ t₀
  · have hzero : noHitCondParamDist (aomTraj η β_sched ε f init S)
        (aomTraj η β_sched ε f init S') iStar t₀ T = 0 := by
      rw [noHitCondParamDist_def]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        ((ae_cond_mem (dependsOnPrefix_mem_noHitEvent iStar t₀).measurableSet).mono fun ω hω ↦ ?_)
        ).trans (integral_zero _ _)
      simp [paramDist_def, aomTraj_eq_of_mem_noHitEvent η β_sched ε f init hS hω T hTt₀]
    rw [hzero, mul_zero, add_zero] at hlem2
    have hμ_nn : 0 ≤ μ := hf_lip.1
    have hY_nn : 0 ≤ constY μ lam1 ε :=
      div_nonneg (mul_nonneg zero_le_two hμ_nn) (Real.sqrt_pos.mpr hlam).le
    have hZ_nn : 0 ≤ constZ μ := constZ_nonneg μ
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀
    exact hlem2.trans (le_add_of_nonneg_right (by positivity))
  · have hmul := mul_le_mul_of_nonneg_left
      (noHitCondParamDist_le_decaying_alpha hn hf_lip init hS hbnd hlam ht₀
        (Nat.le_of_not_ge hTt₀) hc hα_nn hA hη hβ hα) hf_lip.1
    exact hlem2.trans (add_le_add le_rfl (hmul.trans_eq (by ring)))

end DecayingAlphaCorollary

/-! ### Sublinear stability optimization and generalization (Corollary 3 & Appendix H) -/

section SublinearOptimization

variable {Z : Type*} {d : ℕ}

/-- Combined polynomial growth exponent $A = c\sqrt{D_1} + \alpha D_2$ under a decaying
second-moment schedule. -/
noncomputable def adagradConstA (n : ℕ) (L μ lam1 ε c α : ℝ) : ℝ :=
  c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ

/-- Unfolding identity for `adagradConstA`. -/
theorem adagradConstA_def (n : ℕ) (L μ lam1 ε c α : ℝ) :
    adagradConstA n L μ lam1 ε c α =
      c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ := rfl

/-- Prefactor $B = \mu (c Y + \alpha Z) \exp(\gamma c^2 D_1 / 2) / A$ in the decaying-schedule
loss-stability trade-off. -/
noncomputable def adagradConstB (n : ℕ) (L μ lam1 ε c α : ℝ) : ℝ :=
  μ * (c * constY μ lam1 ε + α * constZ μ) *
    Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) / adagradConstA n L μ lam1 ε c α

/-- Unfolding identity for `adagradConstB`. -/
theorem adagradConstB_def (n : ℕ) (L μ lam1 ε c α : ℝ) :
    adagradConstB n L μ lam1 ε c α = μ * (c * constY μ lam1 ε + α * constZ μ) *
      Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) /
      adagradConstA n L μ lam1 ε c α := rfl

/-- Strict positivity of `adagradConstB` when $\mu > 0$, $\mathrm{lam1} + \epsilon > 0$,
$A > 0$, and at least one of $c, \alpha$ is positive. -/
theorem adagradConstB_pos {n : ℕ} {L μ lam1 ε c α : ℝ} (hμ : 0 < μ) (hlam : 0 < lam1 + ε)
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hcα : 0 < c ∨ 0 < α) (hA : 0 < adagradConstA n L μ lam1 ε c α) :
    0 < adagradConstB n L μ lam1 ε c α := by
  have hY_pos : 0 < constY μ lam1 ε := div_pos (by positivity) (Real.sqrt_pos.mpr hlam)
  have hZ_pos : 0 < constZ μ := constZ_pos hμ
  have hlin_pos : 0 < c * constY μ lam1 ε + α * constZ μ := by
    rcases hcα with hc_pos | hα_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos hc_pos hY_pos) (mul_nonneg hα hZ_pos.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc hY_pos.le) (mul_pos hα_pos hZ_pos)
  rw [adagradConstB_def]; positivity

private lemma rpow_div_opt_eq {q A T_real : ℝ} (hq : 0 < q) (hA : 0 < A) (hT : 0 < T_real) :
    (T_real / (q ^ (1 / (A + 1)) * T_real ^ (A / (A + 1)))) ^ A =
      T_real ^ (A / (A + 1)) / q ^ (A / (A + 1)) := by
  have hA1 : 0 < A + 1 := by linarith
  let r₁ := 1 / (A + 1); let r₂ := A / (A + 1)
  have hr_sum : r₁ + r₂ = 1 := by dsimp [r₁, r₂]; field_simp [hA1.ne']; ring
  have hdiv : T_real / (q ^ r₁ * T_real ^ r₂) = T_real ^ r₁ / q ^ r₁ := by
    have hT_split : T_real ^ r₁ * T_real ^ r₂ = T_real := by
      rw [← Real.rpow_add hT, hr_sum, Real.rpow_one]
    calc T_real / (q ^ r₁ * T_real ^ r₂)
      _ = (T_real ^ r₁ * T_real ^ r₂) / (q ^ r₁ * T_real ^ r₂) := by rw [hT_split]
      _ = T_real ^ r₁ / q ^ r₁ := by
          field_simp [(Real.rpow_pos_of_pos hT r₂).ne', (Real.rpow_pos_of_pos hq r₁).ne']
  rw [hdiv, Real.div_rpow (Real.rpow_nonneg hT.le r₁) (Real.rpow_nonneg hq.le r₁),
    ← Real.rpow_mul hT.le, ← Real.rpow_mul hq.le, show r₁ * A = r₂ by dsimp [r₁, r₂]; ring]

/-- Exact value of the continuous stability trade-off $2 M x + B (T_{\mathrm{real}} / x)^A$ at the
stationary point $x^* = (A B / (2 M))^{1 / (A + 1)} T_{\mathrm{real}}^{A / (A + 1)}$. -/
theorem adagrad_tradeoff_eq_at_opt {M A B T_real : ℝ} (hM : 0 < M) (hA : 0 < A) (hB : 0 < B)
    (hT : 0 < T_real) :
    let xStar := (A * B / (2 * M)) ^ (1 / (A + 1)) * T_real ^ (A / (A + 1))
    2 * M * xStar + B * (T_real / xStar) ^ A =
      (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
        B / (A * B / (2 * M)) ^ (A / (A + 1))) * T_real ^ (A / (A + 1)) := by
  intro xStar; dsimp [xStar]; rw [rpow_div_opt_eq (by positivity) hA hT]; ring

/-- Global optimality of $x^* = (A B / (2 M))^{1 / (A + 1)} T_{\mathrm{real}}^{A / (A + 1)}$ for
the continuous trade-off $x \mapsto 2 M x + B (T_{\mathrm{real}} / x)^A$ over $x > 0$. -/
theorem adagrad_tradeoff_min_le {M A B T_real x : ℝ} (hM : 0 < M) (hA : 0 < A) (hB : 0 < B)
    (hT : 0 < T_real) (hx : 0 < x) :
    (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
        B / (A * B / (2 * M)) ^ (A / (A + 1))) * T_real ^ (A / (A + 1)) ≤
      2 * M * x + B * (T_real / x) ^ A := by
  let q := A * B / (2 * M); have hq : 0 < q := by dsimp [q]; positivity
  have hA1 : 0 < A + 1 := by linarith
  let r₁ := 1 / (A + 1); let r₂ := A / (A + 1); let xStar := q ^ r₁ * T_real ^ r₂
  have hxStar : 0 < xStar := mul_pos (Real.rpow_pos_of_pos hq r₁) (Real.rpow_pos_of_pos hT r₂)
  rw [← adagrad_tradeoff_eq_at_opt hM hA hB hT]
  let u := 2 * M * xStar; let v := B * (T_real / xStar) ^ A
  have hv_pos : 0 < v := mul_pos hB (Real.rpow_pos_of_pos (div_pos hT hxStar) A)
  have huv : u = A * v := by
    have hq_split : q = q ^ r₁ * q ^ r₂ := by
      rw [← Real.rpow_add hq, show r₁ + r₂ = 1 by dsimp [r₁, r₂]; field_simp [hA1.ne']; ring,
        Real.rpow_one]
    have hAB : A * B = 2 * M * (q ^ r₁ * q ^ r₂) := by
      rw [← hq_split]; dsimp [q]; field_simp [hM.ne']
    dsimp [u, v, xStar]; rw [rpow_div_opt_eq hq hA hT]
    calc 2 * M * (q ^ r₁ * T_real ^ r₂)
      _ = (2 * M * (q ^ r₁ * q ^ r₂)) * T_real ^ r₂ / q ^ r₂ := by
          field_simp [(Real.rpow_pos_of_pos hq r₂).ne']
      _ = A * (B * (T_real ^ r₂ / q ^ r₂)) := by rw [← hAB]; ring
  let s := x / xStar; have hs_pos : 0 < s := div_pos hx hxStar
  have hx_eq : 2 * M * x = u * s := by dsimp [u, s]; field_simp [hxStar.ne']
  have hv_eq : B * (T_real / x) ^ A = v * s ^ (-A) := by
    have h1 : T_real / x = (T_real / xStar) * s⁻¹ := by dsimp [s]; field_simp [hx.ne', hxStar.ne']
    rw [h1, Real.mul_rpow (div_nonneg hT.le hxStar.le) (inv_nonneg.mpr hs_pos.le),
      Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]; dsimp [v]; ring
  have hamgm : A + 1 ≤ A * s + s ^ (-A) := by
    let w := Real.log s
    have hw1 : w + 1 ≤ s := by simpa [w, Real.exp_log hs_pos] using Real.add_one_le_exp w
    have hw2 : 1 - A * w ≤ s ^ (-A) := by
      have hexp : Real.exp (-A * w) = s ^ (-A) := by
        rw [Real.rpow_def_of_pos hs_pos, show Real.log s * (-A) = -A * w by dsimp [w]; ring]
      linarith [Real.add_one_le_exp (-A * w)]
    nlinarith [mul_le_mul_of_nonneg_left hw1 hA.le]
  change u + v ≤ 2 * M * x + B * (T_real / x) ^ A
  rw [hx_eq, hv_eq, huv]; nlinarith [mul_le_mul_of_nonneg_left hamgm hv_pos.le]

/-- Sublinear discrete-$t_0$ loss-stability bound for adaptive optimization under step size
$\eta_t = c / t$ and decaying second-moment weight $\alpha_t \le \alpha / t$ (`1 ≤ T`), choosing
$t_0 = \lceil x^* \rceil$ to balance the two-part stability trade-off up to $2M / n$. -/
theorem integral_abs_loss_sub_le_adagrad_sublinear {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ}
    {ε c α : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {T : ℕ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < adagradConstA n L μ lam1 ε c α) (hB : 0 < adagradConstB n L μ lam1 ε c α)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) (z : Z) :
    let A := adagradConstA n L μ lam1 ε c α; let B := adagradConstB n L μ lam1 ε c α
    (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
        f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n) ≤
      2 * M / (n : ℝ) + (1 / (n : ℝ)) *
        (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
        (T : ℝ) ^ (A / (A + 1)) := by
  intro A B
  have hM : 0 < M := hf_bdd.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let xStar := (A * B / (2 * M)) ^ (1 / (A + 1)) * (T : ℝ) ^ (A / (A + 1))
  have hxStar_pos : 0 < xStar := by dsimp [xStar]; positivity
  let t₀ : ℕ := Nat.ceil xStar
  have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr hxStar_pos
  have hx_le_t₀ : xStar ≤ (t₀ : ℝ) := Nat.le_ceil xStar
  have ht₀_le : (t₀ : ℝ) ≤ xStar + 1 := (Nat.ceil_lt_add_one hxStar_pos.le).le
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := hxStar_pos.trans_le hx_le_t₀
  have hcor2 := integral_abs_loss_sub_le_decaying_alpha hn hf_lip hf_bdd init hS hbnd hlam
    ht₀ T hc hα_nn hA hη hβ hα z
  have hrpow_le : ((T : ℝ) / (t₀ : ℝ)) ^ A ≤ ((T : ℝ) / xStar) ^ A :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hT_pos.le hxStar_pos hx_le_t₀) hA.le
  have hcor2_le : (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
        f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n) ≤
      (1 / (n : ℝ)) * (2 * M * (t₀ : ℝ) + B * ((T : ℝ) / (t₀ : ℝ)) ^ A) :=
    hcor2.trans_eq <| by
      rw [Real.div_rpow hT_pos.le ht₀_pos.le]; dsimp [A, B, adagradConstA, adagradConstB]; ring
  calc (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
          f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n)
    _ ≤ (1 / (n : ℝ)) * (2 * M * (xStar + 1) + B * ((T : ℝ) / xStar) ^ A) :=
        hcor2_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ht₀_le (by positivity))
            (mul_le_mul_of_nonneg_left hrpow_le hB.le)) (by positivity))
    _ = 2 * M / (n : ℝ) + (1 / (n : ℝ)) * (2 * M * xStar + B * ((T : ℝ) / xStar) ^ A) := by ring
    _ = 2 * M / (n : ℝ) + (1 / (n : ℝ)) *
          (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
          (T : ℝ) ^ (A / (A + 1)) := by rw [adagrad_tradeoff_eq_at_opt hM hA hB hT_pos]; ring

/-- Pure $O(T^{A / (A + 1)} / n)$ sublinear loss-stability bound with prefactor $4 M$ in the
asymptotic regime $1 \le (A B / (2 M))^{1 / (A + 1)} T^{A / (A + 1)}$. -/
theorem integral_abs_loss_sub_le_adagrad_sublinear_pure {n : ℕ} (hn : 0 < n)
    {η β_sched α_sched : ℕ → ℝ} {ε c α : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ L M lam1 lam2 : ℝ} (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z}
    {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {T : ℕ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < adagradConstA n L μ lam1 ε c α) (hB : 0 < adagradConstB n L μ lam1 ε c α)
    (hxStar : 1 ≤ (adagradConstA n L μ lam1 ε c α * adagradConstB n L μ lam1 ε c α / (2 * M)) ^
        (1 / (adagradConstA n L μ lam1 ε c α + 1)) *
        (T : ℝ) ^ (adagradConstA n L μ lam1 ε c α / (adagradConstA n L μ lam1 ε c α + 1)))
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) (z : Z) :
    let A := adagradConstA n L μ lam1 ε c α; let B := adagradConstB n L μ lam1 ε c α
    (∫ ω, |f (aomTraj η β_sched ε f init S ω T).1 z -
        f (aomTraj η β_sched ε f init S' ω T).1 z| ∂aomIndexMeasure n) ≤
      (1 / (n : ℝ)) *
        (4 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
        (T : ℝ) ^ (A / (A + 1)) := by
  intro A B
  have hsub := integral_abs_loss_sub_le_adagrad_sublinear hn hf_lip hf_bdd init hS hbnd hlam hT
    hc hα_nn hA hB hη hβ hα z
  have h2M_le : 2 * M / (n : ℝ) ≤
      (1 / (n : ℝ)) * (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1))) * (T : ℝ) ^ (A / (A + 1)) :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith [hf_bdd.1]) hxStar)
      (Nat.cast_nonneg n)).trans_eq (by ring)
  linarith [hsub, h2M_le]

/-- Uniform stability in expectation of `aomTraj` over `aomIndexMeasure n` at the sublinear
$O(T^{A / (A + 1)} / n)$ rate under decaying second-moment weights. -/
theorem isUniformlyStableInExpectation_aomTraj_adagrad {n : ℕ} (hn : 0 < n)
    {η β_sched α_sched : ℕ → ℝ} {ε c α : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ L M lam1 lam2 : ℝ} (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hbnd : ∀ S S' : Fin n → Z, HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {T : ℕ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < adagradConstA n L μ lam1 ε c α) (hB : 0 < adagradConstB n L μ lam1 ε c α)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) :
    let A := adagradConstA n L μ lam1 ε c α; let B := adagradConstB n L μ lam1 ε c α
    IsUniformlyStableInExpectation (aomIndexMeasure n) f
      (2 * M / (n : ℝ) + (1 / (n : ℝ)) *
        (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
        (T : ℝ) ^ (A / (A + 1)))
      (fun ω S ↦ (aomTraj η β_sched ε f init S ω T).1) :=
  fun S k z' z ↦ integral_abs_loss_sub_le_adagrad_sublinear hn hf_lip hf_bdd init
    (fun _ hjk ↦ (Function.update_of_ne hjk z' S).symm) (hbnd S (Function.update S k z'))
    hlam hT hc hα_nn hA hB hη hβ hα z

/-- Expected generalization error bound for `aomTraj` over `aomIndexMeasure n` and i.i.d. sample
law `sampleMeasure P n` at the sublinear $O(T^{A / (A + 1)} / n)$ rate. -/
theorem abs_expectedGenError_aomTraj_adagrad_le [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hbnd : ∀ S S' : Fin n → Z, HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {T : ℕ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < adagradConstA n L μ lam1 ε c α) (hB : 0 < adagradConstB n L μ lam1 ε c α)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ))
    (hf_joint : Integrable
      (fun q : (ℕ → Fin n) × ((Fin n → Z) × Z) ↦ f (aomTraj η β_sched ε f init q.2.1 q.1 T).1 q.2.2)
      ((aomIndexMeasure n).prod ((sampleMeasure P n).prod P)))
    (hf_emp_joint : ∀ k : Fin n, Integrable
      (fun q : (ℕ → Fin n) × (Fin n → Z) ↦ f (aomTraj η β_sched ε f init q.2 q.1 T).1 (q.2 k))
      ((aomIndexMeasure n).prod (sampleMeasure P n))) :
    let A := adagradConstA n L μ lam1 ε c α; let B := adagradConstB n L μ lam1 ε c α
    |∫ ω, expectedGenError P f (fun S ↦ (aomTraj η β_sched ε f init S ω T).1)
        ∂aomIndexMeasure n| ≤
      2 * M / (n : ℝ) + (1 / (n : ℝ)) *
        (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
        (T : ℝ) ^ (A / (A + 1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact abs_expectedGenError_le_of_isUniformlyStableInExpectation (aomIndexMeasure n) P hn
    (isUniformlyStableInExpectation_aomTraj_adagrad hn hf_lip hf_bdd init hbnd hlam hT hc hα_nn
      hA hB hη hβ hα) hf_joint hf_emp_joint

private lemma measurable_aomStep [MeasurableSpace Z] (ηt βt ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1)) :
    Measurable (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      aomStep ηt βt ε f p.1 p.2) := by
  let gfn := fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    gradient (fun y ↦ f y p.1) p.2.1
  have hg : Measurable gfn :=
    hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_snd) measurable_fst)
  let vfn := fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    βt • p.2.2 + (1 - βt) • vecSq (gfn p)
  have hvNext : Measurable vfn := by
    have heq : vfn = fun p ↦ WithLp.toLp 2 (fun j : Fin d ↦
        βt * p.2.2.ofLp j + (1 - βt) * ((gfn p).ofLp j) ^ 2) := by
      funext p; ext j; simp [vfn, vecSq_ofLp]
    rw [heq]; exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  have hxNext : Measurable (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      p.2.1 - ηt • vecAdaptiveDir ε (gfn p) (vfn p)) := by
    have heq : (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        p.2.1 - ηt • vecAdaptiveDir ε (gfn p) (vfn p)) =
      fun p ↦ WithLp.toLp 2 (fun j : Fin d ↦ p.2.1.ofLp j -
        ηt * ((gfn p).ofLp j / Real.sqrt ((vfn p).ofLp j + ε))) := by
      funext p; ext j; simp [vecAdaptiveDir_ofLp]
    rw [heq]; exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  exact Measurable.prodMk hxNext hvNext

private lemma measurable_aomTraj [MeasurableSpace Z] {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1))
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦ aomTraj η β ε f init q.2 q.1 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have heval : Measurable (fun p : Fin n × (Fin n → Z) ↦ p.2 p.1) :=
      measurable_from_prod_countable_right fun i : Fin n ↦ measurable_pi_apply i
    have hidx : Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦ q.2 (q.1 t)) :=
      heval.comp (Measurable.prodMk ((measurable_pi_apply t).comp measurable_fst) measurable_snd)
    exact (measurable_aomStep (η (t + 1)) (β (t + 1)) ε hg_meas).comp
      (Measurable.prodMk hidx ih)

/-- End-to-end expected generalization error bound for `aomTraj` over `aomIndexMeasure n` and
i.i.d. sample law `sampleMeasure P n` at the sublinear $O(T^{A / (A + 1)} / n)$ rate under
bounded measurable loss and measurable gradient. -/
theorem abs_expectedGenError_aomTraj_adagrad_le_of_isBoundedLoss [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {η β_sched α_sched : ℕ → ℝ} {ε c α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf_lip : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1))
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hbnd : ∀ S S' : Fin n → Z, HasSecondMomentBounds (aomTraj η β_sched ε f init S)
      (aomTraj η β_sched ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {T : ℕ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hα_nn : 0 ≤ α)
    (hA : 0 < adagradConstA n L μ lam1 ε c α) (hB : 0 < adagradConstB n L μ lam1 ε c α)
    (hη : ∀ t, 1 ≤ t → η t = c / (t : ℝ)) (hβ : ∀ t, 1 ≤ t → β_sched t = 1 - α_sched t)
    (hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ α / (t : ℝ)) :
    let A := adagradConstA n L μ lam1 ε c α; let B := adagradConstB n L μ lam1 ε c α
    |∫ ω, expectedGenError P f (fun S ↦ (aomTraj η β_sched ε f init S ω T).1)
        ∂aomIndexMeasure n| ≤
      2 * M / (n : ℝ) + (1 / (n : ℝ)) *
        (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) + B / (A * B / (2 * M)) ^ (A / (A + 1))) *
        (T : ℝ) ^ (A / (A + 1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have htraj_meas : Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦
      (aomTraj η β_sched ε f init q.2 q.1 T).1) :=
    measurable_fst.comp (measurable_aomTraj η β_sched ε hg_meas init T)
  have hf_joint_meas : Measurable (fun q : (ℕ → Fin n) × ((Fin n → Z) × Z) ↦
      f (aomTraj η β_sched ε f init q.2.1 q.1 T).1 q.2.2) :=
    hf_meas.comp (Measurable.prodMk
      (htraj_meas.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd))
  have hf_emp_meas : ∀ k : Fin n, Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦
      f (aomTraj η β_sched ε f init q.2 q.1 T).1 (q.2 k)) := fun k ↦
    hf_meas.comp (Measurable.prodMk htraj_meas ((measurable_pi_apply k).comp measurable_snd))
  refine abs_expectedGenError_aomTraj_adagrad_le P hn hf_lip hf_bdd init hbnd hlam hT hc hα_nn
    hA hB hη hβ hα ⟨hf_joint_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd.2 _ _)⟩
    fun k ↦ ⟨(hf_emp_meas k).aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd.2 _ _)⟩

end SublinearOptimization

/-! ### Intended-domain non-vacuity witness -/

section NonVacuityWitness

private noncomputable def witnessLoss (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  Real.sin (x.ofLp 0 + z)

private lemma hasGradientAt_witnessLoss (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ witnessLoss w z)
      (Real.cos (x.ofLp 0 + z) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_inner : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ w = w.ofLp 0 := fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0 + z)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀) x :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt (x := x)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        rw [InnerProductSpace.toDual_apply_apply, he₀_inner])).add_const z
  have hcomp := (Real.hasDerivAt_sin (x.ofLp 0 + z)).comp_hasFDerivAt x hlin
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hcomp

private lemma isSmoothLipschitzLoss_witnessLoss : IsSmoothLipschitzLoss witnessLoss 1 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  refine ⟨zero_le_one, zero_le_one, fun z x ↦ (hasGradientAt_witnessLoss x z).differentiableAt,
    fun z x y ↦ ?_, fun z x y ↦ ?_⟩
  · exact (Real.abs_sin_sub_sin_le _ _).trans
      ((by simp [PiLp.sub_apply] : |(x.ofLp 0 + z) - (y.ofLp 0 + z)| = |(x - y).ofLp 0|).trans_le
        (by simpa using PiLp.norm_apply_le (x - y) 0))
  · rw [(hasGradientAt_witnessLoss x z).gradient, (hasGradientAt_witnessLoss y z).gradient,
      ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact (Real.abs_cos_sub_cos_le _ _).trans
      ((by simp [PiLp.sub_apply] : |(x.ofLp 0 + z) - (y.ofLp 0 + z)| = |(x - y).ofLp 0|).trans_le
        (by simpa using PiLp.norm_apply_le (x - y) 0))

/-- Simultaneous inhabitation of a concrete smooth bounded non-constant loss on
`EuclideanSpace ℝ (Fin 2)` (`d = 2`, `n = 2`), distinct single-coordinate-differing samples
`S ≠ S'`, and the Adagrad step/momentum schedule $\eta_t = 1 / t$, $\beta_t = 1 - 1 / (2 t)$
satisfying every standing hypothesis and positivity guard of the parameter and uniform-stability
bounds. -/
theorem exists_adagrad_stability_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (init : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (S S' : Fin 2 → ℝ) (iStar : Fin 2) (η β_sched α_sched : ℕ → ℝ),
      (∃ x₁ x₂ z, f x₁ z ≠ f x₂ z) ∧ S ≠ S' ∧ DifferAtOne S S' iStar ∧
      IsSmoothLipschitzLoss f 1 1 ∧ IsBoundedLoss f 1 ∧ (∀ j : Fin 2, 0 ≤ init.2.ofLp j) ∧
      (∀ t, 1 ≤ t → η t = 1 / (t : ℝ)) ∧ (∀ t, 1 ≤ t → β_sched t = 1 - α_sched t) ∧
      (∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ (1 / 2 : ℝ) / (t : ℝ)) ∧
      (∀ S₀ S₁ : Fin 2 → ℝ, HasSecondMomentBounds (aomTraj η β_sched 1 f init S₀)
        (aomTraj η β_sched 1 f init S₁) 0 1) ∧
      0 < constD1 2 1 1 0 1 ∧ 0 < adagradConstA 2 1 1 0 1 1 (1 / 2) ∧
      0 < adagradConstB 2 1 1 0 1 1 (1 / 2) ∧
      ∀ T : ℕ, 1 ≤ T →
        let A := adagradConstA 2 1 1 0 1 1 (1 / 2); let B := adagradConstB 2 1 1 0 1 1 (1 / 2)
        IsUniformlyStableInExpectation (aomIndexMeasure 2) f
          (2 * 1 / (2 : ℝ) + (1 / (2 : ℝ)) *
            (2 * 1 * (A * B / (2 * 1)) ^ (1 / (A + 1)) + B / (A * B / (2 * 1)) ^ (A / (A + 1))) *
            (T : ℝ) ^ (A / (A + 1)))
          (fun ω S₀ ↦ (aomTraj η β_sched 1 f init S₀ ω T).1) := by
  let init : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, 0)
  let S : Fin 2 → ℝ := ![0, 0]; let S' : Fin 2 → ℝ := ![1, 0]
  let η : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
  let α_sched : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) / (t : ℝ)
  let β_sched : ℕ → ℝ := fun t ↦ 1 - α_sched t
  have hf_lip : IsSmoothLipschitzLoss witnessLoss 1 1 := isSmoothLipschitzLoss_witnessLoss
  have hf_bdd : IsBoundedLoss witnessLoss 1 :=
    ⟨zero_lt_one, fun x z ↦ Real.abs_sin_le_one (x.ofLp 0 + z)⟩
  have hnonconst : ∃ x₁ x₂ z, witnessLoss x₁ z ≠ witnessLoss x₂ z :=
    ⟨0, WithLp.toLp 2 ![Real.pi / 2, 0], 0, by simp [witnessLoss]⟩
  have hSne : S ≠ S' := fun h ↦ by have h0 := congrFun h 0; norm_num [S, S'] at h0
  have hdiff : DifferAtOne S S' 0 := fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  have hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ (1 / 2 : ℝ) / (t : ℝ) := by
    intro t ht
    exact ⟨by dsimp [α_sched]; positivity,
      (div_le_self (by norm_num) (by exact_mod_cast ht)).trans (by norm_num), le_rfl⟩
  have hβ_bnd : ∀ t, 1 ≤ t → 0 ≤ β_sched t ∧ β_sched t ≤ 1 := fun t ht ↦
    ⟨by dsimp [β_sched]; linarith [(hα t ht).2.1], by dsimp [β_sched]; linarith [(hα t ht).1]⟩
  have hbnd : ∀ S₀ S₁ : Fin 2 → ℝ, HasSecondMomentBounds (aomTraj η β_sched 1 witnessLoss init S₀)
      (aomTraj η β_sched 1 witnessLoss init S₁) 0 1 := fun S₀ S₁ ↦ by
    simpa using hasSecondMomentBounds_aomTraj_zero η β_sched 1 hf_lip (le_rfl : (0 : ℝ) ≤ 0)
      (init := init) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hβ_bnd S₀ S₁
  have hD1_pos : 0 < constD1 2 1 1 0 1 := by
    have hU_pos : 0 < constU 2 1 1 0 1 :=
      mul_pos (mul_pos (by norm_num) (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))))
        (by norm_num)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hU_pos) (sq_nonneg _)
  have hA_pos : 0 < adagradConstA 2 1 1 0 1 1 (1 / 2) := by
    rw [adagradConstA_def]
    have hsq := Real.sqrt_pos.mpr hD1_pos; have hD2 := constD2_pos 2 1 1
    positivity
  have hB_pos : 0 < adagradConstB 2 1 1 0 1 1 (1 / 2) :=
    adagradConstB_pos zero_lt_one (by norm_num) zero_le_one (by norm_num) (Or.inl zero_lt_one)
      hA_pos
  refine ⟨witnessLoss, init, S, S', 0, η, β_sched, α_sched, hnonconst, hSne, hdiff, hf_lip,
    hf_bdd, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hα, hbnd, hD1_pos, hA_pos, hB_pos,
    fun T hT ↦ isUniformlyStableInExpectation_aomTraj_adagrad (by decide) hf_lip hf_bdd init hbnd
      (by norm_num) hT zero_le_one (by norm_num) hA_pos hB_pos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hα⟩

/-- Simultaneous non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`d = 2`, `n = 2`) certifying:
(a) the end-to-end expected generalization bound for every horizon $T \ge 1$ and every probability
measure $P$ on $\mathbb{R}$, (b) the pure $O(T^{A / (A + 1)} / n)$ asymptotic sublinear stability
regime and bound for a certified horizon $T \ge 1$, and (c) all hypotheses and the conclusion of
the constant-momentum loss-stability bound at $\beta = 1 / 2$, $t_0 = 1$, $T = 2$. -/
theorem exists_adagrad_generalization_witness :
    let A := adagradConstA 2 1 1 0 1 1 (1 / 2)
    let B := adagradConstB 2 1 1 0 1 1 (1 / 2)
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (init : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (S S' : Fin 2 → ℝ) (iStar : Fin 2) (η β_sched α_sched : ℕ → ℝ),
      (∃ x₁ x₂ z, f x₁ z ≠ f x₂ z) ∧ S ≠ S' ∧ DifferAtOne S S' iStar ∧
      IsSmoothLipschitzLoss f 1 1 ∧ IsBoundedLoss f 1 ∧
      Measurable (Function.uncurry f) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gradient (fun y ↦ f y p.2) p.1) ∧
      (∀ j : Fin 2, 0 ≤ init.2.ofLp j) ∧
      (∀ t, 1 ≤ t → η t = 1 / (t : ℝ)) ∧ (∀ t, 1 ≤ t → β_sched t = 1 - α_sched t) ∧
      (∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ (1 / 2 : ℝ) / (t : ℝ)) ∧
      (∀ S₀ S₁ : Fin 2 → ℝ, HasSecondMomentBounds (aomTraj η β_sched 1 f init S₀)
        (aomTraj η β_sched 1 f init S₁) 0 1) ∧
      HasSecondMomentBounds (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 f init S)
        (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 f init S') 0 1 ∧
      0 < constD1 2 1 1 0 1 ∧ 0 < A ∧ 0 < B ∧
      (∀ T : ℕ, 1 ≤ T → ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
        |∫ ω, expectedGenError P f (fun S₀ ↦ (aomTraj η β_sched 1 f init S₀ ω T).1)
            ∂aomIndexMeasure 2| ≤
          2 * 1 / (2 : ℝ) + (1 / (2 : ℝ)) *
            (2 * 1 * (A * B / (2 * 1)) ^ (1 / (A + 1)) +
              B / (A * B / (2 * 1)) ^ (A / (A + 1))) *
            (T : ℝ) ^ (A / (A + 1))) ∧
      (∃ T : ℕ, 1 ≤ T ∧
        1 ≤ (A * B / (2 * 1)) ^ (1 / (A + 1)) * (T : ℝ) ^ (A / (A + 1)) ∧
        ∀ z : ℝ,
          (∫ ω, |f (aomTraj η β_sched 1 f init S ω T).1 z -
              f (aomTraj η β_sched 1 f init S' ω T).1 z| ∂aomIndexMeasure 2) ≤
            (1 / (2 : ℝ)) *
              (4 * 1 * (A * B / (2 * 1)) ^ (1 / (A + 1)) +
                B / (A * B / (2 * 1)) ^ (A / (A + 1))) *
              (T : ℝ) ^ (A / (A + 1))) ∧
      (∀ z : ℝ,
        (∫ ω, |f (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 f init S ω 2).1 z -
            f (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 f init S' ω 2).1 z| ∂aomIndexMeasure 2) ≤
          2 * 1 * ((1 : ℝ) / (2 : ℝ)) +
            (1 / (2 : ℝ)) * Real.exp (zetaTwoConst * (1 ^ 2 * constD1 2 1 1 0 1 / 2) +
                (1 - 1 / 2) * constD2 2 1 1 * (2 : ℝ)) *
              (2 : ℝ) ^ (1 * Real.sqrt (constD1 2 1 1 0 1)) *
              (constY 1 0 1 / Real.sqrt (constD1 2 1 1 0 1) + (1 - 1 / 2) * constZ 1 *
                ∑ t ∈ Finset.Ioc (1 : ℕ) 2,
                  1 / (t : ℝ) ^ (1 * Real.sqrt (constD1 2 1 1 0 1)))) := by
  intro A B
  let init : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, 0)
  let S : Fin 2 → ℝ := ![0, 0]; let S' : Fin 2 → ℝ := ![1, 0]
  let η : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
  let α_sched : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) / (t : ℝ)
  let β_sched : ℕ → ℝ := fun t ↦ 1 - α_sched t
  have hf_lip : IsSmoothLipschitzLoss witnessLoss 1 1 := isSmoothLipschitzLoss_witnessLoss
  have hf_bdd : IsBoundedLoss witnessLoss 1 :=
    ⟨zero_lt_one, fun x z ↦ Real.abs_sin_le_one (x.ofLp 0 + z)⟩
  have hnonconst : ∃ x₁ x₂ z, witnessLoss x₁ z ≠ witnessLoss x₂ z :=
    ⟨0, WithLp.toLp 2 ![Real.pi / 2, 0], 0, by simp [witnessLoss]⟩
  have hSne : S ≠ S' := fun h ↦ by have h0 := congrFun h 0; norm_num [S, S'] at h0
  have hdiff : DifferAtOne S S' 0 := fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  have hx0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0 + p.2) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).add continuous_snd
  have hf_meas : Measurable (Function.uncurry witnessLoss) :=
    (Real.continuous_sin.comp hx0_cont).measurable
  have hg_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gradient (fun y ↦ witnessLoss y p.2) p.1) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gradient (fun y ↦ witnessLoss y p.2) p.1) =
        fun p ↦ Real.cos (p.1.ofLp 0 + p.2) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
      from funext fun p ↦ (hasGradientAt_witnessLoss p.1 p.2).gradient]
    exact ((Real.continuous_cos.comp hx0_cont).smul continuous_const).measurable
  have hα : ∀ t, 1 ≤ t → 0 ≤ α_sched t ∧ α_sched t ≤ 1 ∧ α_sched t ≤ (1 / 2 : ℝ) / (t : ℝ) := by
    intro t ht
    exact ⟨by dsimp [α_sched]; positivity,
      (div_le_self (by norm_num) (by exact_mod_cast ht)).trans (by norm_num), le_rfl⟩
  have hβ_bnd : ∀ t, 1 ≤ t → 0 ≤ β_sched t ∧ β_sched t ≤ 1 := fun t ht ↦
    ⟨by dsimp [β_sched]; linarith [(hα t ht).2.1], by dsimp [β_sched]; linarith [(hα t ht).1]⟩
  have hbnd : ∀ S₀ S₁ : Fin 2 → ℝ, HasSecondMomentBounds (aomTraj η β_sched 1 witnessLoss init S₀)
      (aomTraj η β_sched 1 witnessLoss init S₁) 0 1 := fun S₀ S₁ ↦ by
    simpa using hasSecondMomentBounds_aomTraj_zero η β_sched 1 hf_lip (le_rfl : (0 : ℝ) ≤ 0)
      (init := init) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hβ_bnd S₀ S₁
  have hbnd_const : HasSecondMomentBounds (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 witnessLoss init S)
      (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 witnessLoss init S') 0 1 := by
    simpa using hasSecondMomentBounds_aomTraj_zero η (fun _ ↦ (1 / 2 : ℝ)) 1 hf_lip
      (le_rfl : (0 : ℝ) ≤ 0) (init := init) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) S S'
  have hD1_pos : 0 < constD1 2 1 1 0 1 := by
    have hU_pos : 0 < constU 2 1 1 0 1 :=
      mul_pos (mul_pos (by norm_num) (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))))
        (by norm_num)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hU_pos) (sq_nonneg _)
  have hA_pos : 0 < A := by
    dsimp only [A]; rw [adagradConstA_def]
    have hsq := Real.sqrt_pos.mpr hD1_pos; have hD2 := constD2_pos 2 1 1
    positivity
  have hB_pos : 0 < B :=
    adagradConstB_pos zero_lt_one (by norm_num) zero_le_one (by norm_num) (Or.inl zero_lt_one)
      hA_pos
  have hpure : ∃ T : ℕ, 1 ≤ T ∧
      1 ≤ (A * B / (2 * 1)) ^ (1 / (A + 1)) * (T : ℝ) ^ (A / (A + 1)) ∧
      ∀ z : ℝ,
        (∫ ω, |witnessLoss (aomTraj η β_sched 1 witnessLoss init S ω T).1 z -
            witnessLoss (aomTraj η β_sched 1 witnessLoss init S' ω T).1 z| ∂aomIndexMeasure 2) ≤
          (1 / (2 : ℝ)) *
            (4 * 1 * (A * B / (2 * 1)) ^ (1 / (A + 1)) +
              B / (A * B / (2 * 1)) ^ (A / (A + 1))) *
            (T : ℝ) ^ (A / (A + 1)) := by
    let q : ℝ := A * B / (2 * 1)
    have hq_pos : 0 < q := by dsimp [q]; positivity
    let T : ℕ := max 1 (Nat.ceil (q⁻¹ ^ (1 / A)))
    have hT : 1 ≤ T := le_max_left _ _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hceil_le : q⁻¹ ^ (1 / A) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (q⁻¹ ^ (1 / A))))
    have hpow_le : q⁻¹ ≤ (T : ℝ) ^ A := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hq_pos.le) _)
        hceil_le hA_pos.le
      rwa [← Real.rpow_mul (inv_nonneg.mpr hq_pos.le), one_div_mul_cancel hA_pos.ne',
        Real.rpow_one] at h1
    have hqT_ge : 1 ≤ q * (T : ℝ) ^ A := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le hq_pos.le
      rwa [mul_inv_cancel₀ hq_pos.ne'] at h1
    have hxStar : 1 ≤ q ^ (1 / (A + 1)) * (T : ℝ) ^ (A / (A + 1)) := by
      have h1 : 1 ≤ (q * (T : ℝ) ^ A) ^ (1 / (A + 1)) :=
        Real.one_le_rpow hqT_ge (by positivity)
      rwa [Real.mul_rpow hq_pos.le (Real.rpow_nonneg hT_pos.le A),
        ← Real.rpow_mul hT_pos.le, mul_one_div] at h1
    exact ⟨T, hT, hxStar, fun z ↦
      integral_abs_loss_sub_le_adagrad_sublinear_pure (by decide) hf_lip hf_bdd init hdiff
        (hbnd S S') (by norm_num) hT zero_le_one (by norm_num) hA_pos hB_pos hxStar
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hα z⟩
  have hconst : ∀ z : ℝ,
      (∫ ω, |witnessLoss (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 witnessLoss init S ω 2).1 z -
          witnessLoss (aomTraj η (fun _ ↦ (1 / 2 : ℝ)) 1 witnessLoss init S' ω 2).1 z|
          ∂aomIndexMeasure 2) ≤
        2 * 1 * ((1 : ℝ) / (2 : ℝ)) +
          (1 / (2 : ℝ)) * Real.exp (zetaTwoConst * (1 ^ 2 * constD1 2 1 1 0 1 / 2) +
              (1 - 1 / 2) * constD2 2 1 1 * (2 : ℝ)) *
            (2 : ℝ) ^ (1 * Real.sqrt (constD1 2 1 1 0 1)) *
            (constY 1 0 1 / Real.sqrt (constD1 2 1 1 0 1) + (1 - 1 / 2) * constZ 1 *
              ∑ t ∈ Finset.Ioc (1 : ℕ) 2,
                1 / (t : ℝ) ^ (1 * Real.sqrt (constD1 2 1 1 0 1))) := fun z ↦ by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      integral_abs_loss_sub_le_adam_const_beta (by decide : 0 < 2) hf_lip hf_bdd init
        hdiff hbnd_const (by norm_num) (le_rfl : 1 ≤ 1) (by decide : 1 ≤ 2) zero_lt_one hD1_pos
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) z
  refine ⟨witnessLoss, init, S, S', 0, η, β_sched, α_sched, hnonconst, hSne, hdiff, hf_lip,
    hf_bdd, hf_meas, hg_meas, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hα, hbnd, hbnd_const,
    hD1_pos, hA_pos, hB_pos, fun T hT P _ ↦
      abs_expectedGenError_aomTraj_adagrad_le_of_isBoundedLoss P (by decide) hf_lip hf_bdd hf_meas
        hg_meas init hbnd (by norm_num) hT zero_le_one (by norm_num) hA_pos hB_pos
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hα,
    hpure, hconst⟩

end NonVacuityWitness

end Papers.arxiv_2211_03970
