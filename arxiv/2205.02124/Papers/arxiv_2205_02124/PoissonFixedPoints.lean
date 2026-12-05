module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v1), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.TreeProbabilities

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Extended Poisson Survival-Difference Maps, Implicit Smoothness, and Fixed-Point Asymptotics

Global real extensions $F_{i,\lambda}$ (`extPoissonF`) of the survival-difference maps under
$\mathrm{Poisson}(\lambda)$ offspring, their fixed points $c_{k,\lambda}$ (`cPoisson`),
implicit-function-theorem $C^\infty$ smoothness and strict monotonicity in $\lambda$, explicit
derivatives (`deriv_cPoisson_eq`, `deriv_cPoisson_two`), and $\lambda \to \infty$ asymptotics of
$c_{k,\lambda}$ and $F_{j,\lambda}(c_{k,\lambda})$, proved under standard Lean axioms.

## Main declarations

- **Extended Poisson maps & fixed points**: `extPoissonF`, `extPoissonF_eq_jumpF`,
  `extPoissonF_strictAnti`, `deriv_extPoissonF_eq`, `deriv_jumpF_poisson_eq`, `cPoisson`,
  `cPoisson_eq_of_extPoissonF_eq`, `poissonMeasure_real_singleton_zero_eq`,
  `poissonMeasure_real_singleton_zero_pos`, `poissonMeasure_real_singleton_zero_lt_one`.
- **Smoothness & monotonicity in $\lambda$**: `continuousAt_cPoisson`, `contDiffAt_cPoisson`,
  `differentiableAt_cPoisson`, `extPoissonDerivA`, `extPoissonDerivB`,
  `hasDerivAt_extPoissonF_comp`, `deriv_cPoisson_eq`, `hasDerivAt_cPoisson`,
  `deriv_cPoisson_neg`, `cPoisson_strictAntiOn`, `deriv_cPoisson_two`, `hasDerivAt_cPoisson_two`.
- **Asymptotics as $\lambda \to \infty$**: `tendsto_cPoisson_zero`, `tendsto_log_cPoisson_div`,
  `tendsto_extPoissonF_cPoisson`, `tendsto_pow_mul_cPoisson_zero`,
  `tendsto_pow_mul_cPoisson_atTop`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v1`):
  `\S 5.1`–`\S 5.3` (L605–714), Lemma `\ref{lem:F_{i}_derivatives}` (L732–737),
  Appendix B (L1330–1347), Appendix C (`\eqref{c_{2,lambda}_derivative}`, L1354–1358).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Extended Poisson survival-difference maps `extPoissonF` and fixed points `cPoisson` -/
section ExtendedPoissonF

/-- Extended Poisson survival-difference maps $F_{0,\lambda}(x) = 1$,
$F_{i+1,\lambda}(x) = \exp(\lambda (F_{i,\lambda}(x) - x - 1))$ defined on all of $\mathbb{R}$. -/
def extPoissonF (lam : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, x => Real.exp (lam * (extPoissonF lam i x - x - 1))
/-- Definitional unfolding of `extPoissonF`. -/
theorem extPoissonF_def (lam : ℝ) :
    extPoissonF lam = Nat.rec (fun _ ↦ 1) (fun _ F x ↦ Real.exp (lam * (F x - x - 1))) := by
  funext i x; induction i generalizing x with
  | zero => rfl | succ i ih => simp [extPoissonF, ih]
@[simp, grind =] theorem extPoissonF_zero (lam x : ℝ) : extPoissonF lam 0 x = 1 := rfl
@[simp, grind =] theorem extPoissonF_succ (lam : ℝ) (i : ℕ) (x : ℝ) :
    extPoissonF lam (i + 1) x = Real.exp (lam * (extPoissonF lam i x - x - 1)) := rfl
@[grind =] theorem extPoissonF_one (lam x : ℝ) :
    extPoissonF lam 1 x = Real.exp (-(lam * x)) := by
  rw [extPoissonF_succ, extPoissonF_zero]; ring_nf
@[simp, grind =] theorem extPoissonF_eval_zero (lam : ℝ) (i : ℕ) :
    extPoissonF lam i 0 = 1 := by induction i with | zero => rfl | succ i ih => simp [ih]
/-- Identification `extPoissonF lam i x = jumpF (poissonMeasure lam.toNNReal) i x` for all
$\lambda \ge 0$, $i \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
theorem extPoissonF_eq_jumpF {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) (x : ℝ) :
    extPoissonF lam i x = jumpF (poissonMeasure lam.toNNReal) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [extPoissonF_succ, jumpF_succ, ih, TauCeti.Probability.pgf_poissonMeasure,
      Real.coe_toNNReal lam hlam, sub_sub]
/-- Strict positivity $0 < F_{i,\lambda}(x)$ for all $\lambda, x \in \mathbb{R}$ and
$i \in \mathbb{N}$. -/
theorem extPoissonF_pos (lam : ℝ) (i : ℕ) (x : ℝ) : 0 < extPoissonF lam i x := by
  cases i with | zero => norm_num | succ _ => exact Real.exp_pos _
/-- Upper bound $F_{i,\lambda}(x) \le 1$ whenever $0 \le \lambda$ and $0 \le x$. -/
theorem extPoissonF_le_one {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    extPoissonF lam i x ≤ 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [extPoissonF_succ, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
/-- Strict upper bound $F_{i,\lambda}(x) < 1$ whenever $0 < \lambda$, $1 \le i$, and $0 < x$. -/
theorem extPoissonF_lt_one {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx : 0 < x) :
    extPoissonF lam i x < 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [extPoissonF_succ, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg hlam (by linarith [extPoissonF_le_one hlam.le j hx.le])
/-- Global antitonicity of $x \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$ for $\lambda \ge 0$. -/
theorem extPoissonF_antitone {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    Antitone (extPoissonF lam i) := by
  induction i with
  | zero => intro _ _ _; exact le_rfl
  | succ i ih =>
    intro x y hxy; rw [extPoissonF_succ, extPoissonF_succ, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [ih hxy]) hlam
/-- Global strict decrease of $x \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$ for $\lambda > 0$
and $i \ge 1$. -/
theorem extPoissonF_strictAnti {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) :
    StrictAnti (extPoissonF lam i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  intro x y hxy; rw [extPoissonF_succ, extPoissonF_succ, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (by linarith [extPoissonF_antitone hlam.le j hxy.le]) hlam
/-- Joint $C^\infty$ smoothness of $(\lambda, x) \mapsto F_{i,\lambda}(x)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_extPoissonF (i : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ extPoissonF p.1 i p.2) := by
  induction i with
  | zero => exact contDiff_const
  | succ i ih => exact (contDiff_fst.mul ((ih.sub contDiff_snd).sub contDiff_const)).exp
/-- Smoothness of $x \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$. -/
theorem contDiff_extPoissonF_arg (lam : ℝ) (i : ℕ) : ContDiff ℝ ∞ (extPoissonF lam i) :=
  (contDiff_extPoissonF i).comp (contDiff_const.prodMk contDiff_id)
/-- Differentiability of $x \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$. -/
theorem differentiable_extPoissonF_arg (lam : ℝ) (i : ℕ) : Differentiable ℝ (extPoissonF lam i) :=
  (contDiff_extPoissonF_arg lam i).differentiable (by simp)
/-- Smoothness of $\lambda \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$. -/
theorem contDiff_extPoissonF_param (i : ℕ) (x : ℝ) :
    ContDiff ℝ ∞ (fun lam ↦ extPoissonF lam i x) :=
  (contDiff_extPoissonF i).comp (contDiff_id.prodMk contDiff_const)
/-- Differentiability of $\lambda \mapsto F_{i,\lambda}(x)$ on $\mathbb{R}$. -/
theorem differentiable_extPoissonF_param (i : ℕ) (x : ℝ) :
    Differentiable ℝ (fun lam ↦ extPoissonF lam i x) :=
  (contDiff_extPoissonF_param i x).differentiable (by simp)
/-- Derivative step for $F_{i+1,\lambda}$ with respect to $x \in \mathbb{R}$. -/
theorem hasDerivAt_extPoissonF_succ (lam : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (extPoissonF lam (i + 1))
      (lam * (deriv (extPoissonF lam i) x - 1) * extPoissonF lam (i + 1) x) x := by
  have hi := (differentiable_extPoissonF_arg lam i x).hasDerivAt
  have hexp : HasDerivAt (fun t ↦ Real.exp (lam * (extPoissonF lam i t - t - 1)))
      (Real.exp (lam * (extPoissonF lam i x - x - 1)) *
        (lam * (deriv (extPoissonF lam i) x - 1))) x :=
    (((hi.sub (hasDerivAt_id x)).sub_const 1).const_mul lam).exp
  exact hexp.congr_deriv (by rw [extPoissonF_succ]; ring)
/-- Explicit derivative identity (`HasDerivAt`) for $F_{i,\lambda}$ at any $x \in \mathbb{R}$
when $i \ge 1$. -/
theorem hasDerivAt_extPoissonF_eq (lam : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    HasDerivAt (extPoissonF lam i)
      (-lam * (∑ t ∈ Finset.Icc 1 (i - 1),
        lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x + 1) *
        extPoissonF lam i x) x := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      zero_add, mul_one]
    have hd0 : deriv (extPoissonF lam 0) x = 0 := by
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0; simp
    simpa [hd0] using hasDerivAt_extPoissonF_succ lam 0 x
  | succ i hi1 ih =>
    have hstep := hasDerivAt_extPoissonF_succ lam i x
    rw [ih.deriv] at hstep; convert hstep using 1
    simp only [Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), show i + 1 - i = 1 from by omega, pow_one,
      Finset.Icc_self, Finset.prod_singleton]
    have hsum : ∑ t ∈ Finset.Icc 1 (i - 1),
          lam ^ (i + 1 - t) * ∏ j ∈ Finset.Icc t i, extPoissonF lam j x =
        lam * (∑ t ∈ Finset.Icc 1 (i - 1),
          lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x) *
          extPoissonF lam i x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm := Finset.mem_Icc.mp ht
      have hIt : Finset.Icc t i = insert i (Finset.Icc t (i - 1)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIt, Finset.prod_insert (by simp; omega), show i + 1 - t = (i - t) + 1 from by omega,
        pow_succ']; ring
    rw [hsum]; ring
/-- Explicit derivative formula for $F_{i,\lambda}'(x)$ for $i \ge 1$ and $x \in \mathbb{R}$. -/
theorem deriv_extPoissonF_eq (lam : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    deriv (extPoissonF lam i) x =
      -lam * (∑ t ∈ Finset.Icc 1 (i - 1),
        lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x + 1) *
        extPoissonF lam i x :=
  (hasDerivAt_extPoissonF_eq lam hi x).deriv
/-- Strict negativity $F_{i,\lambda}'(x) < 0$ for all $\lambda > 0$, $i \ge 1$, and
$x \in \mathbb{R}$. -/
theorem deriv_extPoissonF_neg {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    deriv (extPoissonF lam i) x < 0 := by
  rw [deriv_extPoissonF_eq lam hi x]
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 (i - 1),
      lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), extPoissonF lam j x :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hlam.le _)
      (Finset.prod_nonneg fun j _ ↦ (extPoissonF_pos lam j x).le)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hlam) (by linarith)) (extPoissonF_pos lam i x)
/-- Derivative formula for `jumpF` under $\mathrm{Poisson}(\lambda)$ offspring for $\lambda \ge 0$,
$i \ge 1$, and all $x \in \mathbb{R}$. -/
theorem deriv_jumpF_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    deriv (jumpF (poissonMeasure lam.toNNReal) i) x =
      -lam * (∑ t ∈ Finset.Icc 1 (i - 1),
        lam ^ (i - t) * ∏ j ∈ Finset.Icc t (i - 1), jumpF (poissonMeasure lam.toNNReal) j x + 1) *
        jumpF (poissonMeasure lam.toNNReal) i x := by
  have hfun : jumpF (poissonMeasure lam.toNNReal) i = extPoissonF lam i :=
    funext fun t ↦ (extPoissonF_eq_jumpF hlam i t).symm
  rw [hfun, deriv_extPoissonF_eq lam hi x]; simp_rw [extPoissonF_eq_jumpF hlam]
/-- Fixed point $c_{k,\lambda}$ of `jumpF (poissonMeasure lam.toNNReal) k`. -/
def cPoisson (k : ℕ) (lam : ℝ) : ℝ := jumpFixedPt (poissonMeasure lam.toNNReal) k
/-- Definitional unfolding of `cPoisson`. -/
theorem cPoisson_def (k : ℕ) (lam : ℝ) :
    cPoisson k lam = jumpFixedPt (poissonMeasure lam.toNNReal) k := rfl
@[simp, grind =] theorem cPoisson_zero (lam : ℝ) : cPoisson 0 lam = 1 := jumpFixedPt_zero _
/-- Evaluation `(poissonMeasure lam.toNNReal).real {0} = exp (-lam)` for `0 ≤ lam`. -/
theorem poissonMeasure_real_singleton_zero_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    (poissonMeasure lam.toNNReal).real {0} = Real.exp (-lam) := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, Real.coe_toNNReal lam hlam]
/-- Strict positivity `0 < (poissonMeasure lam.toNNReal).real {0}`. -/
theorem poissonMeasure_real_singleton_zero_pos (lam : ℝ) :
    0 < (poissonMeasure lam.toNNReal).real {0} := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]; exact Real.exp_pos _
/-- Upper bound `(poissonMeasure lam.toNNReal).real {0} < 1` for `0 < lam`. -/
theorem poissonMeasure_real_singleton_zero_lt_one {lam : ℝ} (hlam : 0 < lam) :
    (poissonMeasure lam.toNNReal).real {0} < 1 := by
  rw [poissonMeasure_real_singleton_zero_eq hlam.le, Real.exp_lt_one_iff]; linarith
/-- Lower bound $\exp(-\lambda) < c_{k,\lambda}$ for $\lambda > 0$. -/
theorem exp_neg_lt_cPoisson {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Real.exp (-lam) < cPoisson k lam := by
  rw [← poissonMeasure_real_singleton_zero_eq hlam.le]
  exact measureReal_zero_lt_jumpFixedPt _ (poissonMeasure_real_singleton_zero_pos lam)
    (poissonMeasure_real_singleton_zero_lt_one hlam) k
/-- Strict positivity $0 < c_{k,\lambda}$ for $\lambda > 0$. -/
theorem cPoisson_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < cPoisson k lam :=
  (Real.exp_pos _).trans (exp_neg_lt_cPoisson hlam k)
/-- Stepwise strict decrease $c_{k+1,\lambda} < c_{k,\lambda}$ for $\lambda > 0$. -/
theorem cPoisson_lt_pred {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    cPoisson (k + 1) lam < cPoisson k lam :=
  jumpFixedPt_lt_pred _ (poissonMeasure_real_singleton_zero_pos lam)
    (poissonMeasure_real_singleton_zero_lt_one hlam) k
/-- Strict decrease of $k \mapsto c_{k,\lambda}$ in the index for $\lambda > 0$. -/
theorem cPoisson_strictAnti_index {lam : ℝ} (hlam : 0 < lam) :
    StrictAnti (fun k ↦ cPoisson k lam) :=
  strictAnti_nat_of_succ_lt (cPoisson_lt_pred hlam)
/-- Strict upper bound $c_{k,\lambda} < c_{k-1,\lambda}$ for $\lambda > 0$ and $k \ge 1$. -/
theorem cPoisson_lt_sub {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    cPoisson k lam < cPoisson (k - 1) lam :=
  cPoisson_strictAnti_index hlam (by omega)
/-- Strict upper bound $c_{k,\lambda} < 1$ for $\lambda > 0$ and $k \ge 1$. -/
theorem cPoisson_lt_one {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    cPoisson k lam < 1 := by simpa using cPoisson_strictAnti_index hlam hk
/-- Fixed-point equation $F_{k,\lambda}(c_{k,\lambda}) = c_{k,\lambda}$ for $\lambda > 0$. -/
theorem extPoissonF_cPoisson_eq {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    extPoissonF lam k (cPoisson k lam) = cPoisson k lam := by
  rw [extPoissonF_eq_jumpF hlam.le, cPoisson_def]
  exact jumpF_jumpFixedPt_eq _ (poissonMeasure_real_singleton_zero_pos lam)
    (poissonMeasure_real_singleton_zero_lt_one hlam) k
/-- Global fixed-point uniqueness on $\mathbb{R}$: any $x \in \mathbb{R}$ satisfying
$F_{k,\lambda}(x) = x$ with $\lambda > 0$ and $k \ge 1$ equals $c_{k,\lambda}$. -/
theorem cPoisson_eq_of_extPoissonF_eq {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : extPoissonF lam k x = x) : cPoisson k lam = x := by
  have hsanti : StrictAnti (fun t ↦ extPoissonF lam k t - t) :=
    fun _ _ hxy ↦ sub_lt_sub (extPoissonF_strictAnti hlam hk hxy) hxy
  refine hsanti.injective ?_
  rw [extPoissonF_cPoisson_eq hlam k, hx, sub_self, sub_self]

end ExtendedPoissonF

/-! ### 2. Smoothness and strict monotonicity of $\lambda \mapsto c_{k,\lambda}$ -/
section SmoothnessAndMonotonicity

/-- Continuity of $\lambda \mapsto c_{k,\lambda}$ at every $\lambda > 0$ for $k \ge 1$. -/
theorem continuousAt_cPoisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousAt (cPoisson k) lam := by
  rw [Metric.continuousAt_iff]; intro ε hε; set c₀ := cPoisson k lam
  have hlt1 : c₀ - ε < extPoissonF lam k (c₀ - ε) := by
    have := extPoissonF_strictAnti hlam hk (by linarith : c₀ - ε < c₀)
    rw [extPoissonF_cPoisson_eq hlam k] at this; linarith
  have hlt2 : extPoissonF lam k (c₀ + ε) < c₀ + ε := by
    have := extPoissonF_strictAnti hlam hk (by linarith : c₀ < c₀ + ε)
    rw [extPoissonF_cPoisson_eq hlam k] at this; linarith
  have hcont : ∀ y : ℝ, Continuous (fun t ↦ extPoissonF t k y) := fun y ↦
    (contDiff_extPoissonF k).continuous.comp (continuous_id.prodMk continuous_const)
  have hev := Filter.Eventually.and (Ioi_mem_nhds hlam)
    (((hcont (c₀ - ε)).continuousAt.eventually (lt_mem_nhds hlt1)).and
      ((hcont (c₀ + ε)).continuousAt.eventually (gt_mem_nhds hlt2)))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  obtain ⟨ht0, ht1, ht2⟩ := hδ_prop ht
  have hanti := extPoissonF_antitone ht0.le k
  have hfix := extPoissonF_cPoisson_eq ht0 k
  have hlow : c₀ - ε < cPoisson k t := by
    by_contra hle; push Not at hle; have := hanti hle; rw [hfix] at this; linarith
  have hhigh : cPoisson k t < c₀ + ε := by
    by_contra hle; push Not at hle; have := hanti hle; rw [hfix] at this; linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
/-- Continuity of $\lambda \mapsto c_{k,\lambda}$ on $(0, \infty)$ for $k \ge 1$. -/
theorem continuousOn_cPoisson {k : ℕ} (hk : 1 ≤ k) : ContinuousOn (cPoisson k) (Ioi 0) :=
  fun _ hlam ↦ (continuousAt_cPoisson hk hlam).continuousWithinAt
/-- Local $C^\infty$ smoothness of $\lambda \mapsto c_{k,\lambda}$ at every $\lambda > 0$ for
$k \ge 1$ via the implicit function theorem. -/
theorem contDiffAt_cPoisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ContDiffAt ℝ ∞ (cPoisson k) lam := by
  let f : ℝ × ℝ → ℝ := fun p ↦ extPoissonF p.1 k p.2 - p.2
  let c₀ := cPoisson k lam
  let u : ℝ × ℝ := (lam, c₀)
  have hcf : ContDiffAt ℝ ∞ f u := ((contDiff_extPoissonF k).sub contDiff_snd).contDiffAt
  have hderiv_y : HasDerivAt (fun y ↦ f (lam, y)) (deriv (extPoissonF lam k) c₀ - 1) c₀ :=
    (differentiable_extPoissonF_arg lam k c₀).hasDerivAt.sub (hasDerivAt_id c₀)
  have hfderiv_inr : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (extPoissonF lam k) c₀ - 1 := by
    have hcomp := ((hcf.differentiableAt (by simp)).hasFDerivAt).comp c₀
      ((hasFDerivAt_const lam c₀).prodMk (hasFDerivAt_id c₀))
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1) (HasFDerivAt.unique hcomp hderiv_y.hasFDerivAt)
  have hne : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 ≠ 0 := by
    rw [hfderiv_inr]; linarith [deriv_extPoissonF_neg hlam hk c₀]
  let L := fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL : ∀ y : ℝ, L y = y * L 1 := fun y ↦ by simpa [smul_eq_mul] using map_smul L y 1
  have hinv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hL, mul_comm ((L 1)⁻¹) x, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      nth_rw 2 [hL]; rw [mul_comm x (L 1), inv_mul_cancel_left₀ hne]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have htend : Tendsto (fun t ↦ (t, cPoisson k t)) (𝓝 lam) (𝓝 u) :=
    continuousAt_id.prodMk (continuousAt_cPoisson hk hlam)
  have hfu : f u = 0 := by simp [f, u, c₀, extPoissonF_cPoisson_eq hlam k]
  have hev_eq : cPoisson k =ᶠ[𝓝 lam] hcf.implicitFunction hn hinv := by
    filter_upwards [Ioi_mem_nhds hlam,
      htend.eventually (hcf.eventually_apply_eq_iff_implicitFunction hn hinv)] with t ht0 hiff
    have hft : f (t, cPoisson k t) = 0 := by simp [f, extPoissonF_cPoisson_eq ht0 k]
    exact (hiff.mp (hft.trans hfu.symm)).symm
  exact (hcf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq hev_eq
/-- Differentiability of $\lambda \mapsto c_{k,\lambda}$ at every $\lambda > 0$ for $k \ge 1$. -/
theorem differentiableAt_cPoisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableAt ℝ (cPoisson k) lam :=
  (contDiffAt_cPoisson hk hlam).differentiableAt (by simp)
/-- First chain-rule coefficient $A_i(\lambda, y)$ in
$\frac{\mathrm{d}}{\mathrm{d}\lambda} F_{i,\lambda}(f(\lambda)) =
A_i(\lambda, f(\lambda)) + B_i(\lambda, f(\lambda)) f'(\lambda)$. -/
def extPoissonDerivA : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | i + 1, lam, y =>
      (extPoissonF lam i y - 1 - y + lam * extPoissonDerivA i lam y) * extPoissonF lam (i + 1) y
/-- Definitional unfolding of `extPoissonDerivA`. -/
theorem extPoissonDerivA_def (i : ℕ) (lam y : ℝ) :
    extPoissonDerivA i lam y = match i with
      | 0 => 0
      | j + 1 => (extPoissonF lam j y - 1 - y + lam * extPoissonDerivA j lam y) *
          extPoissonF lam (j + 1) y := by cases i <;> rfl
@[simp, grind =] theorem extPoissonDerivA_zero (lam y : ℝ) : extPoissonDerivA 0 lam y = 0 := rfl
@[simp, grind =] theorem extPoissonDerivA_succ (i : ℕ) (lam y : ℝ) :
    extPoissonDerivA (i + 1) lam y =
      (extPoissonF lam i y - 1 - y + lam * extPoissonDerivA i lam y) *
        extPoissonF lam (i + 1) y := rfl
@[grind =] theorem extPoissonDerivA_one (lam y : ℝ) :
    extPoissonDerivA 1 lam y = -y * Real.exp (-(lam * y)) := by
  rw [extPoissonDerivA_succ, extPoissonDerivA_zero, extPoissonF_zero, extPoissonF_one]; ring
/-- Second chain-rule coefficient $B_i(\lambda, y)$ in
$\frac{\mathrm{d}}{\mathrm{d}\lambda} F_{i,\lambda}(f(\lambda)) =
A_i(\lambda, f(\lambda)) + B_i(\lambda, f(\lambda)) f'(\lambda)$. -/
def extPoissonDerivB : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | i + 1, lam, y => lam * (extPoissonDerivB i lam y - 1) * extPoissonF lam (i + 1) y
/-- Definitional unfolding of `extPoissonDerivB`. -/
theorem extPoissonDerivB_def (i : ℕ) (lam y : ℝ) :
    extPoissonDerivB i lam y = match i with
      | 0 => 0
      | j + 1 => lam * (extPoissonDerivB j lam y - 1) * extPoissonF lam (j + 1) y := by
  cases i <;> rfl
@[simp, grind =] theorem extPoissonDerivB_zero (lam y : ℝ) : extPoissonDerivB 0 lam y = 0 := rfl
@[simp, grind =] theorem extPoissonDerivB_succ (i : ℕ) (lam y : ℝ) :
    extPoissonDerivB (i + 1) lam y =
      lam * (extPoissonDerivB i lam y - 1) * extPoissonF lam (i + 1) y := rfl
@[grind =] theorem extPoissonDerivB_one (lam y : ℝ) :
    extPoissonDerivB 1 lam y = -lam * Real.exp (-(lam * y)) := by
  rw [extPoissonDerivB_succ, extPoissonDerivB_zero, extPoissonF_one]; ring
/-- Nonpositivity $A_i(\lambda, y) \le 0$ for $\lambda \ge 0$ and $y \ge 0$. -/
theorem extPoissonDerivA_nonpos {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    extPoissonDerivA i lam y ≤ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [extPoissonDerivA_succ]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (extPoissonF_pos lam (i + 1) y).le
    linarith [extPoissonF_le_one hlam i hy, mul_nonpos_of_nonneg_of_nonpos hlam ih]
/-- Strict negativity $A_i(\lambda, y) < 0$ for $\lambda > 0$, $i \ge 1$, and $y > 0$. -/
theorem extPoissonDerivA_neg {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) {y : ℝ} (hy : 0 < y) :
    extPoissonDerivA i lam y < 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [extPoissonDerivA_succ]
  refine mul_neg_of_neg_of_pos ?_ (extPoissonF_pos lam (j + 1) y)
  linarith [extPoissonF_le_one hlam.le j hy.le,
    mul_nonpos_of_nonneg_of_nonpos hlam.le (extPoissonDerivA_nonpos hlam.le j hy.le)]
/-- Nonpositivity $B_i(\lambda, y) \le 0$ for $\lambda \ge 0$ and $y \in \mathbb{R}$. -/
theorem extPoissonDerivB_nonpos {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) (y : ℝ) :
    extPoissonDerivB i lam y ≤ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [extPoissonDerivB_succ]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam (by linarith))
      (extPoissonF_pos lam (i + 1) y).le
/-- Strict negativity $B_i(\lambda, y) < 0$ for $\lambda > 0$, $i \ge 1$, and $y \in \mathbb{R}$. -/
theorem extPoissonDerivB_neg {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) (y : ℝ) :
    extPoissonDerivB i lam y < 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [extPoissonDerivB_succ]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hlam (by linarith [extPoissonDerivB_nonpos hlam.le j y]))
    (extPoissonF_pos lam (j + 1) y)
/-- Chain-rule derivative formula for $t \mapsto F_{i,t}(f(t))$ whenever $f$ is differentiable at
$\lambda$. -/
theorem hasDerivAt_extPoissonF_comp {f : ℝ → ℝ} {f' lam : ℝ} (hf : HasDerivAt f f' lam)
    (i : ℕ) :
    HasDerivAt (fun t ↦ extPoissonF t i (f t))
      (extPoissonDerivA i lam (f lam) + extPoissonDerivB i lam (f lam) * f') lam := by
  induction i with
  | zero => simpa using hasDerivAt_const lam (1 : ℝ)
  | succ i ih =>
    have harg : HasDerivAt (fun t ↦ t * (extPoissonF t i (f t) - f t - 1))
        (1 * (extPoissonF lam i (f lam) - f lam - 1) +
          lam * (extPoissonDerivA i lam (f lam) + extPoissonDerivB i lam (f lam) * f' - f'))
        lam :=
      (hasDerivAt_id lam).mul ((ih.sub hf).sub_const 1)
    refine harg.exp.congr_deriv ?_
    rw [extPoissonDerivA_succ, extPoissonDerivB_succ, extPoissonF_succ]; ring
/-- Explicit derivative identity for $c_{k,\lambda}$ at $\lambda > 0$ ($k \ge 1$):
$c'_{k,\lambda} = A_k(\lambda, c_{k,\lambda}) / (1 - B_k(\lambda, c_{k,\lambda}))$. -/
theorem deriv_cPoisson_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    deriv (cPoisson k) lam =
      extPoissonDerivA k lam (cPoisson k lam) / (1 - extPoissonDerivB k lam (cPoisson k lam)) := by
  have hc_diff := (differentiableAt_cPoisson hk hlam).hasDerivAt
  have hev : cPoisson k =ᶠ[𝓝 lam] fun t ↦ extPoissonF t k (cPoisson k t) := by
    filter_upwards [Ioi_mem_nhds hlam] with t ht; exact (extPoissonF_cPoisson_eq ht k).symm
  have heq := (hasDerivAt_extPoissonF_comp hc_diff k).unique
    (hc_diff.congr_of_eventuallyEq hev.symm)
  have hden : 0 < 1 - extPoissonDerivB k lam (cPoisson k lam) := by
    linarith [extPoissonDerivB_neg hlam hk (cPoisson k lam)]
  exact eq_div_of_mul_eq hden.ne' (by linarith)
/-- `HasDerivAt` for $\lambda \mapsto c_{k,\lambda}$ at $\lambda > 0$ ($k \ge 1$). -/
theorem hasDerivAt_cPoisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (cPoisson k)
      (extPoissonDerivA k lam (cPoisson k lam) / (1 - extPoissonDerivB k lam (cPoisson k lam)))
      lam := by
  rw [← deriv_cPoisson_eq hk hlam]; exact (differentiableAt_cPoisson hk hlam).hasDerivAt
/-- Strict negativity $c'_{k,\lambda} < 0$ for every $k \ge 1$ and $\lambda > 0$. -/
theorem deriv_cPoisson_neg {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    deriv (cPoisson k) lam < 0 := by
  rw [deriv_cPoisson_eq hk hlam]
  exact div_neg_of_neg_of_pos (extPoissonDerivA_neg hlam hk (cPoisson_pos hlam k))
    (by linarith [extPoissonDerivB_neg hlam hk (cPoisson k lam)])
/-- Strict decrease of $\lambda \mapsto c_{k,\lambda}$ on $(0, \infty)$ for every $k \ge 1$. -/
theorem cPoisson_strictAntiOn {k : ℕ} (hk : 1 ≤ k) : StrictAntiOn (cPoisson k) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_cPoisson hk)
    fun _ hlam ↦ deriv_cPoisson_neg hk (by rwa [interior_Ioi] at hlam)
/-- Explicit derivative formula for $c_{2,\lambda}$ at $\lambda > 0$. -/
theorem deriv_cPoisson_two {lam : ℝ} (hlam : 0 < lam) :
    deriv (cPoisson 2) lam =
      (Real.exp (-(lam * cPoisson 2 lam)) - cPoisson 2 lam - 1 -
          lam * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam))) * cPoisson 2 lam /
        (1 + lam ^ 2 * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam)) +
          lam * cPoisson 2 lam) := by
  rw [deriv_cPoisson_eq (by omega) hlam, show (2 : ℕ) = 1 + 1 from rfl,
    extPoissonDerivA_succ, extPoissonDerivB_succ, extPoissonF_cPoisson_eq hlam 2,
    extPoissonDerivA_one, extPoissonDerivB_one, extPoissonF_one]
  ring_nf
/-- `HasDerivAt` version of `deriv_cPoisson_two`. -/
theorem hasDerivAt_cPoisson_two {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (cPoisson 2)
      ((Real.exp (-(lam * cPoisson 2 lam)) - cPoisson 2 lam - 1 -
          lam * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam))) * cPoisson 2 lam /
        (1 + lam ^ 2 * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam)) +
          lam * cPoisson 2 lam))
      lam := by
  rw [← deriv_cPoisson_two hlam]; exact (differentiableAt_cPoisson (by omega) hlam).hasDerivAt

end SmoothnessAndMonotonicity

/-! ### 3. Asymptotics of $c_{k,\lambda}$ and $F_{j,\lambda}(c_{k,\lambda})$ as
$\lambda \to \infty$ -/
section PoissonAsymptotics

private lemma log_cPoisson_div_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (cPoisson k lam) / lam =
      extPoissonF lam (k - 1) (cPoisson k lam) - cPoisson k lam - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfix := extPoissonF_cPoisson_eq hlam (m + 1); rw [extPoissonF_succ] at hfix
  have hlog : Real.log (cPoisson (m + 1) lam) =
      lam * (extPoissonF lam m (cPoisson (m + 1) lam) - cPoisson (m + 1) lam - 1) := by
    nth_rw 1 [← hfix]; rw [Real.log_exp]
  rw [hlog, Nat.add_sub_cancel]; field_simp [hlam.ne']
/-- Convergence $\lim_{\lambda \to \infty} c_{k,\lambda} = 0$ for every $k \ge 1$. -/
theorem tendsto_cPoisson_zero {k : ℕ} (hk : 1 ≤ k) : Tendsto (cPoisson k) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n ↦ cPoisson k ((n : ℝ) + 1)
  have hf_anti : Antitone f := fun m n hmn ↦ (cPoisson_strictAntiOn hk).antitoneOn
    (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hf_bdd : BddBelow (range f) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (cPoisson_pos (by positivity) k).le⟩
  set c := ⨅ n : ℕ, f n
  have hpos_cast : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m ↦ by positivity
  have hf_tend : Tendsto f atTop (𝓝 c) := tendsto_atTop_ciInf hf_anti hf_bdd
  have hsub_tend : Tendsto (fun lam : ℝ ↦ Nat.floor lam - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ) + 1, fun lam hlam ↦
      Nat.le_sub_of_add_le (Nat.le_floor (by exact_mod_cast hlam))⟩
  have htend_c : Tendsto (cPoisson k) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hf_tend.comp tendsto_nat_floor_atTop) (hf_tend.comp hsub_tend) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (cPoisson_strictAntiOn hk).antitoneOn hlam (hpos_cast _) (Nat.lt_floor_add_one lam).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hn : (1 : ℕ) ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam)
      have hsub : ((Nat.floor lam - 1 : ℕ) : ℝ) + 1 = (Nat.floor lam : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      change cPoisson k lam ≤ cPoisson k (((Nat.floor lam - 1 : ℕ) : ℝ) + 1); rw [hsub]
      have hfl_pos : (0 : ℝ) < (Nat.floor lam : ℝ) := by exact_mod_cast hn
      exact (cPoisson_strictAntiOn hk).antitoneOn hfl_pos
        (by linarith : (0 : ℝ) < lam) (Nat.floor_le (by linarith))
  rcases eq_or_lt_of_le (le_ciInf fun n ↦ (cPoisson_pos (hpos_cast n) k).le) with hc0 | hc_pos
  · exact hc0 ▸ htend_c
  · exfalso
    have hlog_tend : Tendsto (fun lam ↦ Real.log (cPoisson k lam) / lam) atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log hc_pos.ne').tendsto.comp htend_c).div_atTop tendsto_id
    have hle : ∀ᶠ lam in atTop, Real.log (cPoisson k lam) / lam ≤ -c := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [log_cPoisson_div_eq hk hlam]
      have hF := extPoissonF_le_one hlam.le (k - 1) (cPoisson_pos hlam k).le
      have hc_le : c ≤ cPoisson k lam := (ciInf_le hf_bdd (Nat.floor lam)).trans
        ((cPoisson_strictAntiOn hk).antitoneOn hlam (hpos_cast _) (Nat.lt_floor_add_one lam).le)
      linarith
    linarith [le_of_tendsto hlog_tend hle]
private lemma extPoissonF_cPoisson_lower_of_log_le {k : ℕ} {a lam : ℝ} (hlam : 0 < lam)
    (hla : Real.log (cPoisson k lam) / lam ≤ a) :
    ∀ j : ℕ, 1 ≤ j →
      Real.exp (-∑ t ∈ Finset.Icc 1 j, lam ^ t * Real.exp (a * lam)) ≤
        extPoissonF lam j (cPoisson k lam) := by
  have hc_le : cPoisson k lam ≤ Real.exp (a * lam) := by
    have h1 : Real.log (cPoisson k lam) ≤ a * lam := by rwa [div_le_iff₀ hlam] at hla
    calc cPoisson k lam = Real.exp (Real.log (cPoisson k lam)) :=
          (Real.exp_log (cPoisson_pos hlam k)).symm
      _ ≤ Real.exp (a * lam) := Real.exp_le_exp.mpr h1
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [extPoissonF_one, Finset.Icc_self, Finset.sum_singleton, pow_one, Real.exp_le_exp]; nlinarith
  | succ j hj1 ih =>
    rw [extPoissonF_succ, Real.exp_le_exp]
    set S := ∑ t ∈ Finset.Icc 1 j, lam ^ t * Real.exp (a * lam)
    have h_exp : -S ≤ Real.exp (-S) - 1 := by linarith [Real.add_one_le_exp (-S)]
    have hIcc : Finset.Icc 1 (j + 1) = insert 1 (Finset.Icc 2 (j + 1)) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmap : ∑ t ∈ Finset.Icc 2 (j + 1), lam ^ t * Real.exp (a * lam) = lam * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun s hs ↦ by
          simp only [Finset.mem_Icc] at hs
          exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      rw [← mul_assoc, ← pow_succ', show t - 1 + 1 = t from by omega]
    have hsum_shift : ∑ t ∈ Finset.Icc 1 (j + 1), lam ^ t * Real.exp (a * lam) =
        lam * S + lam * Real.exp (a * lam) := by
      rw [hIcc, Finset.sum_insert (by simp), pow_one, hmap]; ring
    rw [hsum_shift]; nlinarith
/-- Logarithmic decay $\lim_{\lambda \to \infty} \frac{\log c_{k,\lambda}}{\lambda} = 0$ for
every $k \ge 1$. -/
theorem tendsto_log_cPoisson_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun lam ↦ Real.log (cPoisson k lam) / lam) atTop (𝓝 0) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra hnot; rw [not_eventually] at hnot
    have hfreq : ∃ᶠ lam : ℝ in atTop, 0 < lam ∧ Real.log (cPoisson k lam) / lam ≤ a :=
      (hnot.and_eventually (eventually_gt_atTop (0 : ℝ))).mono
        fun _ ⟨hla, hl0⟩ ↦ ⟨hl0, not_lt.mp hla⟩
    have hsum_tend : Tendsto (fun lam : ℝ ↦
        Real.exp (-∑ t ∈ Finset.Icc 1 k, lam ^ t * Real.exp (a * lam))) atTop (𝓝 1) := by
      have hterm : ∀ t : ℕ, Tendsto (fun lam : ℝ ↦ lam ^ t * Real.exp (a * lam)) atTop (𝓝 0) := by
        intro t; have hc : 0 < -a := by linarith
        have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero t).comp
          (tendsto_id.const_mul_atTop hc)
        have hscale : (fun lam : ℝ ↦ lam ^ t * Real.exp (a * lam)) =
            fun lam : ℝ ↦ (-a)⁻¹ ^ t * (((-a) * lam) ^ t * Real.exp (-((-a) * lam))) := by
          ext lam
          calc lam ^ t * Real.exp (a * lam)
              = ((-a)⁻¹ * -a) ^ t * lam ^ t * Real.exp (a * lam) := by
                rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul]
            _ = (-a)⁻¹ ^ t * (((-a) * lam) ^ t * Real.exp (-((-a) * lam))) := by
                rw [mul_pow, mul_pow, show -((-a) * lam) = a * lam by ring]; ring
        rw [hscale]; simpa using hbase.const_mul ((-a)⁻¹ ^ t)
      have hfin : Tendsto (fun lam : ℝ ↦
          -∑ t ∈ Finset.Icc 1 k, lam ^ t * Real.exp (a * lam)) atTop (𝓝 0) := by
        simpa using (tendsto_finsetSum (Finset.Icc 1 k) fun t _ ↦ hterm t).neg
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hfin
    have hev1 := hsum_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev2 := (tendsto_cPoisson_zero hk).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨lam, ⟨hlam, hla⟩, hgt, hlt⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
    have hlk := extPoissonF_cPoisson_lower_of_log_le hlam hla k hk
    rw [extPoissonF_cPoisson_eq hlam k] at hlk; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (div_neg_of_neg_of_pos
      (Real.log_neg (cPoisson_pos hlam k) (cPoisson_lt_one hlam hk)) hlam).trans hb
/-- Convergence $\lim_{\lambda \to \infty} F_{j,\lambda}(c_{k,\lambda}) = 1$ for all $j < k$. -/
theorem tendsto_extPoissonF_cPoisson {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) :
    Tendsto (fun lam ↦ extPoissonF lam j (cPoisson k lam)) atTop (𝓝 1) := by
  have hk_pred : Tendsto (fun lam ↦ extPoissonF lam (k - 1) (cPoisson k lam)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun lam ↦ Real.log (cPoisson k lam) / lam + cPoisson k lam + 1)
        atTop (𝓝 (0 + 0 + 1)) :=
      ((tendsto_log_cPoisson_div hk).add (tendsto_cPoisson_zero hk)).add tendsto_const_nhds
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    linarith [log_cPoisson_div_eq hk hlam]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk_pred tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hpred_le : cPoisson k lam ≤ cPoisson (k - 1 - 1) lam := by
      rcases eq_or_lt_of_le hk with rfl | _
      · simp [(cPoisson_lt_one hlam le_rfl).le]
      · exact (cPoisson_strictAnti_index hlam (by omega : k - 1 - 1 < k)).le
    rw [extPoissonF_eq_jumpF hlam.le, extPoissonF_eq_jumpF hlam.le]
    exact jumpF_antitone_in_index _ (poissonMeasure_real_singleton_zero_pos lam)
      (poissonMeasure_real_singleton_zero_lt_one hlam) (by omega : j ≤ k - 1)
      ⟨(cPoisson_pos hlam k).le, hpred_le⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact extPoissonF_le_one hlam.le j (cPoisson_pos hlam k).le
/-- Exact asymptotic ratio $-\log(F_{i,\lambda}(c_{k,\lambda})) / (\lambda^i c_{k,\lambda}) \to 1$
as $\lambda \to \infty$ for $1 \le i \le k$. -/
theorem tendsto_neg_log_extPoissonF_div {k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Tendsto (fun lam ↦ (-Real.log (extPoissonF lam i (cPoisson k lam))) /
      (lam ^ i * cPoisson k lam)) atTop (𝓝 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hc := cPoisson_pos hlam k
    rw [extPoissonF_one, Real.log_exp, pow_one, neg_neg]; field_simp [hlam.ne', hc.ne']
  | succ i hi1 ih =>
    have hik_lt : i < k := Nat.lt_of_succ_le hik
    have hL_tend : Tendsto (fun lam ↦ -Real.log (extPoissonF lam i (cPoisson k lam)))
        atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_extPoissonF_cPoisson (by omega) hik_lt)).neg
    have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1
      exact hd.tendsto_slope_zero.congr' (Eventually.of_forall fun u ↦ by
        simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
        rw [mul_comm, div_eq_mul_inv])
    have hL_ne : ∀ᶠ lam : ℝ in atTop, -Real.log (extPoissonF lam i (cPoisson k lam)) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact neg_ne_zero.mpr (Real.log_neg (extPoissonF_pos lam i _)
        (extPoissonF_lt_one hlam hi1 (cPoisson_pos hlam k))).ne
    have hratio : Tendsto (fun lam ↦ (1 - extPoissonF lam i (cPoisson k lam)) /
          (-Real.log (extPoissonF lam i (cPoisson k lam)))) atTop (𝓝 1) := by
      refine (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hL_tend hL_ne)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      simp [Real.exp_log (extPoissonF_pos lam i _)]
    have hpow_inv : Tendsto (fun lam : ℝ ↦ (lam ^ i)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : i ≠ 0))
    have hprod := (hratio.mul (ih hik_lt.le)).add hpow_inv; rw [mul_one, add_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL_ne] with lam hlam hL0
    have hc := cPoisson_pos hlam k
    rw [extPoissonF_succ, Real.log_exp, pow_succ', div_mul_div_cancel₀ hL0]
    field_simp [hlam.ne', hc.ne']; ring
/-- Polynomial-rate vanishing $\lim_{\lambda \to \infty} \lambda^i c_{k,\lambda} = 0$ for all
$k \ge 1$ and $i < k$. -/
theorem tendsto_pow_mul_cPoisson_zero {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) :
    Tendsto (fun lam ↦ lam ^ i * cPoisson k lam) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simpa using tendsto_cPoisson_zero hk
  · have hL_tend : Tendsto (fun lam ↦ -Real.log (extPoissonF lam i (cPoisson k lam)))
        atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_extPoissonF_cPoisson hk hik)).neg
    have hres := hL_tend.div (tendsto_neg_log_extPoissonF_div hi1 hik.le) one_ne_zero
    rw [zero_div] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hL0 : -Real.log (extPoissonF lam i (cPoisson k lam)) ≠ 0 :=
      neg_ne_zero.mpr (Real.log_neg (extPoissonF_pos lam i _)
        (extPoissonF_lt_one hlam hi1 (cPoisson_pos hlam k))).ne
    change -Real.log (extPoissonF lam i (cPoisson k lam)) /
        (-Real.log (extPoissonF lam i (cPoisson k lam)) / (lam ^ i * cPoisson k lam)) =
      lam ^ i * cPoisson k lam
    exact div_div_cancel₀ hL0
/-- Divergence $\lim_{\lambda \to \infty} \lambda^k c_{k,\lambda} = \infty$ for every $k \ge 1$. -/
theorem tendsto_pow_mul_cPoisson_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun lam ↦ lam ^ k * cPoisson k lam) atTop atTop := by
  have hc_nhds : Tendsto (cPoisson k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_cPoisson_zero hk)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; exact cPoisson_pos hlam k)
  have hlog_atTop : Tendsto (fun lam ↦ -Real.log (cPoisson k lam)) atTop atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hc_nhds
  have hinv_tend : Tendsto (fun lam ↦ (lam ^ k * cPoisson k lam) /
      (-Real.log (cPoisson k lam))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_neg_log_extPoissonF_div hk le_rfl)
      one_ne_zero
    rw [div_one] at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    change (1 : ℝ) / (-Real.log (extPoissonF lam k (cPoisson k lam)) /
        (lam ^ k * cPoisson k lam)) = lam ^ k * cPoisson k lam / -Real.log (cPoisson k lam)
    rw [extPoissonF_cPoisson_eq hlam k, one_div_div]
  refine (hlog_atTop.atTop_mul_pos one_pos hinv_tend).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hL0 : -Real.log (cPoisson k lam) ≠ 0 :=
    neg_ne_zero.mpr (Real.log_neg (cPoisson_pos hlam k) (cPoisson_lt_one hlam hk)).ne
  change -Real.log (cPoisson k lam) * (lam ^ k * cPoisson k lam / -Real.log (cPoisson k lam)) =
    lam ^ k * cPoisson k lam
  exact mul_div_cancel₀ _ hL0

end PoissonAsymptotics

end Papers.arxiv_2205_02124
