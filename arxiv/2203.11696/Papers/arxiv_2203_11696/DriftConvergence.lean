module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.CalculusLemmas
public import Papers.arxiv_2203_11696.DriftDefs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Drift Perturbation Hierarchy and Majorant Convergence Criterion

This module formalizes the existence and uniqueness of the drift perturbation ODE hierarchy and the
majorant convergence analysis in Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger,
*Accelerating Extremum Seeking Convergence by Richardson Extrapolation Methods*
(`arXiv:2203.11696v1`), proved under standard Lean axioms. (The Catalan asymptotics and Riccati
series solution live in `Papers.arxiv_2203_11696.DriftSeriesSolution`.)

## Main declarations
- `Papers.arxiv_2203_11696.drift_cauchy_product_finset`,
  `Papers.arxiv_2203_11696.drift_cauchy_product_tsum`,
  `Papers.arxiv_2203_11696.continuous_driftPerturbSeq`,
  `Papers.arxiv_2203_11696.driftPerturbSeq_isHierarchy`,
  `Papers.arxiv_2203_11696.eq_driftPerturbSeq_of_isHierarchy`:
  Cauchy product identities and existence and uniqueness of the drift perturbation ODE hierarchy.
- `Papers.arxiv_2203_11696.drift_u0_le_alpha0`,
  `Papers.arxiv_2203_11696.drift_uk_recursive_bound`,
  `Papers.arxiv_2203_11696.drift_un_le_alpha`,
  `Papers.arxiv_2203_11696.drift_alpha_summable`,
  `Papers.arxiv_2203_11696.drift_alpha_tsum_quadratic`,
  `Papers.arxiv_2203_11696.drift_alpha_tsum_closed_form`,
  `Papers.arxiv_2203_11696.drift_four_C_alpha0_delta_le_gamma`,
  `Papers.arxiv_2203_11696.suppconvergencelemma`,
  `Papers.arxiv_2203_11696.suppconvergencelemma_simulation_witness`,
  `Papers.arxiv_2203_11696.suppconvergencelemma_not_necessary_witness`:
  majorant bounds, generating function identity, convergence criterion $\Gamma < 1$, concrete
  benchmark verification, and non-necessity witness ($\Gamma > 1$ with convergent series).

## Source correspondence
- Section III.B, Equations (15)–(17), Equation (20),
  Section IV.C, Appendix E, Equations (23)–(25),
  and Supplementary Section H, Lemma H.4, Equations (42)–(45).
-/

public section

namespace Papers.arxiv_2203_11696

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := funext (fun _ ↦ Finset.sum_insert ha)
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem sum_range_triangle_eq (a b : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M - j + 1), a j * b k) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), a j * b (n - j) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) =
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1), a j * b k) +
          ∑ j ∈ Finset.range (m + 2), a j * b (m + 1 - j) := by
      rw [Finset.sum_range_succ (fun j ↦ ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) (m + 1),
        Finset.sum_range_succ (fun j ↦ a j * b (m + 1 - j)) (m + 1)]
      have hlast : (∑ k ∈ Finset.range (m + 1 - (m + 1) + 1), a (m + 1) * b k) =
          a (m + 1) * b (m + 1 - (m + 1)) := by simp
      rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.sum_range_succ]
    rw [hsplit, ih, Finset.sum_range_succ (fun n ↦
      ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) (m + 1)]

/-! ### Part 1: Cauchy Product Identities and Perturbation Hierarchy Existence & Uniqueness -/

/-- Triangle Cauchy product rearrangement for finite power-series truncations. -/
theorem drift_cauchy_product_finset (z : ℕ → ℝ) (q δ : ℝ) (N : ℕ) :
    δ * q * (∑ j ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N - j + 1), (z j * δ ^ j) * (z k * δ ^ k)) =
      q * ∑ n ∈ Finset.range (N + 1),
        δ ^ (n + 1) * ∑ j ∈ Finset.range (n + 1), z j * z (n - j) := by
  rw [sum_range_triangle_eq (fun j ↦ z j * δ ^ j) (fun k ↦ z k * δ ^ k) N]
  rw [show δ * q * ∑ n ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (n + 1), (z j * δ ^ j) * (z (n - j) * δ ^ (n - j)) =
    q * (δ * ∑ n ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (n + 1), (z j * δ ^ j) * (z (n - j) * δ ^ (n - j))) by ring,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    δ * ((z j * δ ^ j) * (z (n - j) * δ ^ (n - j)))
        = δ * (δ ^ j * δ ^ (n - j)) * (z j * z (n - j)) := by ring
    _ = δ ^ (n + 1) * (z j * z (n - j)) := by rw [← pow_add, Nat.add_sub_of_le hj_le, pow_succ']

/-- Infinite-series Cauchy product identity for the quadratic drift term when
$\sum_{n=0}^\infty z_n \delta^n$ is absolutely summable. -/
theorem drift_cauchy_product_tsum (z : ℕ → ℝ) (q₀ δ t : ℝ)
    (hz : Summable (fun n : ℕ ↦ ‖z n * δ ^ n‖)) :
    δ * driftSignal q₀ δ t * (∑' l : ℕ, z l * δ ^ l) * (∑' k : ℕ, z k * δ ^ k) =
      driftSignal q₀ δ t *
        ∑' n : ℕ, (δ ^ (n + 1) * ∑ j ∈ Finset.range (n + 1), z j * z (n - j)) := by
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hz hz
  have hterm :
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (z j * δ ^ j) * (z (n - j) * δ ^ (n - j))) =
      fun n : ℕ ↦ δ ^ n * ∑ j ∈ Finset.range (n + 1), z j * z (n - j) := by
    ext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (z j * δ ^ j) * (z (n - j) * δ ^ (n - j))
          = (δ ^ j * δ ^ (n - j)) * (z j * z (n - j)) := by ring
      _ = δ ^ n * (z j * z (n - j)) := by rw [← pow_add, Nat.add_sub_of_le hj_le]
  rw [hterm] at hcauchy
  calc
    δ * driftSignal q₀ δ t * (∑' l : ℕ, z l * δ ^ l) * (∑' k : ℕ, z k * δ ^ k)
        = driftSignal q₀ δ t *
            (δ * ((∑' l : ℕ, z l * δ ^ l) * (∑' k : ℕ, z k * δ ^ k))) := by ring
    _ = driftSignal q₀ δ t *
          (δ * ∑' n : ℕ, (δ ^ n * ∑ j ∈ Finset.range (n + 1), z j * z (n - j))) := by rw [hcauchy]
    _ = driftSignal q₀ δ t *
          ∑' n : ℕ, (δ * (δ ^ n * ∑ j ∈ Finset.range (n + 1), z j * z (n - j))) := by
          rw [← tsum_mul_left]
    _ = driftSignal q₀ δ t *
          ∑' n : ℕ, (δ ^ (n + 1) * ∑ j ∈ Finset.range (n + 1), z j * z (n - j)) := by
          congr 2; ext n; rw [pow_succ']; ring

/-- Every function in `driftPerturbSeq` is continuous on $\mathbb{R}$ when $\omega \neq 0$. -/
theorem continuous_driftPerturbSeq {ε ω q₀ δ z₀_init : ℝ} (hω : ω ≠ 0) (n : ℕ) :
    Continuous (driftPerturbSeq ε ω q₀ δ z₀_init n) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [driftPerturbSeq_zero]
      exact (contDiff_linearDitherSolution ε hω z₀_init (by fun_prop)).continuous
    · rw [driftPerturbSeq_succ]
      refine (contDiff_linearDitherSolution ε hω 0 ?_).continuous
      refine (continuous_driftSignal q₀ δ).neg.mul (continuous_finset_sum_real _ (fun j hj ↦ ?_))
      exact (ih j (Finset.mem_range.mp hj)).mul
        (ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)))

/-- For $\omega \neq 0$, the canonical sequence `driftPerturbSeq` solves the drift perturbation
ODE hierarchy `IsDriftPerturbHierarchy`. -/
theorem driftPerturbSeq_isHierarchy {ε ω q₀ δ z₀_init : ℝ} (hω : ω ≠ 0) :
    IsDriftPerturbHierarchy ε ω q₀ δ z₀_init (driftPerturbSeq ε ω q₀ δ z₀_init) := by
  have hR_zero : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) := by fun_prop
  have hR_succ : ∀ n : ℕ, Continuous (fun t : ℝ ↦ -driftSignal q₀ δ t *
      ∑ j ∈ Finset.range (n + 1),
        driftPerturbSeq ε ω q₀ δ z₀_init j t * driftPerturbSeq ε ω q₀ δ z₀_init (n - j) t) :=
    fun n ↦ (continuous_driftSignal q₀ δ).neg.mul (continuous_finset_sum_real _ (fun j _ ↦
      (continuous_driftPerturbSeq hω j).mul (continuous_driftPerturbSeq hω (n - j))))
  refine ⟨?_, by rw [driftPerturbSeq_zero, linearDitherSolution_zero],
    fun t ↦ by rw [driftPerturbSeq_zero]; exact deriv_linearDitherSolution ε hω z₀_init hR_zero t,
    fun n ↦ by rw [driftPerturbSeq_succ, linearDitherSolution_zero],
    fun n t ↦ by rw [driftPerturbSeq_succ]; exact deriv_linearDitherSolution ε hω 0 (hR_succ n) t⟩
  intro n
  rcases n with _ | m
  · rw [driftPerturbSeq_zero]; exact contDiff_linearDitherSolution ε hω z₀_init hR_zero
  · rw [driftPerturbSeq_succ]; exact contDiff_linearDitherSolution ε hω 0 (hR_succ m)

/-- Uniqueness of the drift perturbation hierarchy: for $\omega \neq 0$, any sequence $z$
satisfying `IsDriftPerturbHierarchy` is equal to `driftPerturbSeq`. -/
theorem eq_driftPerturbSeq_of_isHierarchy {ε ω q₀ δ z₀_init : ℝ} (hω : ω ≠ 0)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) (t : ℝ) :
    z n t = driftPerturbSeq ε ω q₀ δ z₀_init n t := by
  revert t
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro t
    rcases k with _ | m
    · rw [driftPerturbSeq_zero, ← hz.zero_init]
      exact eq_linearDitherSolution_of_ode ε hω (by fun_prop) (hz.differentiable 0) hz.zero_ode t
    · rw [driftPerturbSeq_succ]
      have hR_eq : (fun s : ℝ ↦ -driftSignal q₀ δ s *
            ∑ j ∈ Finset.range (m + 1), z j s * z (m - j) s) =
          (fun s : ℝ ↦ -driftSignal q₀ δ s * ∑ j ∈ Finset.range (m + 1),
            driftPerturbSeq ε ω q₀ δ z₀_init j s *
              driftPerturbSeq ε ω q₀ δ z₀_init (m - j) s) := by
        ext s
        congr 1
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        rw [ih j (Finset.mem_range.mp hj) s, ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)) s]
      have hR_cont : Continuous (fun s : ℝ ↦ -driftSignal q₀ δ s *
          ∑ j ∈ Finset.range (m + 1), z j s * z (m - j) s) :=
        (continuous_driftSignal q₀ δ).neg.mul (continuous_finset_sum_real _ (fun j _ ↦
          (hz.continuous j).mul (hz.continuous (m - j))))
      have hsol := eq_linearDitherSolution_of_ode ε hω hR_cont
        (hz.differentiable (m + 1)) (hz.succ_ode m) t
      rwa [hz.succ_init m, hR_eq] at hsol

/-! ### Part 2: Majorant Bounds and Perturbation Series Convergence -/

private theorem driftHorizon_pos {δ : ℝ} (hδ : 0 < δ) : 0 < driftHorizon δ := by
  rw [driftHorizon_def]; positivity

private theorem le_driftSupNorm (δ : ℝ) {z : ℕ → ℝ → ℝ} (k : ℕ)
    (hcont : Continuous (z k)) {s : ℝ} (hs : s ∈ Set.Icc 0 (driftHorizon δ)) :
    |z k s| ≤ driftSupNorm δ z k := by
  rw [driftSupNorm_def]
  exact le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨s, hs, rfl⟩

private theorem driftSupNorm_nonneg {δ : ℝ} (hδ : 0 < δ) {z : ℕ → ℝ → ℝ} (k : ℕ)
    (hcont : Continuous (z k)) : 0 ≤ driftSupNorm δ z k := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (driftHorizon δ) := ⟨le_rfl, (driftHorizon_pos hδ).le⟩
  exact (abs_nonneg (z k 0)).trans (le_driftSupNorm δ k hcont h0)

private theorem driftSupNorm_le_of_forall_le {δ : ℝ} (hδ : 0 < δ) {z : ℕ → ℝ → ℝ} (k : ℕ)
    {B : ℝ} (h : ∀ s ∈ Set.Icc 0 (driftHorizon δ), |z k s| ≤ B) : driftSupNorm δ z k ≤ B := by
  rw [driftSupNorm_def]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (driftHorizon δ) := ⟨le_rfl, (driftHorizon_pos hδ).le⟩
  refine csSup_le ⟨|z k 0|, 0, h0, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private theorem driftAlphaZero_nonneg {ε ω δ z₀_init : ℝ} (hδ : 0 < δ) :
    0 ≤ driftAlphaZero ε ω δ z₀_init := by
  rw [driftAlphaZero_def, driftHorizon_def]; positivity

private theorem driftRecursionConst_nonneg {ε ω q₀ δ : ℝ} (hδ : 0 < δ) :
    0 ≤ driftRecursionConst ε ω q₀ δ := by
  rw [driftRecursionConst_def]; positivity

private theorem driftAlpha_nonneg {ε ω q₀ δ z₀_init : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 ≤ driftAlpha ε ω q₀ δ z₀_init n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [driftAlpha_zero]; exact driftAlphaZero_nonneg hδ
    · rw [driftAlpha_succ]
      refine mul_nonneg (driftRecursionConst_nonneg hδ) (Finset.sum_nonneg (fun j hj ↦ ?_))
      exact mul_nonneg (ih j (Finset.mem_range.mp hj))
        (ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)))

/-- Upper bound on the zeroth perturbation function $z_0$ and its supremum norm $u_0$: for
$0 < \epsilon \le \delta$ and $\omega > 0$, $|z_0(s)| \le \alpha_0$ for all $s \in [0, t_0]$ and
$u_0 \le \alpha_0$. -/
theorem drift_u0_le_alpha0 {ε ω q₀ δ z₀_init : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) :
    (∀ s ∈ Set.Icc 0 (driftHorizon δ), |z 0 s| ≤ driftAlphaZero ε ω δ z₀_init) ∧
      driftSupNorm δ z 0 ≤ driftAlphaZero ε ω δ z₀_init := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have ht0_le : driftHorizon δ ≤ 1 / (2 * ε) := by
    rw [driftHorizon_def]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpt : ∀ s ∈ Set.Icc 0 (driftHorizon δ), |z 0 s| ≤ driftAlphaZero ε ω δ z₀_init := by
    intro s hs
    have hest := estimateLem1 hε hω (by fun_prop) (hz.differentiable 0) hz.zero_ode
      hs.1 (hs.2.trans ht0_le)
    rw [hz.zero_init] at hest
    have hexp_le : |z₀_init| * Real.exp (ε / (2 * ω)) * Real.exp (ε * s) ≤
        |z₀_init| * Real.exp (ε / (2 * ω) + ε * driftHorizon δ) := by
      rw [Real.exp_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hs.2]
    have hint_le : (∫ u in (0 : ℝ)..s, |Real.sin (ω * u)|) ≤ driftHorizon δ := by
      have h1 : (∫ u in (0 : ℝ)..s, |Real.sin (ω * u)|) ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hs.1
          ((by fun_prop : Continuous fun u ↦ |Real.sin (ω * u)|).intervalIntegrable 0 s)
          (continuous_const.intervalIntegrable 0 s)
          (fun u _ ↦ abs_le.mpr ⟨Real.neg_one_le_sin (ω * u), Real.sin_le_one (ω * u)⟩)
      have h2 : (∫ _ in (0 : ℝ)..s, (1 : ℝ)) = s := by simp
      linarith [hs.2]
    rw [driftAlphaZero_def]
    have hmul_int :=
      mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 2 * Real.exp (ε / ω))
    linarith
  exact ⟨hpt, driftSupNorm_le_of_forall_le hδ 0 hpt⟩

/-- Recursive supremum norm bound for $u_{n+1}$: for $0 < \epsilon \le \delta$ and $\omega > 0$,
$u_{n+1} \le 4 e^{\frac{\epsilon}{\omega}} |q_0| e^{-\delta t_0} t_0 \sum_{j=0}^n u_j u_{n-j} \le
C \sum_{j=0}^n u_j u_{n-j}$. -/
theorem drift_uk_recursive_bound {ε ω q₀ δ z₀_init : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) :
    driftSupNorm δ z (n + 1) ≤
      4 * Real.exp (ε / ω) * |q₀| * Real.exp (-δ * driftHorizon δ) * driftHorizon δ *
        ∑ j ∈ Finset.range (n + 1), driftSupNorm δ z j * driftSupNorm δ z (n - j) ∧
    driftSupNorm δ z (n + 1) ≤ driftRecursionConst ε ω q₀ δ *
        ∑ j ∈ Finset.range (n + 1), driftSupNorm δ z j * driftSupNorm δ z (n - j) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have ht0_pos : 0 < driftHorizon δ := driftHorizon_pos hδ
  have ht0_le : driftHorizon δ ≤ 1 / (2 * ε) := by
    rw [driftHorizon_def]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let S : ℝ := ∑ j ∈ Finset.range (n + 1), driftSupNorm δ z j * driftSupNorm δ z (n - j)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (driftSupNorm_nonneg hδ j (hz.continuous j))
      (driftSupNorm_nonneg hδ (n - j) (hz.continuous (n - j))))
  let R : ℝ → ℝ := fun s ↦
    -driftSignal q₀ δ s * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s
  have hR_cont : Continuous R :=
    (continuous_driftSignal q₀ δ).neg.mul (continuous_finset_sum_real _ (fun j _ ↦
      (hz.continuous j).mul (hz.continuous (n - j))))
  have hpt : ∀ t ∈ Set.Icc 0 (driftHorizon δ), |z (n + 1) t| ≤
      4 * Real.exp (ε / ω) * |q₀| * Real.exp (-δ * driftHorizon δ) * driftHorizon δ * S := by
    intro t ht
    have hest := estimateLem1 hε hω hR_cont (hz.differentiable (n + 1)) (hz.succ_ode n)
      ht.1 (ht.2.trans ht0_le)
    rw [hz.succ_init n, abs_zero, zero_mul, zero_mul, zero_add] at hest
    have hR_bound : ∀ s ∈ Set.Icc 0 t, |R s| ≤ |q₀| * S * (Real.exp (-δ * s) * 1) := by
      intro s hs
      have hs_t0 : s ∈ Set.Icc 0 (driftHorizon δ) := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp [R]
      rw [driftSignal_def, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos (-δ * s))]
      have hsum_le : |∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s| ≤ S := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_))
        rw [abs_mul]
        exact mul_le_mul (le_driftSupNorm δ j (hz.continuous j) hs_t0)
          (le_driftSupNorm δ (n - j) (hz.continuous (n - j)) hs_t0)
          (abs_nonneg _) (driftSupNorm_nonneg hδ j (hz.continuous j))
      calc
        |q₀| * Real.exp (-δ * s) * |∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s|
            ≤ |q₀| * Real.exp (-δ * s) * S := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = |q₀| * S * (Real.exp (-δ * s) * 1) := by ring
    have hint1 : (∫ s in (0 : ℝ)..t, |R s|) ≤
        (|q₀| * S) * ∫ s in (0 : ℝ)..t, Real.exp (-δ * s) * 1 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 (hR_cont.abs.intervalIntegrable 0 t)
        ((by fun_prop :
          Continuous fun s ↦ (|q₀| * S) * (Real.exp (-δ * s) * 1)).intervalIntegrable 0 t) hR_bound
    have hint2 : (∫ s in (0 : ℝ)..t, Real.exp (-δ * s) * 1) ≤
        ∫ s in (0 : ℝ)..driftHorizon δ, Real.exp (-δ * s) * 1 := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
        ((by fun_prop :
          Continuous fun s ↦ Real.exp (-δ * s) * 1).intervalIntegrable 0 (driftHorizon δ))
      filter_upwards with s; positivity
    have hest0 := estimateLem0 hδ continuous_const (fun _ ↦ zero_le_one)
      ht0_pos.le (le_of_eq (driftHorizon_def δ))
    have hint_one : (∫ _ in (0 : ℝ)..driftHorizon δ, (1 : ℝ)) = driftHorizon δ := by simp
    rw [hint_one] at hest0
    have hint_total : (∫ s in (0 : ℝ)..t, |R s|) ≤
        (|q₀| * S) * (2 * Real.exp (-δ * driftHorizon δ) * driftHorizon δ) :=
      hint1.trans (mul_le_mul_of_nonneg_left (hint2.trans hest0) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hint_total
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (ε / ω))
    linarith
  have h1 : driftSupNorm δ z (n + 1) ≤
      4 * Real.exp (ε / ω) * |q₀| * Real.exp (-δ * driftHorizon δ) * driftHorizon δ * S :=
    driftSupNorm_le_of_forall_le hδ (n + 1) hpt
  refine ⟨h1, h1.trans ?_⟩
  rw [driftRecursionConst_def, driftHorizon_def]
  have hexp_half : Real.exp (-δ * (1 / (2 * δ))) * (1 / (2 * δ)) ≤ (Real.exp 1 * δ)⁻¹ := by
    have harg : -δ * (1 / (2 * δ)) = -(1 / 2 : ℝ) := by
      have hδ0 : δ ≠ 0 := hδ.ne'; field_simp
    rw [harg]
    have hhalf := le_exp_neg_of_le_half ⟨by norm_num, le_rfl⟩
    have hle : Real.exp (-(1 / 2 : ℝ)) * (1 / 2) ≤ (Real.exp 1)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (-(1 / 2 : ℝ))).le
      rw [← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
        Real.exp_neg 1] at hmul
      exact hmul
    calc
      Real.exp (-(1 / 2 : ℝ)) * (1 / (2 * δ)) = (Real.exp (-(1 / 2 : ℝ)) * (1 / 2)) * δ⁻¹ := by ring
      _ ≤ (Real.exp 1)⁻¹ * δ⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hδ.le)
      _ = (Real.exp 1 * δ)⁻¹ := (mul_inv (Real.exp 1) δ).symm
  have hcoeff := mul_le_mul_of_nonneg_left hexp_half
    (by positivity : (0 : ℝ) ≤ 4 * Real.exp (ε / ω) * |q₀|)
  nlinarith

/-- Inductive majorant bound $|z_n(t)| \le u_n \le \alpha_n$ for all $n \in \mathbb{N}$ and
$t \in [0, \frac{1}{2\delta}]$ when $0 < \epsilon \le \delta$ and $\omega > 0$. -/
theorem drift_un_le_alpha {ε ω q₀ δ z₀_init : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) :
    driftSupNorm δ z n ≤ driftAlpha ε ω q₀ δ z₀_init n ∧
      ∀ t ∈ Set.Icc 0 (driftHorizon δ), |z n t| ≤ driftAlpha ε ω q₀ δ z₀_init n := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have hu : driftSupNorm δ z n ≤ driftAlpha ε ω q₀ δ z₀_init n := by
    induction n using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · rw [driftAlpha_zero]; exact (drift_u0_le_alpha0 hε hεδ hω hz).2
      · rw [driftAlpha_succ]
        refine (drift_uk_recursive_bound hε hεδ hω hz m).2.trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj ↦ ?_))
          (driftRecursionConst_nonneg hδ)
        exact mul_le_mul (ih j (Finset.mem_range.mp hj))
          (ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)))
          (driftSupNorm_nonneg hδ (m - j) (hz.continuous (m - j))) (driftAlpha_nonneg hδ j)
  exact ⟨hu, fun t ht ↦ (le_driftSupNorm δ n (hz.continuous n) ht).trans hu⟩

/-- Summability and upper bound $A(x) = \sum_{n=0}^\infty \alpha_n x^n \le 2\alpha_0$ for the
majorant generating function whenever $0 \le x$ and $4 C \alpha_0 x \le 1$. -/
theorem drift_alpha_summable {ε ω q₀ δ z₀_init x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * x ≤ 1) :
    Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * x ^ n) ∧
      (∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * x ^ n) ≤ 2 * driftAlphaZero ε ω δ z₀_init := by
  let α : ℕ → ℝ := driftAlpha ε ω q₀ δ z₀_init
  let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
  let C : ℝ := driftRecursionConst ε ω q₀ δ
  have hα₀_nonneg : 0 ≤ α₀ := driftAlphaZero_nonneg hδ
  have hC_nonneg : 0 ≤ C := driftRecursionConst_nonneg hδ
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ α n * x ^ n :=
    fun n ↦ mul_nonneg (driftAlpha_nonneg hδ n) (pow_nonneg hx n)
  have htri_le_sq : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j))) ≤
      (∑ j ∈ Finset.range (N + 1), α j * x ^ j) ^ 2 := by
    intro N
    rw [← sum_range_triangle_eq (fun j ↦ α j * x ^ j) (fun k ↦ α k * x ^ k) N,
      sq, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le N j)))
      (fun k _ _ ↦ mul_nonneg (hterm_nonneg j) (hterm_nonneg k))
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, α n * x ^ n ≤ 2 * α₀ := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M ih =>
      rcases M with _ | K
      · rw [Finset.sum_range_one]; dsimp [α, α₀]; rw [driftAlpha_zero]; linarith
      · have hsplit : (∑ n ∈ Finset.range (K + 2), α n * x ^ n) =
            α₀ + C * x * ∑ n ∈ Finset.range (K + 1),
              ∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j)) := by
          rw [Finset.sum_range_succ' _ (K + 1)]
          have h0 : α 0 * x ^ 0 = α₀ := by dsimp [α, α₀]; simp
          rw [h0, add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          dsimp [α, C]
          rw [driftAlpha_succ]
          calc
            C * (∑ j ∈ Finset.range (n + 1), α j * α (n - j)) * x ^ (n + 1)
                = C * x * (x ^ n * ∑ j ∈ Finset.range (n + 1), α j * α (n - j)) := by
                  rw [pow_succ']; ring
            _ = C * x * ∑ j ∈ Finset.range (n + 1),
                  (α j * x ^ j) * (α (n - j) * x ^ (n - j)) := by
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
                  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  calc
                    x ^ n * (α j * α (n - j))
                        = (x ^ j * x ^ (n - j)) * (α j * α (n - j)) := by
                          rw [← pow_add, Nat.add_sub_of_le hj_le]
                    _ = (α j * x ^ j) * (α (n - j) * x ^ (n - j)) := by ring
        rw [hsplit]
        have h1 := htri_le_sq K
        have hsq_le : (∑ j ∈ Finset.range (K + 1), α j * x ^ j) ^ 2 ≤ (2 * α₀) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ ↦ hterm_nonneg j)) ih 2
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hsq_le) (mul_nonneg hC_nonneg hx)
        have h3 : C * x * (2 * α₀) ^ 2 = (4 * C * α₀ * x) * α₀ := by ring
        have h4 := mul_le_mul_of_nonneg_right hcrit hα₀_nonneg
        linarith
  have hsum : Summable (fun n : ℕ ↦ α n * x ^ n) := summable_of_sum_range_le hterm_nonneg hpart_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart_le⟩

/-- Quadratic generating-function equation $C x A(x)^2 = A(x) - \alpha_0$ for
$A(x) = \sum_{n=0}^\infty \alpha_n x^n$ when $0 \le x$ and $4 C \alpha_0 x \le 1$. -/
theorem drift_alpha_tsum_quadratic {ε ω q₀ δ z₀_init x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * x ≤ 1) :
    let A : ℝ := ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * x ^ n
    driftRecursionConst ε ω q₀ δ * x * A ^ 2 = A - driftAlphaZero ε ω δ z₀_init := by
  intro A
  let α : ℕ → ℝ := driftAlpha ε ω q₀ δ z₀_init
  let C : ℝ := driftRecursionConst ε ω q₀ δ
  have hsum := (drift_alpha_summable hδ hx hcrit).1
  have hnorm : Summable (fun n : ℕ ↦ ‖α n * x ^ n‖) := by
    refine hsum.congr (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (driftAlpha_nonneg hδ n) (pow_nonneg hx n))]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
  have hshift : (fun n : ℕ ↦ C * x *
        ∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j))) =
      fun n : ℕ ↦ α (n + 1) * x ^ (n + 1) := by
    ext n
    dsimp [α, C]
    rw [driftAlpha_succ, pow_succ']
    have h1 : (∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j))) =
        x ^ n * ∑ j ∈ Finset.range (n + 1), α j * α (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        (α j * x ^ j) * (α (n - j) * x ^ (n - j))
            = (x ^ j * x ^ (n - j)) * (α j * α (n - j)) := by ring
        _ = x ^ n * (α j * α (n - j)) := by rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [h1]
    dsimp [α, C]
    ring
  calc
    C * x * A ^ 2 = C * x * ((∑' n : ℕ, α n * x ^ n) * (∑' n : ℕ, α n * x ^ n)) := by
          dsimp [A, α]; rw [sq]
    _ = C * x * ∑' n : ℕ,
          ∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j)) := by rw [hcauchy]
    _ = ∑' n : ℕ, C * x *
          ∑ j ∈ Finset.range (n + 1), (α j * x ^ j) * (α (n - j) * x ^ (n - j)) := by
          rw [← tsum_mul_left]
    _ = ∑' n : ℕ, α (n + 1) * x ^ (n + 1) := by rw [hshift]
    _ = A - driftAlphaZero ε ω δ z₀_init := by
          have h0 := hsum.tsum_eq_zero_add
          dsimp [A, α] at h0 ⊢
          rw [driftAlpha_zero, pow_zero, mul_one] at h0
          linarith

/-- Closed-form generating function formula
$A(x) = \sum_{n=0}^\infty \alpha_n x^n = \frac{1 - \sqrt{1 - 4 C \alpha_0 x}}{2 C x}$
whenever $0 \le x$, $4 C \alpha_0 x \le 1$, and $C x \neq 0$. -/
theorem drift_alpha_tsum_closed_form {ε ω q₀ δ z₀_init x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * x ≤ 1)
    (hCx : driftRecursionConst ε ω q₀ δ * x ≠ 0) :
    (∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * x ^ n) = (1 - Real.sqrt
        (1 - 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * x)) /
      (2 * driftRecursionConst ε ω q₀ δ * x) := by
  let A : ℝ := ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * x ^ n
  let C : ℝ := driftRecursionConst ε ω q₀ δ
  let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
  change A = (1 - Real.sqrt (1 - 4 * C * α₀ * x)) / (2 * C * x)
  have hC_nonneg : 0 ≤ C := driftRecursionConst_nonneg hδ
  have hA_le : A ≤ 2 * α₀ := (drift_alpha_summable hδ hx hcrit).2
  have hquad : C * x * A ^ 2 = A - α₀ := drift_alpha_tsum_quadratic hδ hx hcrit
  have hsq : (1 - 2 * C * x * A) ^ 2 = 1 - 4 * C * α₀ * x := by
    calc
      (1 - 2 * C * x * A) ^ 2 = 1 - 4 * C * x * (A - C * x * A ^ 2) := by ring
      _ = 1 - 4 * C * α₀ * x := by rw [hquad]; ring
  have hnonneg : 0 ≤ 1 - 2 * C * x * A := by
    have hmul := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 2 * C * x)
    linarith
  have hsqrt : Real.sqrt (1 - 4 * C * α₀ * x) = 1 - 2 * C * x * A := by
    rw [← hsq, Real.sqrt_sq hnonneg]
  have h2Cx : 2 * C * x ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hCx
  rw [hsqrt, eq_div_iff h2Cx]; ring

/-- Comparison inequality $4 C \alpha_0 \delta \le \Gamma$ for $0 < \epsilon \le \delta$ and
$\omega > 0$. -/
theorem drift_four_C_alpha0_delta_le_gamma {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hω : 0 < ω) :
    4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤
      driftGamma ε ω q₀ δ z₀_init := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have hδ0 : δ ≠ 0 := hδ.ne'
  have he_half : Real.exp (ε / (2 * δ)) ≤ 4 := by
    have hle_half : ε / (2 * δ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hhalf_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
        rw [← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hmul
    exact (Real.exp_le_exp.mpr hle_half).trans (by linarith)
  have he_ω : Real.exp (ε / (2 * ω)) ≤ Real.exp (ε / ω) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hα₀_le : driftAlphaZero ε ω δ z₀_init ≤ 4 * Real.exp (ε / ω) * (|z₀_init| + 1 / δ) := by
    rw [driftAlphaZero_def, driftHorizon_def]
    have hexp_prod : Real.exp (ε / (2 * ω) + ε * (1 / (2 * δ))) =
        Real.exp (ε / (2 * ω)) * Real.exp (ε / (2 * δ)) := by rw [Real.exp_add]; congr 2; ring
    rw [hexp_prod]
    have hterm1 : |z₀_init| * (Real.exp (ε / (2 * ω)) * Real.exp (ε / (2 * δ))) ≤
        |z₀_init| * (Real.exp (ε / ω) * 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul he_ω he_half (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)
    have hterm2 : 2 * Real.exp (ε / ω) * (1 / (2 * δ)) ≤ 4 * Real.exp (ε / ω) * (1 / δ) := by
      have h1 : 2 * Real.exp (ε / ω) * (1 / (2 * δ)) = Real.exp (ε / ω) * (1 / δ) := by field_simp
      rw [h1]
      have : 0 ≤ Real.exp (ε / ω) * (1 / δ) := by positivity
      linarith
    linarith
  have h64_le_24 : 64 * (Real.exp 1)⁻¹ ≤ 24 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  rw [driftRecursionConst_def, driftGamma_def]
  have hcancel : 4 * (4 * (Real.exp 1 * δ)⁻¹ * Real.exp (ε / ω) * |q₀|) *
        driftAlphaZero ε ω δ z₀_init * δ =
      16 * (Real.exp 1)⁻¹ * Real.exp (ε / ω) * |q₀| * driftAlphaZero ε ω δ z₀_init := by
    rw [mul_inv]; field_simp; ring
  rw [hcancel]
  calc
    16 * (Real.exp 1)⁻¹ * Real.exp (ε / ω) * |q₀| * driftAlphaZero ε ω δ z₀_init
        ≤ 16 * (Real.exp 1)⁻¹ * Real.exp (ε / ω) * |q₀| *
            (4 * Real.exp (ε / ω) * (|z₀_init| + 1 / δ)) :=
          mul_le_mul_of_nonneg_left hα₀_le (by positivity)
    _ = (64 * (Real.exp 1)⁻¹) * (Real.exp (ε / ω) * Real.exp (ε / ω)) *
          |q₀| * (|z₀_init| + 1 / δ) := by ring
    _ = (64 * (Real.exp 1)⁻¹) * (Real.exp (2 * ε / ω) * |q₀| * (|z₀_init| + 1 / δ)) := by
          rw [← Real.exp_add, show ε / ω + ε / ω = 2 * ε / ω by ring]; ring
    _ ≤ 24 * (Real.exp (2 * ε / ω) * |q₀| * (|z₀_init| + 1 / δ)) :=
          mul_le_mul_of_nonneg_right h64_le_24 (by positivity)
    _ = 24 * Real.exp (2 * ε / ω) * |q₀| * (|z₀_init| + 1 / δ) := by ring

/-- Perturbation series convergence theorem: if $0 < \epsilon < \delta$, $\omega > 0$, $z$ solves
the drift perturbation ODE hierarchy, and $\Gamma < 1$, then $\sum_{n=0}^\infty \alpha_n \delta^n$
converges and $\sum_{n=0}^\infty z_n(t)\delta^n$ converges absolutely on
$[0, \frac{1}{2\delta}]$. -/
theorem suppconvergencelemma {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1) :
    Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) ∧
      ∀ t ∈ Set.Icc 0 (driftHorizon δ),
        Summable (fun n : ℕ ↦ |z n t * δ ^ n|) ∧ Summable (fun n : ℕ ↦ z n t * δ ^ n) := by
  have hδ : 0 < δ := hε.trans hεδ
  have hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤ 1 :=
    (drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le
  have hα_sum := (drift_alpha_summable hδ hδ.le hcrit).1
  refine ⟨hα_sum, fun t ht ↦ ?_⟩
  have Habs : Summable (fun n : ℕ ↦ |z n t * δ ^ n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hα_sum
    rw [abs_mul, abs_of_pos (pow_pos hδ n)]
    exact mul_le_mul_of_nonneg_right
      ((drift_un_le_alpha hε hεδ.le hω hz n).2 t ht) (pow_nonneg hδ.le n)
  have Hnorm : Summable (fun n : ℕ ↦ ‖z n t * δ ^ n‖) := by
    simpa only [Real.norm_eq_abs] using Habs
  exact ⟨Habs, Hnorm.of_norm⟩

/-- Concrete non-vacuity verification on the simulation benchmark parameters
($T = 3$, $\omega = \frac{2\pi}{3}$, $z(0) = \frac{1}{2}$, $\delta = \frac{2}{5}$,
$\epsilon = \frac{1}{10}$, $q_0 = \frac{1}{100}$). -/
theorem suppconvergencelemma_simulation_witness :
    let ε : ℝ := 1 / 10; let ω : ℝ := 2 * Real.pi / 3; let q₀ : ℝ := 1 / 100
    let δ : ℝ := 2 / 5; let z₀_init : ℝ := 1 / 2
    let z : ℕ → ℝ → ℝ := driftPerturbSeq ε ω q₀ δ z₀_init
    IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z ∧ driftGamma ε ω q₀ δ z₀_init < 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (5 / 4),
        Summable (fun n : ℕ ↦ |z n t * δ ^ n|) ∧ Summable (fun n : ℕ ↦ z n t * δ ^ n) := by
  intro ε ω q₀ δ z₀_init z
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hεδ : ε < δ := by dsimp [ε, δ]; norm_num
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z := driftPerturbSeq_isHierarchy hω.ne'
  have hΓ : driftGamma ε ω q₀ δ z₀_init < 1 := by
    rw [driftGamma_def]
    dsimp [ε, ω, q₀, δ, z₀_init]
    have hexp_arg : 2 * (1 / 10 : ℝ) / (2 * Real.pi / 3) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi]
    have hexp_four : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 4 ≠ 0)]
    have hexp_le : Real.exp (2 * (1 / 10 : ℝ) / (2 * Real.pi / 3)) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr hexp_arg).trans hexp_four
    have hval : |(1 / 100 : ℝ)| * (|(1 / 2 : ℝ)| + 1 / (2 / 5 : ℝ)) = 3 / 100 := by norm_num
    calc 24 * Real.exp (2 * (1 / 10 : ℝ) / (2 * Real.pi / 3)) *
          |(1 / 100 : ℝ)| * (|(1 / 2 : ℝ)| + 1 / (2 / 5 : ℝ))
        = 24 * Real.exp (2 * (1 / 10 : ℝ) / (2 * Real.pi / 3)) * (3 / 100) := by
          rw [mul_assoc (_ * _), hval]
      _ ≤ 24 * (4 / 3) * (3 / 100) := by nlinarith
      _ < 1 := by norm_num
  have hconv := (suppconvergencelemma hε hεδ hω hz hΓ).2
  rw [show driftHorizon δ = 5 / 4 by rw [driftHorizon_def]; dsimp [δ]; norm_num] at hconv
  exact ⟨hz, hΓ, hconv⟩

/-- Non-necessity of $\Gamma < 1$: concrete witness with $\Gamma > 1$ for which the majorant
criterion $4 C \alpha_0 \delta \le 1$ still holds, so $\sum_{n=0}^\infty \alpha_n \delta^n$
and $\sum_{n=0}^\infty z_n(t)\delta^n$ still converge absolutely on $[0, \frac{1}{2\delta}]$
($\epsilon = \frac{1}{10}$, $\omega = \frac{2\pi}{3}$, $q_0 = \frac{1}{10}$, $\delta = 1$,
$z(0) = 0$). -/
theorem suppconvergencelemma_not_necessary_witness :
    let ε : ℝ := 1 / 10; let ω : ℝ := 2 * Real.pi / 3; let q₀ : ℝ := 1 / 10
    let δ : ℝ := 1; let z₀_init : ℝ := 0
    let z : ℕ → ℝ → ℝ := driftPerturbSeq ε ω q₀ δ z₀_init
    IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z ∧
      1 < driftGamma ε ω q₀ δ z₀_init ∧
      4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤ 1 ∧
      Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (driftHorizon δ),
        Summable (fun n : ℕ ↦ |z n t * δ ^ n|) ∧ Summable (fun n : ℕ ↦ z n t * δ ^ n) := by
  intro ε ω q₀ δ z₀_init z
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hεδ : ε ≤ δ := by dsimp [ε, δ]; norm_num
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z := driftPerturbSeq_isHierarchy hω.ne'
  have hΓ : 1 < driftGamma ε ω q₀ δ z₀_init := by
    rw [driftGamma_def]
    dsimp [ε, ω, q₀, δ, z₀_init]
    have hexp_ge : 1 ≤ Real.exp (2 * (1 / 10 : ℝ) / (2 * Real.pi / 3)) :=
      Real.one_le_exp (by positivity)
    have hval : |(1 / 10 : ℝ)| * (|(0 : ℝ)| + 1 / (1 : ℝ)) = 1 / 10 := by norm_num
    rw [mul_assoc (24 * _), hval]
    linarith
  have hexp_arg : ε / ω ≤ 1 / 8 := by
    dsimp [ε, ω]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.two_le_pi]
  have hexp_eight : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have hle := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have hexp_neg : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith
    have hexp_pos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hexp_le : Real.exp (ε / ω) ≤ 8 / 7 :=
    (Real.exp_le_exp.mpr hexp_arg).trans hexp_eight
  have hα₀_le : driftAlphaZero ε ω δ z₀_init ≤ 8 / 7 := by
    rw [driftAlphaZero_def, driftHorizon_def]
    dsimp [δ, z₀_init]
    have hzero : |(0 : ℝ)| * Real.exp (ε / (2 * ω) + ε * (1 / (2 * 1))) = 0 := by
      rw [abs_zero, zero_mul]
    rw [hzero, zero_add, show 2 * Real.exp (ε / ω) * (1 / (2 * 1)) = Real.exp (ε / ω) by ring]
    exact hexp_le
  have hC_le : driftRecursionConst ε ω q₀ δ ≤ (4 / 10) * (8 / 7) / (5 / 2) := by
    rw [driftRecursionConst_def]
    dsimp [q₀, δ]
    have he_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_le : (Real.exp 1 * (1 : ℝ))⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := by
      rw [mul_one, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
      exact he_ge
    have hq0 : |(1 / 10 : ℝ)| = 1 / 10 := by norm_num
    rw [hq0]
    calc 4 * (Real.exp 1 * 1)⁻¹ * Real.exp (ε / ω) * (1 / 10)
        = (4 / 10) * (Real.exp 1 * 1)⁻¹ * Real.exp (ε / ω) := by ring
      _ ≤ (4 / 10) * (5 / 2 : ℝ)⁻¹ * (8 / 7) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
            hexp_le (Real.exp_pos _).le (by positivity)
      _ = (4 / 10) * (8 / 7) / (5 / 2) := by ring
  have hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤ 1 := by
    have hα0 : 0 ≤ driftAlphaZero ε ω δ z₀_init := driftAlphaZero_nonneg hδ
    have hprod : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤
        4 * ((4 / 10) * (8 / 7) / (5 / 2)) * (8 / 7) * 1 := by
      dsimp [δ]
      rw [mul_one, mul_one, mul_assoc (4 : ℝ), mul_assoc (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hC_le hα₀_le hα0 (by positivity)) (by norm_num)
    exact hprod.trans (by norm_num)
  have hα_sum : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) :=
    (drift_alpha_summable hδ hδ.le hcrit).1
  refine ⟨hz, hΓ, hcrit, hα_sum, fun t ht ↦ ?_⟩
  have Habs : Summable (fun n : ℕ ↦ |z n t * δ ^ n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hα_sum
    rw [abs_mul, abs_of_pos (pow_pos hδ n)]
    exact mul_le_mul_of_nonneg_right
      ((drift_un_le_alpha hε hεδ hω hz n).2 t ht) (pow_nonneg hδ.le n)
  have Hnorm : Summable (fun n : ℕ ↦ ‖z n t * δ ^ n‖) := by
    simpa only [Real.norm_eq_abs] using Habs
  exact ⟨Habs, Hnorm.of_norm⟩

end Papers.arxiv_2203_11696
