module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructive Triggiani Null-Steering Controls and Discrete Norm Bounds

This module formalizes the finite-dimensional constructive null-steering control of Triggiani
and the associated uniform $L^2$ blow-up estimate for families of finite-dimensional linear
control systems $Y' = A Y + B U$ over $\mathbb{R}$:

1. **Scalar polynomial bump weight**: `triggianiWeightDenom` ($C_{T,k} = \int_0^T t^k (T-t)^k\,dt$)
   and `triggianiWeight` ($f_T(t) = t^k (T-t)^k / C_{T,k}$), with positivity, homogeneity scaling,
   explicit $k = 1$ formulas, smoothness, vanishing of derivatives of order $< k$ at $0$ and $T$,
   scaling of iterated derivatives, and the polynomial-divisibility bound
   `|f_T^{(j-r)}(t)| / t^r ≤ B / T^{j+1}`.
2. **Block Kalman matrix and constructive steering control**: the block Kalman matrix
   `kalmanBlockMatrix` $[B, AB, \dots, A^k B]$, the auxiliary vector `triggianiMu`
   $\mu(t) = -f_T(t) K^{-1} e^{t A} Y_0$, its block slices `triggianiMuComp`, and the
   constructive steering control `triggianiControl`
   $u^*(t) = \sum_{j=0}^k \mu_j^{(j)}(t)$ together with its explicit Leibniz expansion,
   smoothness, and $k = 1$ specialization.
3. **Exact null steering**: under $K K^{-1} = I$ and $T > 0$, the variation-of-constants
   trajectory `Matrix.linearVariationOfConstants` driven by $B u^*$ satisfies the linear ODE
   $Y'(t) = A Y(t) + B u^*(t)$ everywhere, starts at $Y(0) = Y_0$, and reaches $Y(T) = 0$.
4. **Uniform $L^2$ energy bounds and discrete null-control theorem**: a single-system
   multi-scale $L^2(0, T)$ estimate (`exists_triggianiControl_l2_bound_multiscale`) with
   constant depending solely on $k$, the bounded-horizon uniform $T^{-(k+1/2)}$ theorem
   (`triggiani_discrete_null_control_bound`), and concrete `Fin 2` non-vacuity and
   large-horizon sharpness witnesses.

## Main declarations

- `Papers.arxiv_2209_08486.triggianiWeightDenom`,
  `Papers.arxiv_2209_08486.triggianiWeightDenom_def`,
  `Papers.arxiv_2209_08486.triggianiWeightDenom_pos`,
  `Papers.arxiv_2209_08486.triggianiWeightDenom_eq_pow_mul`,
  `Papers.arxiv_2209_08486.triggianiWeightDenom_one_eq`.
- `Papers.arxiv_2209_08486.triggianiWeight`,
  `Papers.arxiv_2209_08486.triggianiWeight_def`,
  `Papers.arxiv_2209_08486.integral_triggianiWeight_eq_one`,
  `Papers.arxiv_2209_08486.triggianiWeight_one_eq`,
  `Papers.arxiv_2209_08486.deriv_triggianiWeight_one_eq`,
  `Papers.arxiv_2209_08486.contDiff_triggianiWeight`,
  `Papers.arxiv_2209_08486.iteratedDeriv_triggianiWeight_zero`,
  `Papers.arxiv_2209_08486.iteratedDeriv_triggianiWeight_endpoint`,
  `Papers.arxiv_2209_08486.iteratedDeriv_triggianiWeight_scaling`,
  `Papers.arxiv_2209_08486.exists_bound_div_pow_iteratedDeriv_triggianiWeight`.
- `Papers.arxiv_2209_08486.kalmanBlockMatrix`,
  `Papers.arxiv_2209_08486.kalmanBlockMatrix_def`,
  `Papers.arxiv_2209_08486.kalmanBlockMatrix_apply`,
  `Papers.arxiv_2209_08486.kalmanBlockMatrix_mulVec`,
  `Papers.arxiv_2209_08486.triggianiMu`,
  `Papers.arxiv_2209_08486.triggianiMu_def`,
  `Papers.arxiv_2209_08486.triggianiMuComp`,
  `Papers.arxiv_2209_08486.triggianiMuComp_def`,
  `Papers.arxiv_2209_08486.triggianiControl`,
  `Papers.arxiv_2209_08486.triggianiControl_def`,
  `Papers.arxiv_2209_08486.triggianiControl_leibniz`,
  `Papers.arxiv_2209_08486.contDiff_triggianiControl`,
  `Papers.arxiv_2209_08486.triggianiControl_k1_eq`.
- `Papers.arxiv_2209_08486.hasDerivAt_linearVariationOfConstants_triggianiControl`,
  `Papers.arxiv_2209_08486.linearVariationOfConstants_triggianiControl_eq_zero`.
- `Papers.arxiv_2209_08486.exists_triggianiControl_l2_bound_multiscale`,
  `Papers.arxiv_2209_08486.triggiani_discrete_null_control_bound`,
  `Papers.arxiv_2209_08486.triggiani_fin2_witness`,
  `Papers.arxiv_2209_08486.triggiani_fin2_large_T_sharpness`.

## Source correspondence

Formalizes Section 1 (`lines 247–294`) of `main.tex`
(`arXiv:2209.08486v1`):
- : finite-dimensional control system driven via
  `Matrix.linearVariationOfConstants` and
  `hasDerivAt_linearVariationOfConstants_triggianiControl`.
- : `kalmanBlockMatrix`, `kalmanBlockMatrix_apply`, `kalmanBlockMatrix_mulVec`.
- : `triggianiWeightDenom`, `triggianiWeight`, and their integral, derivative,
  boundary-vanishing, and scaling properties.
- : `triggianiMu`, `triggianiMuComp`.
- : `triggianiControl`, `triggianiControl_leibniz`, `triggianiControl_k1_eq`,
  and exact null steering `linearVariationOfConstants_triggianiControl_eq_zero`.
- , , , :
  `exists_triggianiControl_l2_bound_multiscale`, `triggiani_discrete_null_control_bound`.

## Formalization Notes

In `Theorem \ref{thm:Discrete}` (`\eqref{controlbound}`), the source states
`‖u_N^*‖_{L^2(0,T)} ≤ C_k^* ‖Y_{N,0}‖ / T^{k + 1/2}` without explicitly recording a finite
horizon cap `T ≤ T₀` (for `T` arbitrarily large, the `j = 0` term scales like `T^{-1/2}`
rather than `T^{-(k+1/2)}`). The theorem `exists_triggianiControl_l2_bound_multiscale` gives
the exact multi-scale bound `∑_{j=0}^k T^{-(j+1/2)}` valid for all `T > 0`,
`triggiani_discrete_null_control_bound` formalizes the uniform `T^{-(k+1/2)}` estimate on
`T ∈ (0, T₀]`, and `triggiani_fin2_large_T_sharpness` proves that a `T`-independent constant
fails as `T → ∞` when `k = 1`.
-/
@[expose] public section
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2209_08486
/-! ### Scalar polynomial bump weight -/
section ScalarWeight
/-- Normalization integral $C_{T,k} = \int_0^T t^k (T - t)^k\,dt$ for the Triggiani scalar
polynomial weight of order $k$ on $[0, T]$. -/
noncomputable def triggianiWeightDenom (k : ℕ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, t ^ k * (T - t) ^ k
/-- Defining integral formula for `triggianiWeightDenom`. -/
theorem triggianiWeightDenom_def (k : ℕ) (T : ℝ) :
    triggianiWeightDenom k T = ∫ t in (0 : ℝ)..T, t ^ k * (T - t) ^ k := rfl

/-- Homogeneity scaling of the weight denominator:
$C_{T,k} = T^{2k + 1} C_{1,k}$ for all $T > 0$. -/
theorem triggianiWeightDenom_eq_pow_mul (k : ℕ) {T : ℝ} (hT : 0 < T) :
    triggianiWeightDenom k T = T ^ (2 * k + 1) * triggianiWeightDenom k 1 := by
  have hTne : T ≠ 0 := hT.ne'
  rw [triggianiWeightDenom_def, triggianiWeightDenom_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ t ^ k * (T - t) ^ k) (a := (0 : ℝ)) (b := (1 : ℝ)) hTne
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hintegrand :
      (∫ x in (0 : ℝ)..1, (T * x) ^ k * (T - T * x) ^ k) =
        T ^ (2 * k) * ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show T - T * x = T * (1 - x) by ring, mul_pow, mul_pow]
    ring
  have hfinal := congrArg (T * ·) hcomp
  simp only [← mul_assoc, mul_inv_cancel₀ hTne, one_mul] at hfinal
  rw [← hfinal, hintegrand]
  ring

/-- Explicit value of the weight denominator for $k = 1$: $C_{T,1} = T^3 / 6$. -/
theorem triggianiWeightDenom_one_eq (T : ℝ) :
    triggianiWeightDenom 1 T = T ^ 3 / 6 := by
  rw [triggianiWeightDenom_def]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ T * s ^ 2 / 2 - s ^ 3 / 3) (t ^ 1 * (T - t) ^ 1) t := by
    intro t _
    convert (((hasDerivAt_pow 2 t).const_mul T).div_const 2).sub
      ((hasDerivAt_pow 3 t).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  ring

/-- Positivity of the weight denominator $C_{T,k} > 0$ for every $k \in \mathbb{N}$ and $T > 0$. -/
theorem triggianiWeightDenom_pos {k : ℕ} {T : ℝ} (hT : 0 < T) :
    0 < triggianiWeightDenom k T := by
  rw [triggianiWeightDenom_def]
  refine intervalIntegral.integral_pos hT
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ k * (T - t) ^ k).continuousOn
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le k) (pow_nonneg (sub_nonneg.mpr ht.2) k))
    ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [show T - T / 2 = T / 2 by ring]
  positivity

/-- Normalized scalar polynomial bump weight
$f_T(t) = t^k (T - t)^k / C_{T,k}$ on $[0, T]$. -/
noncomputable def triggianiWeight (k : ℕ) (T t : ℝ) : ℝ :=
  t ^ k * (T - t) ^ k / triggianiWeightDenom k T

/-- Defining formula for `triggianiWeight`. -/
theorem triggianiWeight_def (k : ℕ) (T t : ℝ) :
    triggianiWeight k T t = t ^ k * (T - t) ^ k / triggianiWeightDenom k T := rfl

/-- Normalization property: $\int_0^T f_T(t)\,dt = 1$ for every $k \in \mathbb{N}$ and $T > 0$. -/
theorem integral_triggianiWeight_eq_one {k : ℕ} {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, triggianiWeight k T t = 1 := by
  simp only [triggianiWeight_def, intervalIntegral.integral_div]
  rw [← triggianiWeightDenom_def]
  exact div_self (triggianiWeightDenom_pos hT).ne'

/-- Explicit formula for the $k = 1$ scalar weight: $f_T(t) = 6 t (T - t) / T^3$ for $T > 0$. -/
theorem triggianiWeight_one_eq {T : ℝ} (hT : 0 < T) (t : ℝ) :
    triggianiWeight 1 T t = 6 * t * (T - t) / T ^ 3 := by
  rw [triggianiWeight_def, triggianiWeightDenom_one_eq]
  field_simp [hT.ne']

/-- Explicit derivative of the $k = 1$ scalar weight:
$f_T'(t) = 6 (T - 2t) / T^3$ for $T > 0$. -/
theorem deriv_triggianiWeight_one_eq {T : ℝ} (hT : 0 < T) (t : ℝ) :
    deriv (triggianiWeight 1 T) t = 6 * (T - 2 * t) / T ^ 3 := by
  rw [show triggianiWeight 1 T = fun s ↦ 6 * s * (T - s) / T ^ 3 from
    funext (triggianiWeight_one_eq hT)]
  have hd : HasDerivAt (fun s : ℝ ↦ 6 * s * (T - s) / T ^ 3)
      ((6 * 1 * (T - t) + 6 * t * (0 - 1)) / T ^ 3) t :=
    (((hasDerivAt_id t).const_mul 6).mul
      ((hasDerivAt_const t T).sub (hasDerivAt_id t))).div_const _
  rw [hd.deriv]
  ring

/-- Smoothness of the scalar polynomial bump weight $f_T \in C^\infty(\mathbb{R})$. -/
theorem contDiff_triggianiWeight (k : ℕ) (T : ℝ) :
    ContDiff ℝ ⊤ (triggianiWeight k T) := by
  unfold triggianiWeight
  fun_prop

/-- Homogeneity scaling of `triggianiWeight`:
$f_T(t) = T^{-1} f_1(t / T)$ for $T > 0$. -/
private lemma triggianiWeight_scaling (k : ℕ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    triggianiWeight k T t = T⁻¹ * triggianiWeight k 1 (t / T) := by
  have hTne : T ≠ 0 := hT.ne'
  have hC1ne : triggianiWeightDenom k 1 ≠ 0 := (triggianiWeightDenom_pos zero_lt_one).ne'
  rw [triggianiWeight_def, triggianiWeight_def, triggianiWeightDenom_eq_pow_mul k hT]
  rw [show 1 - t / T = (T - t) / T by field_simp [hTne], div_pow, div_pow,
    show T ^ (2 * k + 1) = T * T ^ k * T ^ k by rw [pow_succ, two_mul, pow_add]; ring]
  field_simp [hTne, hC1ne]

/-- Every derivative of order $r < k$ of $f_T$ vanishes at $t = 0$. -/
theorem iteratedDeriv_triggianiWeight_zero {k r : ℕ} {T : ℝ} (hr : r < k) :
    iteratedDeriv r (triggianiWeight k T) 0 = 0 := by
  change iteratedDeriv r (fun t ↦ (t ^ k * (T - t) ^ k) / triggianiWeightDenom k T) 0 = 0
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_mul (n := r) (x := (0 : ℝ))
    (by fun_prop : ContDiff ℝ r (fun t : ℝ ↦ t ^ k)).contDiffAt
    (by fun_prop : ContDiff ℝ r (fun t : ℝ ↦ (T - t) ^ k)).contDiffAt, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have hik : i < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hik.ne)]
    simp

/-- Symmetry of the scalar weight around $T / 2$: $f_T(T - t) = f_T(t)$. -/
private lemma triggianiWeight_sub (k : ℕ) (T t : ℝ) :
    triggianiWeight k T (T - t) = triggianiWeight k T t := by
  simp only [triggianiWeight_def, sub_sub_cancel, mul_comm]

/-- Every derivative of order $r < k$ of $f_T$ vanishes at the terminal time $t = T$. -/
theorem iteratedDeriv_triggianiWeight_endpoint {k r : ℕ} {T : ℝ} (hr : r < k) :
    iteratedDeriv r (triggianiWeight k T) T = 0 := by
  have hcomp : iteratedDeriv r (fun t ↦ triggianiWeight k T (T - t)) 0 =
      (-1 : ℝ) ^ r * iteratedDeriv r (triggianiWeight k T) T := by
    simpa [sub_zero, smul_eq_mul] using
      congrFun (iteratedDeriv_comp_const_sub r (triggianiWeight k T) T) 0
  rw [show (fun t ↦ triggianiWeight k T (T - t)) = triggianiWeight k T from
    funext (triggianiWeight_sub k T), iteratedDeriv_triggianiWeight_zero hr] at hcomp
  exact (mul_eq_zero.mp hcomp.symm).resolve_left (pow_ne_zero r (by norm_num))

/-- Homogeneity scaling of iterated derivatives of `triggianiWeight`:
$f_T^{(m)}(t) = T^{-(m+1)} f_1^{(m)}(t / T)$ for all $m \in \mathbb{N}$ and $T > 0$. -/
theorem iteratedDeriv_triggianiWeight_scaling (k m : ℕ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    iteratedDeriv m (triggianiWeight k T) t =
      T ^ (-(m + 1 : ℤ)) * iteratedDeriv m (triggianiWeight k 1) (t / T) := by
  have heq : triggianiWeight k T = fun s ↦ T⁻¹ * triggianiWeight k 1 (T⁻¹ * s) := by
    ext s; rw [triggianiWeight_scaling k hT s, div_eq_inv_mul]
  rw [heq, iteratedDeriv_const_mul_field]
  have hcd : ContDiff ℝ m (triggianiWeight k 1) := (contDiff_triggianiWeight k 1).of_le le_top
  rw [congrFun (iteratedDeriv_comp_const_mul hcd T⁻¹) t, div_eq_inv_mul,
    ← mul_assoc, ← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
  simp [add_comm]

/-- On the unit interval $(0, 1]$, every ratio $|f_1^{(j - r)}(u)| / u^r$ with $0 \le r \le j \le k$
is uniformly bounded by a constant depending only on $k$, $j$, and $r$. -/
private lemma exists_unit_bound_div_pow_iteratedDeriv (k j r : ℕ) (hrj : r ≤ j) (hjk : j ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv (j - r) (triggianiWeight k 1) u| / u ^ r ≤ B := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) ^ k
  have hg_cd : ContDiff ℝ ⊤ g := by fun_prop
  let p : ℝ → ℝ := fun u ↦
    (∑ i ∈ Finset.range (j - r + 1),
      ((j - r).choose i : ℝ) * (k.descFactorial i : ℝ) *
        u ^ (k - i - r) * iteratedDeriv (j - r - i) g u) / triggianiWeightDenom k 1
  have hp_cont : Continuous p := by
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    have hgi : Continuous (iteratedDeriv (j - r - i) g) :=
      hg_cd.continuous_iteratedDeriv (j - r - i) (by simp)
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ |p u|) hp_cont.abs.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  have hderiv : iteratedDeriv (j - r) (triggianiWeight k 1) u = p u * u ^ r := by
    change iteratedDeriv (j - r) (fun s ↦ (s ^ k * g s) / triggianiWeightDenom k 1) u = _
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_mul (n := j - r) (x := u)
      (by fun_prop : ContDiff ℝ (j - r) (fun s : ℝ ↦ s ^ k)).contDiffAt
      (hg_cd.of_le le_top).contDiffAt, div_mul_eq_mul_div]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ j - r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDeriv_pow, show u ^ (k - i) = u ^ (k - i - r) * u ^ r by
      rw [← pow_add]; congr 1; omega]
    ring
  rw [hderiv, abs_mul, abs_of_pos (pow_pos hu.1 r),
    mul_div_cancel_right₀ _ (pow_ne_zero r hu.1.ne')]
  exact (by simpa only [Real.norm_eq_abs, abs_abs] using hM u ⟨hu.1.le, hu.2⟩ : |p u| ≤ M).trans
    (le_max_left M 0)

/-- Polynomial-divisibility bound for iterated derivatives of `triggianiWeight`:
there exists $B \ge 0$ depending only on $k$ such that for all $j \in \{0, \dots, k\}$,
$0 \le r \le j$, $T > 0$, and $t \in (0, T]$,
$|f_T^{(j - r)}(t)| / t^r \le B / T^{j + 1}$. -/
theorem exists_bound_div_pow_iteratedDeriv_triggianiWeight (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin (k + 1), ∀ r ≤ j.1, ∀ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      |iteratedDeriv (j.1 - r) (triggianiWeight k T) t| / t ^ r ≤ B / T ^ (j.1 + 1) := by
  classical
  have hpair : ∀ p : {p : Fin (k + 1) × Fin (k + 1) // p.2.1 ≤ p.1.1},
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        |iteratedDeriv (p.1.1.1 - p.1.2.1) (triggianiWeight k 1) u| / u ^ p.1.2.1 ≤ B :=
    fun ⟨⟨j, r⟩, hrj⟩ ↦
      exists_unit_bound_div_pow_iteratedDeriv k j.1 r.1 hrj (Nat.lt_succ_iff.mp j.2)
  choose Bfun hBnonneg hBspec using hpair
  let B : ℝ := ∑ p : {p : Fin (k + 1) × Fin (k + 1) // p.2.1 ≤ p.1.1}, Bfun p
  refine ⟨B, Finset.sum_nonneg fun p _ ↦ hBnonneg p, fun j r hrj T hT t ht ↦ ?_⟩
  let p : {p : Fin (k + 1) × Fin (k + 1) // p.2.1 ≤ p.1.1} :=
    ⟨(j, ⟨r, lt_of_le_of_lt hrj j.2⟩), hrj⟩
  have hunit : |iteratedDeriv (j.1 - r) (triggianiWeight k 1) (t / T)| / (t / T) ^ r ≤ B :=
    (hBspec p (t / T) ⟨div_pos ht.1 hT, (div_le_one hT).mpr ht.2⟩).trans
      (Finset.single_le_sum (fun q _ ↦ hBnonneg q) (Finset.mem_univ p))
  rw [iteratedDeriv_triggianiWeight_scaling k (j.1 - r) hT t, abs_mul,
    abs_of_pos (zpow_pos hT _)]
  have hscale :
      T ^ (-(↑(j.1 - r) + 1 : ℤ)) * |iteratedDeriv (j.1 - r) (triggianiWeight k 1) (t / T)| /
          t ^ r =
        (|iteratedDeriv (j.1 - r) (triggianiWeight k 1) (t / T)| / (t / T) ^ r) /
          T ^ (j.1 + 1) := by
    rw [div_pow, zpow_neg, ← Nat.cast_add_one, zpow_natCast,
      show T ^ (j.1 + 1) = T ^ (j.1 - r + 1) * T ^ r by rw [← pow_add]; congr 1; omega]
    field_simp [hT.ne', ht.1.ne']
  rw [hscale]
  exact div_le_div_of_nonneg_right hunit (pow_nonneg hT.le _)

end ScalarWeight

/-! ### Block Kalman matrix and constructive steering control -/

section KalmanDefs

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Block Kalman controllability matrix
$K = [B, A B, A^2 B, \dots, A^k B]$ of shape $\alpha \times (\mathrm{Fin}(k+1) \times \iota)$. -/
def kalmanBlockMatrix (k : ℕ) (A : Matrix α α ℝ) (B : Matrix α ι ℝ) :
    Matrix α (Fin (k + 1) × ι) ℝ :=
  Matrix.of fun r jc ↦ (A ^ jc.1.1 * B) r jc.2

/-- Defining formula for `kalmanBlockMatrix`. -/
theorem kalmanBlockMatrix_def (k : ℕ) (A : Matrix α α ℝ) (B : Matrix α ι ℝ) :
    kalmanBlockMatrix k A B = Matrix.of fun r jc ↦ (A ^ jc.1.1 * B) r jc.2 := rfl

/-- Entrywise evaluation of `kalmanBlockMatrix`. -/
@[simp, grind =]
theorem kalmanBlockMatrix_apply (k : ℕ) (A : Matrix α α ℝ) (B : Matrix α ι ℝ)
    (r : α) (jc : Fin (k + 1) × ι) :
    kalmanBlockMatrix k A B r jc = (A ^ jc.1.1 * B) r jc.2 := rfl

/-- Block matrix-vector multiplication identity for `kalmanBlockMatrix`:
$K \mu = \sum_{j=0}^k (A^j B) \mu_j$. -/
theorem kalmanBlockMatrix_mulVec [Fintype ι] (k : ℕ) (A : Matrix α α ℝ) (B : Matrix α ι ℝ)
    (μ : Fin (k + 1) × ι → ℝ) :
    kalmanBlockMatrix k A B *ᵥ μ =
      ∑ j : Fin (k + 1), (A ^ j.1 * B) *ᵥ (fun c ↦ μ (j, c)) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, kalmanBlockMatrix_apply, Finset.sum_apply,
    Fintype.sum_prod_type]

/-- Auxiliary vector-valued function
$\mu(t) = -f_T(t)\, K^{-1} e^{t A} Y_0 \in \mathbb{R}^{\mathrm{Fin}(k+1) \times \iota}$. -/
noncomputable def triggianiMu (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    Fin (k + 1) × ι → ℝ :=
  -(triggianiWeight k T t) • (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀))

/-- Defining formula for `triggianiMu`. -/
theorem triggianiMu_def (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    triggianiMu k A Kinv Y₀ T t =
      -(triggianiWeight k T t) • (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) := rfl

/-- The $j$-th block component $\mu_j(t) \in \mathbb{R}^\iota$ of `triggianiMu`. -/
noncomputable def triggianiMuComp (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ)
    (j : Fin (k + 1)) (t : ℝ) : ι → ℝ :=
  fun c ↦ triggianiMu k A Kinv Y₀ T t (j, c)

/-- Defining formula for `triggianiMuComp`. -/
theorem triggianiMuComp_def (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ)
    (j : Fin (k + 1)) (t : ℝ) :
    triggianiMuComp k A Kinv Y₀ T j t = fun c ↦ triggianiMu k A Kinv Y₀ T t (j, c) := rfl

/-- Constructive Triggiani null-steering control
$u^*(t) = \sum_{j=0}^k \mu_j^{(j)}(t) \in \mathbb{R}^\iota$. -/
noncomputable def triggianiControl [Fintype ι] (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) : ι → ℝ :=
  ∑ j : Fin (k + 1), iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) t

/-- Defining formula for `triggianiControl`. -/
theorem triggianiControl_def [Fintype ι] (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    triggianiControl k A Kinv Y₀ T t =
      ∑ j : Fin (k + 1), iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) t := rfl

end KalmanDefs

section KalmanAnalysis

/-- Continuous linear map extracting the $j$-th block
$\mathbb{R}^{\mathrm{Fin}(k+1) \times \iota} \to \mathbb{R}^\iota$. -/
private noncomputable def blockProjCLM {ι : Type*} [Fintype ι] (k : ℕ) (j : Fin (k + 1)) :
    (Fin (k + 1) × ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v c ↦ v (j, c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Smoothness of the matrix exponential map $t \mapsto e^{t A}$. -/
private lemma contDiff_exp_smul {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
  have han : AnalyticOnNhd ℝ (fun M : Matrix α α ℝ ↦ NormedSpace.exp M) Set.univ :=
    fun M _ ↦ NormedSpace.exp_analytic M
  exact han.contDiff.comp (contDiff_id.smul contDiff_const)

/-- Smoothness of $t \mapsto e^{t A} Y_0$. -/
private lemma contDiff_exp_smul_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (Y₀ : α → ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Y₀) :=
  ((LinearMap.mk₂ ℝ (fun (M : Matrix α α ℝ) (w : α → ℝ) ↦ M *ᵥ w)
    (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
    (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip Y₀
    |>.toContinuousLinearMap).contDiff.comp (contDiff_exp_smul A)

/-- Iterated derivative of $t \mapsto e^{t A} Y_0$:
$\frac{d^r}{dt^r}(e^{t A} Y_0) = (A^r e^{t A}) Y_0$. -/
private lemma iteratedDeriv_exp_smul_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (Y₀ : α → ℝ) :
    ∀ r : ℕ, ∀ t : ℝ,
      iteratedDeriv r (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ Y₀) t =
        (A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀
  | 0, t => by simp
  | r + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ Y₀) =
        fun s ↦ (A ^ r) *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀) := by
      ext s i; rw [iteratedDeriv_exp_smul_mulVec A Y₀ r s, Matrix.mulVec_mulVec]
    rw [hfun]
    let L : (α → ℝ) →L[ℝ] (α → ℝ) := (A ^ r).mulVecLin.toContinuousLinearMap
    have hd : HasDerivAt (fun s ↦ L (NormedSpace.exp (s • A) *ᵥ Y₀))
        (L ((A * NormedSpace.exp (t • A)) *ᵥ Y₀)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul_mulVec A Y₀ t)
    change deriv (fun s ↦ L (NormedSpace.exp (s • A) *ᵥ Y₀)) t = _
    rw [hd.deriv]
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, pow_succ, Matrix.mul_assoc]

/-- Continuous linear maps commute with `iteratedDeriv`. -/
private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : ContDiff ℝ ⊤ f) :
    ∀ n : ℕ, ∀ t : ℝ, iteratedDeriv n (fun s ↦ L (f s)) t = L (iteratedDeriv n f t)
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun s ↦ L (f s)) = fun s ↦ L (iteratedDeriv n f s) from
        funext (iteratedDeriv_comp_clm L hf n)]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable_iteratedDeriv n (by simp)).differentiableAt.hasDerivAt)).deriv

/-- Iterated derivatives of a real-analytic map remain real-analytic. -/
private lemma contDiff_top_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact (hf.analyticOnNhd.iterated_deriv n).contDiff

/-- Leibniz rule for `iteratedDeriv` of scalar multiplication of a smooth scalar function and a
smooth vector-valued function. -/
private lemma iteratedDeriv_smul_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ∀ n : ℕ, ∀ t : ℝ,
      iteratedDeriv n (fun s ↦ f s • g s) t =
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) • (iteratedDeriv (n - r) f t • iteratedDeriv r g t)
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun s ↦ f s • g s) = fun s ↦ ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) • (iteratedDeriv (n - r) f s • iteratedDeriv r g s) from
        funext (iteratedDeriv_smul_vector hf hg n)]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        HasDerivAt
          (fun s ↦ (n.choose r : ℝ) • (iteratedDeriv (n - r) f s • iteratedDeriv r g s))
          ((n.choose r : ℝ) •
            (iteratedDeriv (n - r) f t • iteratedDeriv (r + 1) g t +
             iteratedDeriv (n - r + 1) f t • iteratedDeriv r g t)) t := by
      intro r _
      have hdf : HasDerivAt (iteratedDeriv (n - r) f) (iteratedDeriv (n - r + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv (n - r) (by simp)).differentiableAt.hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g t) t := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv r (by simp)).differentiableAt.hasDerivAt
      exact (hdf.smul hdg).const_smul (n.choose r : ℝ)
    rw [(HasDerivAt.fun_sum hterm).deriv]
    simp only [smul_add, Finset.sum_add_distrib]
    have hshift :
        (∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) • (iteratedDeriv (n - r) f t • iteratedDeriv (r + 1) g t)) =
        (∑ r ∈ Finset.range n,
          (n.choose r : ℝ) • (iteratedDeriv (n + 1 - (r + 1)) f t • iteratedDeriv (r + 1) g t)) +
        ((n.choose n : ℝ) • (iteratedDeriv 0 f t • iteratedDeriv (n + 1) g t)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Nat.add_sub_add_right]
      · simp
    have hfirst :
        (∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) • (iteratedDeriv (n - r + 1) f t • iteratedDeriv r g t)) =
        (∑ r ∈ Finset.range n,
          (n.choose (r + 1) : ℝ) •
            (iteratedDeriv (n + 1 - (r + 1)) f t • iteratedDeriv (r + 1) g t)) +
        ((n.choose 0 : ℝ) • (iteratedDeriv (n + 1) f t • iteratedDeriv 0 g t)) := by
      rw [Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < n := Finset.mem_range.mp hr
      rw [show n - (r + 1) + 1 = n + 1 - (r + 1) by omega]
    have hmid :
        (∑ r ∈ Finset.range n,
          (n.choose r : ℝ) •
            (iteratedDeriv (n + 1 - (r + 1)) f t • iteratedDeriv (r + 1) g t)) +
        (∑ r ∈ Finset.range n,
          (n.choose (r + 1) : ℝ) •
            (iteratedDeriv (n + 1 - (r + 1)) f t • iteratedDeriv (r + 1) g t)) =
        ∑ r ∈ Finset.range n,
          ((n + 1).choose (r + 1) : ℝ) •
            (iteratedDeriv (n + 1 - (r + 1)) f t • iteratedDeriv (r + 1) g t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ n r]
    rw [hshift, hfirst, Finset.sum_range_succ', Finset.sum_range_succ, ← hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.sub_self]
    abel

/-- Smoothness of `triggianiMu`. -/
private lemma contDiff_triggianiMu {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ) :
    ContDiff ℝ ⊤ (triggianiMu k A Kinv Y₀ T) :=
  (contDiff_triggianiWeight k T).neg.smul
    (Kinv.mulVecLin.toContinuousLinearMap.contDiff.comp (contDiff_exp_smul_mulVec A Y₀))

/-- Smoothness of each block slice `triggianiMuComp`. -/
private lemma contDiff_triggianiMuComp {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ) (j : Fin (k + 1)) :
    ContDiff ℝ ⊤ (triggianiMuComp k A Kinv Y₀ T j) := by
  change ContDiff ℝ ⊤ (fun s ↦ blockProjCLM k j (triggianiMu k A Kinv Y₀ T s))
  exact (blockProjCLM k j).contDiff.comp (contDiff_triggianiMu k A Kinv Y₀ T)

/-- Iterated derivative of the $j$-th block component `triggianiMuComp` via the Leibniz rule. -/
private lemma iteratedDeriv_triggianiMuComp {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ)
    (j : Fin (k + 1)) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (triggianiMuComp k A Kinv Y₀ T j) t =
      -∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) •
          (iteratedDeriv (m - r) (triggianiWeight k T) t •
            blockProjCLM k j (Kinv *ᵥ ((A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀))) := by
  change iteratedDeriv m (fun s ↦ blockProjCLM k j (triggianiMu k A Kinv Y₀ T s)) t = _
  rw [iteratedDeriv_comp_clm (blockProjCLM k j) (contDiff_triggianiMu k A Kinv Y₀ T) m t]
  have hf : ContDiff ℝ ⊤ (fun s ↦ -(triggianiWeight k T s)) := (contDiff_triggianiWeight k T).neg
  have hg : ContDiff ℝ ⊤ (fun s ↦ Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀)) :=
    Kinv.mulVecLin.toContinuousLinearMap.contDiff.comp (contDiff_exp_smul_mulVec A Y₀)
  change blockProjCLM k j (iteratedDeriv m (fun s ↦ -(triggianiWeight k T s) •
    (Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀))) t) = _
  rw [iteratedDeriv_smul_vector hf hg m t, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, map_smul, iteratedDeriv_fun_neg, neg_smul, smul_neg]
  congr 3
  have hK := iteratedDeriv_comp_clm Kinv.mulVecLin.toContinuousLinearMap
    (contDiff_exp_smul_mulVec A Y₀) r t
  change iteratedDeriv r (fun s ↦ Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀)) t =
    Kinv *ᵥ iteratedDeriv r (fun s ↦ NormedSpace.exp (s • A) *ᵥ Y₀) t at hK
  rw [hK, iteratedDeriv_exp_smul_mulVec A Y₀ r t]

/-- Explicit Leibniz expansion of `triggianiControl`:
$u^*(t) = -\sum_{j=0}^k \sum_{r=0}^j \binom{j}{r} f_T^{(j-r)}(t)
  \left(K^{-1} A^r e^{t A} Y_0\right)_j$. -/
theorem triggianiControl_leibniz {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    triggianiControl k A Kinv Y₀ T t =
      -∑ j : Fin (k + 1), ∑ r ∈ Finset.range (j.1 + 1),
        (j.1.choose r : ℝ) •
          (iteratedDeriv (j.1 - r) (triggianiWeight k T) t •
            fun c ↦
              (Kinv *ᵥ ((A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀)) (j, c)) := by
  rw [triggianiControl_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_triggianiMuComp]
  rfl

/-- Smoothness of the constructive Triggiani control
$u^* \in C^\infty(\mathbb{R}; \mathbb{R}^\iota)$. -/
theorem contDiff_triggianiControl {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ) :
    ContDiff ℝ ⊤ (triggianiControl k A Kinv Y₀ T) := by
  rw [show triggianiControl k A Kinv Y₀ T =
      fun t ↦ ∑ j : Fin (k + 1), iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) t from
    funext (triggianiControl_def k A Kinv Y₀ T)]
  exact ContDiff.sum fun j _ ↦
    contDiff_top_iteratedDeriv (contDiff_triggianiMuComp k A Kinv Y₀ T j) j.1

/-- Specialization of `triggianiControl` for $k = 1$:
$u^*(t) = \mu_0(t) + \mu_1'(t)$. -/
theorem triggianiControl_k1_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (A : Matrix α α ℝ) (Kinv : Matrix (Fin 2 × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    triggianiControl 1 A Kinv Y₀ T t =
      triggianiMuComp 1 A Kinv Y₀ T 0 t +
        deriv (triggianiMuComp 1 A Kinv Y₀ T 1) t := by
  rw [triggianiControl_def, Fin.sum_univ_two]
  simp [iteratedDeriv_zero, iteratedDeriv_one]

/-- Every derivative of `triggianiMuComp` of order $m < k$ vanishes at $t = 0$. -/
private lemma iteratedDeriv_triggianiMuComp_zero {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ)
    (j : Fin (k + 1)) {m : ℕ} (hm : m < k) :
    iteratedDeriv m (triggianiMuComp k A Kinv Y₀ T j) 0 = 0 := by
  rw [iteratedDeriv_triggianiMuComp, Finset.sum_eq_zero, neg_zero]
  intro r _
  rw [iteratedDeriv_triggianiWeight_zero (lt_of_le_of_lt (Nat.sub_le m r) hm), zero_smul, smul_zero]

/-- Every derivative of `triggianiMuComp` of order $m < k$ vanishes at $t = T$. -/
private lemma iteratedDeriv_triggianiMuComp_endpoint {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (k : ℕ) (A : Matrix α α ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T : ℝ)
    (j : Fin (k + 1)) {m : ℕ} (hm : m < k) :
    iteratedDeriv m (triggianiMuComp k A Kinv Y₀ T j) T = 0 := by
  rw [iteratedDeriv_triggianiMuComp, Finset.sum_eq_zero, neg_zero]
  intro r _
  rw [iteratedDeriv_triggianiWeight_endpoint (lt_of_le_of_lt (Nat.sub_le m r) hm),
    zero_smul, smul_zero]

end KalmanAnalysis

/-! ### Exact null steering -/

section ExactSteering

/-- Derivative of a matrix-vector product $s \mapsto M(s) *ᵥ v(s)$. -/
private lemma hasDerivAt_mulVec_fun {α : Type*} [Fintype α]
    {M M' : ℝ → Matrix α α ℝ} {v v' : ℝ → α → ℝ} {s : ℝ}
    (hM : HasDerivAt M (M' s) s) (hv : HasDerivAt v (v' s) s) :
    HasDerivAt (fun t ↦ M t *ᵥ v t) (M' s *ᵥ v s + M s *ᵥ v' s) s := by
  rw [hasDerivAt_pi]
  intro i
  change HasDerivAt (fun t ↦ ∑ l : α, M t i l * v t l)
    (∑ l : α, M' s i l * v s l + ∑ l : α, M s i l * v' s l) s
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ ↦
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) l).mul ((hasDerivAt_pi.mp hv) l)

/-- Continuity of a matrix-vector product $s \mapsto M(s) *ᵥ v(s)$. -/
private lemma continuous_mulVec_fun {α : Type*} [Fintype α]
    {M : ℝ → Matrix α α ℝ} {v : ℝ → α → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun s ↦ M s *ᵥ v s) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_apply l).comp ((continuous_apply i).comp hM)).mul ((continuous_apply l).comp hv)

/-- Single integration-by-parts step for the Duhamel integral:
for $g \in C^\infty(\mathbb{R}; \mathbb{R}^\iota)$ vanishing at $0$ and $T$,
$\int_0^T e^{(T - s) A} (A^r B g'(s))\,ds = \int_0^T e^{(T - s) A} (A^{r+1} B g(s))\,ds$. -/
private lemma integral_exp_mulVec_deriv_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (A : Matrix α α ℝ) (B : Matrix α ι ℝ) (r : ℕ) (T : ℝ) {g : ℝ → ι → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hg0 : g 0 = 0) (hgT : g T = 0) :
    (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ deriv g s)) =
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s) := by
  let F : ℝ → α → ℝ := fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ g s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F
        (-(NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) +
          NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ deriv g s)) s := by
    intro s _
    have hM : HasDerivAt (fun t ↦ NormedSpace.exp ((T - t) • A))
        (-(NormedSpace.exp ((T - s) • A) * A)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const A (T - s)).scomp s ((hasDerivAt_id s).const_sub T)
    let L : (ι → ℝ) →L[ℝ] (α → ℝ) := (A ^ r * B).mulVecLin.toContinuousLinearMap
    have hv : HasDerivAt (fun t ↦ (A ^ r * B) *ᵥ g t) ((A ^ r * B) *ᵥ deriv g s) s :=
      L.hasFDerivAt.comp_hasDerivAt s ((hg.differentiable (by simp)).differentiableAt.hasDerivAt)
    refine (hasDerivAt_mulVec_fun (M' := fun t ↦ -(NormedSpace.exp ((T - t) • A) * A))
      (v' := fun t ↦ (A ^ r * B) *ᵥ deriv g t) hM hv).congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, pow_succ', ← Matrix.mul_assoc A (A ^ r) B]
  have hMcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((T - s) • A)) :=
    (contDiff_exp_smul A).continuous.comp (continuous_const.sub continuous_id)
  have hint1 : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) volume 0 T :=
    (continuous_mulVec_fun hMcont
      ((A ^ (r + 1) * B).mulVecLin.toContinuousLinearMap.continuous.comp
        hg.continuous)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ deriv g s)) volume 0 T :=
    (continuous_mulVec_fun hMcont
      ((A ^ r * B).mulVecLin.toContinuousLinearMap.continuous.comp
        (hg.continuous_deriv (by simp)))).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.neg.add hint2)
  rw [show F T = 0 by simp [F, hgT], show F 0 = 0 by simp [F, hg0], sub_self] at hftc
  have hsplit := intervalIntegral.integral_add hint1.neg hint2
  have hneg :
      (∫ s in (0 : ℝ)..T,
        (-fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) s) =
      -(∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) :=
    intervalIntegral.integral_neg
  change (∫ s in (0 : ℝ)..T,
      (-fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) s +
        NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ deriv g s)) = 0 at hftc
  rw [hsplit] at hftc
  change (∫ s in (0 : ℝ)..T,
      (-fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + 1) * B) *ᵥ g s)) s) +
      (∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ deriv g s)) = 0 at hftc
  rw [hneg] at hftc
  exact (neg_add_eq_zero.mp hftc).symm

/-- Iterated integration by parts for the Duhamel integral:
if $g \in C^\infty(\mathbb{R}; \mathbb{R}^\iota)$ satisfies $g^{(m)}(0) = g^{(m)}(T) = 0$
for all $m < j$, then
$\int_0^T e^{(T - s) A} (A^r B g^{(j)}(s))\,ds = \int_0^T e^{(T - s) A} (A^{r+j} B g(s))\,ds$. -/
private lemma integral_exp_mulVec_iteratedDeriv_eq {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (A : Matrix α α ℝ) (B : Matrix α ι ℝ) (T : ℝ) {g : ℝ → ι → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∀ j r : ℕ,
      (∀ m < j, iteratedDeriv m g 0 = 0) →
      (∀ m < j, iteratedDeriv m g T = 0) →
      (∫ s in (0 : ℝ)..T,
          NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ r * B) *ᵥ iteratedDeriv j g s)) =
        ∫ s in (0 : ℝ)..T,
          NormedSpace.exp ((T - s) • A) *ᵥ ((A ^ (r + j) * B) *ᵥ g s)
  | 0, r, _, _ => by simp
  | j + 1, r, h0, hT => by
    have hstep := integral_exp_mulVec_deriv_eq A B r T
      (contDiff_top_iteratedDeriv hg j)
      (h0 j (Nat.lt_succ_self j)) (hT j (Nat.lt_succ_self j))
    rw [(iteratedDeriv_succ (n := j) (f := g)).symm] at hstep
    rw [hstep, integral_exp_mulVec_iteratedDeriv_eq A B T hg j (r + 1)
      (fun m hm ↦ h0 m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hT m (Nat.lt_succ_of_lt hm)),
      show r + 1 + j = r + (j + 1) by omega]

/-- Differential-equation satisfaction for `Matrix.linearVariationOfConstants` driven by
`triggianiControl`: the trajectory $Y(t)$ is differentiable everywhere and satisfies
$Y'(t) = A Y(t) + B u^*(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearVariationOfConstants_triggianiControl {α ι : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] (k : ℕ) (A : Matrix α α ℝ) (B : Matrix α ι ℝ)
    (Kinv : Matrix (Fin (k + 1) × ι) α ℝ) (Y₀ : α → ℝ) (T t : ℝ) :
    HasDerivAt
      (Matrix.linearVariationOfConstants A
        (fun s ↦ B *ᵥ triggianiControl k A Kinv Y₀ T s) 0 Y₀)
      (A *ᵥ Matrix.linearVariationOfConstants A
          (fun s ↦ B *ᵥ triggianiControl k A Kinv Y₀ T s) 0 Y₀ t +
        B *ᵥ triggianiControl k A Kinv Y₀ T t) t := by
  let f : ℝ → α → ℝ := fun s ↦ B *ᵥ triggianiControl k A Kinv Y₀ T s
  have hf_cont : Continuous f :=
    B.mulVecLin.toContinuousLinearMap.continuous.comp
      (contDiff_triggianiControl k A Kinv Y₀ T).continuous
  let g : ℝ → α → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hg_cont : Continuous g :=
    continuous_mulVec_fun ((contDiff_exp_smul A).continuous.comp continuous_neg) hf_cont
  have hYeq : Matrix.linearVariationOfConstants A f 0 Y₀ =
      fun s ↦ NormedSpace.exp (s • A) *ᵥ (Y₀ + ∫ u in (0 : ℝ)..s, g u) := by
    ext s i
    rw [Matrix.linearVariationOfConstants_def, sub_zero, Matrix.mulVec_add]
    have hcomm : (∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u) =
        NormedSpace.exp (s • A) *ᵥ (∫ u in (0 : ℝ)..s, g u) := by
      let L : (α → ℝ) →L[ℝ] (α → ℝ) := (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap
      exact L.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 s)
    have hint_eq : (∫ u in (0 : ℝ)..s, NormedSpace.exp ((s - u) • A) *ᵥ f u) =
        ∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g, Matrix.mulVec_mulVec, sub_eq_add_neg, add_smul]
      rw [Matrix.exp_add_of_commute (s • A) ((-u) • A)
        (((Commute.refl A).smul_left s).smul_right (-u))]
    rw [hint_eq, hcomm]
  rw [hYeq]
  have hM : HasDerivAt (fun s ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hprim : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds t)) hg_cont.continuousAt
  refine (hasDerivAt_mulVec_fun (M' := fun s ↦ A * NormedSpace.exp (s • A))
    (v' := fun s ↦ g s) hM (hprim.const_add Y₀)).congr_deriv ?_
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • A) ((-t) • A)
      (((Commute.refl A).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero]
  rw [(Matrix.mulVec_mulVec _ _ _).symm,
    show NormedSpace.exp (t • A) *ᵥ g t = f t by
      simp only [g, Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]]

/-- Exact null steering of the constructive Triggiani control:
if $K K^{-1} = I$ and $T > 0$, then the solution of $Y' = A Y + B u^*$ with $Y(0) = Y_0$
reaches $Y(T) = 0$. -/
theorem linearVariationOfConstants_triggianiControl_eq_zero {α ι : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] {k : ℕ} {A : Matrix α α ℝ} {B : Matrix α ι ℝ}
    {Kinv : Matrix (Fin (k + 1) × ι) α ℝ} (Y₀ : α → ℝ) {T : ℝ}
    (hK : kalmanBlockMatrix k A B * Kinv = 1) (hT : 0 < T) :
    Matrix.linearVariationOfConstants A
      (fun s ↦ B *ᵥ triggianiControl k A Kinv Y₀ T s) 0 Y₀ T = 0 := by
  rw [Matrix.linearVariationOfConstants_def, sub_zero]
  have hMcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((T - s) • A)) :=
    (contDiff_exp_smul A).continuous.comp (continuous_const.sub continuous_id)
  have hsplit :
      (∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ triggianiControl k A Kinv Y₀ T s)) =
      ∑ j : Fin (k + 1),
        ∫ s in (0 : ℝ)..T,
          NormedSpace.exp ((T - s) • A) *ᵥ
            (B *ᵥ iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) s) := by
    have hcongr : (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ
        (B *ᵥ triggianiControl k A Kinv Y₀ T s)) =
      fun s ↦ ∑ j : Fin (k + 1),
        NormedSpace.exp ((T - s) • A) *ᵥ
          (B *ᵥ iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) s) := by
      ext s i; simp only [triggianiControl_def, Matrix.mulVec_sum, Finset.sum_apply]
    rw [hcongr, intervalIntegral.integral_finsetSum]
    intro j _
    exact (continuous_mulVec_fun hMcont (B.mulVecLin.toContinuousLinearMap.continuous.comp
      ((contDiff_triggianiMuComp k A Kinv Y₀ T j).continuous_iteratedDeriv j.1
        (by simp)))).intervalIntegrable 0 T
  have hibp : ∀ j : Fin (k + 1),
      (∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ
          (B *ᵥ iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) s)) =
      ∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ
          ((A ^ j.1 * B) *ᵥ triggianiMuComp k A Kinv Y₀ T j s) := by
    intro j
    simpa only [pow_zero, Matrix.one_mul, zero_add] using
      integral_exp_mulVec_iteratedDeriv_eq A B T
        (contDiff_triggianiMuComp k A Kinv Y₀ T j) j.1 0
        (fun m hm ↦ iteratedDeriv_triggianiMuComp_zero k A Kinv Y₀ T j
          (lt_of_lt_of_le hm (Nat.lt_succ_iff.mp j.2)))
        (fun m hm ↦ iteratedDeriv_triggianiMuComp_endpoint k A Kinv Y₀ T j
          (lt_of_lt_of_le hm (Nat.lt_succ_iff.mp j.2)))
  have hsum_eq :
      (∑ j : Fin (k + 1),
        ∫ s in (0 : ℝ)..T,
          NormedSpace.exp ((T - s) • A) *ᵥ
            (B *ᵥ iteratedDeriv j.1 (triggianiMuComp k A Kinv Y₀ T j) s)) =
      ∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((T - s) • A) *ᵥ
          (kalmanBlockMatrix k A B *ᵥ triggianiMu k A Kinv Y₀ T s) := by
    simp_rw [hibp]
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [kalmanBlockMatrix_mulVec, Matrix.mulVec_sum]; rfl
    · intro j _
      exact (continuous_mulVec_fun hMcont
        ((A ^ j.1 * B).mulVecLin.toContinuousLinearMap.continuous.comp
          (contDiff_triggianiMuComp k A Kinv Y₀ T j).continuous)).intervalIntegrable 0 T
  have hintegrand : ∀ s : ℝ,
      NormedSpace.exp ((T - s) • A) *ᵥ
          (kalmanBlockMatrix k A B *ᵥ triggianiMu k A Kinv Y₀ T s) =
        -(triggianiWeight k T s) • (NormedSpace.exp (T • A) *ᵥ Y₀) := by
    intro s
    rw [triggianiMu_def, Matrix.mulVec_smul, Matrix.mulVec_smul,
      show kalmanBlockMatrix k A B *ᵥ (Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀)) =
        NormedSpace.exp (s • A) *ᵥ Y₀ by rw [Matrix.mulVec_mulVec, hK, Matrix.one_mulVec],
      Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute ((T - s) • A) (s • A)
        (((Commute.refl A).smul_left (T - s)).smul_right s), ← add_smul, sub_add_cancel]
  rw [hsplit, hsum_eq]
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_neg,
    integral_triggianiWeight_eq_one hT, neg_smul, one_smul, add_neg_cancel]

end ExactSteering

/-! ### Norm estimates and discrete null-control theorem -/

section NormEstimates

/-- Euclidean norm of a block slice is bounded by the Euclidean norm of the full product vector. -/
private lemma norm_blockSlice_le {k : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin (k + 1) × ι → ℝ) (j : Fin (k + 1)) :
    ‖WithLp.toLp 2 (fun c : ι ↦ v (j, c))‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j' : Fin (k + 1) ↦ ∑ c : ι, ‖v (j', c)‖ ^ 2)
    (fun j' _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Pointwise Euclidean norm bound for a single Leibniz term in `triggianiControl`. -/
private lemma norm_triggianiControl_term_le {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {k : ℕ} {A : Matrix α α ℝ} {Kinv : Matrix (Fin (k + 1) × ι) α ℝ}
    {C_k E_k B T t : ℝ} (hC : 0 ≤ C_k) (hKinv : ‖Kinv‖ ≤ C_k)
    (hExp : ∀ j : Fin (k + 1), ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1)
    (hB : ∀ j : Fin (k + 1), ∀ r ≤ j.1, ∀ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      |iteratedDeriv (j.1 - r) (triggianiWeight k T) t| / t ^ r ≤ B / T ^ (j.1 + 1))
    (hT : 0 < T) (Y₀ : α → ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) T)
    (j : Fin (k + 1)) (r : ℕ) (hrj : r ≤ j.1) :
    ‖((j.1.choose r : ℝ) * iteratedDeriv (j.1 - r) (triggianiWeight k T) t) •
        WithLp.toLp 2 (fun c : ι ↦
          (Kinv *ᵥ ((A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀)) (j, c))‖ ≤
      (j.1.choose r : ℝ) * (B / T ^ (j.1 + 1)) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ := by
  have hrlt : r < k + 1 := lt_of_le_of_lt hrj j.2
  have hE : 0 ≤ E_k := by
    have h0 := hExp ⟨0, Nat.zero_lt_succ k⟩ 1 zero_lt_one
    simp only [pow_zero, one_mul, div_one] at h0
    exact le_trans (norm_nonneg _) h0
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  let v : α → ℝ := (A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ (E_k / t ^ r) * ‖WithLp.toLp 2 Y₀‖ :=
    ((A ^ r * NormedSpace.exp (t • A)).l2_opNorm_mulVec (WithLp.toLp 2 Y₀)).trans
      (mul_le_mul_of_nonneg_right (hExp ⟨r, hrlt⟩ t ht.1) (norm_nonneg _))
  have hKv_norm : ‖WithLp.toLp 2 (Kinv *ᵥ v)‖ ≤ C_k * (E_k / t ^ r) * ‖WithLp.toLp 2 Y₀‖ :=
    ((Kinv.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
      (mul_le_mul hKinv hv_norm (norm_nonneg _) hC)).trans_eq (by ring)
  have hslice : ‖WithLp.toLp 2 (fun c : ι ↦ (Kinv *ᵥ v) (j, c))‖ ≤
      C_k * (E_k / t ^ r) * ‖WithLp.toLp 2 Y₀‖ :=
    (norm_blockSlice_le (Kinv *ᵥ v) j).trans hKv_norm
  have hmul := mul_le_mul_of_nonneg_left hslice
    (mul_nonneg (Nat.cast_nonneg (j.1.choose r))
      (abs_nonneg (iteratedDeriv (j.1 - r) (triggianiWeight k T) t)))
  rw [show (j.1.choose r : ℝ) * |iteratedDeriv (j.1 - r) (triggianiWeight k T) t| *
        (C_k * (E_k / t ^ r) * ‖WithLp.toLp 2 Y₀‖) =
      (j.1.choose r : ℝ) * (|iteratedDeriv (j.1 - r) (triggianiWeight k T) t| / t ^ r) *
        C_k * E_k * ‖WithLp.toLp 2 Y₀‖ by ring] at hmul
  have hfac : 0 ≤ C_k * E_k * ‖WithLp.toLp 2 Y₀‖ := by positivity
  have h1 : (j.1.choose r : ℝ) * (|iteratedDeriv (j.1 - r) (triggianiWeight k T) t| / t ^ r) ≤
      (j.1.choose r : ℝ) * (B / T ^ (j.1 + 1)) :=
    mul_le_mul_of_nonneg_left (hB j r hrj T hT t ht) (Nat.cast_nonneg _)
  exact hmul.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hfac)

/-- Pointwise Euclidean norm bound on `triggianiControl` on $(0, T]$ from operator-norm bounds
on `Kinv` and `A^r * exp(t • A)`. -/
private lemma norm_triggianiControl_le_of_bounds {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {k : ℕ} {A : Matrix α α ℝ}
    {Kinv : Matrix (Fin (k + 1) × ι) α ℝ} {C_k E_k B : ℝ}
    (hC : 0 ≤ C_k) (hE : 0 ≤ E_k) (hKinv : ‖Kinv‖ ≤ C_k)
    (hExp : ∀ j : Fin (k + 1), ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1)
    (hB : ∀ j : Fin (k + 1), ∀ r ≤ j.1, ∀ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      |iteratedDeriv (j.1 - r) (triggianiWeight k T) t| / t ^ r ≤ B / T ^ (j.1 + 1))
    {T : ℝ} (hT : 0 < T) (Y₀ : α → ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    ‖WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)‖ ≤
      ((2 : ℝ) ^ k * B) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ *
        ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 : ℝ)) := by
  have htoLp_eq : WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t) =
      -∑ j : Fin (k + 1), ∑ r ∈ Finset.range (j.1 + 1),
        ((j.1.choose r : ℝ) * iteratedDeriv (j.1 - r) (triggianiWeight k T) t) •
          WithLp.toLp 2 (fun c : ι ↦
            (Kinv *ᵥ ((A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀)) (j, c)) := by
    rw [triggianiControl_leibniz, WithLp.toLp_neg, WithLp.toLp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.toLp_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_smul, WithLp.toLp_smul, WithLp.toLp_smul]
  rw [htoLp_eq, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hsum_j :
      (∑ j : Fin (k + 1),
        ‖∑ r ∈ Finset.range (j.1 + 1),
          ((j.1.choose r : ℝ) * iteratedDeriv (j.1 - r) (triggianiWeight k T) t) •
            WithLp.toLp 2 (fun c : ι ↦
              (Kinv *ᵥ ((A ^ r * NormedSpace.exp (t • A)) *ᵥ Y₀)) (j, c))‖) ≤
      ∑ j : Fin (k + 1),
        ((2 : ℝ) ^ k * B) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ * T ^ (-(j.1 + 1 : ℝ)) := by
    refine Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun r hr ↦ norm_triggianiControl_term_le hC hKinv hExp hB hT Y₀ ht j r
      (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      show (∑ r ∈ Finset.range (j.1 + 1), (j.1.choose r : ℝ)) = (2 : ℝ) ^ j.1 by
        exact_mod_cast Nat.sum_range_choose j.1]
    have hpow2 : (2 : ℝ) ^ j.1 ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp j.2)
    have hB0 : 0 ≤ B := by
      have h0 := hB ⟨0, Nat.zero_lt_succ k⟩ 0 le_rfl 1 zero_lt_one 1 ⟨zero_lt_one, le_rfl⟩
      simp only [Nat.sub_zero, pow_zero, div_one, zero_add, pow_one] at h0
      exact le_trans (abs_nonneg _) h0
    rw [show T ^ (-(j.1 + 1 : ℝ)) = (T ^ (j.1 + 1))⁻¹ by
      rw [Real.rpow_neg hT.le, ← Nat.cast_add_one, Real.rpow_natCast]]
    have hfac : 0 ≤ B / T ^ (j.1 + 1) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ := by positivity
    have hstep := mul_le_mul_of_nonneg_right hpow2 hfac
    have hleft : (2 : ℝ) ^ j.1 * (B / T ^ (j.1 + 1) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖) =
        (2 : ℝ) ^ j.1 * (B / T ^ (j.1 + 1)) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ := by ring
    have hright : (2 : ℝ) ^ k * (B / T ^ (j.1 + 1) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖) =
        (2 : ℝ) ^ k * B * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ * (T ^ (j.1 + 1))⁻¹ := by
      rw [div_eq_mul_inv]; ring
    rwa [← hleft, ← hright]
  exact hsum_j.trans_eq (Finset.mul_sum _ _ _).symm

/-- General single-system multi-scale $L^2(0, T)$ bound for the constructive Triggiani control:
for every $k \in \mathbb{N}$ there exists $M > 0$ depending only on $k$ such that for any
finite-dimensional system satisfying $\|K^{-1}\| \le C_k$ and
$\|A^j e^{t A}\| \le E_k / t^j$ ($0 \le j \le k$, $t > 0$), and any $T > 0$ and $Y_0$,
$\left(\int_0^T \|u^*(t)\|_2^2\,dt\right)^{1/2}
  \le M C_k E_k \|Y_0\|_2 \sum_{j=0}^k T^{-(j + 1/2)}$. -/
theorem exists_triggianiControl_l2_bound_multiscale (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
        (A : Matrix α α ℝ) (Kinv : Matrix (Fin (k + 1) × ι) α ℝ)
        (C_k E_k : ℝ), 0 ≤ C_k → 0 ≤ E_k →
        ‖Kinv‖ ≤ C_k →
        (∀ j : Fin (k + 1), ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1) →
        ∀ {T : ℝ}, 0 < T → ∀ (Y₀ : α → ℝ),
          Real.sqrt (∫ t in (0 : ℝ)..T,
              ‖WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)‖ ^ 2) ≤
            M * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ *
              ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_div_pow_iteratedDeriv_triggianiWeight k
  refine ⟨(2 : ℝ) ^ k * B + 1, by positivity, ?_⟩
  intro α ι _ _ _ A Kinv C_k E_k hC hE hKinv hExp T hT Y₀
  let S : ℝ := ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 : ℝ))
  let R : ℝ := ((2 : ℝ) ^ k * B) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ * S
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg hT.le _
  have hR0 : 0 ≤ R := by positivity
  have hcont : Continuous (fun t ↦ ‖WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)‖ ^ 2) := by
    have h1 : Continuous (fun t ↦ WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)) :=
      (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
        (contDiff_triggianiControl k A Kinv Y₀ T).continuous
    fun_prop
  have hint_le : (∫ t in (0 : ℝ)..T,
        ‖WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)‖ ^ 2) ≤ T * R ^ 2 := by
    rw [← show ∫ _t in (0 : ℝ)..T, R ^ 2 = T * R ^ 2 by simp,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on hcont.integrableOn_Ioc
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_triggianiControl_le_of_bounds hC hE hKinv hExp hB hT Y₀ ht) 2
  have hsqrt : Real.sqrt (∫ t in (0 : ℝ)..T,
        ‖WithLp.toLp 2 (triggianiControl k A Kinv Y₀ T t)‖ ^ 2) ≤ Real.sqrt T * R :=
    (Real.sqrt_le_sqrt hint_le).trans_eq (by rw [Real.sqrt_mul hT.le _, Real.sqrt_sq hR0])
  have hS_scale : Real.sqrt T * S = ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]
    congr 1; ring
  have hstep : Real.sqrt T * R =
      ((2 : ℝ) ^ k * B) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ *
        ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ)) := by
    calc Real.sqrt T * R
        = ((2 : ℝ) ^ k * B) * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ * (Real.sqrt T * S) := by
            simp only [R]; ring
      _ = _ := by rw [hS_scale]
  refine hsqrt.trans ?_
  rw [hstep]
  have htail : 0 ≤ C_k * E_k * ‖WithLp.toLp 2 Y₀‖ *
      ∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg hT.le _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one : (2 : ℝ) ^ k * B ≤ (2 : ℝ) ^ k * B + 1) htail

/-- Full rank of a square matrix over $\mathbb{R}$ implies $K K^{-1} = I$. -/
private lemma mul_nonsing_inv_of_rank_eq_card {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hrank : K.rank = Fintype.card m) :
    K * K⁻¹ = 1 :=
  Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank)))

/-- Bounded-horizon uniform discrete null-control theorem:
for a family of finite-dimensional control systems on $\mathbb{R}^{(k+1) N}$ with input
dimension $N$ satisfying the uniform Kalman rank condition `(A1)`, uniform Kalman inverse
bound `(A2)` (`‖K_N⁻¹‖ ≤ C_k`), and uniform analytic-type semigroup derivative bound `(A3)`
(`‖A_N^j e^{t A_N}‖ ≤ E_k / t^j`), on any finite time horizon $(0, T_0]$ there exists a
constant $C^* > 0$ independent of $N$ and $T \in (0, T_0]$ such that the constructive
Triggiani control steers every initial state $Y_0$ to $0$ at time $T$ and satisfies
$\left(\int_0^T \|u_N^*(t)\|_2^2\,dt\right)^{1/2} \le C^* \|Y_0\|_2 / T^{k + 1/2}$. -/
theorem triggiani_discrete_null_control_bound (k : ℕ)
    (A : ∀ N : ℕ, Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℝ)
    (B : ∀ N : ℕ, Matrix (Fin (k + 1) × Fin N) (Fin N) ℝ)
    {C_k E_k T₀ : ℝ} (hC : 0 ≤ C_k) (hE : 0 ≤ E_k) (hT₀ : 0 < T₀)
    (hA1 : ∀ N : ℕ, (kalmanBlockMatrix k (A N) (B N)).rank = (k + 1) * N)
    (hA2 : ∀ N : ℕ, ‖(kalmanBlockMatrix k (A N) (B N))⁻¹‖ ≤ C_k)
    (hA3 : ∀ N : ℕ, ∀ j : Fin (k + 1), ∀ t > 0,
      ‖(A N) ^ j.1 * NormedSpace.exp (t • A N)‖ ≤ E_k / t ^ j.1) :
    ∃ C_star : ℝ, 0 < C_star ∧
      ∀ (N : ℕ) {T : ℝ}, T ∈ Set.Ioc (0 : ℝ) T₀ →
        ∀ (Y₀ : Fin (k + 1) × Fin N → ℝ),
          Matrix.linearVariationOfConstants (A N)
            (fun s ↦ B N *ᵥ
              triggianiControl k (A N) (kalmanBlockMatrix k (A N) (B N))⁻¹ Y₀ T s)
            0 Y₀ T = 0 ∧
          Real.sqrt (∫ t in (0 : ℝ)..T,
              ‖WithLp.toLp 2
                (triggianiControl k (A N) (kalmanBlockMatrix k (A N) (B N))⁻¹ Y₀ T t)‖ ^ 2) ≤
            C_star * ‖WithLp.toLp 2 Y₀‖ / T ^ ((k : ℝ) + 1 / 2) := by
  obtain ⟨M, hM, hbound⟩ := exists_triggianiControl_l2_bound_multiscale k
  let D : ℝ := ∑ j : Fin (k + 1), T₀ ^ (k - j.1)
  let C_star : ℝ := M * C_k * E_k * D + 1
  refine ⟨C_star, by positivity, fun N T hT Y₀ ↦ ?_⟩
  have hK : kalmanBlockMatrix k (A N) (B N) * (kalmanBlockMatrix k (A N) (B N))⁻¹ = 1 :=
    mul_nonsing_inv_of_rank_eq_card (by simpa [Fintype.card_prod] using hA1 N)
  refine ⟨linearVariationOfConstants_triggianiControl_eq_zero Y₀ hK hT.1, ?_⟩
  have hms := hbound (A N) (kalmanBlockMatrix k (A N) (B N))⁻¹ C_k E_k hC hE
    (hA2 N) (hA3 N) hT.1 Y₀
  have hsum_le :
      (∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ))) ≤
        D / T ^ ((k : ℝ) + 1 / 2) := by
    rw [div_eq_mul_inv]
    change (∑ j : Fin (k + 1), T ^ (-(j.1 + 1 / 2 : ℝ))) ≤
      (∑ j : Fin (k + 1), T₀ ^ (k - j.1)) * (T ^ ((k : ℝ) + 1 / 2))⁻¹
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow : T ^ (-(j.1 + 1 / 2 : ℝ)) =
        T ^ (k - j.1) * (T ^ ((k : ℝ) + 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hT.1.le, ← Real.rpow_natCast, ← Real.rpow_add hT.1]
      congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hT.1.le hT.2 (k - j.1))
      (inv_nonneg.mpr (Real.rpow_nonneg hT.1.le _))
  have h1 := (mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ M * C_k * E_k * ‖WithLp.toLp 2 Y₀‖)).trans_eq (by ring :
    M * C_k * E_k * ‖WithLp.toLp 2 Y₀‖ * (D / T ^ ((k : ℝ) + 1 / 2)) =
      (M * C_k * E_k * D) * ‖WithLp.toLp 2 Y₀‖ / T ^ ((k : ℝ) + 1 / 2))
  refine hms.trans (h1.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    (Real.rpow_nonneg hT.1.le _)))

end NormEstimates

/-! ### Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Fin2Witness

/-- Concrete $2 \times 2$ damped integrator system matrix on `Fin 2 × Fin 1`
corresponding to $\begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$. -/
private def witnessA : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 1 then -1 else 0

/-- Concrete $2 \times 1$ control input matrix on `Fin 2 × Fin 1`
corresponding to $\begin{pmatrix} 0 \\ 1 \end{pmatrix}$. -/
private def witnessB : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0

/-- Explicit inverse of the witness Kalman matrix. -/
private def witnessKinv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 0 then 1 else 0

/-- Closed-form matrix exponential of `t • witnessA`:
$e^{t A} = \begin{pmatrix} 1 & 1 - e^{-t} \\ 0 & e^{-t} \end{pmatrix}$. -/
private lemma exp_smul_witnessA (t : ℝ) :
    NormedSpace.exp (t • witnessA) =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then 1
        else if i.1 = 0 ∧ j.1 = 1 then 1 - Real.exp (-t)
        else if i.1 = 1 ∧ j.1 = 1 then Real.exp (-t)
        else 0 := by
  let M : ℝ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := fun s ↦
    Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i.1 = 0 ∧ j.1 = 1 then 1 - Real.exp (-s)
      else if i.1 = 1 ∧ j.1 = 1 then Real.exp (-s)
      else 0
  have hcol : ∀ v : Fin 2 × Fin 1 → ℝ, M t *ᵥ v = NormedSpace.exp (t • witnessA) *ᵥ v := by
    intro v
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ M r *ᵥ v) (witnessA *ᵥ (M s *ᵥ v)) s := by
      intro s
      rw [hasDerivAt_pi]
      intro ⟨i, c⟩
      fin_cases c
      fin_cases i
      · change HasDerivAt (fun r ↦ (M r *ᵥ v) (0, 0)) ((witnessA *ᵥ (M s *ᵥ v)) (0, 0)) s
        rw [show (fun r ↦ (M r *ᵥ v) (0, 0)) =
            fun r ↦ v (0, 0) + (1 - Real.exp (-r)) * v (1, 0) by
          ext r; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]]
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        have h1 : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-s)) s := by
          simpa using hexp.const_sub (1 : ℝ)
        refine ((h1.mul_const (v (1, 0))).const_add (v (0, 0))).congr_deriv ?_
        simp [M, witnessA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      · change HasDerivAt (fun r ↦ (M r *ᵥ v) (1, 0)) ((witnessA *ᵥ (M s *ᵥ v)) (1, 0)) s
        rw [show (fun r ↦ (M r *ᵥ v) (1, 0)) = fun r ↦ Real.exp (-r) * v (1, 0) by
          ext r; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]]
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        refine (hexp.mul_const (v (1, 0))).congr_deriv ?_
        simp [M, witnessA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have h0 : M 0 *ᵥ v = v := by
      ext ⟨i, c⟩; fin_cases c
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have heq_on : ∀ s ∈ Set.Icc (min 0 t) (max 0 t),
        M s *ᵥ v = NormedSpace.exp ((s - min 0 t) • witnessA) *ᵥ (M (min 0 t) *ᵥ v) :=
      Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero min_le_max
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s)
    have ht_eq := heq_on t ⟨min_le_right 0 t, le_max_right 0 t⟩
    have h0_eq := heq_on 0 ⟨min_le_left 0 t, le_max_left 0 t⟩
    rw [h0] at h0_eq
    have hinv : NormedSpace.exp ((min 0 t - 0) • witnessA) *ᵥ v = M (min 0 t) *ᵥ v := by
      conv_lhs => rw [h0_eq]
      rw [Matrix.mulVec_mulVec (M := NormedSpace.exp ((min 0 t - 0) • witnessA))
        (N := NormedSpace.exp ((0 - min 0 t) • witnessA)),
        ← Matrix.exp_add_of_commute ((min 0 t - 0) • witnessA) ((0 - min 0 t) • witnessA)
          (((Commute.refl witnessA).smul_left _).smul_right _), ← add_smul,
        show min 0 t - 0 + (0 - min 0 t) = 0 by ring, zero_smul, NormedSpace.exp_zero,
        Matrix.one_mulVec]
    have hsub : NormedSpace.exp (t • witnessA) *ᵥ v =
        NormedSpace.exp ((t - min 0 t) • witnessA) *ᵥ (M (min 0 t) *ᵥ v) := by
      rw [← hinv, Matrix.mulVec_mulVec (M := NormedSpace.exp ((t - min 0 t) • witnessA))
        (N := NormedSpace.exp ((min 0 t - 0) • witnessA)),
        ← Matrix.exp_add_of_commute ((t - min 0 t) • witnessA) ((min 0 t - 0) • witnessA)
          (((Commute.refl witnessA).smul_left _).smul_right _), ← add_smul,
        show t - min 0 t + (min 0 t - 0) = t by ring]
    rw [ht_eq, hsub]
  ext i j
  simpa [M, Matrix.mulVec_single] using (congrFun (hcol (Pi.single j 1)) i).symm

/-- Exact right and left inverse identities for the witness Kalman matrix. -/
private lemma witness_kalman_mul_inv :
    kalmanBlockMatrix 1 witnessA witnessB * witnessKinv = 1 ∧
      witnessKinv * kalmanBlockMatrix 1 witnessA witnessB = 1 := by
  constructor <;>
  · ext ⟨i, ci⟩ ⟨j, cj⟩
    fin_cases ci; fin_cases cj
    fin_cases i <;> fin_cases j <;>
      simp [kalmanBlockMatrix, witnessA, witnessB, witnessKinv, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The witness Kalman matrix has full rank 2. -/
private lemma witness_kalman_rank :
    (kalmanBlockMatrix 1 witnessA witnessB).rank = 2 := by
  have hunit : IsUnit (kalmanBlockMatrix 1 witnessA witnessB) :=
    ⟨⟨kalmanBlockMatrix 1 witnessA witnessB, witnessKinv,
      witness_kalman_mul_inv.1, witness_kalman_mul_inv.2⟩, rfl⟩
  simpa [Fintype.card_prod] using
    Matrix.rank_of_isUnit (kalmanBlockMatrix 1 witnessA witnessB) hunit

/-- Entrywise bound implies Euclidean operator-norm bound for $2 \times 2$ matrices. -/
private lemma witness_opNorm_le_two_mul {M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hentry : ∀ i j, |M i j| ≤ c) : ‖M‖ ≤ 2 * c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : Fin 2 × Fin 1,
      ((M *ᵥ x.ofLp) i) ^ 2 ≤ 2 * c ^ 2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2 := by
    intro i
    have h1 : |(M *ᵥ x.ofLp) i| ≤ c * ∑ j : Fin 2 × Fin 1, |x.ofLp j| := by
      calc |(M *ᵥ x.ofLp) i|
          = |∑ j : Fin 2 × Fin 1, M i j * x.ofLp j| := rfl
        _ ≤ ∑ j : Fin 2 × Fin 1, |M i j| * |x.ofLp j| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * x.ofLp j) _
        _ ≤ ∑ j : Fin 2 × Fin 1, c * |x.ofLp j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)
        _ = c * ∑ j : Fin 2 × Fin 1, |x.ofLp j| := (Finset.mul_sum _ _ _).symm
    have h2 : (∑ j : Fin 2 × Fin 1, |x.ofLp j|) ^ 2 ≤
        2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      nlinarith [sq_nonneg (|x.ofLp (0, 0)| - |x.ofLp (1, 0)|),
        sq_abs (x.ofLp (0, 0)), sq_abs (x.ofLp (1, 0))]
    calc ((M *ᵥ x.ofLp) i) ^ 2 = |(M *ᵥ x.ofLp) i| ^ 2 := (sq_abs _).symm
      _ ≤ (c * ∑ j : Fin 2 × Fin 1, |x.ofLp j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = c ^ 2 * (∑ j : Fin 2 × Fin 1, |x.ofLp j|) ^ 2 := mul_pow _ _ 2
      _ ≤ c ^ 2 * (2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
      _ = 2 * c ^ 2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2 := by ring
  calc ∑ i : Fin 2 × Fin 1, ((M *ᵥ x.ofLp) i) ^ 2
      ≤ ∑ _i : Fin 2 × Fin 1, (2 * c ^ 2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (2 * c) ^ 2 * ∑ j : Fin 2 × Fin 1, (x.ofLp j) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num; ring

/-- Operator-norm bound on `witnessA ^ j * exp(t • witnessA)` for $j \in \{0, 1\}$ and
$t > 0$. -/
private lemma witness_exp_bound :
    ∀ j : Fin 2, ∀ t > 0,
      ‖witnessA ^ j.1 * NormedSpace.exp (t • witnessA)‖ ≤ 4 / t ^ j.1 := by
  intro j t ht
  fin_cases j
  · simp only [pow_zero, one_mul, div_one]
    have hle : ‖NormedSpace.exp (t • witnessA)‖ ≤ 2 * 1 := by
      refine witness_opNorm_le_two_mul zero_le_one fun ⟨i, ci⟩ ⟨l, cl⟩ ↦ ?_
      rw [exp_smul_witnessA]
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      fin_cases ci; fin_cases cl
      fin_cases i <;> fin_cases l <;>
        simp [abs_of_nonneg, abs_of_pos, hexp_pos, hexp_le, sub_nonneg.mpr hexp_le]
      linarith
    linarith
  · simp only [pow_one]
    have hexp_t : t * Real.exp (-t) ≤ 1 := by
      have h := Real.add_one_le_exp t
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
      linarith
    have hdiv : Real.exp (-t) ≤ t⁻¹ := by
      rw [← one_div, le_div_iff₀ ht, mul_comm]; exact hexp_t
    have hent : ∀ i l, |(witnessA * NormedSpace.exp (t • witnessA)) i l| ≤ 1 / t := by
      intro ⟨i, ci⟩ ⟨l, cl⟩
      rw [exp_smul_witnessA]
      fin_cases ci; fin_cases cl
      fin_cases i <;> fin_cases l <;>
        simp [witnessA, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          abs_of_pos (Real.exp_pos (-t)), hdiv, ht.le]
    have hle := witness_opNorm_le_two_mul (div_nonneg zero_le_one ht.le) hent
    refine hle.trans ?_
    rw [show (2 : ℝ) * (1 / t) = 2 / t by ring]
    exact div_le_div_of_nonneg_right (by norm_num) ht.le

/-- Concrete `Fin 2` non-vacuity witness: there exists a controllable $k = 1, N = 1$ system
satisfying `(A1)`–`(A3)` whose Triggiani steering control drives every initial state to $0$
at every terminal time $T > 0$. -/
theorem triggiani_fin2_witness :
    ∃ (A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (B : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ)
      (C_k E_k : ℝ),
      0 < C_k ∧ 0 < E_k ∧
      (kalmanBlockMatrix 1 A B).rank = 2 ∧
      ‖(kalmanBlockMatrix 1 A B)⁻¹‖ ≤ C_k ∧
      (∀ j : Fin 2, ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1) ∧
      ∀ {T : ℝ}, 0 < T → ∀ (Y₀ : Fin 2 × Fin 1 → ℝ),
        Matrix.linearVariationOfConstants A
          (fun s ↦ B *ᵥ triggianiControl 1 A (kalmanBlockMatrix 1 A B)⁻¹ Y₀ T s) 0 Y₀ T = 0 := by
  refine ⟨witnessA, witnessB, ‖(kalmanBlockMatrix 1 witnessA witnessB)⁻¹‖ + 1, 4,
    by positivity, by norm_num, witness_kalman_rank,
    le_add_of_nonneg_right zero_le_one, witness_exp_bound, fun hT Y₀ ↦ ?_⟩
  exact linearVariationOfConstants_triggianiControl_eq_zero Y₀
    (mul_nonsing_inv_of_rank_eq_card (by simpa [Fintype.card_prod] using witness_kalman_rank)) hT

/-- Exact $L^2(0, T)$ energy of the $k = 1$ scalar control $-f_T(t) - f_T'(t)$:
$\int_0^T (-f_T(t) - f_T'(t))^2\,dt = \frac{6}{5 T} + \frac{12}{T^3}$. -/
private lemma integral_sq_neg_weight_sub_deriv_one {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, (-(triggianiWeight 1 T t) - deriv (triggianiWeight 1 T) t) ^ 2 =
      6 / (5 * T) + 12 / T ^ 3 := by
  have hTne : T ≠ 0 := hT.ne'
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (-(triggianiWeight 1 T t) - deriv (triggianiWeight 1 T) t) ^ 2 =
        36 / T ^ 6 * (t ^ 4 + (4 - 2 * T) * t ^ 3 + (T ^ 2 - 6 * T + 4) * t ^ 2 +
          2 * T * (T - 2) * t + T ^ 2) := by
    intro t _
    rw [triggianiWeight_one_eq hT, deriv_triggianiWeight_one_eq hT]
    field_simp [hTne]; ring
  rw [intervalIntegral.integral_congr hcongr]
  let P : ℝ → ℝ := fun s ↦
    36 / T ^ 6 * (s ^ 5 / 5 + (4 - 2 * T) * s ^ 4 / 4 +
      (T ^ 2 - 6 * T + 4) * s ^ 3 / 3 + 2 * T * (T - 2) * s ^ 2 / 2 + T ^ 2 * s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt P
        (36 / T ^ 6 * (s ^ 4 + (4 - 2 * T) * s ^ 3 + (T ^ 2 - 6 * T + 4) * s ^ 2 +
          2 * T * (T - 2) * s + T ^ 2)) s := by
    intro s _
    have h5 := (hasDerivAt_pow 5 s).div_const 5
    have h4 := ((hasDerivAt_pow 4 s).const_mul (4 - 2 * T)).div_const 4
    have h3 := ((hasDerivAt_pow 3 s).const_mul (T ^ 2 - 6 * T + 4)).div_const 3
    have h2 := ((hasDerivAt_pow 2 s).const_mul (2 * T * (T - 2))).div_const 2
    have h1 := (hasDerivAt_id s).const_mul (T ^ 2)
    have hcomb := (((((h5.add h4).add h3).add h2).add h1).const_mul (36 / T ^ 6))
    refine hcomb.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [P]
  field_simp [hTne]; ring

/-- Large-horizon sharpness witness for $k = 1$:
for the controllable `Fin 2` system `witnessA`, `witnessB` (which satisfies `(A1)`–`(A3)`
globally for all $t > 0$) and initial state $Y_0 = e_1$, the constructive steering control has
exact $L^2(0, T)$ norm $\sqrt{\frac{6}{5 T} + \frac{12}{T^3}}$. Consequently, for every
candidate constant $C \in \mathbb{R}$, there exists $T > 0$ such that
$\|u^*\|_{L^2(0, T)} > C \|Y_0\|_2 / T^{3/2}$, demonstrating why a finite horizon bound
$T \le T_0$ is necessary for a $T$-independent constant in the uniform $T^{-(k+1/2)}$ bound. -/
theorem triggiani_fin2_large_T_sharpness :
    ∃ (A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (B : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ)
      (Y₀ : Fin 2 × Fin 1 → ℝ)
      (C_k E_k : ℝ),
      0 < C_k ∧ 0 < E_k ∧
      (kalmanBlockMatrix 1 A B).rank = 2 ∧
      ‖(kalmanBlockMatrix 1 A B)⁻¹‖ ≤ C_k ∧
      (∀ j : Fin 2, ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1) ∧
      ‖WithLp.toLp 2 Y₀‖ = 1 ∧
      (∀ {T : ℝ}, 0 < T →
        Real.sqrt (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (triggianiControl 1 A (kalmanBlockMatrix 1 A B)⁻¹ Y₀ T t)‖ ^ 2) =
          Real.sqrt (6 / (5 * T) + 12 / T ^ 3)) ∧
      ∀ C : ℝ, ∃ T > 0,
        C * ‖WithLp.toLp 2 Y₀‖ / T ^ ((1 : ℝ) + 1 / 2) <
          Real.sqrt (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (triggianiControl 1 A (kalmanBlockMatrix 1 A B)⁻¹ Y₀ T t)‖ ^ 2) := by
  let Y₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
  have hY0_norm : ‖WithLp.toLp 2 Y₀‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 Y₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]; simp [Y₀]
    nlinarith [norm_nonneg (WithLp.toLp 2 Y₀)]
  have hKinv_eq : (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ = witnessKinv := by
    have hK : kalmanBlockMatrix 1 witnessA witnessB *
        (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ = 1 :=
      mul_nonsing_inv_of_rank_eq_card (by simpa [Fintype.card_prod] using witness_kalman_rank)
    calc (kalmanBlockMatrix 1 witnessA witnessB)⁻¹
        = (witnessKinv * kalmanBlockMatrix 1 witnessA witnessB) *
            (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ := by
            rw [witness_kalman_mul_inv.2, one_mul]
      _ = witnessKinv := by rw [Matrix.mul_assoc, hK, mul_one]
  have hctrl_val : ∀ (T t : ℝ),
      triggianiControl 1 witnessA (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ Y₀ T t 0 =
        -(triggianiWeight 1 T t) - deriv (triggianiWeight 1 T) t := by
    intro T t
    rw [triggianiControl_k1_eq, hKinv_eq]
    have hmu : ∀ j : Fin 2, ∀ s : ℝ,
        triggianiMuComp 1 witnessA witnessKinv Y₀ T j s = fun _ ↦ -(triggianiWeight 1 T s) := by
      intro j s; ext c
      have hc0 : c = 0 := Subsingleton.elim c 0
      subst hc0
      rw [triggianiMuComp_def, triggianiMu_def, exp_smul_witnessA]
      have hvec : (witnessKinv *ᵥ ((Matrix.of fun i l ↦
          if i.1 = 0 ∧ l.1 = 0 then 1
          else if i.1 = 0 ∧ l.1 = 1 then 1 - Real.exp (-s)
          else if i.1 = 1 ∧ l.1 = 1 then Real.exp (-s)
          else 0) *ᵥ Y₀)) (j, 0) = 1 := by
        fin_cases j <;>
          simp [Y₀, witnessKinv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      change -(triggianiWeight 1 T s) * _ = _
      rw [hvec, mul_one]
    have hmu1 : deriv (triggianiMuComp 1 witnessA witnessKinv Y₀ T 1) t 0 =
        -deriv (triggianiWeight 1 T) t := by
      rw [show triggianiMuComp 1 witnessA witnessKinv Y₀ T 1 =
          fun s _ ↦ -(triggianiWeight 1 T s) from funext (hmu 1)]
      have hd : HasDerivAt (fun s (_ : Fin 1) ↦ -(triggianiWeight 1 T s))
          (fun _ ↦ -deriv (triggianiWeight 1 T) t) t :=
        hasDerivAt_pi.mpr fun _ ↦ ((contDiff_triggianiWeight 1 T).differentiable
          (by simp)).differentiableAt.hasDerivAt.neg
      rw [hd.deriv]
    simp only [Pi.add_apply, hmu 0 t, hmu1, sub_eq_add_neg]
  have hexact : ∀ {T : ℝ}, 0 < T →
      Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖WithLp.toLp 2 (triggianiControl 1 witnessA
            (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ Y₀ T t)‖ ^ 2) =
        Real.sqrt (6 / (5 * T) + 12 / T ^ 3) := by
    intro T hT
    congr 1
    simp_rw [show ∀ t : ℝ,
        ‖WithLp.toLp 2 (triggianiControl 1 witnessA
          (kalmanBlockMatrix 1 witnessA witnessB)⁻¹ Y₀ T t)‖ ^ 2 =
        (-(triggianiWeight 1 T t) - deriv (triggianiWeight 1 T) t) ^ 2 from
      fun t ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [hctrl_val T t]]
    exact integral_sq_neg_weight_sub_deriv_one hT
  refine ⟨witnessA, witnessB, Y₀, ‖(kalmanBlockMatrix 1 witnessA witnessB)⁻¹‖ + 1, 4,
    by positivity, by norm_num, witness_kalman_rank,
    le_add_of_nonneg_right zero_le_one, witness_exp_bound, hY0_norm, hexact, ?_⟩
  intro C
  let T : ℝ := max 1 (C ^ 2 + 1)
  have hT_ge1 : 1 ≤ T := le_max_left 1 _
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hC2_lt : C ^ 2 < T := lt_of_lt_of_le (lt_add_one (C ^ 2)) (le_max_right 1 _)
  refine ⟨T, hT_pos, ?_⟩
  rw [hY0_norm, mul_one, hexact hT_pos]
  by_cases hC0 : C ≤ 0
  · have hpos : 0 < Real.sqrt (6 / (5 * T) + 12 / T ^ 3) := Real.sqrt_pos.mpr (by positivity)
    have hnonpos : C / T ^ ((1 : ℝ) + 1 / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hT_pos.le _)
    linarith
  · push Not at hC0
    rw [Real.lt_sqrt (div_nonneg hC0.le (Real.rpow_nonneg hT_pos.le _)), div_pow,
      show (T ^ ((1 : ℝ) + 1 / 2)) ^ 2 = T ^ 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num]
    have hlt1 : C ^ 2 / T ^ 3 < 1 / T ^ 2 := by
      rw [show 1 / T ^ 2 = T / T ^ 3 by field_simp [hT_pos.ne']]
      exact div_lt_div_of_pos_right hC2_lt (pow_pos hT_pos 3)
    have hlt2 : 1 / T ^ 2 ≤ 6 / (5 * T) := by
      rw [div_le_div_iff₀ (pow_pos hT_pos 2) (by positivity)]; nlinarith
    have hpos12 : 0 < 12 / T ^ 3 := by positivity
    linarith

end Fin2Witness
end Papers.arxiv_2209_08486
