module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.Compact

/-!
# Inner Solver Error Propagation for Backward Euler (Section 3.2)

This module formalizes the inner-solver error propagation analysis for the backward Euler
scheme from Section 3.2 (*The effect of the error of the inner solver*) of Baker et al.
(`arXiv:2204.08621v1`).

## Main declarations

* `innerErrorContractFactor`: the interval contraction factor
  `C(f', s, a, b) = sInf { |1 - s * f'(ξ)| | ξ ∈ Set.uIcc a b }`.
* `innerErrorContractFactor_def`, `innerErrorContractFactor_nonneg`,
  `innerErrorContractFactor_le`, `innerErrorContractFactor_symm`,
  `exists_mem_uIcc_innerErrorContractFactor_eq`, `le_innerErrorContractFactor_of_deriv_le`,
  `one_lt_innerErrorContractFactor_of_deriv_le`: defining equation, nonnegativity, pointwise
  upper bound, endpoint symmetry, attainment on compact intervals when `f'` is continuous, and
  dissipative lower bounds `1 + s * L ≤ C(f', s, a, b)` when `f' ≤ -L`.
* `innerError_step_bound` and `innerError_step_bound_of_le_one`: one-step error propagation
  `C_k * |y (k + 1) - yExact (k + 1)| ≤ |y k - yExact k| + s * |eps k|`, and the printed
  unit-step-size specialization when `s ≤ 1` and `0 ≤ eps k`.
* `innerError_unrolled_bound` and `innerError_unrolled_bound_of_abs_le`: multi-step unrolled
  error bounds over `j ∈ Finset.range k` with products `∏ i ∈ Finset.Ico j k, (C i)⁻¹`.
* `innerError_uniform_bound` and `innerError_uniform_bound_le`: geometric-series and
  horizon-independent non-accumulation bounds when `1 < Cmin ≤ C i` and `|eps i| ≤ tol`.
* `innerError_linear_bound` and `innerError_linear_bound_of_deriv_nonpos`: linear-in-step
  error bounds `|y k - yExact k| ≤ (k : ℝ) * s * tol` when `1 ≤ C i` (in particular when
  `f' ≤ 0`).
* `hilbertInnerError_step_bound`, `hilbertInnerError_unrolled_bound`,
  `hilbertInnerError_uniform_bound`, `hilbertInnerError_linear_bound`,
  `hilbertInnerError_stopping_norm_eq`, `hilbertInnerError_norm_le_of_stopping`,
  `hilbertInnerError_uniform_bound_of_stopping`, and
  `hilbertInnerError_linear_bound_of_stopping`: high-dimensional generalizations on a real
  inner-product space `H` for `L`-dissipative vector fields
  `inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2`, including end-to-end bounds in terms of the
  inner-optimizer stopping tolerance `stopTol / |eta|`.

## Source correspondence

* Compiled Section 3.2 (`main_arxiv.tex`, lines 960–980):
  defines `C_k = min_{ξ ∈ I(y^{k+1}, \hat{y}^{k+1})} |1 - s f'(ξ)|`, establishes the
  one-step inner error inequality, unrolls it into a multi-step sum over `0 ≤ j < k` yielding
  a linear upper bound in `k`, and notes the extension to high-dimensional ODEs.

## Formalization Notes

* **One-step inner error inequality** (`main_arxiv.tex:971`, `arXiv:2204.08621v1`): the printed
  bound `C_k |y^{k+1} - \hat{y}^{k+1}| ≤ |y^k - \hat{y}^k| + ε_k` omits the step-size factor
  `s > 0` and the absolute value around `ε_k` (since `ε_k ≤ ε` allows `ε_k < 0`). Subtracting
  `(y^{k+1} - y^k) / s = f(y^{k+1}) + ε_k` and `(\hat{y}^{k+1} - \hat{y}^k) / s = f(\hat{y}^{k+1})`
  yields `(1 - s f'(ξ))(y^{k+1} - \hat{y}^{k+1}) = (y^k - \hat{y}^k) + s ε_k`, giving the sharp
  bound `C_k |y^{k+1} - \hat{y}^{k+1}| ≤ |y^k - \hat{y}^k| + s |ε_k|` (`innerError_step_bound`;
  see `counterexample_inner_error_missing_step_size` in `Counterexamples.lean`). The printed
  inequality without `s` and `|·|` holds under `s ≤ 1` and `0 ≤ ε_k`
  (`innerError_step_bound_of_le_one`).
* **Unrolled multi-step inner error sum** (`main_arxiv.tex:976–979`, `arXiv:2204.08621v1`): the
  printed formula `∑_{j=0}^{k-1} ∏_{i=j}^{k-1} C_k^{-1} ε_j` writes the constant factor
  `C_k^{-1}` instead of the running product `∏_{i=j}^{k-1} C_i^{-1}` over intermediate steps,
  omits `s` and `|ε_j|`, and tacitly assumes `y^0 = \hat{y}^0` and `C_i > 0` for `i < k` (see
  `counterexample_inner_error_product_index` in `Counterexamples.lean`). All three are
  established in `innerError_unrolled_bound` and `innerError_unrolled_bound_of_abs_le`.
-/

public section

namespace Papers.arxiv_2204_08621

/-! ### Interval Contraction Factor -/

/-- Interval contraction factor
`C(f', s, a, b) = inf_{ξ ∈ Set.uIcc a b} |1 - s * f'(ξ)|` governing single-step inner-solver
error amplification for backward Euler with step size `s`. -/
@[nolint defsWithUnderscore]
noncomputable def innerErrorContractFactor (f' : ℝ → ℝ) (s a b : ℝ) : ℝ :=
  sInf ((fun ξ ↦ |1 - s * f' ξ|) '' Set.uIcc a b)

/-- Definitional unfolding of `innerErrorContractFactor`. -/
theorem innerErrorContractFactor_def (f' : ℝ → ℝ) (s a b : ℝ) :
    innerErrorContractFactor f' s a b =
      sInf ((fun ξ ↦ |1 - s * f' ξ|) '' Set.uIcc a b) := by
  rfl

/-- Nonnegativity of `innerErrorContractFactor`. -/
theorem innerErrorContractFactor_nonneg (f' : ℝ → ℝ) (s a b : ℝ) :
    0 ≤ innerErrorContractFactor f' s a b := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact abs_nonneg _

/-- Pointwise upper bound `innerErrorContractFactor f' s a b ≤ |1 - s * f' ξ|` for
`ξ ∈ Set.uIcc a b`. -/
theorem innerErrorContractFactor_le {f' : ℝ → ℝ} {s a b ξ : ℝ} (hξ : ξ ∈ Set.uIcc a b) :
    innerErrorContractFactor f' s a b ≤ |1 - s * f' ξ| := by
  refine csInf_le ⟨0, ?_⟩ ⟨ξ, hξ, rfl⟩
  rintro _ ⟨η, -, rfl⟩
  exact abs_nonneg _

/-- Endpoint symmetry `innerErrorContractFactor f' s a b = innerErrorContractFactor f' s b a`. -/
theorem innerErrorContractFactor_symm (f' : ℝ → ℝ) (s a b : ℝ) :
    innerErrorContractFactor f' s a b = innerErrorContractFactor f' s b a := by
  simp only [innerErrorContractFactor, Set.uIcc_comm]

/-- When `f'` is continuous, the interval contraction factor `innerErrorContractFactor f' s a b`
is attained at some point `ξ ∈ Set.uIcc a b`. -/
theorem exists_mem_uIcc_innerErrorContractFactor_eq {f' : ℝ → ℝ}
    (hf' : Continuous f') (s a b : ℝ) :
    ∃ ξ ∈ Set.uIcc a b, innerErrorContractFactor f' s a b = |1 - s * f' ξ| := by
  have hcont : Continuous (fun ξ ↦ |1 - s * f' ξ|) :=
    continuous_abs.comp (continuous_const.sub (continuous_const.mul hf'))
  obtain ⟨ξ, hξ, hmin⟩ :=
    isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hcont.continuousOn
  refine ⟨ξ, hξ, le_antisymm (innerErrorContractFactor_le hξ) ?_⟩
  refine le_csInf (Set.nonempty_uIcc.image _) ?_
  rintro _ ⟨η, hη, rfl⟩
  exact hmin hη

/-- In the dissipative regime where `f' ξ ≤ -L` on `Set.uIcc a b` with `0 ≤ s` and `0 ≤ L`,
the interval contraction factor satisfies `1 + s * L ≤ innerErrorContractFactor f' s a b`. -/
theorem le_innerErrorContractFactor_of_deriv_le {f' : ℝ → ℝ} {s a b L : ℝ}
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hf' : ∀ ξ ∈ Set.uIcc a b, f' ξ ≤ -L) :
    1 + s * L ≤ innerErrorContractFactor f' s a b := by
  refine le_csInf (Set.nonempty_uIcc.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have h1 : 1 + s * L ≤ 1 - s * f' ξ := by
    have hmul : s * f' ξ ≤ s * (-L) := mul_le_mul_of_nonneg_left (hf' ξ hξ) hs
    linarith
  have h0 : 0 ≤ 1 + s * L := by positivity
  exact h1.trans (le_abs_self _)

/-- Strictly dissipative systems (`f' ξ ≤ -L` with `0 < s` and `0 < L`) have interval
contraction factor strictly greater than `1`. -/
theorem one_lt_innerErrorContractFactor_of_deriv_le {f' : ℝ → ℝ} {s a b L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hf' : ∀ ξ ∈ Set.uIcc a b, f' ξ ≤ -L) :
    1 < innerErrorContractFactor f' s a b := by
  have h1 : 1 < 1 + s * L := by nlinarith
  exact h1.trans_le (le_innerErrorContractFactor_of_deriv_le hs.le hL.le hf')

/-! ### One-Step Inner Error Propagation -/

private lemma exists_Ioo_deriv_mul_eq_sub {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, f a - f b = f' ξ * (a - b) := by
  let m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x ↦ f x - m * x
  have hg : ∀ x, HasDerivAt g (f' x - m) x := fun x ↦ by
    convert (hf x).sub ((hasDerivAt_id x).const_mul m) using 1
    · ext; simp [g]
    · simp
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hgab : g a = g b := by
    simp only [g, m]
    field_simp [hne]
    ring
  obtain ⟨ξ, hξ, hzero⟩ := exists_hasDerivAt_eq_zero hab
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) hgab (fun x _ ↦ hg x)
  refine ⟨ξ, hξ, ?_⟩
  have hslope : f' ξ = (f b - f a) / (b - a) := sub_eq_zero.mp hzero
  rw [hslope]
  field_simp [hne]
  ring

private lemma exists_mem_uIcc_deriv_mul_eq_sub {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (a b : ℝ) :
    ∃ ξ ∈ Set.uIcc a b, f a - f b = f' ξ * (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hmv⟩ := exists_Ioo_deriv_mul_eq_sub hf hab
    exact ⟨ξ, Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc hξ, hmv⟩
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hmv⟩ := exists_Ioo_deriv_mul_eq_sub hf hba
    have hmem : ξ ∈ Set.uIcc b a := Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc hξ
    rw [Set.uIcc_comm] at hmem
    exact ⟨ξ, hmem, by linarith⟩

/-- One-step inner-solver error propagation bound for backward Euler: if `y` solves the
perturbed backward Euler equation `(y (k + 1) - y k) / s = f (y (k + 1)) + eps k` and `yExact`
solves the exact backward Euler equation `(yExact (k + 1) - yExact k) / s = f (yExact (k + 1))`
with step size `s > 0`, then
`C_k * |y (k + 1) - yExact (k + 1)| ≤ |y k - yExact k| + s * |eps k|`. -/
theorem innerError_step_bound {f f' : ℝ → ℝ} {s : ℝ} {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ k, (y (k + 1) - y k) / s = f (y (k + 1)) + eps k)
    (hyExact : ∀ k, (yExact (k + 1) - yExact k) / s = f (yExact (k + 1))) (k : ℕ) :
    innerErrorContractFactor f' s (y (k + 1)) (yExact (k + 1)) *
        |y (k + 1) - yExact (k + 1)| ≤
      |y k - yExact k| + s * |eps k| := by
  obtain ⟨ξ, hξ, hmv⟩ := exists_mem_uIcc_deriv_mul_eq_sub hf (y (k + 1)) (yExact (k + 1))
  have hs_ne : s ≠ 0 := hs.ne'
  have hy_eq : y (k + 1) - y k = s * f (y (k + 1)) + s * eps k := by
    have h := congrArg (fun t ↦ s * t) (hy k)
    rw [mul_div_cancel₀ _ hs_ne] at h
    linarith
  have hyE_eq : yExact (k + 1) - yExact k = s * f (yExact (k + 1)) := by
    have h := congrArg (fun t ↦ s * t) (hyExact k)
    rw [mul_div_cancel₀ _ hs_ne] at h
    exact h
  have hdiff : (1 - s * f' ξ) * (y (k + 1) - yExact (k + 1)) =
      (y k - yExact k) + s * eps k := by
    calc
      (1 - s * f' ξ) * (y (k + 1) - yExact (k + 1))
        = (y (k + 1) - yExact (k + 1)) - s * (f' ξ * (y (k + 1) - yExact (k + 1))) := by ring
      _ = (y (k + 1) - yExact (k + 1)) - s * (f (y (k + 1)) - f (yExact (k + 1))) := by rw [hmv]
      _ = (y k - yExact k) + s * eps k := by linarith
  have habs : |1 - s * f' ξ| * |y (k + 1) - yExact (k + 1)| ≤
      |y k - yExact k| + s * |eps k| := by
    calc
      |1 - s * f' ξ| * |y (k + 1) - yExact (k + 1)|
        = |(1 - s * f' ξ) * (y (k + 1) - yExact (k + 1))| := (abs_mul _ _).symm
      _ = |(y k - yExact k) + s * eps k| := by rw [hdiff]
      _ ≤ |y k - yExact k| + |s * eps k| := abs_add_le _ _
      _ = |y k - yExact k| + s * |eps k| := by rw [abs_mul, abs_of_pos hs]
  have hC : innerErrorContractFactor f' s (y (k + 1)) (yExact (k + 1)) ≤ |1 - s * f' ξ| :=
    innerErrorContractFactor_le hξ
  exact (mul_le_mul_of_nonneg_right hC (abs_nonneg _)).trans habs

/-- Specialization of `innerError_step_bound` when `s ≤ 1` and `0 ≤ eps k`, recovering the
step-size-free inequality `C_k * |y (k + 1) - yExact (k + 1)| ≤ |y k - yExact k| + eps k`. -/
theorem innerError_step_bound_of_le_one {f f' : ℝ → ℝ} {s : ℝ} {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (k : ℕ) (heps : 0 ≤ eps k) :
    innerErrorContractFactor f' s (y (k + 1)) (yExact (k + 1)) *
        |y (k + 1) - yExact (k + 1)| ≤
      |y k - yExact k| + eps k := by
  have hstep := innerError_step_bound hs hf hy hyExact k
  have hmul : s * |eps k| ≤ eps k := by
    rw [abs_of_nonneg heps]
    exact mul_le_of_le_one_left heps hs1
  linarith

/-! ### Unrolled Multi-Step Error Propagation -/

private lemma innerError_unrolled_bound_aux {f f' : ℝ → ℝ} {s : ℝ} {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1))) (k : ℕ)
    (hC : ∀ i < k, 0 < innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))) :
    |y k - yExact k| ≤
      (∏ i ∈ Finset.range k,
        (innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))⁻¹) * |y 0 - yExact 0| +
      s * ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.Ico j k,
          (innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))⁻¹) * |eps j| := by
  set C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
  induction k with
  | zero => simp
  | succ k ih =>
    have hCk : ∀ i < k, 0 < C i := fun i hi ↦ hC i (Nat.lt_succ_of_lt hi)
    have ih' := ih hCk
    have hCk_pos : 0 < C k := hC k (Nat.lt_succ_self k)
    have hinv_pos : 0 < (C k)⁻¹ := inv_pos.mpr hCk_pos
    have hstep := innerError_step_bound hs hf hy hyExact k
    have h1 : |y (k + 1) - yExact (k + 1)| ≤ (C k)⁻¹ * (|y k - yExact k| + s * |eps k|) := by
      calc
        |y (k + 1) - yExact (k + 1)|
          = (C k)⁻¹ * (C k * |y (k + 1) - yExact (k + 1)|) :=
            (inv_mul_cancel_left₀ hCk_pos.ne' _).symm
        _ ≤ (C k)⁻¹ * (|y k - yExact k| + s * |eps k|) :=
          mul_le_mul_of_nonneg_left hstep hinv_pos.le
    have h2 : (C k)⁻¹ * (|y k - yExact k| + s * |eps k|) ≤
        (C k)⁻¹ * (((∏ i ∈ Finset.range k, (C i)⁻¹) * |y 0 - yExact 0| +
          s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j|) +
          s * |eps k|) := by
      refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
      linarith
    have hprod0 : (C k)⁻¹ * (∏ i ∈ Finset.range k, (C i)⁻¹) =
        ∏ i ∈ Finset.range (k + 1), (C i)⁻¹ := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum : (C k)⁻¹ *
          (s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| + s * |eps k|) =
        s * ∑ j ∈ Finset.range (k + 1), (∏ i ∈ Finset.Ico j (k + 1), (C i)⁻¹) * |eps j| := by
      rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.prod_singleton]
      have hterm : (C k)⁻¹ * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| =
          ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j (k + 1), (C i)⁻¹) * |eps j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        rw [Finset.prod_Ico_succ_top hj_lt.le (fun i ↦ (C i)⁻¹)]
        ring
      calc
        (C k)⁻¹ *
            (s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| + s * |eps k|)
          = s * ((C k)⁻¹ * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j|) +
            s * ((C k)⁻¹ * |eps k|) := by ring
        _ = s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j (k + 1), (C i)⁻¹) * |eps j| +
            s * ((C k)⁻¹ * |eps k|) := by rw [hterm]
        _ = s * ((∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j (k + 1), (C i)⁻¹) * |eps j|) +
            (C k)⁻¹ * |eps k|) := by ring
    calc
      |y (k + 1) - yExact (k + 1)|
        ≤ (C k)⁻¹ * (((∏ i ∈ Finset.range k, (C i)⁻¹) * |y 0 - yExact 0| +
            s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j|) +
            s * |eps k|) := h1.trans h2
      _ = ((C k)⁻¹ * ∏ i ∈ Finset.range k, (C i)⁻¹) * |y 0 - yExact 0| +
          (C k)⁻¹ *
            (s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| +
              s * |eps k|) := by ring
      _ = (∏ i ∈ Finset.range (k + 1), (C i)⁻¹) * |y 0 - yExact 0| +
          s * ∑ j ∈ Finset.range (k + 1), (∏ i ∈ Finset.Ico j (k + 1), (C i)⁻¹) * |eps j| := by
        rw [hprod0, hsum]

/-- Unrolled multi-step inner-solver error propagation bound for backward Euler with matching
initial condition `y 0 = yExact 0`: if the interval contraction factors `C i` are positive for
all `i < k`, then
`|y k - yExact k| ≤ s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j|`. -/
theorem innerError_unrolled_bound {f f' : ℝ → ℝ} {s : ℝ} {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (hC : ∀ i < k, 0 < innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))) :
    |y k - yExact k| ≤
      s * ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.Ico j k,
          (innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))⁻¹) * |eps j| := by
  have h := innerError_unrolled_bound_aux hs hf hy hyExact k hC
  rw [h0, sub_self, abs_zero, mul_zero, zero_add] at h
  exact h

/-- Unrolled multi-step inner-solver error propagation bound under a per-step tolerance bound
`|eps i| ≤ tol` for all `i < k`. -/
theorem innerError_unrolled_bound_of_abs_le {f f' : ℝ → ℝ} {s tol : ℝ}
    {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (hC : ∀ i < k, 0 < innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))
    (heps : ∀ i < k, |eps i| ≤ tol) :
    |y k - yExact k| ≤
      s * tol * ∑ j ∈ Finset.range k,
        ∏ i ∈ Finset.Ico j k,
          (innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))⁻¹ := by
  set C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
  have hunroll := innerError_unrolled_bound hs hf hy hyExact h0 k hC
  have hsum : ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| ≤
      tol * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Ico j k, (C i)⁻¹ :=
      Finset.prod_nonneg fun i hi ↦ inv_nonneg.mpr (hC i (Finset.mem_Ico.mp hi).2).le
    rw [mul_comm tol _]
    exact mul_le_mul_of_nonneg_left (heps j hj_lt) hprod_nonneg
  have hmul : s * ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico j k, (C i)⁻¹) * |eps j| ≤
      s * tol * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hs.le
  exact hunroll.trans hmul

private lemma sum_range_pow_sub_eq {r : ℝ} (hr : r ≠ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ (k - j) = r * (1 - r ^ k) / (1 - r) := by
  have href : ∑ j ∈ Finset.range k, r ^ (k - j) = ∑ m ∈ Finset.range k, r ^ (m + 1) := by
    rw [← Finset.sum_range_reflect (fun m ↦ r ^ (m + 1)) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hidx : k - 1 - j + 1 = k - j := by omega
    rw [hidx]
  have hgeom : ∑ m ∈ Finset.range k, r ^ (m + 1) = r * ((r ^ k - 1) / (r - 1)) := by
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hr k]
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [href, hgeom]
  field_simp [h1, h2]
  ring

/-- Finite-horizon geometric-series error bound under a uniform contraction lower bound
`1 < Cmin ≤ C i` for all `i < k` and per-step inner tolerance `|eps i| ≤ tol` (`0 ≤ tol`). -/
theorem innerError_uniform_bound {f f' : ℝ → ℝ} {s Cmin tol : ℝ}
    {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ) (hCmin1 : 1 < Cmin)
    (hCmin : ∀ i < k, Cmin ≤ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))
    (htol : 0 ≤ tol) (heps : ∀ i < k, |eps i| ≤ tol) :
    |y k - yExact k| ≤ s * tol * (1 - Cmin⁻¹ ^ k) / (Cmin - 1) := by
  set C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
  have hCmin_pos : 0 < Cmin := zero_lt_one.trans hCmin1
  have hC_pos : ∀ i < k, 0 < C i := fun i hi ↦ hCmin_pos.trans_le (hCmin i hi)
  have hunroll := innerError_unrolled_bound_of_abs_le hs hf hy hyExact h0 k hC_pos heps
  have hsum_le : ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ ≤
      ∑ j ∈ Finset.range k, Cmin⁻¹ ^ (k - j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hprod : ∏ i ∈ Finset.Ico j k, (C i)⁻¹ ≤ ∏ _i ∈ Finset.Ico j k, Cmin⁻¹ :=
      Finset.prod_le_prod₀
        (fun i hi ↦ inv_nonneg.mpr (hC_pos i (Finset.mem_Ico.mp hi).2).le)
        (fun i hi ↦ inv_anti₀ hCmin_pos (hCmin i (Finset.mem_Ico.mp hi).2))
    simpa [Finset.prod_const, Nat.card_Ico] using hprod
  have hinv_ne : Cmin⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hCmin1).ne
  have hgeom : ∑ j ∈ Finset.range k, Cmin⁻¹ ^ (k - j) = (1 - Cmin⁻¹ ^ k) / (Cmin - 1) := by
    rw [sum_range_pow_sub_eq hinv_ne k]
    have h1 : 1 - Cmin⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_ne.symm
    have h2 : Cmin - 1 ≠ 0 := sub_ne_zero.mpr hCmin1.ne'
    field_simp [hCmin_pos.ne', h1, h2]
  have hst : 0 ≤ s * tol := mul_nonneg hs.le htol
  calc
    |y k - yExact k|
      ≤ s * tol * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ := hunroll
    _ ≤ s * tol * ∑ j ∈ Finset.range k, Cmin⁻¹ ^ (k - j) :=
      mul_le_mul_of_nonneg_left hsum_le hst
    _ = s * tol * (1 - Cmin⁻¹ ^ k) / (Cmin - 1) := by rw [hgeom, mul_div_assoc]

/-- Horizon-independent non-accumulation bound for the inner solver error when
`1 < Cmin ≤ C i` for all `i < k` and `|eps i| ≤ tol` (`0 ≤ tol`):
`|y k - yExact k| ≤ s * tol / (Cmin - 1)`. -/
theorem innerError_uniform_bound_le {f f' : ℝ → ℝ} {s Cmin tol : ℝ}
    {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ) (hCmin1 : 1 < Cmin)
    (hCmin : ∀ i < k, Cmin ≤ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))
    (htol : 0 ≤ tol) (heps : ∀ i < k, |eps i| ≤ tol) :
    |y k - yExact k| ≤ s * tol / (Cmin - 1) := by
  have hunif := innerError_uniform_bound hs hf hy hyExact h0 k hCmin1 hCmin htol heps
  have hCmin_pos : 0 < Cmin := zero_lt_one.trans hCmin1
  have hpow : 0 ≤ Cmin⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hCmin_pos.le) k
  have hnum : s * tol * (1 - Cmin⁻¹ ^ k) ≤ s * tol := by
    have hst : 0 ≤ s * tol := mul_nonneg hs.le htol
    nlinarith
  have hden : 0 < Cmin - 1 := sub_pos.mpr hCmin1
  exact hunif.trans (div_le_div_of_nonneg_right hnum hden.le)

/-! ### Linear Upper Bound in the Non-Expansive Regime -/

/-- Linear-in-step error bound for backward Euler when the interval contraction factor satisfies
`1 ≤ C i` for all `i < k` and per-step inner tolerance `|eps i| ≤ tol` (`0 ≤ tol`):
`|y k - yExact k| ≤ (k : ℝ) * s * tol`. -/
theorem innerError_linear_bound {f f' : ℝ → ℝ} {s tol : ℝ}
    {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (hC1 : ∀ i < k, 1 ≤ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1)))
    (htol : 0 ≤ tol) (heps : ∀ i < k, |eps i| ≤ tol) :
    |y k - yExact k| ≤ (k : ℝ) * s * tol := by
  set C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
  have hC_pos : ∀ i < k, 0 < C i := fun i hi ↦ zero_lt_one.trans_le (hC1 i hi)
  have hunroll := innerError_unrolled_bound_of_abs_le hs hf hy hyExact h0 k hC_pos heps
  have hsum_le : ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ ≤ (k : ℝ) := by
    have hterm : ∀ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ ≤ (1 : ℝ) := by
      intro j _
      have hprod : ∏ i ∈ Finset.Ico j k, (C i)⁻¹ ≤ ∏ _i ∈ Finset.Ico j k, (1 : ℝ) :=
        Finset.prod_le_prod₀
          (fun i hi ↦ inv_nonneg.mpr (hC_pos i (Finset.mem_Ico.mp hi).2).le)
          (fun i hi ↦ inv_le_one_of_one_le₀ (hC1 i (Finset.mem_Ico.mp hi).2))
      simpa using hprod
    calc
      ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹
        ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (k : ℝ) := by simp
  have hst : 0 ≤ s * tol := mul_nonneg hs.le htol
  calc
    |y k - yExact k|
      ≤ s * tol * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.Ico j k, (C i)⁻¹ := hunroll
    _ ≤ s * tol * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le hst
    _ = (k : ℝ) * s * tol := by ring

/-- Specialization of `innerError_linear_bound` when `f' x ≤ 0` everywhere, which guarantees
`1 ≤ innerErrorContractFactor f' s a b` for `0 < s`. -/
theorem innerError_linear_bound_of_deriv_nonpos {f f' : ℝ → ℝ} {s tol : ℝ}
    {y yExact eps : ℕ → ℝ}
    (hs : 0 < s) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, f' x ≤ 0)
    (hy : ∀ m, (y (m + 1) - y m) / s = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (yExact (m + 1) - yExact m) / s = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (htol : 0 ≤ tol) (heps : ∀ i < k, |eps i| ≤ tol) :
    |y k - yExact k| ≤ (k : ℝ) * s * tol := by
  refine innerError_linear_bound hs hf hy hyExact h0 k ?_ htol heps
  intro i _
  have hC := le_innerErrorContractFactor_of_deriv_le hs.le le_rfl
    (a := y (i + 1)) (b := yExact (i + 1)) (fun ξ _ ↦ by simpa using hf' ξ)
  linarith

/-! ### High-Dimensional Real Inner-Product Space Generalization -/

/-- One-step inner-solver error propagation bound on a real inner-product space `H` for an
`L`-dissipative vector field `f : H → H` (`inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2`):
`(1 + s * L) * ‖y (k + 1) - yExact (k + 1)‖ ≤ ‖y k - yExact k‖ + s * ‖eps k‖`. -/
theorem hilbertInnerError_step_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (k : ℕ) :
    (1 + s * L) * ‖y (k + 1) - yExact (k + 1)‖ ≤ ‖y k - yExact k‖ + s * ‖eps k‖ := by
  have hs_ne : s ≠ 0 := hs.ne'
  set e₁ : H := y (k + 1) - yExact (k + 1)
  set e₀ : H := y k - yExact k
  have hy_eq : y (k + 1) - y k = s • (f (y (k + 1)) + eps k) := by
    have h := congrArg (fun v : H ↦ s • v) (hy k)
    rw [smul_smul, mul_one_div_cancel hs_ne, one_smul] at h
    exact h
  have hyE_eq : yExact (k + 1) - yExact k = s • f (yExact (k + 1)) := by
    have h := congrArg (fun v : H ↦ s • v) (hyExact k)
    rw [smul_smul, mul_one_div_cancel hs_ne, one_smul] at h
    exact h
  have h1 : y (k + 1) - y k - s • f (y (k + 1)) = s • eps k := by
    rw [smul_add] at hy_eq
    rw [hy_eq]
    abel
  have h2 : yExact (k + 1) - yExact k - s • f (yExact (k + 1)) = 0 :=
    sub_eq_zero.mpr hyE_eq
  have hvec : e₁ - s • (f (y (k + 1)) - f (yExact (k + 1))) = e₀ + s • eps k := by
    dsimp only [e₁, e₀]
    rw [smul_sub]
    calc
      y (k + 1) - yExact (k + 1) - (s • f (y (k + 1)) - s • f (yExact (k + 1)))
        = (y (k + 1) - y k - s • f (y (k + 1))) -
            (yExact (k + 1) - yExact k - s • f (yExact (k + 1))) + (y k - yExact k) := by abel
      _ = s • eps k - 0 + (y k - yExact k) := by rw [h1, h2]
      _ = y k - yExact k + s • eps k := by abel
  have hdiss : inner ℝ (f (y (k + 1)) - f (yExact (k + 1))) e₁ ≤ -L * ‖e₁‖ ^ 2 :=
    hf (y (k + 1)) (yExact (k + 1))
  have hlhs : (1 + s * L) * ‖e₁‖ ^ 2 ≤
      inner ℝ (e₁ - s • (f (y (k + 1)) - f (yExact (k + 1)))) e₁ := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hmul : s * inner ℝ (f (y (k + 1)) - f (yExact (k + 1))) e₁ ≤ s * (-L * ‖e₁‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdiss hs.le
    nlinarith
  have hrhs : inner ℝ (e₀ + s • eps k) e₁ ≤ (‖e₀‖ + s * ‖eps k‖) * ‖e₁‖ := by
    have hcs : inner ℝ (e₀ + s • eps k) e₁ ≤ ‖e₀ + s • eps k‖ * ‖e₁‖ :=
      real_inner_le_norm _ _
    have htri : ‖e₀ + s • eps k‖ ≤ ‖e₀‖ + s * ‖eps k‖ := by
      calc
        ‖e₀ + s • eps k‖ ≤ ‖e₀‖ + ‖s • eps k‖ := norm_add_le _ _
        _ = ‖e₀‖ + |s| * ‖eps k‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖e₀‖ + s * ‖eps k‖ := by rw [abs_of_pos hs]
    exact hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
  rw [hvec] at hlhs
  have hsq : ((1 + s * L) * ‖e₁‖) * ‖e₁‖ ≤ (‖e₀‖ + s * ‖eps k‖) * ‖e₁‖ := by
    have hcomb := hlhs.trans hrhs
    linarith [show ((1 + s * L) * ‖e₁‖) * ‖e₁‖ = (1 + s * L) * ‖e₁‖ ^ 2 by ring]
  rcases eq_or_lt_of_le (norm_nonneg e₁) with hzero | hpos
  · have h1 : 0 ≤ ‖e₀‖ + s * ‖eps k‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _))
    have h2 : (1 + s * L) * ‖e₁‖ ≤ 0 := by
      have hc : 0 ≤ 1 + s * L := add_nonneg zero_le_one (mul_nonneg hs.le hL)
      nlinarith
    exact h2.trans h1
  · exact le_of_mul_le_mul_right hsq hpos

private lemma hilbertInnerError_unrolled_bound_aux {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (k : ℕ) :
    ‖y k - yExact k‖ ≤
      ((1 + s * L)⁻¹) ^ k * ‖y 0 - yExact 0‖ +
      s * ∑ j ∈ Finset.range k, ((1 + s * L)⁻¹) ^ (k - j) * ‖eps j‖ := by
  set r : ℝ := (1 + s * L)⁻¹
  have hc_pos : 0 < 1 + s * L := by positivity
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hc_pos.le
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hilbertInnerError_step_bound hs hL hf hy hyExact k
    have h1 : ‖y (k + 1) - yExact (k + 1)‖ ≤ r * (‖y k - yExact k‖ + s * ‖eps k‖) := by
      calc
        ‖y (k + 1) - yExact (k + 1)‖
          = r * ((1 + s * L) * ‖y (k + 1) - yExact (k + 1)‖) :=
            (inv_mul_cancel_left₀ hc_pos.ne' _).symm
        _ ≤ r * (‖y k - yExact k‖ + s * ‖eps k‖) :=
          mul_le_mul_of_nonneg_left hstep hr_nonneg
    have h2 : r * (‖y k - yExact k‖ + s * ‖eps k‖) ≤
        r * ((r ^ k * ‖y 0 - yExact 0‖ +
          s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖) + s * ‖eps k‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
      linarith
    have hpow0 : r * r ^ k = r ^ (k + 1) := (pow_succ' r k).symm
    have hsum : r * (s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ + s * ‖eps k‖) =
        s * ∑ j ∈ Finset.range (k + 1), r ^ (k + 1 - j) * ‖eps j‖ := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
      have hterm : r * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ =
          ∑ j ∈ Finset.range k, r ^ (k + 1 - j) * ‖eps j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        have hidx : k + 1 - j = (k - j) + 1 := by omega
        rw [hidx, pow_succ']
        ring
      calc
        r * (s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ + s * ‖eps k‖)
          = s * (r * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖) + s * (r * ‖eps k‖) := by ring
        _ = s * ∑ j ∈ Finset.range k, r ^ (k + 1 - j) * ‖eps j‖ + s * (r * ‖eps k‖) := by
          rw [hterm]
        _ = s * ((∑ j ∈ Finset.range k, r ^ (k + 1 - j) * ‖eps j‖) + r * ‖eps k‖) := by ring
    calc
      ‖y (k + 1) - yExact (k + 1)‖
        ≤ r * ((r ^ k * ‖y 0 - yExact 0‖ +
            s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖) + s * ‖eps k‖) := h1.trans h2
      _ = (r * r ^ k) * ‖y 0 - yExact 0‖ +
          r * (s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ + s * ‖eps k‖) := by ring
      _ = r ^ (k + 1) * ‖y 0 - yExact 0‖ +
          s * ∑ j ∈ Finset.range (k + 1), r ^ (k + 1 - j) * ‖eps j‖ := by rw [hpow0, hsum]

/-- Unrolled multi-step inner-solver error bound on a real inner-product space `H` for an
`L`-dissipative vector field `f : H → H` with matching initial condition `y 0 = yExact 0` and
per-step tolerance `‖eps i‖ ≤ tol`. -/
theorem hilbertInnerError_unrolled_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L tol : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ) (heps : ∀ i < k, ‖eps i‖ ≤ tol) :
    ‖y k - yExact k‖ ≤ s * tol * ∑ j ∈ Finset.range k, ((1 + s * L)⁻¹) ^ (k - j) := by
  set r : ℝ := (1 + s * L)⁻¹
  have hc_pos : 0 < 1 + s * L := by positivity
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hc_pos.le
  have h := hilbertInnerError_unrolled_bound_aux hs hL hf hy hyExact k
  rw [h0, sub_self, norm_zero, mul_zero, zero_add] at h
  have hsum : ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ ≤
      tol * ∑ j ∈ Finset.range k, r ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    rw [mul_comm tol _]
    exact mul_le_mul_of_nonneg_left (heps j hj_lt) (pow_nonneg hr_nonneg _)
  calc
    ‖y k - yExact k‖
      ≤ s * ∑ j ∈ Finset.range k, r ^ (k - j) * ‖eps j‖ := h
    _ ≤ s * (tol * ∑ j ∈ Finset.range k, r ^ (k - j)) := mul_le_mul_of_nonneg_left hsum hs.le
    _ = s * tol * ∑ j ∈ Finset.range k, r ^ (k - j) := by ring

/-- Horizon-independent uniform inner-solver error bound `‖y k - yExact k‖ ≤ tol / L` on a real
inner-product space `H` when `f` is strictly dissipative (`0 < L`) and `‖eps i‖ ≤ tol`
(`0 ≤ tol`). -/
theorem hilbertInnerError_uniform_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L tol : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 < L)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (htol : 0 ≤ tol) (heps : ∀ i < k, ‖eps i‖ ≤ tol) :
    ‖y k - yExact k‖ ≤ tol / L := by
  set c : ℝ := 1 + s * L
  have hc1 : 1 < c := by dsimp only [c]; nlinarith
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hinv_ne : c⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hc1).ne
  have hunroll := hilbertInnerError_unrolled_bound hs hL.le hf hy hyExact h0 k heps
  have hgeom : ∑ j ∈ Finset.range k, c⁻¹ ^ (k - j) = (1 - c⁻¹ ^ k) / (s * L) := by
    rw [sum_range_pow_sub_eq hinv_ne k]
    have h1 : 1 - c⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_ne.symm
    have h2 : c - 1 = s * L := by dsimp only [c]; ring
    have hsL_ne : s * L ≠ 0 := (mul_pos hs hL).ne'
    rw [← h2]
    field_simp [hc_pos.ne', h1, hsL_ne]
  have hpow : 0 ≤ c⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hc_pos.le) k
  have hst : 0 ≤ s * tol := mul_nonneg hs.le htol
  have hsL_pos : 0 < s * L := mul_pos hs hL
  calc
    ‖y k - yExact k‖
      ≤ s * tol * ∑ j ∈ Finset.range k, c⁻¹ ^ (k - j) := hunroll
    _ = s * tol * ((1 - c⁻¹ ^ k) / (s * L)) := by rw [hgeom]
    _ = s * tol * (1 - c⁻¹ ^ k) / (s * L) := by rw [mul_div_assoc]
    _ ≤ s * tol / (s * L) := by
      refine div_le_div_of_nonneg_right ?_ hsL_pos.le
      nlinarith
    _ = tol / L := mul_div_mul_left tol L hs.ne'

/-- Linear-in-step inner-solver error bound `‖y k - yExact k‖ ≤ (k : ℝ) * s * tol` on a real
inner-product space `H` when `f` is dissipative (`0 ≤ L`) and `‖eps i‖ ≤ tol` (`0 ≤ tol`). -/
theorem hilbertInnerError_linear_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L tol : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (htol : 0 ≤ tol) (heps : ∀ i < k, ‖eps i‖ ≤ tol) :
    ‖y k - yExact k‖ ≤ (k : ℝ) * s * tol := by
  set r : ℝ := (1 + s * L)⁻¹
  have hc1 : 1 ≤ 1 + s * L := by nlinarith
  have hc_pos : 0 < 1 + s * L := zero_lt_one.trans_le hc1
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hc_pos.le
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hunroll := hilbertInnerError_unrolled_bound hs hL hf hy hyExact h0 k heps
  have hsum_le : ∑ j ∈ Finset.range k, r ^ (k - j) ≤ (k : ℝ) := by
    calc
      ∑ j ∈ Finset.range k, r ^ (k - j)
        ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hr_nonneg hr_le
      _ = (k : ℝ) := by simp
  have hst : 0 ≤ s * tol := mul_nonneg hs.le htol
  calc
    ‖y k - yExact k‖
      ≤ s * tol * ∑ j ∈ Finset.range k, r ^ (k - j) := hunroll
    _ ≤ s * tol * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le hst
    _ = (k : ℝ) * s * tol := by ring

/-- Norm identity connecting one gradient-descent inner step increment from the accepted iterate
`y_next` to the backward Euler residual `eps = (1 / s) • (y_next - y_prev) - f y_next`. -/
theorem hilbertInnerError_stopping_norm_eq {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → H} {s eta : ℝ} {y_prev y_next eps : H}
    (hy : (1 / s) • (y_next - y_prev) = f y_next + eps) :
    ‖(y_next - eta • ((1 / s) • (y_next - y_prev) - f y_next)) - y_next‖ =
      |eta| * ‖eps‖ := by
  rw [hy, add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

/-- Per-step residual bound `‖eps‖ ≤ stopTol / |eta|` implied by the inner-optimizer stopping
criterion `‖z^{i+1} - z^i‖ ≤ stopTol` (`eta ≠ 0`). -/
theorem hilbertInnerError_norm_le_of_stopping {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → H} {s eta stopTol : ℝ} {y_prev y_next eps : H}
    (heta : eta ≠ 0) (hy : (1 / s) • (y_next - y_prev) = f y_next + eps)
    (hstop : ‖(y_next - eta • ((1 / s) • (y_next - y_prev) - f y_next)) - y_next‖ ≤ stopTol) :
    ‖eps‖ ≤ stopTol / |eta| := by
  rw [hilbertInnerError_stopping_norm_eq hy, mul_comm] at hstop
  exact (le_div_iff₀ (abs_pos.mpr heta)).mpr hstop

/-- End-to-end horizon-independent inner-solver error bound on a real inner-product space `H`
in terms of the inner optimizer stopping tolerance `stopTol` and step size `eta ≠ 0`:
`‖y k - yExact k‖ ≤ (stopTol / |eta|) / L`. -/
theorem hilbertInnerError_uniform_bound_of_stopping {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L eta stopTol : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 < L) (heta : eta ≠ 0) (hstopTol : 0 ≤ stopTol)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (hstop : ∀ m < k,
      ‖(y (m + 1) - eta • ((1 / s) • (y (m + 1) - y m) - f (y (m + 1)))) - y (m + 1)‖ ≤
        stopTol) :
    ‖y k - yExact k‖ ≤ (stopTol / |eta|) / L :=
  hilbertInnerError_uniform_bound hs hL hf hy hyExact h0 k
    (div_nonneg hstopTol (abs_nonneg eta))
    (fun m hm ↦ hilbertInnerError_norm_le_of_stopping heta (hy m) (hstop m hm))

/-- End-to-end linear-in-step inner-solver error bound on a real inner-product space `H`
in terms of the inner optimizer stopping tolerance `stopTol` and step size `eta ≠ 0`:
`‖y k - yExact k‖ ≤ (k : ℝ) * s * (stopTol / |eta|)`. -/
theorem hilbertInnerError_linear_bound_of_stopping {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s L eta stopTol : ℝ} {y yExact eps : ℕ → H}
    (hs : 0 < s) (hL : 0 ≤ L) (heta : eta ≠ 0) (hstopTol : 0 ≤ stopTol)
    (hf : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -L * ‖u - v‖ ^ 2)
    (hy : ∀ m, (1 / s) • (y (m + 1) - y m) = f (y (m + 1)) + eps m)
    (hyExact : ∀ m, (1 / s) • (yExact (m + 1) - yExact m) = f (yExact (m + 1)))
    (h0 : y 0 = yExact 0) (k : ℕ)
    (hstop : ∀ m < k,
      ‖(y (m + 1) - eta • ((1 / s) • (y (m + 1) - y m) - f (y (m + 1)))) - y (m + 1)‖ ≤
        stopTol) :
    ‖y k - yExact k‖ ≤ (k : ℝ) * s * (stopTol / |eta|) :=
  hilbertInnerError_linear_bound hs hL hf hy hyExact h0 k
    (div_nonneg hstopTol (abs_nonneg eta))
    (fun m hm ↦ hilbertInnerError_norm_le_of_stopping heta (hy m) (hstop m hm))

end Papers.arxiv_2204_08621
