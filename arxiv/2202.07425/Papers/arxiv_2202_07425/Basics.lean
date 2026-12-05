module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Algebraic Sigmoid Generator, Bell Density Function, and Quasi-Interpolation Operators

Formalizes Sections 1–2 of George A. Anastassiou, *"Algebraic function based Banach space valued
ordinary and fractional neural network approximations"* (`arXiv:2202.07425v1`):

- the one-hidden-layer Banach-space-valued feed-forward neural network `oneHiddenLayerNet`;
- the algebraic sigmoidal generator `algebraicSigmoid` ($\varphi_m(x) = x / (1 + x^{2m})^{1/(2m)}$),
  its derivative formula, strict monotonicity, oddness, and asymptotic limits $\pm 1$;
- the bell-shaped activation density `algebraicActivation`
  ($\Phi_m(x) = \frac{1}{4}(\varphi_m(x + 1) - \varphi_m(x - 1))$), its evenness, strict
  positivity, global maximum at $0$, monotonicity on $(-\infty, 0]$ and $[0, \infty)$, and
  vanishing at $\pm\infty$;
- the integer-shift partition of unity $\sum_{i = -\infty}^{\infty} \Phi_m(x - i) = 1$ and the
  unit Lebesgue integral $\int_{-\infty}^{\infty} \Phi_m(x)\,\mathrm{d}x = 1$;
- exact telescoping tail formulas, one-sided tail bounds, and the repaired two-sided tail bound
  (with denominator $2m(n^{1-\alpha} - 2)^{2m}$ instead of $4m(n^{1-\alpha} - 2)^{2m}$);
- the truncated-sum denominator bound, endpoint non-convergence to $1$, lattice-point
  equivalence, and whole-line quasi-interpolation operator `quasiInterpNet`.

## Main declarations

- `Papers.arxiv_2202_07425.oneHiddenLayerNet`
- `Papers.arxiv_2202_07425.algebraicSigmoid`,
  `Papers.arxiv_2202_07425.algebraicSigmoid_def`,
  `Papers.arxiv_2202_07425.hasDerivAt_algebraicSigmoid`,
  `Papers.arxiv_2202_07425.strictMono_algebraicSigmoid`
- `Papers.arxiv_2202_07425.algebraicActivation`,
  `Papers.arxiv_2202_07425.algebraicActivation_def`,
  `Papers.arxiv_2202_07425.algebraicActivation_pos`,
  `Papers.arxiv_2202_07425.algebraicActivation_zero`,
  `Papers.arxiv_2202_07425.strictAntiOn_algebraicActivation_Ici`,
  `Papers.arxiv_2202_07425.algebraicActivation_le_zero`
- `Papers.arxiv_2202_07425.tsum_algebraicActivation_sub`,
  `Papers.arxiv_2202_07425.tsum_sub_algebraicActivation`,
  `Papers.arxiv_2202_07425.tsum_algebraicActivation_add`,
  `Papers.arxiv_2202_07425.integral_algebraicActivation`
- `Papers.arxiv_2202_07425.tsum_algebraicActivation_tail_right`,
  `Papers.arxiv_2202_07425.tsum_algebraicActivation_tail_left`,
  `Papers.arxiv_2202_07425.tsum_algebraicActivation_tail_one_sided_right`,
  `Papers.arxiv_2202_07425.tsum_algebraicActivation_tail_one_sided_left`,
  `Papers.arxiv_2202_07425.tsum_algebraicActivation_tail_two_sided_repaired`,
  `Papers.arxiv_2202_07425.algebraicActivation_tail_two_sided_counterexample`
- `Papers.arxiv_2202_07425.inv_sum_algebraicActivation_lt`,
  `Papers.arxiv_2202_07425.not_tendsto_sum_algebraicActivation_right`,
  `Papers.arxiv_2202_07425.not_exists_tendsto_one_sub_sum_algebraicActivation_right`,
  `Papers.arxiv_2202_07425.not_exists_tendsto_one_sub_sum_algebraicActivation_left`,
  `Papers.arxiv_2202_07425.sum_algebraicActivation_le_one`,
  `Papers.arxiv_2202_07425.exists_nat_ceil_le_floor`,
  `Papers.arxiv_2202_07425.div_mem_Icc_iff_mem_Icc`,
  `Papers.arxiv_2202_07425.supNormReal`,
  `Papers.arxiv_2202_07425.quasiInterpNet`,
  `Papers.arxiv_2202_07425.summable_norm_quasiInterpNet`,
  `Papers.arxiv_2202_07425.tsum_norm_quasiInterpNet_le`

## Source correspondence

- Section 1 (one-hidden-layer FNN): `oneHiddenLayerNet`
- –: `algebraicSigmoid`, `hasDerivAt_algebraicSigmoid`,
  `strictMono_algebraicSigmoid`, `tendsto_algebraicSigmoid_atTop`,
  `tendsto_algebraicSigmoid_atBot`
- –: `algebraicActivation`, `algebraicActivation_neg`,
  `algebraicActivation_pos`, `algebraicActivation_zero`, `hasDerivAt_algebraicActivation`,
  `deriv_algebraicActivation`, `deriv_algebraicActivation_zero`,
  `deriv_algebraicActivation_neg_of_pos`, `deriv_algebraicActivation_pos_of_neg`,
  `strictAntiOn_algebraicActivation_Ici`, `strictMonoOn_algebraicActivation_Iic`,
  `algebraicActivation_le_zero`, `tendsto_algebraicActivation_atTop`,
  `tendsto_algebraicActivation_atBot`
- , , : `tsum_algebraicActivation_sub`,
  `tsum_sub_algebraicActivation`, `tsum_add_algebraicActivation`, `tsum_algebraicActivation_add`,
  `integrable_algebraicActivation`, `integral_algebraicActivation`
-  (counterexample and repaired bound):
  `algebraicActivation_tail_two_sided_counterexample`,
  `tsum_algebraicActivation_tail_one_sided_right`,
  `tsum_algebraicActivation_tail_one_sided_left`,
  `tsum_algebraicActivation_tail_two_sided_repaired`
- , , , , :
  `inv_sum_algebraicActivation_lt`, `not_tendsto_sum_algebraicActivation_right`,
  `not_tendsto_sum_algebraicActivation_left`,
  `not_exists_tendsto_one_sub_sum_algebraicActivation_right`,
  `not_exists_tendsto_one_sub_sum_algebraicActivation_left`,
  `sum_algebraicActivation_le_one`, `exists_nat_ceil_le_floor`, `div_mem_Icc_iff_mem_Icc`,
  `supNormReal`, `quasiInterpNet`, `summable_norm_quasiInterpNet`,
  `tsum_norm_quasiInterpNet_le`

## Formalization Notes

- Theorem 4 (, eq. ): the paper bounds the two-sided tail sum over
  $\{k \in \mathbb{Z} : |nx - k| \ge n^{1-\alpha}\}$ by $\frac{1}{4m(n^{1-\alpha} - 2)^{2m}}$
  after comparing only one tail against an integral. Each single tail is bounded by
  $\frac{1}{4m(n^{1-\alpha} - 2)^{2m}}$, while the two-sided tail sum can exceed that bound
  (`algebraicActivation_tail_two_sided_counterexample`) and satisfies the sharp bound
  $\frac{1}{2m(n^{1-\alpha} - 2)^{2m}}$ proved in
  `tsum_algebraicActivation_tail_two_sided_repaired`.
- Remark 6 (, eqs. , ): for non-integer endpoints $b$
  (respectively $a$) — including rational non-integers such as $a = 0, b = 1/2$ (respectively
  $a = 1/2, b = 1$) as well as irrationals — the fractional parts $\{nb\}$ (respectively $\{na\}$)
  oscillate between distinct values as $n \to \infty$, so
  $1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nb - k)$ and
  $1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(na - k)$ do not converge to any
  limit (`not_exists_tendsto_one_sub_sum_algebraicActivation_right`,
  `not_exists_tendsto_one_sub_sum_algebraicActivation_left`), while still satisfying the uniform
  lower bounds $> \Phi_m(1) > 0$ and non-convergence to $1$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2202_07425

/-! ### Section 1: One-Hidden-Layer Banach-Space-Valued Feed-Forward Neural Networks -/

/-- One-hidden-layer Banach-space-valued feed-forward neural network
$N_n(x) = \sum_{j = 0}^n \sigma(\langle a_j, x \rangle + b_j) c_j$ on $\mathbb{R}^s$. -/
noncomputable def oneHiddenLayerNet {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : ℕ}
    (n : ℕ) (c : Fin (n + 1) → E) (a : Fin (n + 1) → EuclideanSpace ℝ (Fin s))
    (b : Fin (n + 1) → ℝ) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin s)) : E :=
  ∑ j : Fin (n + 1), σ (inner ℝ (a j) x + b j) • c j

/-- Definitional equation for `oneHiddenLayerNet`. -/
lemma oneHiddenLayerNet_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : ℕ}
    (n : ℕ) (c : Fin (n + 1) → E) (a : Fin (n + 1) → EuclideanSpace ℝ (Fin s))
    (b : Fin (n + 1) → ℝ) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    oneHiddenLayerNet n c a b σ x =
      ∑ j : Fin (n + 1), σ (inner ℝ (a j) x + b j) • c j := by
  unfold oneHiddenLayerNet
  rfl

/-! ### Algebraic Sigmoidal Generator -/

/-- Generator algebraic sigmoidal function
$\varphi_m(x) = \frac{x}{(1 + x^{2m})^{1/(2m)}}$ for $m \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
noncomputable def algebraicSigmoid (m : ℕ) (x : ℝ) : ℝ :=
  x / (1 + x ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))

/-- Definitional equation for `algebraicSigmoid`. -/
lemma algebraicSigmoid_def (m : ℕ) (x : ℝ) :
    algebraicSigmoid m x = x / (1 + x ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := by
  unfold algebraicSigmoid
  rfl

private lemma one_add_pow_two_mul_pos (m : ℕ) (x : ℝ) : 0 < 1 + x ^ (2 * m) := by
  have hx : 0 ≤ x ^ (2 * m) := by
    rw [mul_comm, pow_mul]
    exact sq_nonneg (x ^ m)
  linarith

private lemma denom_rpow_pos (m : ℕ) (x : ℝ) :
    0 < (1 + x ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) :=
  Real.rpow_pos_of_pos (one_add_pow_two_mul_pos m x) _

private lemma denom_rpow_pow_two_mul {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ((1 + x ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))) ^ (2 * m) = 1 + x ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_pow_two_mul_pos m x).le]
  push_cast
  rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]

@[simp, grind =] theorem algebraicSigmoid_zero (m : ℕ) : algebraicSigmoid m 0 = 0 := by
  simp [algebraicSigmoid_def]

@[simp, grind =] theorem algebraicSigmoid_neg (m : ℕ) (x : ℝ) :
    algebraicSigmoid m (-x) = -algebraicSigmoid m x := by
  simp only [algebraicSigmoid_def]
  have hev : (-x) ^ (2 * m) = x ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev, neg_div]

/-- Strict unit bound $|\varphi_m(x)| < 1$ for $m \ge 1$ and $x \in \mathbb{R}$. -/
theorem abs_algebraicSigmoid_lt_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |algebraicSigmoid m x| < 1 := by
  have hden : 0 < (1 + x ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := denom_rpow_pos m x
  have hpow : |algebraicSigmoid m x| ^ (2 * m) < 1 ^ (2 * m) := by
    rw [one_pow, algebraicSigmoid_def, abs_div, abs_of_pos hden, div_pow, pow_mul, sq_abs,
      ← pow_mul, denom_rpow_pow_two_mul hm x, div_lt_one (one_add_pow_two_mul_pos m x)]
    linarith
  exact lt_of_pow_lt_pow_left₀ (2 * m) zero_le_one hpow

/-- Nonnegativity of $\varphi_m(x)$ for $x \ge 0$. -/
theorem algebraicSigmoid_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ algebraicSigmoid m x :=
  div_nonneg hx (denom_rpow_pos m x).le

/-- Strict positivity of $\varphi_m(x)$ for $x > 0$. -/
theorem algebraicSigmoid_pos {m : ℕ} {x : ℝ} (hx : 0 < x) : 0 < algebraicSigmoid m x :=
  div_pos hx (denom_rpow_pos m x)

/-- Exact derivative $\varphi_m'(x) = (1 + x^{2m})^{-(2m+1)/(2m)}$ for $m \ge 1$. -/
theorem hasDerivAt_algebraicSigmoid {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (algebraicSigmoid m)
      (1 / (1 + x ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ)))) x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbase : 0 < 1 + x ^ (2 * m) := one_add_pow_two_mul_pos m x
  let p : ℝ := 1 / (2 * (m : ℝ))
  have hg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (2 * m)) ((2 * (m : ℝ)) * x ^ (2 * m - 1)) x := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (hasDerivAt_pow (2 * m) x).const_add 1
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ (2 * m)) ^ p)
      (p * (1 + x ^ (2 * m)) ^ (p - 1) * ((2 * (m : ℝ)) * x ^ (2 * m - 1))) x := by
    convert hg.rpow_const (p := p) (Or.inl hbase.ne') using 1
    ring
  have hdiv := (hasDerivAt_id' x).div hden (denom_rpow_pos m x).ne'
  refine hdiv.congr_deriv ?_
  have hpow_sub : x * x ^ (2 * m - 1) = x ^ (2 * m) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hden_sq : (1 + x ^ (2 * m)) ^ p * (1 + x ^ (2 * m)) ^ p =
      (1 + x ^ (2 * m)) ^ (2 * p) := by
    rw [← Real.rpow_add hbase, two_mul p]
  have hnum : (1 + x ^ (2 * m)) ^ p -
      x * (p * (1 + x ^ (2 * m)) ^ (p - 1) * ((2 * (m : ℝ)) * x ^ (2 * m - 1))) =
      (1 + x ^ (2 * m)) ^ (p - 1) := by
    have hxp : x * (p * (1 + x ^ (2 * m)) ^ (p - 1) * ((2 * (m : ℝ)) * x ^ (2 * m - 1))) =
        x ^ (2 * m) * (1 + x ^ (2 * m)) ^ (p - 1) := by
      calc x * (p * (1 + x ^ (2 * m)) ^ (p - 1) * ((2 * (m : ℝ)) * x ^ (2 * m - 1)))
          = (p * (2 * (m : ℝ))) * (x * x ^ (2 * m - 1)) * (1 + x ^ (2 * m)) ^ (p - 1) := by ring
        _ = 1 * x ^ (2 * m) * (1 + x ^ (2 * m)) ^ (p - 1) := by
          rw [show p * (2 * (m : ℝ)) = 1 by dsimp [p]; field_simp, hpow_sub]
        _ = x ^ (2 * m) * (1 + x ^ (2 * m)) ^ (p - 1) := by ring
    have hsplit : (1 + x ^ (2 * m)) ^ p =
        (1 + x ^ (2 * m)) * (1 + x ^ (2 * m)) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hbase, Real.rpow_one]
    rw [hxp, hsplit]
    ring
  rw [one_mul, hnum, sq, hden_sq, ← Real.rpow_sub hbase, one_div, ← Real.rpow_neg hbase.le]
  congr 1
  dsimp [p]
  field_simp
  ring

/-- Derivative evaluation for `algebraicSigmoid`. -/
@[simp] theorem deriv_algebraicSigmoid {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    deriv (algebraicSigmoid m) x =
      1 / (1 + x ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) :=
  (hasDerivAt_algebraicSigmoid hm x).deriv

/-- Strict monotonicity of $\varphi_m$ on $\mathbb{R}$ for $m \ge 1$. -/
theorem strictMono_algebraicSigmoid {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (algebraicSigmoid m) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [deriv_algebraicSigmoid hm x]
    exact one_div_pos.mpr (Real.rpow_pos_of_pos (one_add_pow_two_mul_pos m x) _)

/-- Evenness of $\varphi_m'$: $\varphi_m'(-x) = \varphi_m'(x)$. -/
theorem deriv_algebraicSigmoid_neg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    deriv (algebraicSigmoid m) (-x) = deriv (algebraicSigmoid m) x := by
  rw [deriv_algebraicSigmoid hm, deriv_algebraicSigmoid hm]
  have hev : (-x) ^ (2 * m) = x ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev]

/-- Upper algebraic sandwich $1 - \varphi_m(s) < \frac{1}{2m s^{2m}}$ for $m \ge 1$ and $s > 0$. -/
theorem one_sub_algebraicSigmoid_lt {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    1 - algebraicSigmoid m s < 1 / (2 * (m : ℝ) * s ^ (2 * m)) := by
  set y : ℝ := algebraicSigmoid m s
  have hy0 : 0 < y := algebraicSigmoid_pos hs
  have hy1 : y < 1 := (abs_lt.mp (abs_algebraicSigmoid_lt_one hm s)).2
  have hden : 0 < 1 + s ^ (2 * m) := one_add_pow_two_mul_pos m s
  have hy2m : y ^ (2 * m) = s ^ (2 * m) / (1 + s ^ (2 * m)) := by
    dsimp [y]
    rw [algebraicSigmoid_def, div_pow, denom_rpow_pow_two_mul hm s]
  have h1y2m : 1 - y ^ (2 * m) = 1 / (1 + s ^ (2 * m)) := by
    rw [hy2m]
    field_simp [hden.ne']
    ring
  have hgeom : (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j = 1 - y ^ (2 * m) := by
    calc (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j
        = -((∑ j ∈ Finset.range (2 * m), y ^ j) * (y - 1)) := by ring
      _ = -(y ^ (2 * m) - 1) := by rw [geom_sum_mul]
      _ = 1 - y ^ (2 * m) := by ring
  have hsum_gt : 2 * (m : ℝ) * y ^ (2 * m) < ∑ j ∈ Finset.range (2 * m), y ^ j := by
    have hmem0 : 0 ∈ Finset.range (2 * m) := Finset.mem_range.mpr (by omega)
    have hle : ∀ j ∈ Finset.range (2 * m), y ^ (2 * m) ≤ y ^ j := fun j hj ↦
      pow_le_pow_of_le_one hy0.le hy1.le (Finset.mem_range.mp hj).le
    have hlt0 : y ^ (2 * m) < y ^ 0 := by
      rw [pow_zero]
      exact pow_lt_one₀ hy0.le hy1 (by omega)
    have hsum_lt := Finset.sum_lt_sum hle ⟨0, hmem0, hlt0⟩
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      using hsum_lt
  have hs2m : 0 < s ^ (2 * m) := pow_pos hs (2 * m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hprod_lt : (1 - y) * (2 * (m : ℝ) * y ^ (2 * m)) < 1 / (1 + s ^ (2 * m)) := by
    calc (1 - y) * (2 * (m : ℝ) * y ^ (2 * m))
        < (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j :=
          mul_lt_mul_of_pos_left hsum_gt h1y_pos
      _ = 1 / (1 + s ^ (2 * m)) := hgeom.trans h1y2m
  rw [lt_div_iff₀ (by positivity)]
  calc (1 - y) * (2 * (m : ℝ) * s ^ (2 * m))
      = (1 - y) * (2 * (m : ℝ) * y ^ (2 * m)) * (1 + s ^ (2 * m)) := by
        rw [hy2m]; field_simp [hden.ne']
    _ < 1 / (1 + s ^ (2 * m)) * (1 + s ^ (2 * m)) :=
        mul_lt_mul_of_pos_right hprod_lt hden
    _ = 1 := one_div_mul_cancel hden.ne'

/-- Lower algebraic sandwich $\frac{1}{2m(s^{2m} + 1)} \le 1 - \varphi_m(s)$ for $m \ge 1$ and
$s \ge 0$. -/
theorem le_one_sub_algebraicSigmoid {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    1 / (2 * (m : ℝ) * (s ^ (2 * m) + 1)) ≤ 1 - algebraicSigmoid m s := by
  set y : ℝ := algebraicSigmoid m s
  have hy0 : 0 ≤ y := algebraicSigmoid_nonneg hs
  have hy1 : y < 1 := (abs_lt.mp (abs_algebraicSigmoid_lt_one hm s)).2
  have hden : 0 < 1 + s ^ (2 * m) := one_add_pow_two_mul_pos m s
  have hy2m : y ^ (2 * m) = s ^ (2 * m) / (1 + s ^ (2 * m)) := by
    dsimp [y]
    rw [algebraicSigmoid_def, div_pow, denom_rpow_pow_two_mul hm s]
  have h1y2m : 1 - y ^ (2 * m) = 1 / (1 + s ^ (2 * m)) := by
    rw [hy2m]
    field_simp [hden.ne']
    ring
  have hgeom : (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j = 1 - y ^ (2 * m) := by
    calc (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j
        = -((∑ j ∈ Finset.range (2 * m), y ^ j) * (y - 1)) := by ring
      _ = -(y ^ (2 * m) - 1) := by rw [geom_sum_mul]
      _ = 1 - y ^ (2 * m) := by ring
  have hsum_le : ∑ j ∈ Finset.range (2 * m), y ^ j ≤ 2 * (m : ℝ) := by
    have hle : ∀ j ∈ Finset.range (2 * m), y ^ j ≤ (1 : ℝ) := fun j _ ↦
      pow_le_one₀ hy0 hy1.le
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hprod_le : 1 / (1 + s ^ (2 * m)) ≤ (1 - y) * (2 * (m : ℝ)) := by
    calc 1 / (1 + s ^ (2 * m))
        = (1 - y) * ∑ j ∈ Finset.range (2 * m), y ^ j := (hgeom.trans h1y2m).symm
      _ ≤ (1 - y) * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hsum_le h1y_pos.le
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = 1 / (1 + s ^ (2 * m)) * (1 + s ^ (2 * m)) := (one_div_mul_cancel hden.ne').symm
    _ ≤ (1 - y) * (2 * (m : ℝ)) * (1 + s ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right hprod_le hden.le
    _ = (1 - y) * (2 * (m : ℝ) * (s ^ (2 * m) + 1)) := by ring

/-- Asymptotic limit $\lim_{x \to +\infty} \varphi_m(x) = 1$ for $m \ge 1$. -/
theorem tendsto_algebraicSigmoid_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (algebraicSigmoid m) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * (m : ℝ) * ε))
  refine ⟨max 1 (N : ℝ), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hx
  have hxN : (N : ℝ) ≤ x := (le_max_right 1 _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hy1 : algebraicSigmoid m x < 1 := (abs_lt.mp (abs_algebraicSigmoid_lt_one hm x)).2
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy1), neg_sub]
  have hup := one_sub_algebraicSigmoid_lt hm hx_pos
  have hx2m : x ≤ x ^ (2 * m) := by
    have : x ^ 1 ≤ x ^ (2 * m) := pow_le_pow_right₀ hx1 (by omega)
    simpa using this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN.le
  have h1 : 1 / (2 * (m : ℝ) * x ^ (2 * m)) ≤ 1 / (2 * (m : ℝ) * (N : ℝ)) := by
    gcongr
    exact hxN.trans hx2m
  have h2 : 1 / (2 * (m : ℝ) * (N : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)] at hN ⊢
    linarith
  linarith

/-- Asymptotic limit $\lim_{x \to -\infty} \varphi_m(x) = -1$ for $m \ge 1$. -/
theorem tendsto_algebraicSigmoid_atBot {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (algebraicSigmoid m) atBot (𝓝 (-1)) := by
  have hneg : (fun x : ℝ ↦ -algebraicSigmoid m (-x)) = algebraicSigmoid m := by
    ext x
    rw [algebraicSigmoid_neg, neg_neg]
  rw [← hneg]
  simpa using (tendsto_algebraicSigmoid_atTop hm).comp tendsto_neg_atBot_atTop |>.neg

/-! ### Bell-Shaped Activation Density Function -/

/-- Bell-shaped algebraic activation density function
$\Phi_m(x) = \frac{1}{4}(\varphi_m(x + 1) - \varphi_m(x - 1))$. -/
noncomputable def algebraicActivation (m : ℕ) (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (algebraicSigmoid m (x + 1) - algebraicSigmoid m (x - 1))

/-- Definitional equation for `algebraicActivation`. -/
lemma algebraicActivation_def (m : ℕ) (x : ℝ) :
    algebraicActivation m x =
      (1 / 4 : ℝ) * (algebraicSigmoid m (x + 1) - algebraicSigmoid m (x - 1)) := by
  unfold algebraicActivation
  rfl

/-- Evenness $\Phi_m(-x) = \Phi_m(x)$. -/
@[simp, grind =] theorem algebraicActivation_neg (m : ℕ) (x : ℝ) :
    algebraicActivation m (-x) = algebraicActivation m x := by
  simp only [algebraicActivation_def, show -x + 1 = -(x - 1) by ring,
    show -x - 1 = -(x + 1) by ring, algebraicSigmoid_neg]
  ring

/-- Strict positivity $\Phi_m(x) > 0$ for all $m \ge 1$ and $x \in \mathbb{R}$. -/
theorem algebraicActivation_pos {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    0 < algebraicActivation m x := by
  rw [algebraicActivation_def]
  have hlt := (strictMono_algebraicSigmoid hm) (by linarith : x - 1 < x + 1)
  linarith

/-- Nonnegativity $\Phi_m(x) \ge 0$ for all $m \ge 1$ and $x \in \mathbb{R}$. -/
theorem algebraicActivation_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    0 ≤ algebraicActivation m x :=
  (algebraicActivation_pos hm x).le

/-- Peak value $\Phi_m(0) = \frac{1}{2 \cdot 2^{1/(2m)}}$. -/
theorem algebraicActivation_zero (m : ℕ) :
    algebraicActivation m 0 = 1 / (2 * (2 : ℝ) ^ (1 / (2 * (m : ℝ)))) := by
  rw [algebraicActivation_def, zero_add, zero_sub, algebraicSigmoid_neg, algebraicSigmoid_def]
  norm_num
  ring

/-- Exact derivative of $\Phi_m$. -/
theorem hasDerivAt_algebraicActivation {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (algebraicActivation m)
      ((1 / 4 : ℝ) * (deriv (algebraicSigmoid m) (x + 1) -
        deriv (algebraicSigmoid m) (x - 1))) x := by
  have h1 : HasDerivAt (fun t ↦ algebraicSigmoid m (t + 1))
      (deriv (algebraicSigmoid m) (x + 1)) x := by
    rw [deriv_algebraicSigmoid hm]
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_algebraicSigmoid hm (x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  have h2 : HasDerivAt (fun t ↦ algebraicSigmoid m (t - 1))
      (deriv (algebraicSigmoid m) (x - 1)) x := by
    rw [deriv_algebraicSigmoid hm]
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_algebraicSigmoid hm (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1)
  exact (h1.sub h2).const_mul (1 / 4 : ℝ)

/-- Continuity of $\Phi_m$ on $\mathbb{R}$ for $m \ge 1$. -/
@[fun_prop] theorem continuous_algebraicActivation {m : ℕ} (hm : 1 ≤ m) :
    Continuous (algebraicActivation m) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_algebraicActivation hm x).continuousAt

/-- Strict negativity of $\Phi_m'(x)$ on $(0, \infty)$ for $m \ge 1$. -/
theorem deriv_algebraicActivation_neg_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    deriv (algebraicActivation m) x < 0 := by
  rw [(hasDerivAt_algebraicActivation hm x).deriv, deriv_algebraicSigmoid hm (x + 1),
    deriv_algebraicSigmoid hm (x - 1)]
  have hsq : (x - 1) ^ 2 < (x + 1) ^ 2 := by nlinarith
  have h2m : (x - 1) ^ (2 * m) < (x + 1) ^ (2 * m) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hsq (sq_nonneg _) (by omega)
  have hexp : (0 : ℝ) < (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) := by positivity
  have hrpow : (1 + (x - 1) ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) <
      (1 + (x + 1) ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) :=
    Real.rpow_lt_rpow (one_add_pow_two_mul_pos m (x - 1)).le (by linarith) hexp
  have hrecip : 1 / (1 + (x + 1) ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) <
      1 / (1 + (x - 1) ^ (2 * m)) ^ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) :=
    one_div_lt_one_div_of_lt
      (Real.rpow_pos_of_pos (one_add_pow_two_mul_pos m (x - 1)) _) hrpow
  linarith

/-- Derivative evaluation for `algebraicActivation`. -/
@[simp] theorem deriv_algebraicActivation {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    deriv (algebraicActivation m) x =
      (1 / 4 : ℝ) * (deriv (algebraicSigmoid m) (x + 1) -
        deriv (algebraicSigmoid m) (x - 1)) :=
  (hasDerivAt_algebraicActivation hm x).deriv

/-- Vanishing of $\Phi_m'(0) = 0$ for $m \ge 1$. -/
theorem deriv_algebraicActivation_zero {m : ℕ} (hm : 1 ≤ m) :
    deriv (algebraicActivation m) 0 = 0 := by
  rw [deriv_algebraicActivation hm 0, zero_add, zero_sub, deriv_algebraicSigmoid_neg hm 1,
    sub_self, mul_zero]

/-- Strict positivity of $\Phi_m'(x)$ on $(-\infty, 0)$ for $m \ge 1$. -/
theorem deriv_algebraicActivation_pos_of_neg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 0) :
    0 < deriv (algebraicActivation m) x := by
  rw [deriv_algebraicActivation hm x, ← deriv_algebraicSigmoid_neg hm (x + 1),
    ← deriv_algebraicSigmoid_neg hm (x - 1),
    show -(x + 1) = (-x) - 1 by ring, show -(x - 1) = (-x) + 1 by ring]
  have hneg := deriv_algebraicActivation_neg_of_pos hm (neg_pos.mpr hx)
  rw [deriv_algebraicActivation hm (-x)] at hneg
  linarith

/-- Strict antitonicity of $\Phi_m$ on $[0, \infty)$ for $m \ge 1$. -/
theorem strictAntiOn_algebraicActivation_Ici {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (algebraicActivation m) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_algebraicActivation hm).continuousOn
    fun x hx ↦ deriv_algebraicActivation_neg_of_pos hm (by simpa using hx)

/-- Strict monotonicity of $\Phi_m$ on $(-\infty, 0]$ for $m \ge 1$. -/
theorem strictMonoOn_algebraicActivation_Iic {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (algebraicActivation m) (Set.Iic 0) := fun x hx y hy hxy ↦ by
  have h := (strictAntiOn_algebraicActivation_Ici hm)
    (show -y ∈ Set.Ici 0 by simp at hy ⊢; linarith)
    (show -x ∈ Set.Ici 0 by simp at hx ⊢; linarith)
    (neg_lt_neg hxy)
  simpa only [algebraicActivation_neg] using h

/-- Global maximum bound $\Phi_m(x) \le \Phi_m(0)$ for all $x \in \mathbb{R}$. -/
theorem algebraicActivation_le_zero {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    algebraicActivation m x ≤ algebraicActivation m 0 := by
  rcases le_total 0 x with hx | hx
  · exact (strictAntiOn_algebraicActivation_Ici hm).antitoneOn le_rfl hx hx
  · exact (strictMonoOn_algebraicActivation_Iic hm).monotoneOn hx le_rfl hx

/-- Asymptotic vanishing $\lim_{x \to +\infty} \Phi_m(x) = 0$ for $m \ge 1$. -/
theorem tendsto_algebraicActivation_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (algebraicActivation m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ algebraicSigmoid m (x + 1)) atTop (𝓝 1) :=
    (tendsto_algebraicSigmoid_atTop hm).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have h2 : Tendsto (fun x : ℝ ↦ algebraicSigmoid m (x - 1)) atTop (𝓝 1) :=
    (tendsto_algebraicSigmoid_atTop hm).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have hsub : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) *
      (algebraicSigmoid m (x + 1) - algebraicSigmoid m (x - 1))) atTop (𝓝 0) := by
    simpa using (h1.sub h2).const_mul (1 / 4 : ℝ)
  exact hsub

/-- Asymptotic vanishing $\lim_{x \to -\infty} \Phi_m(x) = 0$ for $m \ge 1$. -/
theorem tendsto_algebraicActivation_atBot {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (algebraicActivation m) atBot (𝓝 0) := by
  have heq : (fun x : ℝ ↦ algebraicActivation m (-x)) = algebraicActivation m :=
    funext (algebraicActivation_neg m)
  rw [← heq]
  exact (tendsto_algebraicActivation_atTop hm).comp tendsto_neg_atBot_atTop

/-! ### Telescoping Tails, Partition of Unity, and Integral Density -/

private theorem hasSum_algebraicActivation_nat_shift {m : ℕ} (hm : 1 ≤ m) (v : ℝ) :
    HasSum (fun j : ℕ ↦ algebraicActivation m (v - j))
      ((1 / 4 : ℝ) * ((1 - algebraicSigmoid m (-1 - v)) + (1 - algebraicSigmoid m (-v)))) := by
  let ψ : ℝ → ℝ := fun t ↦ algebraicSigmoid m t - algebraicSigmoid m (t - 1)
  have hψ_nonneg : ∀ t : ℝ, 0 ≤ ψ t := fun t ↦
    sub_nonneg.mpr ((strictMono_algebraicSigmoid hm).monotone (by linarith))
  have htele : ∀ w : ℝ, HasSum (fun j : ℕ ↦ ψ (w - j)) (1 + algebraicSigmoid m w) := by
    intro w
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ hψ_nonneg (w - j))]
    have hsum_eq : ∀ N : ℕ, (∑ j ∈ Finset.range N, ψ (w - j)) =
        algebraicSigmoid m w - algebraicSigmoid m (w - N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [ψ]
        push_cast
        ring_nf
    simp_rw [hsum_eq]
    have hlim : Tendsto (fun N : ℕ ↦ algebraicSigmoid m (w - N)) atTop (𝓝 (-1)) := by
      refine (tendsto_algebraicSigmoid_atBot hm).comp ?_
      rw [tendsto_atBot]
      intro b
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_ge (w - b)
      exact ⟨N, fun n hn ↦ by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]⟩
    rw [show (1 : ℝ) + algebraicSigmoid m w = algebraicSigmoid m w - (-1) by ring]
    exact tendsto_const_nhds.sub hlim
  have hadd := ((htele (v + 1)).add (htele v)).mul_left (1 / 4 : ℝ)
  have htarget : (1 / 4 : ℝ) * ((1 + algebraicSigmoid m (v + 1)) + (1 + algebraicSigmoid m v)) =
      (1 / 4 : ℝ) * ((1 - algebraicSigmoid m (-1 - v)) + (1 - algebraicSigmoid m (-v))) := by
    rw [show -1 - v = -(v + 1) by ring, algebraicSigmoid_neg, algebraicSigmoid_neg]
    ring
  have heq : (fun j : ℕ ↦ (1 / 4 : ℝ) * (ψ (v + 1 - j) + ψ (v - j))) =
      fun j : ℕ ↦ algebraicActivation m (v - j) := by
    ext j
    dsimp [ψ]
    rw [algebraicActivation_def, show v + 1 - (j : ℝ) = v - j + 1 by ring,
      show v - (j : ℝ) + 1 - 1 = v - j by ring]
    ring
  rw [heq, htarget] at hadd
  exact hadd

private theorem hasSum_algebraicActivation_nat_pos {m : ℕ} (hm : 1 ≤ m) (v : ℝ) :
    HasSum (fun j : ℕ ↦ algebraicActivation m (v + (j + 1 : ℕ)))
      ((1 / 4 : ℝ) * ((1 - algebraicSigmoid m (v + 1)) + (1 - algebraicSigmoid m v))) := by
  have h := hasSum_algebraicActivation_nat_shift hm (-1 - v)
  have htarget : (1 / 4 : ℝ) *
      ((1 - algebraicSigmoid m (-1 - (-1 - v))) + (1 - algebraicSigmoid m (-(-1 - v)))) =
      (1 / 4 : ℝ) * ((1 - algebraicSigmoid m (v + 1)) + (1 - algebraicSigmoid m v)) := by
    rw [show -1 - (-1 - v) = v by ring, show -(-1 - v) = v + 1 by ring]
    ring
  have heq : (fun j : ℕ ↦ algebraicActivation m (-1 - v - j)) =
      fun j : ℕ ↦ algebraicActivation m (v + (j + 1 : ℕ)) := by
    ext j
    rw [← algebraicActivation_neg m ((-1 - v) - j)]
    congr 1
    push_cast
    ring
  rw [heq, htarget] at h
  exact h

/-- Partition of unity `HasSum` over `ℤ`: $\sum_{i = -\infty}^{\infty} \Phi_m(x - i) = 1$. -/
theorem hasSum_algebraicActivation_sub {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun i : ℤ ↦ algebraicActivation m (x - i)) 1 := by
  rw [← (Equiv.intEquivNatSumNat.symm).hasSum_iff]
  have h1 := hasSum_algebraicActivation_nat_shift hm x
  have h2 := hasSum_algebraicActivation_nat_pos hm x
  have h2' : HasSum (fun j : ℕ ↦
      algebraicActivation m (x - (Equiv.intEquivNatSumNat.symm (Sum.inr j) : ℝ)))
      ((1 / 4 : ℝ) * ((1 - algebraicSigmoid m (x + 1)) + (1 - algebraicSigmoid m x))) := by
    refine h2.congr_fun fun j ↦ ?_
    simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk, Sum.elim_inr, Int.cast_negSucc]
    congr 1
    push_cast
    ring
  have hsum : (1 / 4 : ℝ) * ((1 - algebraicSigmoid m (-1 - x)) + (1 - algebraicSigmoid m (-x))) +
      (1 / 4 : ℝ) * ((1 - algebraicSigmoid m (x + 1)) + (1 - algebraicSigmoid m x)) = 1 := by
    rw [show -1 - x = -(x + 1) by ring, algebraicSigmoid_neg, algebraicSigmoid_neg]
    ring
  rw [← hsum]
  exact HasSum.sum
    (f := fun s : ℕ ⊕ ℕ ↦ algebraicActivation m (x - Equiv.intEquivNatSumNat.symm s)) h1 h2'

/-- Summability of the shifted bell series $i \mapsto \Phi_m(x - i)$ over $\mathbb{Z}$. -/
theorem summable_algebraicActivation_sub {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable (fun i : ℤ ↦ algebraicActivation m (x - i)) :=
  (hasSum_algebraicActivation_sub hm x).summable

/-- Partition of unity $\sum_{i = -\infty}^{\infty} \Phi_m(x - i) = 1$ for $m \ge 1$ and
$x \in \mathbb{R}$. -/
@[simp] theorem tsum_algebraicActivation_sub {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑' i : ℤ, algebraicActivation m (x - i) = 1 :=
  (hasSum_algebraicActivation_sub hm x).tsum_eq

/-- Symmetric partition of unity $\sum_{i = -\infty}^{\infty} \Phi_m(i - x) = 1$ for $m \ge 1$ and
$x \in \mathbb{R}$. -/
@[simp] theorem tsum_sub_algebraicActivation {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑' i : ℤ, algebraicActivation m (i - x) = 1 := by
  have heq : (fun i : ℤ ↦ algebraicActivation m (i - x)) =
      fun i : ℤ ↦ algebraicActivation m (x - i) :=
    funext fun i ↦ by rw [← algebraicActivation_neg, neg_sub]
  rw [heq, tsum_algebraicActivation_sub hm x]

/-- Shifted partition of unity $\sum_{i = -\infty}^{\infty} \Phi_m(x + i) = 1$ for $m \ge 1$ and
$x \in \mathbb{R}$. -/
@[simp] theorem tsum_algebraicActivation_add {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑' i : ℤ, algebraicActivation m (x + i) = 1 := by
  have heq : (fun i : ℤ ↦ algebraicActivation m (x + i)) =
      fun i : ℤ ↦ algebraicActivation m ((-x) - i) :=
    funext fun i ↦ by rw [← algebraicActivation_neg]; congr 1; ring
  rw [heq, tsum_algebraicActivation_sub hm (-x)]

/-- Index-first shifted partition of unity $\sum_{i = -\infty}^{\infty} \Phi_m(i + x) = 1$
for $m \ge 1$ and $x \in \mathbb{R}$. -/
@[simp] theorem tsum_add_algebraicActivation {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑' i : ℤ, algebraicActivation m ((i : ℝ) + x) = 1 := by
  simp_rw [add_comm _ x]
  exact tsum_algebraicActivation_add hm x

private lemma antideriv_algebraicActivation {m : ℕ} (hm : 1 ≤ m) :
    ∃ G : ℝ → ℝ, (∀ x : ℝ, HasDerivAt G (algebraicActivation m x) x) ∧
      Tendsto G atTop (𝓝 (1 / 2 : ℝ)) ∧ Tendsto G atBot (𝓝 (-1 / 2 : ℝ)) := by
  have hcont_sig : Continuous (algebraicSigmoid m) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_algebraicSigmoid hm x).continuousAt
  let G : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) *
    ((∫ u in (0 : ℝ)..(x + 1), algebraicSigmoid m u) -
     (∫ u in (0 : ℝ)..(x - 1), algebraicSigmoid m u))
  have hderiv : ∀ x : ℝ, HasDerivAt G (algebraicActivation m x) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(t + 1), algebraicSigmoid m u)
        (algebraicSigmoid m (x + 1)) x := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        (hcont_sig.intervalIntegrable 0 (x + 1))
        hcont_sig.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_sig.continuousAt
      simpa [Function.comp_def] using h0.comp x ((hasDerivAt_id' x).add_const 1)
    have hd2 : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(t - 1), algebraicSigmoid m u)
        (algebraicSigmoid m (x - 1)) x := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        (hcont_sig.intervalIntegrable 0 (x - 1))
        hcont_sig.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_sig.continuousAt
      simpa [Function.comp_def] using h0.comp x ((hasDerivAt_id' x).sub_const 1)
    simpa [G, algebraicActivation_def] using (hd1.sub hd2).const_mul (1 / 4 : ℝ)
  have hG_eq : ∀ x : ℝ, G x = (1 / 4 : ℝ) * ∫ u in (x - 1)..(x + 1), algebraicSigmoid m u :=
    fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_sig.intervalIntegrable 0 (x - 1))
        (hcont_sig.intervalIntegrable (x - 1) (x + 1))
      dsimp [G]
      rw [← hadj]
      ring
  have htop_lim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * algebraicSigmoid m (x - 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    convert ((tendsto_algebraicSigmoid_atTop hm).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul (1 / 2 : ℝ) using 2
    · simp [sub_eq_add_neg]
    · norm_num
  have hbot_lim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * algebraicSigmoid m (x + 1))
      atBot (𝓝 (-1 / 2 : ℝ)) := by
    convert ((tendsto_algebraicSigmoid_atBot hm).comp
      (tendsto_atBot_add_const_right atBot 1 tendsto_id)).const_mul (1 / 2 : ℝ) using 2 <;>
      norm_num
  have htop : Tendsto G atTop (𝓝 (1 / 2 : ℝ)) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      htop_lim (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      (Eventually.of_forall fun x ↦ by
        rw [hG_eq x]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - 1 ≤ x + 1)
          intervalIntegrable_const (hcont_sig.intervalIntegrable _ _) fun u hu ↦
            (strictMono_algebraicSigmoid hm).monotone hu.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith)
      (Eventually.of_forall fun x ↦ by
        rw [hG_eq x]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - 1 ≤ x + 1)
          (hcont_sig.intervalIntegrable _ _) intervalIntegrable_const fun u _ ↦
            (abs_lt.mp (abs_algebraicSigmoid_lt_one hm u)).2.le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith)
  have hbot : Tendsto G atBot (𝓝 (-1 / 2 : ℝ)) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (-1 / 2 : ℝ))) hbot_lim
      (Eventually.of_forall fun x ↦ by
        rw [hG_eq x]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - 1 ≤ x + 1)
          intervalIntegrable_const (hcont_sig.intervalIntegrable _ _) fun u _ ↦
            (abs_lt.mp (abs_algebraicSigmoid_lt_one hm u)).1.le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith)
      (Eventually.of_forall fun x ↦ by
        rw [hG_eq x]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - 1 ≤ x + 1)
          (hcont_sig.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦
            (strictMono_algebraicSigmoid hm).monotone hu.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith)
  exact ⟨G, hderiv, htop, hbot⟩

/-- Integrability of $\Phi_m$ on $\mathbb{R}$ for $m \ge 1$. -/
theorem integrable_algebraicActivation {m : ℕ} (hm : 1 ≤ m) :
    Integrable (algebraicActivation m) := by
  obtain ⟨G, hderiv, htop, _⟩ := antideriv_algebraicActivation hm
  have hi1 : IntegrableOn (algebraicActivation m) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x)
      (fun x _ ↦ algebraicActivation_nonneg hm x) htop
  have hi2 : IntegrableOn (algebraicActivation m) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp_rw [Function.comp_def, algebraicActivation_neg, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi1
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hi2.union hi1

/-- Unit Lebesgue integral $\int_{-\infty}^{\infty} \Phi_m(x)\,\mathrm{d}x = 1$ for $m \ge 1$. -/
@[simp] theorem integral_algebraicActivation {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : ℝ, algebraicActivation m x = 1 := by
  obtain ⟨G, hderiv, htop, hbot⟩ := antideriv_algebraicActivation hm
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_algebraicActivation hm) hbot htop]
  norm_num

private lemma tsum_algebraicActivation_ge_lt {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 < r)
    (M : ℤ) (y : ℝ) (hMr : r ≤ (M : ℝ) - y) :
    ∑' j : ℕ, algebraicActivation m ((M + j : ℤ) - y) <
      1 / (4 * (m : ℝ) * (r - 1) ^ (2 * m)) := by
  have hsum := hasSum_algebraicActivation_nat_pos hm ((M : ℝ) - y - 1)
  have heq : (fun j : ℕ ↦ algebraicActivation m ((M + j : ℤ) - y)) =
      fun j : ℕ ↦ algebraicActivation m ((M : ℝ) - y - 1 + (j + 1 : ℕ)) := by
    ext j; congr 1; push_cast; ring
  rw [heq, hsum.tsum_eq, show (M : ℝ) - y - 1 + 1 = (M : ℝ) - y by ring]
  have hmono := strictMono_algebraicSigmoid hm
  have h1 : algebraicSigmoid m (r - 1) ≤ algebraicSigmoid m ((M : ℝ) - y - 1) :=
    hmono.monotone (by linarith)
  have h2 : algebraicSigmoid m (r - 1) < algebraicSigmoid m ((M : ℝ) - y) :=
    hmono (by linarith)
  have hs := one_sub_algebraicSigmoid_lt hm (sub_pos.mpr hr)
  have hdiv : (1 / 4 : ℝ) * (1 / (2 * (m : ℝ) * (r - 1) ^ (2 * m)) +
      1 / (2 * (m : ℝ) * (r - 1) ^ (2 * m))) = 1 / (4 * (m : ℝ) * (r - 1) ^ (2 * m)) := by ring
  linarith

private lemma tsum_ite_ge_le_nat_shift {m : ℕ} (hm : 1 ≤ m) (y : ℝ) (M : ℤ)
    (P : ℤ → Prop) [DecidablePred P] (hP : ∀ k : ℤ, P k → M ≤ k) :
    (∑' k : ℤ, if P k then algebraicActivation m (y - k) else 0) ≤
      ∑' j : ℕ, algebraicActivation m ((M + j : ℤ) - y) := by
  let g : ℤ → ℝ := fun k ↦ if M ≤ k then algebraicActivation m (y - k) else 0
  have hg_sum : Summable g :=
    (summable_algebraicActivation_sub hm y).of_nonneg_of_le
      (fun k ↦ by dsimp [g]; split_ifs <;> simp [algebraicActivation_nonneg hm])
      (fun k ↦ by dsimp [g]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hf_sum : Summable (fun k : ℤ ↦ if P k then algebraicActivation m (y - k) else 0) :=
    (summable_algebraicActivation_sub hm y).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> simp [algebraicActivation_nonneg hm])
      (fun k ↦ by split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hle1 : (∑' k : ℤ, if P k then algebraicActivation m (y - k) else 0) ≤ ∑' k : ℤ, g k := by
    refine hf_sum.tsum_le_tsum (fun k ↦ ?_) hg_sum
    dsimp [g]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hP k h1))
    · exact algebraicActivation_nonneg hm _
    · exact le_rfl
  refine hle1.trans_eq ?_
  let e : ℕ → ℤ := fun j ↦ M + (j : ℤ)
  have he_inj : Function.Injective e := fun j₁ j₂ h ↦ by
    dsimp [e] at h; omega
  have hsupp : Function.support g ⊆ Set.range e := by
    intro k hk
    rw [Function.mem_support] at hk
    have hMk : M ≤ k := by
      by_contra hnot
      dsimp [g] at hk
      split_ifs at hk
      exact hk rfl
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hMk)
    exact ⟨j, by dsimp [e]; omega⟩
  rw [← he_inj.tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  dsimp [g, e]
  split_ifs with h
  · rw [← algebraicActivation_neg]
    congr 1
    push_cast
    ring
  · omega

/-- One-sided right tail bound: for $r > 1$,
$\sum_{k \in \mathbb{Z},\, k - y \ge r} \Phi_m(y - k) < \frac{1}{4m(r - 1)^{2m}}$. -/
theorem tsum_algebraicActivation_tail_right_lt {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 < r)
    (y : ℝ) :
    (∑' k : ℤ, if r ≤ (k : ℝ) - y then algebraicActivation m (y - k) else 0) <
      1 / (4 * (m : ℝ) * (r - 1) ^ (2 * m)) := by
  let M : ℤ := Int.ceil (y + r)
  have hMr : r ≤ (M : ℝ) - y := by linarith [Int.le_ceil (y + r)]
  refine lt_of_le_of_lt ?_ (tsum_algebraicActivation_ge_lt hm hr M y hMr)
  exact tsum_ite_ge_le_nat_shift hm y M (fun k ↦ r ≤ (k : ℝ) - y)
    fun k hk ↦ Int.ceil_le.mpr (by linarith)

/-- One-sided left tail bound: for $r > 1$,
$\sum_{k \in \mathbb{Z},\, y - k \ge r} \Phi_m(y - k) < \frac{1}{4m(r - 1)^{2m}}$. -/
theorem tsum_algebraicActivation_tail_left_lt {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 < r)
    (y : ℝ) :
    (∑' k : ℤ, if r ≤ y - (k : ℝ) then algebraicActivation m (y - k) else 0) <
      1 / (4 * (m : ℝ) * (r - 1) ^ (2 * m)) := by
  have heq : (∑' k : ℤ, if r ≤ y - (k : ℝ) then algebraicActivation m (y - k) else 0) =
      ∑' k : ℤ, if r ≤ (k : ℝ) - (-y) then algebraicActivation m ((-y) - k) else 0 := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show y - -(k : ℝ) = -((-y) - k) by ring, algebraicActivation_neg,
      show -((-y) - (k : ℝ)) = (k : ℝ) - (-y) by ring]
  rw [heq]
  exact tsum_algebraicActivation_tail_right_lt hm hr (-y)

private lemma tail_denom_mono {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r) :
    1 / (4 * (m : ℝ) * (r - 1) ^ (2 * m)) < 1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr2 : 0 < r - 2 := sub_pos.mpr hr
  have hpow : (r - 2) ^ (2 * m) < (r - 1) ^ (2 * m) :=
    pow_lt_pow_left₀ (by linarith) hr2.le (by omega)
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

/-- One-sided right tail bound with denominator $4m(r - 2)^{2m}$ for $r > 2$. -/
theorem tsum_algebraicActivation_tail_one_sided_right {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) :
    (∑' k : ℤ, if r ≤ (k : ℝ) - y then algebraicActivation m (y - k) else 0) <
      1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) :=
  (tsum_algebraicActivation_tail_right_lt hm (by linarith) y).trans (tail_denom_mono hm hr)

/-- One-sided left tail bound with denominator $4m(r - 2)^{2m}$ for $r > 2$. -/
theorem tsum_algebraicActivation_tail_one_sided_left {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) :
    (∑' k : ℤ, if r ≤ y - (k : ℝ) then algebraicActivation m (y - k) else 0) <
      1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) :=
  (tsum_algebraicActivation_tail_left_lt hm (by linarith) y).trans (tail_denom_mono hm hr)

/-- Repaired two-sided tail bound: for $m \ge 1$, $r > 2$, and $y \in \mathbb{R}$,
$\sum_{k \in \mathbb{Z},\, |y - k| \ge r} \Phi_m(y - k) < \frac{1}{2m(r - 2)^{2m}}$. -/
theorem tsum_algebraicActivation_tail_two_sided_repaired {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2 < r) (y : ℝ) :
    (∑' k : ℤ, if r ≤ |y - (k : ℝ)| then algebraicActivation m (y - k) else 0) <
      1 / (2 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  let fR : ℤ → ℝ := fun k ↦ if r ≤ (k : ℝ) - y then algebraicActivation m (y - k) else 0
  let fL : ℤ → ℝ := fun k ↦ if r ≤ y - (k : ℝ) then algebraicActivation m (y - k) else 0
  let fB : ℤ → ℝ := fun k ↦ if r ≤ |y - (k : ℝ)| then algebraicActivation m (y - k) else 0
  have hfR : Summable fR := (summable_algebraicActivation_sub hm y).of_nonneg_of_le
    (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hfL : Summable fL := (summable_algebraicActivation_sub hm y).of_nonneg_of_le
    (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hfB : Summable fB := (summable_algebraicActivation_sub hm y).of_nonneg_of_le
    (fun k ↦ by dsimp [fB]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    (fun k ↦ by dsimp [fB]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hle : ∑' k : ℤ, fB k ≤ ∑' k : ℤ, (fR k + fL k) := by
    refine hfB.tsum_le_tsum (fun k ↦ ?_) (hfR.add hfL)
    dsimp [fB, fR, fL]
    rcases le_total (y - (k : ℝ)) 0 with h0 | h0
    · rw [abs_of_nonpos h0, neg_sub]
      split_ifs <;> linarith [algebraicActivation_nonneg hm (y - k)]
    · rw [abs_of_nonneg h0]
      split_ifs <;> linarith [algebraicActivation_nonneg hm (y - k)]
  rw [hfR.tsum_add hfL] at hle
  have hR := tsum_algebraicActivation_tail_one_sided_right hm hr y
  have hL := tsum_algebraicActivation_tail_one_sided_left hm hr y
  have hsum : 1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) +
      1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) = 1 / (2 * (m : ℝ) * (r - 2) ^ (2 * m)) := by ring
  linarith

/-- Strict-inequality two-sided tail bound: for $m \ge 1$, $r > 2$, and $y \in \mathbb{R}$,
$\sum_{k \in \mathbb{Z},\, |y - k| > r} \Phi_m(y - k) < \frac{1}{2m(r - 2)^{2m}}$. -/
theorem tsum_algebraicActivation_tail_two_sided_gt_repaired {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2 < r) (y : ℝ) :
    (∑' k : ℤ, if r < |y - (k : ℝ)| then algebraicActivation m (y - k) else 0) <
      1 / (2 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  let g1 : ℤ → ℝ := fun k ↦ if r < |y - (k : ℝ)| then algebraicActivation m (y - k) else 0
  let g2 : ℤ → ℝ := fun k ↦ if r ≤ |y - (k : ℝ)| then algebraicActivation m (y - k) else 0
  have hf1 : Summable g1 :=
    (summable_algebraicActivation_sub hm y).of_nonneg_of_le
      (fun k ↦ by dsimp [g1]; split_ifs <;> simp [algebraicActivation_nonneg hm])
      (fun k ↦ by dsimp [g1]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hf2 : Summable g2 :=
    (summable_algebraicActivation_sub hm y).of_nonneg_of_le
      (fun k ↦ by dsimp [g2]; split_ifs <;> simp [algebraicActivation_nonneg hm])
      (fun k ↦ by dsimp [g2]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have hle := hf1.tsum_le_tsum (fun k : ℤ ↦ by
    dsimp [g1, g2]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.le)
    · exact algebraicActivation_nonneg hm _
    · exact le_rfl) hf2
  exact hle.trans_lt (tsum_algebraicActivation_tail_two_sided_repaired hm hr y)

/-- Counterexample showing that the two-sided tail sum over $|nx - k| \ge n^{1-\alpha}$ need
not be bounded by $\frac{1}{4m(n^{1-\alpha} - 2)^{2m}}$: at $m = 1$, $n = 100$, $\alpha = 1/2$,
and $x = 0$, the two-sided tail sum exceeds $\frac{1}{256}$. -/
theorem algebraicActivation_tail_two_sided_counterexample :
    ¬ (∀ (m n : ℕ) (α x : ℝ), 1 ≤ m → 0 < α → α < 1 →
      (2 : ℝ) < (n : ℝ) ^ (1 - α) →
      (∑' k : ℤ, if (n : ℝ) ^ (1 - α) ≤ |(n : ℝ) * x - (k : ℝ)| then
        algebraicActivation m ((n : ℝ) * x - k) else 0) <
        1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
  intro h
  have hrpow : ((100 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) = 10 := by
    rw [Nat.cast_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hspec := h 1 100 (1 / 2) 0 le_rfl (by norm_num) (by norm_num) (by rw [hrpow]; norm_num)
  rw [hrpow] at hspec
  simp only [mul_zero, zero_sub, Nat.cast_one, mul_one] at hspec
  let f : ℤ → ℝ := fun k ↦ if (10 : ℝ) ≤ |-(k : ℝ)| then algebraicActivation 1 (-(k : ℝ)) else 0
  let gR : ℤ → ℝ := fun k ↦ if (10 : ℝ) ≤ (k : ℝ) then algebraicActivation 1 (-(k : ℝ)) else 0
  let gL : ℤ → ℝ := fun k ↦ if (k : ℝ) ≤ (-10 : ℝ) then algebraicActivation 1 (-(k : ℝ)) else 0
  have hsub0 : Summable (fun k : ℤ ↦ algebraicActivation 1 ((0 : ℝ) - k)) :=
    summable_algebraicActivation_sub le_rfl 0
  have hf_sum : Summable f := hsub0.of_nonneg_of_le
    (fun k ↦ by dsimp [f]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
    (fun k ↦ by dsimp [f]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
  have hgR_sum : Summable gR := hsub0.of_nonneg_of_le
    (fun k ↦ by dsimp [gR]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
    (fun k ↦ by dsimp [gR]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
  have hgL_sum : Summable gL := hsub0.of_nonneg_of_le
    (fun k ↦ by dsimp [gL]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
    (fun k ↦ by dsimp [gL]; split_ifs <;> simp [algebraicActivation_nonneg le_rfl])
  have hle_sum : ∑' k : ℤ, (gR k + gL k) ≤ ∑' k : ℤ, f k := by
    refine (hgR_sum.add hgL_sum).tsum_le_tsum (fun k ↦ ?_) hf_sum
    dsimp [f, gR, gL]
    rw [abs_neg]
    rcases lt_or_ge (k : ℝ) 10 with hkR | hkR
    · rcases lt_or_ge (-10 : ℝ) (k : ℝ) with hkL | hkL
      · simp only [not_le.mpr hkR, not_le.mpr hkL, ↓reduceIte, add_zero]
        split_ifs
        · exact algebraicActivation_nonneg le_rfl _
        · exact le_rfl
      · have hkR' : ¬ ((10 : ℝ) ≤ (k : ℝ)) := not_le.mpr hkR
        have habs : (10 : ℝ) ≤ |(k : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
        simp [hkR', hkL, habs]
    · have hkL : ¬ ((k : ℝ) ≤ -10) := by linarith
      have habs : (10 : ℝ) ≤ |(k : ℝ)| := hkR.trans (le_abs_self _)
      simp [hkR, hkL, habs]
  have hgR_eq : ∑' k : ℤ, gR k =
      (1 / 4 : ℝ) * ((1 - algebraicSigmoid 1 10) + (1 - algebraicSigmoid 1 9)) := by
    let e : ℕ → ℤ := fun j ↦ (10 + j : ℕ)
    have he_inj : Function.Injective e := fun a b hab ↦ by
      dsimp [e] at hab; omega
    have hsupp : Function.support gR ⊆ Set.range e := by
      intro k hk
      rw [Function.mem_support] at hk
      have hk10 : 10 ≤ k := by
        by_contra hlt
        dsimp [gR] at hk
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt (by exact_mod_cast h : 10 ≤ k))] at hk
        exact hk rfl
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk10)
      exact ⟨j, by dsimp [e]; omega⟩
    rw [← he_inj.tsum_eq hsupp]
    have hterm : (fun j : ℕ ↦ gR (e j)) =
        fun j : ℕ ↦ algebraicActivation 1 (9 + (j + 1 : ℕ)) := by
      ext j
      dsimp [gR, e]
      rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; push_cast; linarith),
        ← algebraicActivation_neg]
      congr 1
      push_cast
      ring
    rw [hterm, (hasSum_algebraicActivation_nat_pos le_rfl 9).tsum_eq]
    norm_num
  have hgL_eq : ∑' k : ℤ, gL k = ∑' k : ℤ, gR k := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp [gL, gR]
    simp only [Equiv.neg_apply, Int.cast_neg, neg_neg]
    have hiff : -(k : ℝ) ≤ -10 ↔ (10 : ℝ) ≤ (k : ℝ) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · exact (algebraicActivation_neg 1 (k : ℝ)).symm
    · rfl
  have h10 : 1 / (202 : ℝ) ≤ 1 - algebraicSigmoid 1 10 := by
    have := le_one_sub_algebraicSigmoid (m := 1) le_rfl (s := 10) (by norm_num)
    norm_num at this
    exact this
  have h9 : 1 / (164 : ℝ) ≤ 1 - algebraicSigmoid 1 9 := by
    have := le_one_sub_algebraicSigmoid (m := 1) le_rfl (s := 9) (by norm_num)
    norm_num at this
    exact this
  rw [hgR_sum.tsum_add hgL_sum, hgL_eq, hgR_eq] at hle_sum
  have hrhs : (1 : ℝ) / (4 * 1 * ((10 : ℝ) - 2) ^ 2) = 1 / 256 := by norm_num
  change ∑' k : ℤ, f k < _ at hspec
  linarith

/-! ### Truncated-Sum Bounds and Quasi-Interpolation Operator -/

/-- Exact value $\Phi_m(1) = \frac{1}{2(1 + 4^m)^{1/(2m)}}$. -/
theorem algebraicActivation_one (m : ℕ) :
    algebraicActivation m 1 = 1 / (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ)))) := by
  rw [algebraicActivation_def, sub_self, algebraicSigmoid_zero, sub_zero, algebraicSigmoid_def]
  have h4 : (1 + 1 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [h4]
  ring

private lemma exists_mem_Icc_abs_sub_lt_one {a b x : ℝ} (n : ℕ)
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)) (hx : x ∈ Icc a b) :
    ∃ k₀ ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      |(n : ℝ) * x - (k₀ : ℝ)| < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hna : (n : ℝ) * a ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 hn
  have hnb : (n : ℝ) * x ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_left hx.2 hn
  rcases le_or_gt ((n : ℝ) * x) (Int.ceil ((n : ℝ) * a) : ℝ) with h1 | h1
  · refine ⟨Int.ceil ((n : ℝ) * a), Finset.mem_Icc.mpr ⟨le_rfl, hceil⟩, ?_⟩
    have hlt := Int.ceil_lt_add_one ((n : ℝ) * a)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  · rcases le_or_gt (Int.floor ((n : ℝ) * b) : ℝ) ((n : ℝ) * x) with h2 | h2
    · refine ⟨Int.floor ((n : ℝ) * b), Finset.mem_Icc.mpr ⟨hceil, le_rfl⟩, ?_⟩
      have hlt := Int.sub_one_lt_floor ((n : ℝ) * b)
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith
    · refine ⟨Int.floor ((n : ℝ) * x), Finset.mem_Icc.mpr ⟨?_, Int.floor_mono hnb⟩, ?_⟩
      · exact Int.le_floor.mpr h1.le
      · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one ((n : ℝ) * x)]

/-- Strict lower bound on the truncated activation sum: for $m \ge 1$, $x \in [a, b]$, and
$\lceil na \rceil \le \lfloor nb \rfloor$,
$\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k) >
\frac{1}{2(1 + 4^m)^{1/(2m)}}$. -/
theorem sum_algebraicActivation_gt_one {m : ℕ} (hm : 1 ≤ m) {a b x : ℝ} (n : ℕ)
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)) (hx : x ∈ Icc a b) :
    1 / (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ)))) <
      ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) := by
  obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := exists_mem_Icc_abs_sub_lt_one n hceil hx
  have hsingle : algebraicActivation m ((n : ℝ) * x - k₀) ≤
      ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) :=
    Finset.single_le_sum (f := fun k : ℤ ↦ algebraicActivation m ((n : ℝ) * x - k))
      (fun k _ ↦ algebraicActivation_nonneg hm _) hk₀_mem
  have hstrict : algebraicActivation m 1 < algebraicActivation m ((n : ℝ) * x - k₀) := by
    have hev : algebraicActivation m ((n : ℝ) * x - k₀) =
        algebraicActivation m |(n : ℝ) * x - k₀| := by
      rcases le_total 0 ((n : ℝ) * x - k₀) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, algebraicActivation_neg]
    rw [hev]
    exact (strictAntiOn_algebraicActivation_Ici hm) (abs_nonneg _) zero_le_one hk₀_lt
  rw [← algebraicActivation_one m]
  exact hstrict.trans_le hsingle

/-- Positive lower bound on the truncated activation sum. -/
theorem sum_algebraicActivation_pos {m : ℕ} (hm : 1 ≤ m) {a b x : ℝ} (n : ℕ)
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)) (hx : x ∈ Icc a b) :
    0 < ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      algebraicActivation m ((n : ℝ) * x - k) :=
  lt_trans (by positivity) (sum_algebraicActivation_gt_one hm n hceil hx)

/-- Reciprocal denominator bound: for $m \ge 1$, $x \in [a, b]$, and
$\lceil na \rceil \le \lfloor nb \rfloor$,
$\left(\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k)\right)^{-1} <
2(1 + 4^m)^{1/(2m)}$. -/
theorem inv_sum_algebraicActivation_lt {m : ℕ} (hm : 1 ≤ m) {a b x : ℝ} (n : ℕ)
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)) (hx : x ∈ Icc a b) :
    1 / (∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k)) <
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by
  have hgt := sum_algebraicActivation_gt_one hm n hceil hx
  have hpos : (0 : ℝ) < 1 / (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ)))) := by positivity
  have hinv := one_div_lt_one_div_of_lt hpos hgt
  simpa [one_div_one_div] using hinv

/-- Upper unit bound on any truncated activation sum:
$\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k) \le 1$. -/
theorem sum_algebraicActivation_le_one {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      algebraicActivation m ((n : ℝ) * x - k) ≤ 1 := by
  calc ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k)
      ≤ ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) :=
        (summable_algebraicActivation_sub hm ((n : ℝ) * x)).sum_le_tsum _
          (fun k _ ↦ algebraicActivation_nonneg hm _)
    _ = 1 := tsum_algebraicActivation_sub hm ((n : ℝ) * x)

/-- Endpoint defect lower bound at $b$:
$\Phi_m(1) < 1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nb - k)$. -/
theorem algebraicActivation_one_lt_one_sub_right {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (n : ℕ) :
    algebraicActivation m 1 <
      1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * b - k) := by
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let k₁ : ℤ := Int.floor ((n : ℝ) * b) + 1
  let k₂ : ℤ := Int.floor ((n : ℝ) * b) + 2
  have hk₁ : k₁ ∉ S := fun h ↦ by
    have := (Finset.mem_Icc.mp h).2
    omega
  have hk₂ : k₂ ∉ insert k₁ S := fun h ↦ by
    rcases Finset.mem_insert.mp h with hk21 | hk2S
    · omega
    · have := (Finset.mem_Icc.mp hk2S).2
      omega
  have hsum_le : ∑ k ∈ insert k₂ (insert k₁ S), algebraicActivation m ((n : ℝ) * b - k) ≤ 1 :=
    (summable_algebraicActivation_sub hm ((n : ℝ) * b)).sum_le_tsum _
      (fun k _ ↦ algebraicActivation_nonneg hm _) |>.trans_eq
      (tsum_algebraicActivation_sub hm ((n : ℝ) * b))
  rw [Finset.sum_insert hk₂, Finset.sum_insert hk₁] at hsum_le
  have hmono : algebraicActivation m 1 ≤ algebraicActivation m ((n : ℝ) * b - k₁) := by
    have hev : algebraicActivation m ((n : ℝ) * b - k₁) =
        algebraicActivation m (k₁ - (n : ℝ) * b) := by
      rw [← algebraicActivation_neg, neg_sub]
    rw [hev]
    have h01 : 0 ≤ (k₁ : ℝ) - (n : ℝ) * b ∧ (k₁ : ℝ) - (n : ℝ) * b ≤ 1 := by
      dsimp [k₁]
      push_cast
      constructor
      · linarith [Int.lt_floor_add_one ((n : ℝ) * b)]
      · linarith [Int.floor_le ((n : ℝ) * b)]
    exact (strictAntiOn_algebraicActivation_Ici hm).antitoneOn h01.1 zero_le_one h01.2
  have hpos₂ : 0 < algebraicActivation m ((n : ℝ) * b - k₂) := algebraicActivation_pos hm _
  linarith

/-- Non-convergence of the truncated activation sum to $1$ at $x = b$. -/
theorem not_tendsto_sum_algebraicActivation_right {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * b - k)) atTop (𝓝 1) := by
  intro htend
  have hle : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * b - k)) ≤ 1 - algebraicActivation m 1 := fun n ↦ by
    linarith [(algebraicActivation_one_lt_one_sub_right hm a b n).le]
  have hlim := le_of_tendsto htend (Eventually.of_forall hle)
  linarith [algebraicActivation_pos hm 1]

/-- Endpoint defect lower bound at $a$:
$\Phi_m(1) < 1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(na - k)$. -/
theorem algebraicActivation_one_lt_one_sub_left {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (n : ℕ) :
    algebraicActivation m 1 <
      1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * a - k) := by
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let k₀ : ℤ := Int.ceil ((n : ℝ) * a) - 1
  let k₁ : ℤ := Int.ceil ((n : ℝ) * a) - 2
  have hk₀ : k₀ ∉ S := fun h ↦ by
    have := (Finset.mem_Icc.mp h).1
    omega
  have hk₁ : k₁ ∉ insert k₀ S := fun h ↦ by
    rcases Finset.mem_insert.mp h with hk10 | hk1S
    · omega
    · have := (Finset.mem_Icc.mp hk1S).1
      omega
  have hsum_le : ∑ k ∈ insert k₁ (insert k₀ S), algebraicActivation m ((n : ℝ) * a - k) ≤ 1 :=
    (summable_algebraicActivation_sub hm ((n : ℝ) * a)).sum_le_tsum _
      (fun k _ ↦ algebraicActivation_nonneg hm _) |>.trans_eq
      (tsum_algebraicActivation_sub hm ((n : ℝ) * a))
  rw [Finset.sum_insert hk₁, Finset.sum_insert hk₀] at hsum_le
  have hmono : algebraicActivation m 1 ≤ algebraicActivation m ((n : ℝ) * a - k₀) := by
    have h01 : 0 ≤ (n : ℝ) * a - (k₀ : ℝ) ∧ (n : ℝ) * a - (k₀ : ℝ) ≤ 1 := by
      dsimp [k₀]
      push_cast
      constructor
      · linarith [Int.ceil_lt_add_one ((n : ℝ) * a)]
      · linarith [Int.le_ceil ((n : ℝ) * a)]
    exact (strictAntiOn_algebraicActivation_Ici hm).antitoneOn h01.1 zero_le_one h01.2
  have hpos₁ : 0 < algebraicActivation m ((n : ℝ) * a - k₁) := algebraicActivation_pos hm _
  linarith

/-- Non-convergence of the truncated activation sum to $1$ at $x = a$. -/
theorem not_tendsto_sum_algebraicActivation_left {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * a - k)) atTop (𝓝 1) := by
  intro htend
  have hle : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * a - k)) ≤ 1 - algebraicActivation m 1 := fun n ↦ by
    linarith [(algebraicActivation_one_lt_one_sub_left hm a b n).le]
  have hlim := le_of_tendsto htend (Eventually.of_forall hle)
  linarith [algebraicActivation_pos hm 1]

private lemma sum_Icc_zero_nat_eq_range (j : ℕ) (g : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (j : ℤ), g k) =
      ∑ i ∈ Finset.range (j + 1), g ((j : ℤ) - (i : ℤ)) := by
  refine Finset.sum_bij (fun k _ ↦ (j - k).toNat)
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · rw [Finset.mem_range] at hi
    refine ⟨(j : ℤ) - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · rw [Finset.mem_Icc] at hk
    congr 1
    omega

/-- Counterexample showing that
$1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nb - k)$ need not converge as
$n \to \infty$: for $m = 1$, $a = 0$, and $b = 1/2$, the even subsequence converges to
$\frac{1}{2} - \frac{\varphi_1(1)}{4}$ while the odd subsequence converges to $\frac{1}{2}$. -/
theorem not_exists_tendsto_one_sub_sum_algebraicActivation_right :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦
        1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * 0)) (Int.floor ((n : ℝ) * (1 / 2))),
          algebraicActivation 1 ((n : ℝ) * (1 / 2) - k)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let s : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * 0)) (Int.floor ((n : ℝ) * (1 / 2))),
      algebraicActivation 1 ((n : ℝ) * (1 / 2) - k)
  have heven : Tendsto (fun j : ℕ ↦ s (2 * j)) atTop
      (𝓝 ((1 / 4 : ℝ) * ((1 - algebraicSigmoid 1 (-1)) + (1 - algebraicSigmoid 1 0)))) := by
    have hlim0 := (hasSum_algebraicActivation_nat_shift le_rfl 0).tendsto_sum_nat
    have hlim1 : Tendsto
        (fun j : ℕ ↦ ∑ i ∈ Finset.range (j + 1), algebraicActivation 1 (0 - (i : ℝ)))
        atTop (𝓝 ((1 / 4 : ℝ) * ((1 - algebraicSigmoid 1 (-1)) + (1 - algebraicSigmoid 1 0)))) := by
      simpa using (tendsto_add_atTop_iff_nat 1).mpr hlim0
    refine hlim1.congr fun j ↦ ?_
    dsimp [s]
    have hceil : Int.ceil (((2 * j : ℕ) : ℝ) * 0) = 0 := by simp
    have hfloor : Int.floor (((2 * j : ℕ) : ℝ) * (1 / 2)) = (j : ℤ) := by
      have : ((2 * j : ℕ) : ℝ) * (1 / 2) = ((j : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    rw [hceil, hfloor, sum_Icc_zero_nat_eq_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraicActivation_neg]
    congr 1
    push_cast
    ring
  have hodd : Tendsto (fun j : ℕ ↦ s (2 * j + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlim0 := (hasSum_algebraicActivation_nat_shift le_rfl (-1 / 2)).tendsto_sum_nat
    have hlim1 : Tendsto
        (fun j : ℕ ↦ ∑ i ∈ Finset.range (j + 1), algebraicActivation 1 (-1 / 2 - (i : ℝ)))
        atTop (𝓝 ((1 / 4 : ℝ) *
          ((1 - algebraicSigmoid 1 (-1 - (-1 / 2))) + (1 - algebraicSigmoid 1 (-(-1 / 2)))))) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim0
    have hval : (1 / 4 : ℝ) *
        ((1 - algebraicSigmoid 1 (-1 - (-1 / 2))) + (1 - algebraicSigmoid 1 (-(-1 / 2)))) =
        1 / 2 := by
      rw [show -1 - (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring,
        algebraicSigmoid_neg]
      ring
    rw [hval] at hlim1
    refine hlim1.congr fun j ↦ ?_
    dsimp [s]
    have hceil : Int.ceil (((2 * j + 1 : ℕ) : ℝ) * 0) = 0 := by simp
    have hfloor : Int.floor (((2 * j + 1 : ℕ) : ℝ) * (1 / 2)) = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor, sum_Icc_zero_nat_eq_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraicActivation_neg]
    congr 1
    push_cast
    ring
  have hL_even : Tendsto (fun j : ℕ ↦ 1 - s (2 * j)) atTop
      (𝓝 (1 - (1 / 4 : ℝ) * ((1 - algebraicSigmoid 1 (-1)) + (1 - algebraicSigmoid 1 0)))) :=
    tendsto_const_nhds.sub heven
  have hL_odd : Tendsto (fun j : ℕ ↦ 1 - s (2 * j + 1)) atTop (𝓝 (1 - 1 / 2 : ℝ)) :=
    tendsto_const_nhds.sub hodd
  have hmul2 : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hmul2_add1 : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega)
      fun b ↦ ⟨b, by omega⟩
  have hL1 := tendsto_nhds_unique (hL.comp hmul2) hL_even
  have hL2 := tendsto_nhds_unique (hL.comp hmul2_add1) hL_odd
  rw [algebraicSigmoid_neg, algebraicSigmoid_zero] at hL1
  have hsig : algebraicSigmoid 1 1 = 0 := by linarith
  linarith [algebraicSigmoid_pos (m := 1) zero_lt_one]

/-- Counterexample showing that
$1 - \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(na - k)$ need not converge as
$n \to \infty$: for $m = 1$, $a = 1/2$, and $b = 1$, the sum equals that for $a = 0, b = 1/2$
at every $n \in \mathbb{N}$ and therefore fails to converge. -/
theorem not_exists_tendsto_one_sub_sum_algebraicActivation_left :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦
        1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * (1 / 2))) (Int.floor ((n : ℝ) * 1)),
          algebraicActivation 1 ((n : ℝ) * (1 / 2) - k)) atTop (𝓝 L) := by
  suffices h : (fun n : ℕ ↦
      1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * (1 / 2))) (Int.floor ((n : ℝ) * 1)),
        algebraicActivation 1 ((n : ℝ) * (1 / 2) - k)) =
    (fun n : ℕ ↦
      1 - ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * 0)) (Int.floor ((n : ℝ) * (1 / 2))),
        algebraicActivation 1 ((n : ℝ) * (1 / 2) - k)) by
    rw [h]
    exact not_exists_tendsto_one_sub_sum_algebraicActivation_right
  ext n
  congr 1
  have hceil0 : Int.ceil ((n : ℝ) * 0) = 0 := by simp
  have hfloor1 : Int.floor ((n : ℝ) * 1) = (n : ℤ) := by
    rw [mul_one, ← Int.cast_natCast, Int.floor_intCast]
  have hceil_half : Int.ceil ((n : ℝ) * (1 / 2)) = (n : ℤ) - Int.floor ((n : ℝ) * (1 / 2)) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · linarith [Int.lt_floor_add_one ((n : ℝ) * (1 / 2))]
    · linarith [Int.floor_le ((n : ℝ) * (1 / 2))]
  rw [hceil0, hfloor1, hceil_half]
  refine Finset.sum_bij (fun k _ ↦ (n : ℤ) - k)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by omega) (fun k' hk' ↦ ?_) (fun k _ ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢
    omega
  · rw [Finset.mem_Icc] at hk'
    exact ⟨(n : ℤ) - k', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [← algebraicActivation_neg]
    congr 1
    push_cast
    ring

/-- Whole-line uniform sup-norm $\|f\|_{\infty, \mathbb{R}} = \sup_{x \in \mathbb{R}} \|f(x)\|$. -/
noncomputable def supNormReal {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) : ℝ :=
  sSup (range (fun x : ℝ ↦ ‖f x‖))

/-- Definitional equation for `supNormReal`. -/
lemma supNormReal_def {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    supNormReal f = sSup (range (fun x : ℝ ↦ ‖f x‖)) := by
  unfold supNormReal
  rfl

/-- Nonnegativity of `supNormReal`. -/
theorem supNormReal_nonneg {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    0 ≤ supNormReal f :=
  Real.sSup_nonneg <| by rintro _ ⟨_, rfl⟩; exact norm_nonneg _

/-- Pointwise bound $\|f(x)\| \le \|f\|_{\infty, \mathbb{R}}$ for a bounded function
$f : \mathbb{R} \to E$. -/
theorem norm_le_supNormReal {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    ‖f x‖ ≤ supNormReal f := by
  obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
  refine le_csSup ⟨M, ?_⟩ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact mem_closedBall_zero_iff.mp (hM (mem_range_self y))

/-- Upper-bound characterization of `supNormReal` for $M \ge 0$. -/
theorem supNormReal_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ℝ, ‖f x‖ ≤ M) :
    supNormReal f ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hM

/-- Whole-line Banach-space-valued quasi-interpolation neural network operator
$\overline{A_n}(f, x) = \sum_{k = -\infty}^{\infty} f(k/n) \Phi_m(nx - k)$. -/
noncomputable def quasiInterpNet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (m n : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)

/-- Definitional equation for `quasiInterpNet`. -/
lemma quasiInterpNet_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (m n : ℕ) (f : ℝ → E) (x : ℝ) :
    quasiInterpNet m n f x =
      ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n) := by
  unfold quasiInterpNet
  rfl

/-- Absolute summability of `quasiInterpNet` terms for bounded functions $f : \mathbb{R} \to E$. -/
theorem summable_norm_quasiInterpNet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    Summable (fun k : ℤ ↦ ‖algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)‖) := by
  refine ((summable_algebraicActivation_sub hm ((n : ℝ) * x)).mul_left
    (supNormReal f)).of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _), mul_comm (supNormReal f)]
  exact mul_le_mul_of_nonneg_left (norm_le_supNormReal hbd _) (algebraicActivation_nonneg hm _)

/-- Uniform series bound $\sum_{k=-\infty}^{\infty} \|f(k/n)\| \Phi_m(nx - k) \le
\|f\|_{\infty, \mathbb{R}}$ for bounded $f : \mathbb{R} \to E$. -/
theorem tsum_norm_quasiInterpNet_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    (∑' k : ℤ, ‖algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)‖) ≤
      supNormReal f := by
  have hsum := summable_norm_quasiInterpNet hm n hbd x
  have hle : (∑' k : ℤ, ‖algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)‖) ≤
      ∑' k : ℤ, supNormReal f * algebraicActivation m ((n : ℝ) * x - k) := by
    refine hsum.tsum_le_tsum (fun k ↦ ?_)
      ((summable_algebraicActivation_sub hm ((n : ℝ) * x)).mul_left (supNormReal f))
    rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
    calc algebraicActivation m ((n : ℝ) * x - k) * ‖f ((k : ℝ) / n)‖
        ≤ algebraicActivation m ((n : ℝ) * x - k) * supNormReal f :=
          mul_le_mul_of_nonneg_left (norm_le_supNormReal hbd _) (algebraicActivation_nonneg hm _)
      _ = supNormReal f * algebraicActivation m ((n : ℝ) * x - k) := mul_comm _ _
  rw [tsum_mul_left, tsum_algebraicActivation_sub hm ((n : ℝ) * x), mul_one] at hle
  exact hle

/-- Unconditional summability of `quasiInterpNet` in a Banach space for bounded
$f : \mathbb{R} \to E$. -/
theorem summable_quasiInterpNet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    Summable (fun k : ℤ ↦ algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)) :=
  (summable_norm_quasiInterpNet hm n hbd x).of_norm

/-- For $a < b$, all sufficiently large $n \in \mathbb{N}$ satisfy
$\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem exists_nat_ceil_le_floor {a b : ℝ} (hab : a < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - a))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_gt : 2 < (n : ℝ) * (b - a) := by
    have h2 : 2 < (N : ℝ) * (b - a) := (div_lt_iff₀ hba).mp hN
    exact h2.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hba.le)
  have hceil : (Int.ceil ((n : ℝ) * a) : ℝ) < (n : ℝ) * a + 1 := Int.ceil_lt_add_one _
  have hfloor : (n : ℝ) * b - 1 < (Int.floor ((n : ℝ) * b) : ℝ) := Int.sub_one_lt_floor _
  exact (Int.cast_le (R := ℝ)).mp
    (by linarith [show (n : ℝ) * (b - a) = (n : ℝ) * b - (n : ℝ) * a by ring])

/-- Lattice-point membership equivalence $a \le \frac{k}{n} \le b \iff
\lceil na \rceil \le k \le \lfloor nb \rfloor$ for $n \ge 1$. -/
theorem div_mem_Icc_iff_mem_Icc {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    (k : ℝ) / (n : ℝ) ∈ Icc a b ↔
      k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [mem_Icc, Finset.mem_Icc, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos,
    mul_comm (n : ℝ) a, mul_comm (n : ℝ) b, Int.ceil_le, Int.le_floor]

/-- Difference identity $\overline{A_n}(f, x) - f(x) =
\sum_{k = -\infty}^{\infty} \Phi_m(nx - k) \cdot (f(k/n) - f(x))$ for bounded
$f : \mathbb{R} \to E$. -/
theorem quasiInterpNet_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    quasiInterpNet m n f x - f x =
      ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x) := by
  rw [quasiInterpNet_def]
  have hsum1 := summable_quasiInterpNet hm n hbd x
  have hsum2 : Summable (fun k : ℤ ↦ algebraicActivation m ((n : ℝ) * x - k) • f x) :=
    (summable_algebraicActivation_sub hm ((n : ℝ) * x)).smul_const (f x)
  have hfx : f x = ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • f x := by
    rw [(summable_algebraicActivation_sub hm ((n : ℝ) * x)).tsum_smul_const (f x),
      tsum_algebraicActivation_sub hm ((n : ℝ) * x), one_smul]
  conv_lhs => rhs; rw [hfx]
  rw [← hsum1.tsum_sub hsum2]
  exact tsum_congr fun k ↦ (smul_sub _ _ _).symm

end Papers.arxiv_2202_07425
