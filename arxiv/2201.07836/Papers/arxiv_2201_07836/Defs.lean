module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Core Definitions, Second-Difference Mean Value Theorem, and Log-Root Decomposition

This module formalizes under standard Lean axioms the core sequences, threshold constants,
asymptotic decomposition identities, log-convexity bridges, discrete-to-continuous second-difference
mean value theorem, and logarithmic shift bounds for Gargi Mukherjee, *Log-convexity and the
overpartition function* (`arXiv:2201.07836`).

## Main declarations

- `Papers.arxiv_2201_07836.overpartitionCount_pos`,
  `Papers.arxiv_2201_07836.overpartitionRoot`: positivity of $\overline{p}(n)$ and the normalized
  root sequence $r_\alpha(n) = (\overline{p}(n) / n^\alpha)^{1/n}$, with logarithmic expansion
  `log_overpartitionRoot`.
- `Papers.arxiv_2201_07836.asymptoticThreshold`,
  `Papers.arxiv_2201_07836.natFloor_3490_div_eq_intFloor_toNat`: the threshold $N(\alpha)$ for
  $\alpha \ge 0$, together with positivity/zero specializations, equivalence between `Nat.floor`
  and `Int.floor` for $\lfloor 3490 / \alpha \rfloor$, and lower-bound extraction lemmas.
- `Papers.arxiv_2201_07836.overpartitionMu`, `Papers.arxiv_2201_07836.overpartitionConst`,
  `Papers.arxiv_2201_07836.overpartitionMainTerm`,
  `Papers.arxiv_2201_07836.overpartitionRemainder`,
  `Papers.arxiv_2201_07836.overpartitionErrorRatio`,
  `Papers.arxiv_2201_07836.overpartitionLogError`,
  `Papers.arxiv_2201_07836.overpartitionLowerBoundG1`,
  `Papers.arxiv_2201_07836.overpartitionUpperBoundG2`: asymptotic main term $\overline{T}(n)$,
  remainder $\overline{R}(n)$, relative error $\overline{e}(n)$, logarithmic error
  $\overline{E}(n)$, and comparison bounds $\overline{G}_1(n)$, $\overline{G}_2(n)$.
- `Papers.arxiv_2201_07836.fwdDiff_two_nat`, `Papers.arxiv_2201_07836.fwdDiff_two_pred`,
  `Papers.arxiv_2201_07836.overpartitionCount_eq_mainTerm_add_remainder`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_pred`,
  `Papers.arxiv_2201_07836.exp_fwdDiff_two_log_pred`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_pred_pos_iff_isStrictLogConvexAt`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_pred_nonneg_iff_isLogConvexAt`: second-order forward
  difference identities and bridges to `IsStrictLogConvexAt` and `IsLogConvexAt`.
- `Papers.arxiv_2201_07836.exists_second_diff_eq_hasDerivAt`,
  `Papers.arxiv_2201_07836.exists_fwdDiff_two_eq_iteratedDeriv_two`,
  `Papers.arxiv_2201_07836.exists_fwdDiff_two_eq_iteratedDerivWithin_two`,
  `Papers.arxiv_2201_07836.iteratedDeriv_two_lt_fwdDiff_two_of_strictMonoOn`,
  `Papers.arxiv_2201_07836.iteratedDeriv_two_lt_fwdDiff_two_of_strictAntiOn`,
  `Papers.arxiv_2201_07836.iteratedDerivWithin_two_lt_fwdDiff_two_of_strictMonoOn`,
  `Papers.arxiv_2201_07836.iteratedDerivWithin_two_lt_fwdDiff_two_of_strictAntiOn`,
  `Papers.arxiv_2201_07836.fwdDiff_two_bounds_of_hasDerivAt`: second-difference mean value theorem
  and monotonicity comparison bounds.
- `Papers.arxiv_2201_07836.neg_fwdDiff_two_log_div_bounds`,
  `Papers.arxiv_2201_07836.neg_mul_fwdDiff_two_log_div_bounds`: sharp upper and lower bounds for
  $-\alpha \Delta^2 (\log(n - 1) / (n - 1))$ for all $n \ge 7$.

## Source correspondence

Source file: `main.tex`:

- Section 1, lines 168–182: `overpartitionRoot`,
  `asymptoticThreshold`, and associated threshold bounds.
- Section 2, lines 228–241:
  `exists_second_diff_eq_hasDerivAt`, `exists_fwdDiff_two_eq_iteratedDeriv_two`,
  `exists_fwdDiff_two_eq_iteratedDerivWithin_two`,
  `iteratedDeriv_two_lt_fwdDiff_two_of_strictMonoOn`,
  `iteratedDeriv_two_lt_fwdDiff_two_of_strictAntiOn`,
  `iteratedDerivWithin_two_lt_fwdDiff_two_of_strictMonoOn`,
  `iteratedDerivWithin_two_lt_fwdDiff_two_of_strictAntiOn`, `fwdDiff_two_bounds_of_hasDerivAt`,
  `fwdDiff_two_nat_bounds_of_third_deriv_pos`, `fwdDiff_two_nat_bounds_of_third_deriv_neg`.
- Section 2, lines 242–265: `overpartitionMu`,
  `overpartitionConst`, `overpartitionMainTerm`, `overpartitionRemainder`,
  `overpartitionErrorRatio`, `overpartitionLogError`,
  `overpartitionCount_eq_mainTerm_add_remainder`, `fwdDiff_two_log_overpartitionRoot_pred`.
- Section 2, lines 267–271 ( definitions): `overpartitionLowerBoundG1`,
  `overpartitionUpperBoundG2`, `fwdDiff_two_log_overpartitionMainTerm_div_pred`.
- Section 2, lines 441–457:
  `neg_fwdDiff_two_log_div_bounds`, `neg_mul_fwdDiff_two_log_div_bounds`,
  `neg_mul_fwdDiff_two_log_div_le_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07836

/-! ### 1. Core Sequences, Thresholds, and Asymptotic Functions -/

/-- For every natural number $n$, the overpartition count $\overline{p}(n)$ is strictly positive. -/
theorem overpartitionCount_pos (n : ℕ) : 0 < Nat.Partition.overpartitionCount n := by
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow]
  exact Finset.sum_pos (fun _ _ ↦ Nat.two_pow_pos _) Finset.univ_nonempty

/-- Real-cast positivity of the overpartition count $\overline{p}(n)$. -/
theorem overpartitionCount_cast_pos (n : ℕ) :
    (0 : ℝ) < (Nat.Partition.overpartitionCount n : ℝ) :=
  Nat.cast_pos.mpr (overpartitionCount_pos n)

/-- The normalized $n$-th root sequence
$r_\alpha(n) = \bigl(\overline{p}(n) / n^\alpha\bigr)^{1/n}$. -/
noncomputable def overpartitionRoot (α : ℝ) (n : ℕ) : ℝ :=
  ((Nat.Partition.overpartitionCount n : ℝ) / (n : ℝ) ^ α) ^ ((n : ℝ)⁻¹)

/-- Definitional equation for `overpartitionRoot`. -/
theorem overpartitionRoot_def (α : ℝ) (n : ℕ) :
    overpartitionRoot α n =
      ((Nat.Partition.overpartitionCount n : ℝ) / (n : ℝ) ^ α) ^ ((n : ℝ)⁻¹) := rfl

/-- At $\alpha = 0$, $r_0(n) = \overline{p}(n)^{1/n}$. -/
@[simp, grind =]
theorem overpartitionRoot_zero_alpha (n : ℕ) :
    overpartitionRoot 0 n = (Nat.Partition.overpartitionCount n : ℝ) ^ ((n : ℝ)⁻¹) := by
  simp [overpartitionRoot_def]

/-- For every $n \ge 1$ and $\alpha \in \mathbb{R}$, $r_\alpha(n) > 0$. -/
theorem overpartitionRoot_pos {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < overpartitionRoot α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [overpartitionRoot_def]
  exact Real.rpow_pos_of_pos
    (div_pos (overpartitionCount_cast_pos n) (Real.rpow_pos_of_pos hn_pos α)) _

/-- Logarithmic expansion $\log r_\alpha(n) = \frac{\log \overline{p}(n)}{n} -
\alpha \frac{\log n}{n}$ for $n \ge 1$. -/
theorem log_overpartitionRoot {α : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Real.log (overpartitionRoot α n) =
      Real.log (Nat.Partition.overpartitionCount n : ℝ) / (n : ℝ) -
        α * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (Nat.Partition.overpartitionCount n : ℝ) := overpartitionCount_cast_pos n
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  rw [overpartitionRoot_def, Real.log_rpow (div_pos hp_pos hpow_pos),
    Real.log_div hp_pos.ne' hpow_pos.ne', Real.log_rpow hn_pos]
  ring

/-- The explicit threshold $N(\alpha)$ above which the two-sided asymptotic bounds for
$\Delta^2 \log r_\alpha(n - 1)$ hold. -/
noncomputable def asymptoticThreshold (α : ℝ) : ℕ :=
  if α > 0 then
    max (⌊3490 / α⌋₊ + 2) (max ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ 5505)
  else
    4522

/-- Definitional equation for `asymptoticThreshold`. -/
theorem asymptoticThreshold_def (α : ℝ) :
    asymptoticThreshold α =
      if α > 0 then
        max (⌊3490 / α⌋₊ + 2) (max ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ 5505)
      else
        4522 := rfl

/-- Evaluation of `asymptoticThreshold` at $\alpha = 0$. -/
@[simp, grind =]
theorem asymptoticThreshold_zero : asymptoticThreshold 0 = 4522 := by
  simp [asymptoticThreshold_def]

/-- Evaluation of `asymptoticThreshold` when $\alpha \le 0$. -/
theorem asymptoticThreshold_of_nonpos {α : ℝ} (hα : α ≤ 0) : asymptoticThreshold α = 4522 := by
  rw [asymptoticThreshold_def]
  split_ifs with h
  · linarith
  · rfl

/-- Evaluation of `asymptoticThreshold` when $\alpha > 0$. -/
theorem asymptoticThreshold_of_pos {α : ℝ} (hα : 0 < α) :
    asymptoticThreshold α =
      max (⌊3490 / α⌋₊ + 2) (max ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ 5505) := by
  rw [asymptoticThreshold_def]
  split_ifs with h
  · rfl
  · linarith

/-- The natural floor $\lfloor 3490 / \alpha \rfloor_+$ coincides with the integer floor
`⌊3490 / α⌋.toNat`. -/
theorem natFloor_3490_div_eq_intFloor_toNat (α : ℝ) :
    ⌊3490 / α⌋₊ = ⌊3490 / α⌋.toNat :=
  (Int.floor_toNat (3490 / α)).symm

/-- Formulation of `asymptoticThreshold` for $\alpha > 0$ using integer floor `⌊3490 / α⌋.toNat`. -/
theorem asymptoticThreshold_of_pos_eq_intFloor {α : ℝ} (hα : 0 < α) :
    asymptoticThreshold α =
      max (⌊3490 / α⌋.toNat + 2) (max ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ 5505) := by
  rw [asymptoticThreshold_of_pos hα, natFloor_3490_div_eq_intFloor_toNat]

/-- Universal lower bound $4522 \le N(\alpha)$ for every $\alpha \in \mathbb{R}$. -/
theorem le_asymptoticThreshold_four_five_two_two (α : ℝ) : 4522 ≤ asymptoticThreshold α := by
  rw [asymptoticThreshold_def]
  split_ifs
  · exact le_trans (by omega : 4522 ≤ 5505) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_rfl

/-- For $\alpha > 0$, $5505 \le N(\alpha)$. -/
theorem five_five_zero_five_le_asymptoticThreshold {α : ℝ} (hα : 0 < α) :
    5505 ≤ asymptoticThreshold α := by
  rw [asymptoticThreshold_of_pos hα]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- For $\alpha > 0$ and $n \ge N(\alpha)$, $3490 / \alpha < n - 1$. -/
theorem div_lt_sub_one_of_asymptoticThreshold_le {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : asymptoticThreshold α ≤ n) : 3490 / α < (n : ℝ) - 1 := by
  rw [asymptoticThreshold_of_pos hα] at hn
  have h1 : ⌊3490 / α⌋₊ + 2 ≤ n := le_trans (le_max_left _ _) hn
  have hlt : 3490 / α < (⌊3490 / α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (3490 / α)
  have hcast : (⌊3490 / α⌋₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
  linarith

/-- For $\alpha > 0$ and $n \ge N(\alpha)$,
$\bigl(\frac{4(11 + 5\alpha)}{3\pi}\bigr)^4 \le n$. -/
theorem pow_four_le_of_asymptoticThreshold_le {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : asymptoticThreshold α ≤ n) :
    ((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ) ≤ (n : ℝ) := by
  rw [asymptoticThreshold_of_pos hα] at hn
  have h1 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)

/-- The exponent function $\overline{\mu}(x) = \pi \sqrt{x}$. -/
noncomputable def overpartitionMu (x : ℝ) : ℝ := Real.pi * Real.sqrt x

/-- Definitional equation for `overpartitionMu`. -/
theorem overpartitionMu_def (x : ℝ) : overpartitionMu x = Real.pi * Real.sqrt x := rfl

/-- Evaluation of $\overline{\mu}$ at $0$. -/
@[simp, grind =]
theorem overpartitionMu_zero : overpartitionMu 0 = 0 := by
  simp [overpartitionMu_def]

/-- Evaluation of $\overline{\mu}$ at $1$. -/
@[simp, grind =]
theorem overpartitionMu_one : overpartitionMu 1 = Real.pi := by
  simp [overpartitionMu_def]

/-- Nonnegativity of $\overline{\mu}(x)$ for every $x \in \mathbb{R}$. -/
theorem overpartitionMu_nonneg (x : ℝ) : 0 ≤ overpartitionMu x := by
  rw [overpartitionMu_def]
  positivity

/-- Strict positivity of $\overline{\mu}(x)$ for $x > 0$. -/
theorem overpartitionMu_pos {x : ℝ} (hx : 0 < x) : 0 < overpartitionMu x := by
  rw [overpartitionMu_def]
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hx)

/-- Square identity $\overline{\mu}(x)^2 = \pi^2 x$ for $x \ge 0$. -/
theorem overpartitionMu_sq {x : ℝ} (hx : 0 ≤ x) : overpartitionMu x ^ 2 = Real.pi ^ 2 * x := by
  rw [overpartitionMu_def, mul_pow, Real.sq_sqrt hx]

/-- Strict monotonicity of $\overline{\mu}$ on $[0, \infty)$. -/
theorem overpartitionMu_lt_overpartitionMu {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    overpartitionMu x < overpartitionMu y := by
  rw [overpartitionMu_def, overpartitionMu_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy) Real.pi_pos

/-- For every $x \ge 1$, $\overline{\mu}(x) > 1$. -/
theorem one_lt_overpartitionMu {x : ℝ} (hx : 1 ≤ x) : 1 < overpartitionMu x := by
  rw [overpartitionMu_def]
  have hsqrt : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- The leading constant $\overline{c} = \pi^2 / 8$ in the overpartition main term. -/
noncomputable def overpartitionConst : ℝ := Real.pi ^ 2 / 8

/-- Definitional equation for `overpartitionConst`. -/
theorem overpartitionConst_def : overpartitionConst = Real.pi ^ 2 / 8 := rfl

/-- Strict positivity of $\overline{c} = \pi^2 / 8$. -/
theorem overpartitionConst_pos : 0 < overpartitionConst := by
  rw [overpartitionConst_def]
  positivity

/-- The constant $\overline{c} = \pi^2 / 8$ satisfies $\overline{c} > 1$. -/
theorem one_lt_overpartitionConst : 1 < overpartitionConst := by
  rw [overpartitionConst_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- Leading asymptotic term
$\overline{T}(n) = \frac{\overline{c}}{\overline{\mu}(n)^2}
\bigl(1 - \frac{1}{\overline{\mu}(n)}\bigr) e^{\overline{\mu}(n)}$
for the overpartition function $\overline{p}(n)$. -/
noncomputable def overpartitionMainTerm (n : ℕ) : ℝ :=
  (overpartitionConst / overpartitionMu n ^ 2) * (1 - 1 / overpartitionMu n) *
    Real.exp (overpartitionMu n)

/-- Definitional equation for `overpartitionMainTerm`. -/
theorem overpartitionMainTerm_def (n : ℕ) :
    overpartitionMainTerm n =
      (overpartitionConst / overpartitionMu n ^ 2) * (1 - 1 / overpartitionMu n) *
        Real.exp (overpartitionMu n) := rfl

/-- Simplified form $\overline{T}(n) = \frac{1}{8n}\bigl(1 - \frac{1}{\overline{\mu}(n)}\bigr)
e^{\overline{\mu}(n)}$ for $n \ge 1$. -/
theorem overpartitionMainTerm_eq_div_eight {n : ℕ} (hn : 1 ≤ n) :
    overpartitionMainTerm n =
      (1 / (8 * (n : ℝ))) * (1 - 1 / overpartitionMu n) * Real.exp (overpartitionMu n) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [overpartitionMainTerm_def, overpartitionConst_def, overpartitionMu_sq hn0]
  congr 2
  field_simp

/-- Strict positivity $\overline{T}(n) > 0$ for every $n \ge 1$. -/
theorem overpartitionMainTerm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < overpartitionMainTerm n := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmu1 : 1 < overpartitionMu n := one_lt_overpartitionMu h1
  have hmu0 : 0 < overpartitionMu n := lt_trans zero_lt_one hmu1
  have hsub : 0 < 1 - 1 / overpartitionMu n := by
    rw [sub_pos, div_lt_one hmu0]
    exact hmu1
  rw [overpartitionMainTerm_def]
  exact mul_pos (mul_pos (div_pos overpartitionConst_pos (pow_pos hmu0 2)) hsub) (Real.exp_pos _)

/-- Logarithmic expansion of $\overline{T}(n)$ for $n \ge 1$. -/
theorem log_overpartitionMainTerm {n : ℕ} (hn : 1 ≤ n) :
    Real.log (overpartitionMainTerm n) =
      overpartitionMu n - 3 * Real.log (overpartitionMu n) +
        Real.log (overpartitionMu n - 1) + Real.log overpartitionConst := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmu1 : 1 < overpartitionMu n := one_lt_overpartitionMu h1
  have hmu0 : 0 < overpartitionMu n := lt_trans zero_lt_one hmu1
  have hsub : 0 < overpartitionMu n - 1 := sub_pos.mpr hmu1
  have hc : 0 < overpartitionConst := overpartitionConst_pos
  have hrew : overpartitionMainTerm n =
      (overpartitionConst / overpartitionMu n ^ 2) *
        ((overpartitionMu n - 1) / overpartitionMu n) * Real.exp (overpartitionMu n) := by
    rw [overpartitionMainTerm_def]
    congr 2
    field_simp [hmu0.ne']
  rw [hrew, Real.log_mul (mul_ne_zero (div_ne_zero hc.ne' (pow_ne_zero 2 hmu0.ne'))
      (div_ne_zero hsub.ne' hmu0.ne')) (Real.exp_pos _).ne',
    Real.log_mul (div_ne_zero hc.ne' (pow_ne_zero 2 hmu0.ne')) (div_ne_zero hsub.ne' hmu0.ne'),
    Real.log_div hc.ne' (pow_ne_zero 2 hmu0.ne'), Real.log_pow,
    Real.log_div hsub.ne' hmu0.ne', Real.log_exp]
  push_cast
  ring

/-- Four-term decomposition of $\frac{\log \overline{T}(n)}{n}$ for $n \ge 1$. -/
theorem log_overpartitionMainTerm_div {n : ℕ} (hn : 1 ≤ n) :
    Real.log (overpartitionMainTerm n) / (n : ℝ) =
      overpartitionMu n / (n : ℝ) - 3 * Real.log (overpartitionMu n) / (n : ℝ) +
        Real.log (overpartitionMu n - 1) / (n : ℝ) + Real.log overpartitionConst / (n : ℝ) := by
  rw [log_overpartitionMainTerm hn]
  ring

/-- Remainder $\overline{R}(n) = \overline{p}(n) - \overline{T}(n)$ between the overpartition
count and its leading asymptotic term. -/
noncomputable def overpartitionRemainder (n : ℕ) : ℝ :=
  (Nat.Partition.overpartitionCount n : ℝ) - overpartitionMainTerm n

/-- Definitional equation for `overpartitionRemainder`. -/
theorem overpartitionRemainder_def (n : ℕ) :
    overpartitionRemainder n =
      (Nat.Partition.overpartitionCount n : ℝ) - overpartitionMainTerm n := rfl

/-- Relative error $\overline{e}(n) = \overline{R}(n) / \overline{T}(n)$. -/
noncomputable def overpartitionErrorRatio (n : ℕ) : ℝ :=
  overpartitionRemainder n / overpartitionMainTerm n

/-- Definitional equation for `overpartitionErrorRatio`. -/
theorem overpartitionErrorRatio_def (n : ℕ) :
    overpartitionErrorRatio n = overpartitionRemainder n / overpartitionMainTerm n := rfl

/-- For $n \ge 1$, $1 + \overline{e}(n) = \overline{p}(n) / \overline{T}(n)$. -/
theorem one_add_overpartitionErrorRatio {n : ℕ} (hn : 1 ≤ n) :
    1 + overpartitionErrorRatio n =
      (Nat.Partition.overpartitionCount n : ℝ) / overpartitionMainTerm n := by
  have hT : overpartitionMainTerm n ≠ 0 := (overpartitionMainTerm_pos hn).ne'
  rw [overpartitionErrorRatio_def, overpartitionRemainder_def]
  field_simp
  ring

/-- For $n \ge 1$, $\overline{e}(n) = \overline{p}(n) / \overline{T}(n) - 1$. -/
theorem overpartitionErrorRatio_eq_div_sub_one {n : ℕ} (hn : 1 ≤ n) :
    overpartitionErrorRatio n =
      (Nat.Partition.overpartitionCount n : ℝ) / overpartitionMainTerm n - 1 := by
  linarith [one_add_overpartitionErrorRatio hn]

/-- Strict positivity $1 + \overline{e}(n) > 0$ for every $n \ge 1$. -/
theorem one_add_overpartitionErrorRatio_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 + overpartitionErrorRatio n := by
  rw [one_add_overpartitionErrorRatio hn]
  exact div_pos (overpartitionCount_cast_pos n) (overpartitionMainTerm_pos hn)

/-- Logarithmic error term $\overline{E}(n) = \log(1 + \overline{e}(n))$. -/
noncomputable def overpartitionLogError (n : ℕ) : ℝ :=
  Real.log (1 + overpartitionErrorRatio n)

/-- Definitional equation for `overpartitionLogError`. -/
theorem overpartitionLogError_def (n : ℕ) :
    overpartitionLogError n = Real.log (1 + overpartitionErrorRatio n) := rfl

/-- Exact additive splitting $\log \overline{p}(n) = \log \overline{T}(n) + \overline{E}(n)$
for $n \ge 1$. -/
theorem log_overpartitionCount_eq_log_mainTerm_add_logError {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.Partition.overpartitionCount n : ℝ) =
      Real.log (overpartitionMainTerm n) + overpartitionLogError n := by
  rw [overpartitionLogError_def, one_add_overpartitionErrorRatio hn,
    Real.log_div (overpartitionCount_cast_pos n).ne' (overpartitionMainTerm_pos hn).ne']
  ring

/-- Explicit lower comparison function
$\overline{G}_1(n) = \frac{3\pi}{4(n + 1)^{5/2}} - \frac{5 \log \overline{\mu}(n - 1)}{(n - 1)^3}$
for the second difference of $\frac{\log \overline{T}(k)}{k}$. -/
noncomputable def overpartitionLowerBoundG1 (n : ℕ) : ℝ :=
  3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
    5 * Real.log (overpartitionMu ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ)

/-- Definitional equation for `overpartitionLowerBoundG1`. -/
theorem overpartitionLowerBoundG1_def (n : ℕ) :
    overpartitionLowerBoundG1 n =
      3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        5 * Real.log (overpartitionMu ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) := rfl

/-- Explicit upper comparison function
$\overline{G}_2(n) = \frac{3\pi}{4(n - 1)^{5/2}} - \frac{3 \log \overline{\mu}(n + 1)}{(n + 1)^3} +
\frac{4}{(n - 1)^3}$ for the second difference of $\frac{\log \overline{T}(k)}{k}$. -/
noncomputable def overpartitionUpperBoundG2 (n : ℕ) : ℝ :=
  3 * Real.pi / (4 * ((n : ℝ) - 1) ^ ((5 : ℝ) / 2)) -
    3 * Real.log (overpartitionMu ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) +
    4 / ((n : ℝ) - 1) ^ (3 : ℕ)

/-- Definitional equation for `overpartitionUpperBoundG2`. -/
theorem overpartitionUpperBoundG2_def (n : ℕ) :
    overpartitionUpperBoundG2 n =
      3 * Real.pi / (4 * ((n : ℝ) - 1) ^ ((5 : ℝ) / 2)) -
        3 * Real.log (overpartitionMu ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        4 / ((n : ℝ) - 1) ^ (3 : ℕ) := rfl

/-! ### 2. Second-Order Forward Differences, Decomposition, and Log-Convexity Bridges -/

/-- Expansion of the second forward difference $\Delta^2 f(m) = f(m + 2) + f(m) - 2 f(m + 1)$. -/
theorem fwdDiff_two_nat (f : ℕ → ℝ) (m : ℕ) :
    ((fwdDiff 1)^[2] f) m = f (m + 2) + f m - 2 * f (m + 1) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff]
  have hm : m + 1 + 1 = m + 2 := by omega
  rw [hm]
  ring

/-- Centered expansion $\Delta^2 f(n - 1) = f(n + 1) + f(n - 1) - 2 f(n)$ for $n \ge 1$. -/
theorem fwdDiff_two_pred {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ((fwdDiff 1)^[2] f) (n - 1) = f (n + 1) + f (n - 1) - 2 * f n := by
  rw [fwdDiff_two_nat]
  have h1 : n - 1 + 2 = n + 1 := by omega
  have h2 : n - 1 + 1 = n := by omega
  rw [h1, h2]

/-- Additive splitting $\overline{p}(n) = \overline{T}(n) + \overline{R}(n)$. -/
theorem overpartitionCount_eq_mainTerm_add_remainder (n : ℕ) :
    (Nat.Partition.overpartitionCount n : ℝ) =
      overpartitionMainTerm n + overpartitionRemainder n := by
  rw [overpartitionRemainder_def]
  ring

/-- Decomposition of $\Delta^2 \log r_\alpha(n - 1)$ into the overpartition log-count term and the
logarithmic shift term for $n \ge 2$. -/
theorem fwdDiff_two_log_overpartitionRoot_eq_sub {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) =
      ((fwdDiff 1)^[2]
          (fun k : ℕ ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) / (k : ℝ))) (n - 1) -
        α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_pred hn1, fwdDiff_two_pred hn1, fwdDiff_two_pred hn1,
    log_overpartitionRoot (by omega : 1 ≤ n + 1),
    log_overpartitionRoot (by omega : 1 ≤ n - 1),
    log_overpartitionRoot hn1]
  ring

/-- Three-part decomposition of $\Delta^2 \log r_\alpha(n - 1)$ into main term, logarithmic error,
and $\alpha$-weighted logarithmic shift for $n \ge 2$. -/
theorem fwdDiff_two_log_overpartitionRoot_pred {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) =
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ))) (n - 1) +
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1) -
        α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_log_overpartitionRoot_eq_sub hn,
    fwdDiff_two_pred hn1 (fun k : ℕ ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) / (k : ℝ)),
    fwdDiff_two_pred hn1 (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ)),
    fwdDiff_two_pred hn1 (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ)),
    log_overpartitionCount_eq_log_mainTerm_add_logError (by omega : 1 ≤ n + 1),
    log_overpartitionCount_eq_log_mainTerm_add_logError (by omega : 1 ≤ n - 1),
    log_overpartitionCount_eq_log_mainTerm_add_logError hn1]
  ring

/-- Four-summand decomposition of $\Delta^2 \bigl(\frac{\log \overline{T}(k)}{k}\bigr)(n - 1)$
for $n \ge 2$. -/
theorem fwdDiff_two_log_overpartitionMainTerm_div_pred {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ))) (n - 1) =
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionMu k / (k : ℝ))) (n - 1) +
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ -3 * Real.log (overpartitionMu k) / (k : ℝ))) (n - 1) +
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMu k - 1) / (k : ℝ))) (n - 1) +
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log overpartitionConst / (k : ℝ))) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_pred hn1, fwdDiff_two_pred hn1, fwdDiff_two_pred hn1,
    fwdDiff_two_pred hn1, fwdDiff_two_pred hn1,
    log_overpartitionMainTerm_div (by omega : 1 ≤ n + 1),
    log_overpartitionMainTerm_div (by omega : 1 ≤ n - 1),
    log_overpartitionMainTerm_div hn1]
  ring

/-- Exponential of the second forward difference of $\log a_k$ equals the ratio
$a_{n + 1} a_{n - 1} / a_n^2$ for positive terms and $n \ge 1$. -/
theorem exp_fwdDiff_two_log_pred {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hprev : 0 < a (n - 1)) (hcur : 0 < a n) (hnext : 0 < a (n + 1)) :
    Real.exp (((fwdDiff 1)^[2] (fun k ↦ Real.log (a k))) (n - 1)) =
      a (n + 1) * a (n - 1) / a n ^ 2 := by
  rw [fwdDiff_two_pred hn, Real.exp_sub, Real.exp_add, Real.exp_log hnext, Real.exp_log hprev]
  have h2 : 2 * Real.log (a n) = Real.log (a n ^ 2) := by
    rw [Real.log_pow]
    push_cast
    rfl
  rw [h2, Real.exp_log (pow_pos hcur 2)]

/-- Strict positivity of $\Delta^2 (\log a)(n - 1)$ is equivalent to `IsStrictLogConvexAt a n`
whenever $a_{n - 1}, a_n, a_{n + 1} > 0$ and $n \ge 1$. -/
theorem fwdDiff_two_log_pred_pos_iff_isStrictLogConvexAt {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hprev : 0 < a (n - 1)) (hcur : 0 < a n) (hnext : 0 < a (n + 1)) :
    0 < ((fwdDiff 1)^[2] (fun k ↦ Real.log (a k))) (n - 1) ↔ IsStrictLogConvexAt a n := by
  rw [← Real.exp_lt_exp, Real.exp_zero, exp_fwdDiff_two_log_pred hn hprev hcur hnext,
    mul_comm (a (n + 1)), one_lt_div_sq_iff_isStrictLogConvexAt hn hcur]

/-- Nonnegativity of $\Delta^2 (\log a)(n - 1)$ is equivalent to `IsLogConvexAt a n`
whenever $a_{n - 1}, a_n, a_{n + 1} > 0$ and $n \ge 1$. -/
theorem fwdDiff_two_log_pred_nonneg_iff_isLogConvexAt {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hprev : 0 < a (n - 1)) (hcur : 0 < a n) (hnext : 0 < a (n + 1)) :
    0 ≤ ((fwdDiff 1)^[2] (fun k ↦ Real.log (a k))) (n - 1) ↔ IsLogConvexAt a n := by
  rw [← Real.exp_le_exp, Real.exp_zero, exp_fwdDiff_two_log_pred hn hprev hcur hnext,
    mul_comm (a (n + 1)), one_le_div_sq_iff_isLogConvexAt hn hcur]

/-- Exponential ratio identity for $\Delta^2 \log r_\alpha(n - 1)$ when $n \ge 2$. -/
theorem exp_fwdDiff_two_log_overpartitionRoot_pred {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1)) =
      overpartitionRoot α (n + 1) * overpartitionRoot α (n - 1) / overpartitionRoot α n ^ 2 :=
  exp_fwdDiff_two_log_pred (by omega)
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))

/-- For $n \ge 2$, strict positivity of $\Delta^2 \log r_\alpha(n - 1)$ is equivalent to
`IsStrictLogConvexAt (overpartitionRoot α) n`. -/
theorem fwdDiff_two_log_overpartitionRoot_pred_pos_iff {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    0 < ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) ↔
      IsStrictLogConvexAt (overpartitionRoot α) n :=
  fwdDiff_two_log_pred_pos_iff_isStrictLogConvexAt (by omega)
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))

/-- For $n \ge 2$, nonnegativity of $\Delta^2 \log r_\alpha(n - 1)$ is equivalent to
`IsLogConvexAt (overpartitionRoot α) n`. -/
theorem fwdDiff_two_log_overpartitionRoot_pred_nonneg_iff {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) ↔
      IsLogConvexAt (overpartitionRoot α) n :=
  fwdDiff_two_log_pred_nonneg_iff_isLogConvexAt (by omega)
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))
    (overpartitionRoot_pos (by omega))

/-! ### 3. Discrete-to-Continuous Second-Difference Mean Value Theorem -/

/-- General second-difference mean value theorem on $[a - 1, a + 1]$: if $f$ is continuous on
$[a - 1, a + 1]$ and twice differentiable on $(a - 1, a + 1)$ with derivatives $f'$ and $f''$,
then $f(a + 1) + f(a - 1) - 2 f(a) = f''(c)$ for some $c \in (a - 1, a + 1)$. -/
theorem exists_second_diff_eq_hasDerivAt {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hfc : ContinuousOn f (Set.Icc (a - 1) (a + 1)))
    (hf' : ∀ x ∈ Set.Ioo (a - 1) (a + 1), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo (a - 1) (a + 1), HasDerivAt f' (f'' x) x) :
    ∃ c ∈ Set.Ioo (a - 1) (a + 1), f (a + 1) + f (a - 1) - 2 * f a = f'' c := by
  let g : ℝ → ℝ := fun t ↦ f (a + t) + f (a - t) - 2 * f a
  let g' : ℝ → ℝ := fun t ↦ f' (a + t) - f' (a - t)
  have hmap_add : Set.MapsTo (fun t ↦ a + t) (Set.Icc (0 : ℝ) 1) (Set.Icc (a - 1) (a + 1)) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap_sub : Set.MapsTo (fun t ↦ a - t) (Set.Icc (0 : ℝ) 1) (Set.Icc (a - 1) (a + 1)) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgc : ContinuousOn g (Set.Icc 0 1) :=
    ((hfc.comp (continuous_const.add continuous_id).continuousOn hmap_add).add
      (hfc.comp (continuous_const.sub continuous_id).continuousOn hmap_sub)).sub continuousOn_const
  have hgg' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hadd_in : a + t ∈ Set.Ioo (a - 1) (a + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_in : a - t ∈ Set.Ioo (a - 1) (a + 1) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd1 : HasDerivAt (fun s ↦ f (a + s)) (f' (a + t) * 1) t :=
      HasDerivAt.comp t (hf' (a + t) hadd_in) ((hasDerivAt_id t).const_add a)
    have hd2 : HasDerivAt (fun s ↦ f (a - s)) (f' (a - t) * (0 - 1)) t :=
      HasDerivAt.comp t (hf' (a - t) hsub_in) ((hasDerivAt_const t a).fun_sub (hasDerivAt_id t))
    have hd := (hd1.fun_add hd2).sub_const (2 * f a)
    simpa only [g, g', mul_one, zero_sub, mul_neg, ← sub_eq_add_neg, sub_zero] using hd
  have hhc : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) := (continuous_pow 2).continuousOn
  have hhh' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  obtain ⟨t₁, ht₁, hcmvt⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope g g' zero_lt_one hgc hgg'
      (fun t ↦ t ^ 2) (fun t ↦ 2 * t) hhc hhh'
  have hf'c : ContinuousOn f' (Set.Icc (a - t₁) (a + t₁)) := fun x hx ↦
    (hf'' x ⟨by linarith [hx.1, ht₁.2], by linarith [hx.2, ht₁.2]⟩).continuousAt.continuousWithinAt
  have hf''_sub : ∀ x ∈ Set.Ioo (a - t₁) (a + t₁), HasDerivAt f' (f'' x) x := fun x hx ↦
    hf'' x ⟨by linarith [hx.1, ht₁.2], by linarith [hx.2, ht₁.2]⟩
  obtain ⟨c, hc, hmvt⟩ :=
    exists_hasDerivAt_eq_slope f' f'' (by linarith [ht₁.1] : a - t₁ < a + t₁) hf'c hf''_sub
  refine ⟨c, ⟨by linarith [hc.1, ht₁.2], by linarith [hc.2, ht₁.2]⟩, ?_⟩
  have hsub_eq : (a + t₁) - (a - t₁) = 2 * t₁ := by ring
  have ht₁_ne : 2 * t₁ ≠ 0 := by linarith [ht₁.1]
  rw [hsub_eq, eq_div_iff ht₁_ne] at hmvt
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = f (a + 1) + f (a - 1) - 2 * f a := rfl
  have hslope : g' t₁ = (f (a + 1) + f (a - 1) - 2 * f a) * (2 * t₁) := by
    simpa [g', hg0, hg1] using hcmvt
  exact mul_right_cancel₀ ht₁_ne (hslope.symm.trans hmvt.symm)

/-- Ergonomic `HasDerivAt` second-difference bound on $[a - 1, a + 1]$: pointwise strict bounds
$L < f''(x) < U$ on $(a - 1, a + 1)$ transfer directly to $f(a + 1) + f(a - 1) - 2 f(a)$. -/
theorem fwdDiff_two_bounds_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a L U : ℝ}
    (hf : ∀ x ∈ Set.Icc (a - 1) (a + 1), HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x)
    (hL : ∀ x ∈ Set.Ioo (a - 1) (a + 1), L < f'' x)
    (hU : ∀ x ∈ Set.Ioo (a - 1) (a + 1), f'' x < U) :
    L < f (a + 1) + f (a - 1) - 2 * f a ∧ f (a + 1) + f (a - 1) - 2 * f a < U := by
  have hfc : ContinuousOn f (Set.Icc (a - 1) (a + 1)) :=
    fun x hx ↦ (hf x hx).1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_second_diff_eq_hasDerivAt hfc
    (fun x hx ↦ (hf x (Set.Ioo_subset_Icc_self hx)).1)
    (fun x hx ↦ (hf x (Set.Ioo_subset_Icc_self hx)).2)
  rw [hceq]
  exact ⟨hL c hc, hU c hc⟩

/-- Second-difference mean value theorem on $[n - 1, n + 1]$ for functions that are $C^2$ at each
point of $[n - 1, n + 1]$. -/
theorem exists_fwdDiff_two_eq_iteratedDeriv_two {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1), ContDiffAt ℝ 2 f x) :
    ∃ c ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) = iteratedDeriv 2 f c := by
  have hfc : ContinuousOn f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hf1 : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), HasDerivAt f (deriv f x) x :=
    fun x hx ↦ ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)).hasDerivAt
  have hf2 : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
      HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    intro x hx
    have hcd1 : ContDiffAt ℝ 1 (deriv f) x :=
      (hf x (Set.Ioo_subset_Icc_self hx)).derivWithin (by norm_num)
    exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_second_diff_eq_hasDerivAt hfc hf1 hf2
  refine ⟨c, hc, ?_⟩
  rw [fwdDiff_two_pred hn, Nat.cast_add_one, Nat.cast_sub hn, Nat.cast_one, hceq,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Second-difference mean value theorem under the weaker hypothesis
`ContDiffOn ℝ 2 f (Set.Icc (n - 1) (n + 1))` on the closed interval $[n - 1, n + 1]$. -/
theorem exists_fwdDiff_two_eq_iteratedDerivWithin_two {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1))) :
    ∃ c ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) =
        iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) c := by
  have hcd_int : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), ContDiffAt ℝ 2 f x :=
    fun x hx ↦ (hf x (Set.Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hf1 : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), HasDerivAt f (deriv f x) x :=
    fun x hx ↦ ((hcd_int x hx).differentiableAt (by norm_num)).hasDerivAt
  have hf2 : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
      HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x hx ↦ (((hcd_int x hx).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_second_diff_eq_hasDerivAt hf.continuousOn hf1 hf2
  refine ⟨c, hc, ?_⟩
  have hmem : c ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) := Set.Ioo_subset_Icc_self hc
  have huniq : UniqueDiffOn ℝ (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) :=
    uniqueDiffOn_Icc (by linarith)
  rw [fwdDiff_two_pred hn, Nat.cast_add_one, Nat.cast_sub hn, Nat.cast_one, hceq,
    iteratedDerivWithin_eq_iteratedDeriv huniq (hcd_int c hc) hmem,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- If $f$ is $C^2$ on $[n - 1, n + 1]$ and $f''$ is strictly increasing on $[n - 1, n + 1]$, then
$f''(n - 1) < \Delta^2 f(n - 1) < f''(n + 1)$. -/
theorem iteratedDeriv_two_lt_fwdDiff_two_of_strictMonoOn {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1), ContDiffAt ℝ 2 f x)
    (hmono : StrictMonoOn (iteratedDeriv 2 f) (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1))) :
    iteratedDeriv 2 f ((n : ℝ) - 1) < ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) < iteratedDeriv 2 f ((n : ℝ) + 1) := by
  obtain ⟨c, hc, hceq⟩ := exists_fwdDiff_two_eq_iteratedDeriv_two hn hf
  rw [hceq]
  exact ⟨hmono ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hc) hc.1,
    hmono (Set.Ioo_subset_Icc_self hc) ⟨by linarith, le_rfl⟩ hc.2⟩

/-- If $f$ is $C^2$ on $[n - 1, n + 1]$ and $f''$ is strictly decreasing on $[n - 1, n + 1]$, then
$f''(n + 1) < \Delta^2 f(n - 1) < f''(n - 1)$. -/
theorem iteratedDeriv_two_lt_fwdDiff_two_of_strictAntiOn {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1), ContDiffAt ℝ 2 f x)
    (hanti : StrictAntiOn (iteratedDeriv 2 f) (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1))) :
    iteratedDeriv 2 f ((n : ℝ) + 1) < ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) < iteratedDeriv 2 f ((n : ℝ) - 1) := by
  obtain ⟨c, hc, hceq⟩ := exists_fwdDiff_two_eq_iteratedDeriv_two hn hf
  rw [hceq]
  exact ⟨hanti (Set.Ioo_subset_Icc_self hc) ⟨by linarith, le_rfl⟩ hc.2,
    hanti ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hc) hc.1⟩

/-- Closed-interval `ContDiffOn` version: if $f$ is $C^2$ on $[n - 1, n + 1]$ and its second
derivative within $[n - 1, n + 1]$ is strictly increasing on $[n - 1, n + 1]$, then
$f''(n - 1) < \Delta^2 f(n - 1) < f''(n + 1)$. -/
theorem iteratedDerivWithin_two_lt_fwdDiff_two_of_strictMonoOn {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)))
    (hmono : StrictMonoOn (iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)))
      (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1))) :
    iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ((n : ℝ) - 1) <
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) <
        iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  obtain ⟨c, hc, hceq⟩ := exists_fwdDiff_two_eq_iteratedDerivWithin_two hn hf
  rw [hceq]
  exact ⟨hmono ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hc) hc.1,
    hmono (Set.Ioo_subset_Icc_self hc) ⟨by linarith, le_rfl⟩ hc.2⟩

/-- Closed-interval `ContDiffOn` version: if $f$ is $C^2$ on $[n - 1, n + 1]$ and its second
derivative within $[n - 1, n + 1]$ is strictly decreasing on $[n - 1, n + 1]$, then
$f''(n + 1) < \Delta^2 f(n - 1) < f''(n - 1)$. -/
theorem iteratedDerivWithin_two_lt_fwdDiff_two_of_strictAntiOn {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)))
    (hanti : StrictAntiOn (iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)))
      (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1))) :
    iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ((n : ℝ) + 1) <
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) <
        iteratedDerivWithin 2 f (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ((n : ℝ) - 1) := by
  obtain ⟨c, hc, hceq⟩ := exists_fwdDiff_two_eq_iteratedDerivWithin_two hn hf
  rw [hceq]
  exact ⟨hanti (Set.Ioo_subset_Icc_self hc) ⟨by linarith, le_rfl⟩ hc.2,
    hanti ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hc) hc.1⟩

/-- Direct three-derivative helper for strictly positive third derivative: if $f, f', f''$ have
derivatives $f', f'', f'''$ on $[n - 1, n + 1]$ and $f'''(x) > 0$ on $(n - 1, n + 1)$, then
$f''(n - 1) < \Delta^2 f(n - 1) < f''(n + 1)$. -/
theorem fwdDiff_two_nat_bounds_of_third_deriv_pos {f f' f'' f''' : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1),
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x)
    (hpos : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), 0 < f''' x) :
    f'' ((n : ℝ) - 1) < ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) < f'' ((n : ℝ) + 1) := by
  let I := Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)
  have hf''_cont : ContinuousOn f'' I := fun x hx ↦ (hf x hx).2.2.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f'' I := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf''_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hf x (Set.Ioo_subset_Icc_self hx)).2.2.deriv]
    exact hpos x hx
  have hbds := fwdDiff_two_bounds_of_hasDerivAt
    (fun x hx ↦ ⟨(hf x hx).1, (hf x hx).2.1⟩)
    (fun x hx ↦ hmono ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hx) hx.1)
    (fun x hx ↦ hmono (Set.Ioo_subset_Icc_self hx) ⟨by linarith, le_rfl⟩ hx.2)
  rw [fwdDiff_two_pred hn, Nat.cast_add_one, Nat.cast_sub hn, Nat.cast_one]
  exact hbds

/-- Direct three-derivative helper for strictly negative third derivative: if $f, f', f''$ have
derivatives $f', f'', f'''$ on $[n - 1, n + 1]$ and $f'''(x) < 0$ on $(n - 1, n + 1)$, then
$f''(n + 1) < \Delta^2 f(n - 1) < f''(n - 1)$. -/
theorem fwdDiff_two_nat_bounds_of_third_deriv_neg {f f' f'' f''' : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1),
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x)
    (hneg : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), f''' x < 0) :
    f'' ((n : ℝ) + 1) < ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ f k)) (n - 1) < f'' ((n : ℝ) - 1) := by
  let I := Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)
  have hf''_cont : ContinuousOn f'' I := fun x hx ↦ (hf x hx).2.2.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn f'' I := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hf''_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hf x (Set.Ioo_subset_Icc_self hx)).2.2.deriv]
    exact hneg x hx
  have hbds := fwdDiff_two_bounds_of_hasDerivAt
    (fun x hx ↦ ⟨(hf x hx).1, (hf x hx).2.1⟩)
    (fun x hx ↦ hanti (Set.Ioo_subset_Icc_self hx) ⟨by linarith, le_rfl⟩ hx.2)
    (fun x hx ↦ hanti ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hx) hx.1)
  rw [fwdDiff_two_pred hn, Nat.cast_add_one, Nat.cast_sub hn, Nat.cast_one]
  exact hbds

/-! ### 4. Logarithmic Shift Second-Difference Bounds -/

private lemma log_seven_bounds :
    Real.log 2 + Real.log 3 + 2 / 13 < Real.log 7 ∧
      Real.log 7 < 3 * Real.log 2 - 2 / 15 := by
  have hpad6 : 2 * (1 / 6 : ℝ) / ((1 / 6 : ℝ) + 2) < Real.log (1 + 1 / 6) :=
    Real.lt_log_one_add_of_pos (by norm_num)
  have hpad7 : 2 * (1 / 7 : ℝ) / ((1 / 7 : ℝ) + 2) < Real.log (1 + 1 / 7) :=
    Real.lt_log_one_add_of_pos (by norm_num)
  have h7_eq : (7 : ℝ) = 2 * 3 * (1 + 1 / 6) := by norm_num
  have h8_eq : (8 : ℝ) = 7 * (1 + 1 / 7) := by norm_num
  have hlog7 : Real.log 7 = Real.log 2 + Real.log 3 + Real.log (1 + 1 / 6) := by
    rw [h7_eq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlog8 : 3 * Real.log 2 = Real.log 7 + Real.log (1 + 1 / 7) := by
    have h2pow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have h := congrArg Real.log h8_eq
    rw [h2pow, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
    push_cast at h
    exact h
  constructor <;> linarith

private lemma hasDerivAt_neg_log_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ -Real.log t / t) ((Real.log x - 1) / x ^ (2 : ℕ)) x ∧
      HasDerivAt (fun t ↦ (Real.log t - 1) / t ^ (2 : ℕ))
        (-2 * Real.log x / x ^ (3 : ℕ) + 3 / x ^ (3 : ℕ)) x ∧
      HasDerivAt (fun t ↦ -2 * Real.log t / t ^ (3 : ℕ) + 3 / t ^ (3 : ℕ))
        ((6 * Real.log x - 11) / x ^ (4 : ℕ)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  refine ⟨?_, ?_, ?_⟩
  · convert ((Real.hasDerivAt_log hx0).fun_neg).fun_div (hasDerivAt_id' x) hx0 using 1
    field_simp
    ring
  · convert ((Real.hasDerivAt_log hx0).sub_const 1).fun_div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx0) using 1
    field_simp
    ring
  · have hfun : (fun t : ℝ ↦ -2 * Real.log t / t ^ (3 : ℕ) + 3 / t ^ (3 : ℕ)) =
        fun t : ℝ ↦ (3 - 2 * Real.log t) / t ^ (3 : ℕ) := by
      ext t; ring
    rw [hfun]
    convert ((hasDerivAt_const x (3 : ℝ)).fun_sub
      ((Real.hasDerivAt_log hx0).const_mul 2)).fun_div
      (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx0) using 1
    field_simp
    ring

private lemma neg_fwdDiff_two_log_div_bounds_seven :
    -2 * Real.log ((7 : ℝ) - 1) / ((7 : ℝ) - 1) ^ (3 : ℕ) + 3 / ((7 : ℝ) - 1) ^ (3 : ℕ) <
      -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (7 - 1) ∧
    -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (7 - 1) <
      -2 * Real.log ((7 : ℝ) + 1) / ((7 : ℝ) + 1) ^ (3 : ℕ) + 3 / ((7 : ℝ) + 1) ^ (3 : ℕ) := by
  rw [fwdDiff_two_pred (by omega : 1 ≤ 7)]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat]
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  obtain ⟨h7_lo, h7_hi⟩ := log_seven_bounds
  rw [h6, h8]
  constructor <;> linarith

/-- Unscaled two-sided bounds on $-\Delta^2 (\log k / k)(n - 1)$ for every $n \ge 7$. -/
theorem neg_fwdDiff_two_log_div_bounds {n : ℕ} (hn : 7 ≤ n) :
    -2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
        3 / ((n : ℝ) - 1) ^ (3 : ℕ) <
      -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) ∧
    -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) <
      -2 * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        3 / ((n : ℝ) + 1) ^ (3 : ℕ) := by
  obtain rfl | hn8 : 7 = n ∨ 8 ≤ n := by omega
  · exact neg_fwdDiff_two_log_div_bounds_seven
  · have hn1 : 1 ≤ n := by omega
    have h7_gt : 11 < 6 * Real.log 7 := by
      have h2_lo := Real.log_two_gt_d9
      have h3_lo := Real.log_three_gt_d9
      have h7_lo := log_seven_bounds.1
      linarith
    have hbds := fwdDiff_two_nat_bounds_of_third_deriv_pos
      (f := fun x ↦ -Real.log x / x)
      (f' := fun x ↦ (Real.log x - 1) / x ^ (2 : ℕ))
      (f'' := fun x ↦ -2 * Real.log x / x ^ (3 : ℕ) + 3 / x ^ (3 : ℕ))
      (f''' := fun x ↦ (6 * Real.log x - 11) / x ^ (4 : ℕ))
      hn1
      (fun x hx ↦ hasDerivAt_neg_log_div (by
        have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
        linarith [hx.1]))
      (fun x hx ↦ by
        have hx7 : (7 : ℝ) ≤ x := by
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          linarith [hx.1]
        have hlog : Real.log 7 ≤ Real.log x := Real.log_le_log (by norm_num) hx7
        have hnum : 0 < 6 * Real.log x - 11 := by linarith
        have hden : 0 < x ^ (4 : ℕ) := pow_pos (by linarith) 4
        exact div_pos hnum hden)
    have hneg_eq :
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ -Real.log (k : ℝ) / (k : ℝ))) (n - 1) =
          -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) := by
      rw [fwdDiff_two_pred hn1, fwdDiff_two_pred hn1]
      ring
    rwa [hneg_eq] at hbds

/-- Strict two-sided bounds on $-\alpha \Delta^2 (\log k / k)(n - 1)$ for $\alpha > 0$ and
$n \ge 7$. -/
theorem neg_mul_fwdDiff_two_log_div_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 7 ≤ n) :
    -2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
        3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) <
      -α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) ∧
    -α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) <
      -2 * α * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        3 * α / ((n : ℝ) + 1) ^ (3 : ℕ) := by
  obtain ⟨hlo, hhi⟩ := neg_fwdDiff_two_log_div_bounds hn
  constructor
  · convert mul_lt_mul_of_pos_left hlo hα using 1 <;> ring
  · convert mul_lt_mul_of_pos_left hhi hα using 1 <;> ring

/-- Non-strict two-sided bounds on $-\alpha \Delta^2 (\log k / k)(n - 1)$ valid for all
$\alpha \ge 0$ and $n \ge 7$ (including $\alpha = 0$). -/
theorem neg_mul_fwdDiff_two_log_div_le_bounds {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 7 ≤ n) :
    -2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
        3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) ≤
      -α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) ∧
    -α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) ≤
      -2 * α * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        3 * α / ((n : ℝ) + 1) ^ (3 : ℕ) := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨hlo, hhi⟩ := neg_mul_fwdDiff_two_log_div_bounds hpos hn
    exact ⟨hlo.le, hhi.le⟩

end Papers.arxiv_2201_07836
