module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Kira V. Khmelnytskaya,
   Vladislav V. Kravchenko, "Recovery of a potential on a quantum star graph from Weyl's
   matrix", arXiv:2210.15536, https://arxiv.org/abs/2210.15536, DOI:
   https://doi.org/10.3934/ipi.2023034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2210_15536.InverseProblem

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Example 1: Nine-Edge Quantum Star Graph, Grids, and Pipeline Instantiation

Formalization of Section 7 (*Numerical examples*, Example 1) of Avdonin, Khmelnytskaya, and
Kravchenko, *Recovery of a potential on a quantum star graph from Weyl's matrix*
(`arXiv:2210.15536v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The benchmark considers a quantum star graph with $M = 9$ edges of lengths
$$
L_1 = \frac{e}{2},\quad L_2 = 1,\quad L_3 = \frac{\pi}{2},\quad L_4 = \frac{\pi}{3},\quad
L_5 = \frac{e^2}{4},\quad L_6 = 1.1,\quad L_7 = 1.2,\quad L_8 = 1,\quad L_9 = 1.4,
$$
and nine real-valued edge potentials $q_1, \dots, q_9$, including the piecewise quadratic
saddle potential $q_8$ on $[0, 1]$ and the Bessel potential $q_9(x) = J_0(9x)$ on $[0, 1.4]$.
We prove positivity of all edge lengths, global continuity of $q_8$, continuity and
$L^2(0, L_i)$-membership of every $q_i$ (and nonnegativity for $q_1, \dots, q_8$), assemble
`example1Graph : StarGraphData 9`, define the uniform 190-point grid on
$[1 + 0.1i, 100 + 0.1i]$ and logarithmically uniform 90-point and 30-point grids
$\rho_k = 10^{\alpha_k} + 0.1i$, establish non-reality $\rho_k^2 \notin \mathbb{R}$, verify
Weyl-matrix existence/invertibility/symmetry and sample-count thresholds, and instantiate
Theorem 4.1, Theorem 6.1, and the full six-step inverse-problem pipeline on `example1Graph`.

## Main declarations

* `Papers.arxiv_2210_15536.example1NumEdges`,
  `Papers.arxiv_2210_15536.example1Length`,
  `Papers.arxiv_2210_15536.example1Length_pos`: edge count $M = 9$ and positive edge lengths.
* `Papers.arxiv_2210_15536.example1SaddlePotential`,
  `Papers.arxiv_2210_15536.continuous_example1SaddlePotential`,
  `Papers.arxiv_2210_15536.example1Potential`,
  `Papers.arxiv_2210_15536.continuousOn_example1Potential`,
  `Papers.arxiv_2210_15536.memLp_example1Potential`,
  `Papers.arxiv_2210_15536.example1Potential_nonneg`: saddle and nine edge potentials.
* `Papers.arxiv_2210_15536.example1Graph`: assembled `StarGraphData 9` star graph instance.
* `Papers.arxiv_2210_15536.example1UniformGrid`,
  `Papers.arxiv_2210_15536.example1UniformGrid190`,
  `Papers.arxiv_2210_15536.example1LogGrid`,
  `Papers.arxiv_2210_15536.example1LogGrid90`,
  `Papers.arxiv_2210_15536.example1LogGrid30`: Section 7 spectral parameter grids and
  non-reality proofs $\rho_k^2 \notin \mathbb{R}$.
* `Papers.arxiv_2210_15536.example1_directSystem_uniform190`,
  `Papers.arxiv_2210_15536.example1_directSystem_log`,
  `Papers.arxiv_2210_15536.example1_uniform190_threshold`,
  `Papers.arxiv_2210_15536.example1_log30_thresholds`,
  `Papers.arxiv_2210_15536.example1_theorem_4_1`,
  `Papers.arxiv_2210_15536.example1_theorem_6_1`,
  `Papers.arxiv_2210_15536.example1_uniform190_inverse_pipeline`,
  `Papers.arxiv_2210_15536.example1_log30_full_inverse_pipeline`: non-vacuous Section 7
  instantiations of direct Weyl well-posedness, system thresholds, Theorem 4.1, Theorem 6.1, and
  the six-step inverse-problem reconstruction pipeline.

## Source correspondence

* `Weyl3.tex` (`\section{Numerical examples}`, Example 1,
  ):
  - Edge count $M = 9$ and lengths `\eqref{L}`: `example1NumEdges`, `example1Length`,
    `example1Length_pos`.
  - Piecewise quadratic saddle potential $q_8$: `example1SaddlePotential`,
    `continuous_example1SaddlePotential`, `example1SaddlePotential_nonneg`,
    `example1SaddlePotential_le`, `example1SaddlePotential_symm`.
  - Nine edge potentials $q_1, \dots, q_9$: `example1Potential`,
    `continuousOn_example1Potential`, `memLp_example1Potential`, `example1Potential_nonneg`.
  - Star graph, uniform 190-point grid on $[1 + 0.1i, 100 + 0.1i]$ ($N = 9$, $M_k = 0$),
    log-uniform 90-point and 30-point grids $\rho_k = 10^{\alpha_k} + 0.1i$ ($N = 7$,
    $M_k = 0$ and $M_k = 7$), and pipeline instantiations: `example1Graph`,
    `example1UniformGrid190`, `example1LogGrid90`, `example1LogGrid30`,
    `example1_uniform190_threshold`, `example1_log30_thresholds`, `example1_theorem_4_1`,
    `example1_theorem_6_1`, `example1_uniform190_inverse_pipeline`,
    `example1_log30_full_inverse_pipeline`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_15536

open MeasureTheory Set

/-! ### Edge count and edge lengths -/

/-- Number of edges $M = 9$ of the star graph in Example 1. -/
def example1NumEdges : ℕ := 9

/-- Definitional equation for `example1NumEdges`. -/
theorem example1NumEdges_def : example1NumEdges = 9 := by rfl

/-- Simplification of `example1NumEdges` to `9`. -/
@[simp]
theorem example1NumEdges_eq : example1NumEdges = 9 := by rfl

/-- Edge lengths $(L_1, \dots, L_9)$ of the nine-edge star graph in Example 1 (0-indexed). -/
def example1Length : Fin 9 → ℝ
  | 0 => Real.exp 1 / 2
  | 1 => 1
  | 2 => Real.pi / 2
  | 3 => Real.pi / 3
  | 4 => Real.exp 2 / 4
  | 5 => 11 / 10
  | 6 => 6 / 5
  | 7 => 1
  | 8 => 7 / 5

/-- Definitional equation for `example1Length`. -/
theorem example1Length_def :
    example1Length = fun i : Fin 9 ↦
      match i with
      | 0 => Real.exp 1 / 2
      | 1 => 1
      | 2 => Real.pi / 2
      | 3 => Real.pi / 3
      | 4 => Real.exp 2 / 4
      | 5 => 11 / 10
      | 6 => 6 / 5
      | 7 => 1
      | 8 => 7 / 5 := by rfl

/-- Length of edge 1 ($L_1 = e / 2$). -/
@[simp]
theorem example1Length_zero : example1Length 0 = Real.exp 1 / 2 := by rfl

/-- Length of edge 2 ($L_2 = 1$). -/
@[simp]
theorem example1Length_one : example1Length 1 = 1 := by rfl

/-- Length of edge 3 ($L_3 = \pi / 2$). -/
@[simp]
theorem example1Length_two : example1Length 2 = Real.pi / 2 := by rfl

/-- Length of edge 4 ($L_4 = \pi / 3$). -/
@[simp]
theorem example1Length_three : example1Length 3 = Real.pi / 3 := by rfl

/-- Length of edge 5 ($L_5 = e^2 / 4$). -/
@[simp]
theorem example1Length_four : example1Length 4 = Real.exp 2 / 4 := by rfl

/-- Length of edge 6 ($L_6 = 1.1$). -/
@[simp]
theorem example1Length_five : example1Length 5 = 11 / 10 := by rfl

/-- Length of edge 7 ($L_7 = 1.2$). -/
@[simp]
theorem example1Length_six : example1Length 6 = 6 / 5 := by rfl

/-- Length of edge 8 ($L_8 = 1$). -/
@[simp]
theorem example1Length_seven : example1Length 7 = 1 := by rfl

/-- Length of edge 9 ($L_9 = 1.4$). -/
@[simp]
theorem example1Length_eight : example1Length 8 = 7 / 5 := by rfl

/-- Every edge length in Example 1 is strictly positive. -/
theorem example1Length_pos : ∀ i : Fin 9, 0 < example1Length i := by
  intro i
  fin_cases i
  · exact div_pos (Real.exp_pos 1) two_pos
  · exact zero_lt_one
  · exact div_pos Real.pi_pos two_pos
  · exact div_pos Real.pi_pos (by norm_num)
  · exact div_pos (Real.exp_pos 2) (by norm_num)
  · norm_num
  · norm_num
  · exact zero_lt_one
  · norm_num

/-! ### Piecewise quadratic saddle potential $q_8$ -/

/-- Piecewise quadratic saddle potential $q_8$ on $[0, 1]$ from Example 1:
$$
q_8(x) = \begin{cases}
-\frac{176}{5} x^2 + \frac{88}{5} x, & x < \frac{1}{4}, \\
\frac{176}{5} x^2 - \frac{176}{5} x + \frac{44}{5}, & \frac{1}{4} \le x < \frac{3}{4}, \\
-\frac{176}{5} x^2 + \frac{264}{5} x - \frac{88}{5}, & \frac{3}{4} \le x.
\end{cases}
$$ -/
def example1SaddlePotential (x : ℝ) : ℝ :=
  if x < 1 / 4 then -176 / 5 * x ^ 2 + 88 / 5 * x
  else if x < 3 / 4 then 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5
  else -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5

/-- Definitional equation for `example1SaddlePotential`. -/
theorem example1SaddlePotential_def :
    example1SaddlePotential = fun x : ℝ ↦
      if x < 1 / 4 then -176 / 5 * x ^ 2 + 88 / 5 * x
      else if x < 3 / 4 then 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5
      else -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5 := by rfl

/-- Pointwise evaluation equation for `example1SaddlePotential`. -/
theorem example1SaddlePotential_apply (x : ℝ) :
    example1SaddlePotential x =
      if x < 1 / 4 then -176 / 5 * x ^ 2 + 88 / 5 * x
      else if x < 3 / 4 then 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5
      else -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5 := by rfl

/-- Value of the saddle potential at the left endpoint $x = 0$. -/
@[simp]
theorem example1SaddlePotential_zero : example1SaddlePotential 0 = 0 := by
  simp [example1SaddlePotential]

/-- Value of the saddle potential at the first breakpoint $x = 1/4$. -/
theorem example1SaddlePotential_quarter : example1SaddlePotential (1 / 4) = 11 / 5 := by
  rw [example1SaddlePotential]
  split_ifs <;> linarith

/-- Value of the saddle potential at the midpoint $x = 1/2$. -/
theorem example1SaddlePotential_half : example1SaddlePotential (1 / 2) = 0 := by
  rw [example1SaddlePotential]
  split_ifs <;> linarith

/-- Value of the saddle potential at the second breakpoint $x = 3/4$. -/
@[simp]
theorem example1SaddlePotential_three_quarters : example1SaddlePotential (3 / 4) = 11 / 5 := by
  rw [example1SaddlePotential]
  split_ifs <;> linarith

/-- Value of the saddle potential at the right endpoint $x = 1$. -/
@[simp]
theorem example1SaddlePotential_one : example1SaddlePotential 1 = 0 := by
  rw [example1SaddlePotential]
  split_ifs <;> linarith

/-- Reflection symmetry $q_8(1 - x) = q_8(x)$ of the saddle potential about $x = 1/2$. -/
theorem example1SaddlePotential_symm (x : ℝ) :
    example1SaddlePotential (1 - x) = example1SaddlePotential x := by
  simp only [example1SaddlePotential]
  split_ifs with h1 h2 h3 h4 h5 h6
  · linarith
  · linarith
  · ring
  · linarith
  · ring
  · have hx : x = 3 / 4 := by linarith
    subst hx
    norm_num
  · ring
  · have hx : x = 1 / 4 := by linarith
    subst hx
    norm_num
  · linarith

/-- Global continuity of the piecewise quadratic saddle potential `example1SaddlePotential`,
including matching values $11 / 5$ at the breakpoints $x = 1/4$ and $x = 3/4$. -/
theorem continuous_example1SaddlePotential : Continuous example1SaddlePotential := by
  have h1 : Continuous fun x : ℝ ↦ -176 / 5 * x ^ 2 + 88 / 5 * x := by fun_prop
  have h2 : Continuous fun x : ℝ ↦ 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5 := by fun_prop
  have h3 : Continuous fun x : ℝ ↦ -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5 := by fun_prop
  have h23 : Continuous fun x : ℝ ↦
      if 3 / 4 ≤ x then -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5
      else 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5 :=
    h3.if_le h2 continuous_const continuous_id fun x hx ↦ by
      rw [← hx]
      norm_num
  have h123 : Continuous fun x : ℝ ↦
      if 1 / 4 ≤ x then
        (if 3 / 4 ≤ x then -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5
        else 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5)
      else -176 / 5 * x ^ 2 + 88 / 5 * x :=
    h23.if_le h1 continuous_const continuous_id fun x hx ↦ by
      rw [← hx]
      norm_num
  convert h123 using 1
  ext x
  simp only [example1SaddlePotential_apply, ← not_le, ite_not]

/-- Nonnegativity $0 \le q_8(x)$ of the saddle potential on $[0, 1]$. -/
theorem example1SaddlePotential_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ example1SaddlePotential x := by
  simp only [example1SaddlePotential]
  split_ifs with h1 h2
  · have hfac : -176 / 5 * x ^ 2 + 88 / 5 * x = 88 / 5 * x * (1 - 2 * x) := by ring
    rw [hfac]
    have hx' : 0 ≤ 1 - 2 * x := by linarith
    positivity
  · have hfac : 176 / 5 * x ^ 2 - 176 / 5 * x + 44 / 5 = 176 / 5 * (x - 1 / 2) ^ 2 := by ring
    rw [hfac]
    positivity
  · have hfac : -176 / 5 * x ^ 2 + 264 / 5 * x - 88 / 5 = 88 / 5 * (1 - x) * (2 * x - 1) := by ring
    rw [hfac]
    have hx1' : 0 ≤ 1 - x := by linarith
    have hx2' : 0 ≤ 2 * x - 1 := by linarith
    positivity

/-- Global upper bound $q_8(x) \le 11 / 5$ of the saddle potential on $\mathbb{R}$. -/
theorem example1SaddlePotential_le (x : ℝ) :
    example1SaddlePotential x ≤ 11 / 5 := by
  simp only [example1SaddlePotential]
  split_ifs with h1 h2
  · have hsq : 0 ≤ 176 / 5 * (x - 1 / 4) ^ 2 := by positivity
    linarith
  · have hbd : (x - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [sq_le_sq, abs_le]
      have hquarter : |(1 : ℝ) / 4| = 1 / 4 := abs_of_nonneg (by norm_num)
      rw [hquarter]
      constructor <;> linarith
    linarith
  · have hsq : 0 ≤ 176 / 5 * (x - 3 / 4) ^ 2 := by positivity
    linarith

/-! ### Nine edge potentials $q_1, \dots, q_9$ -/

/-- The nine edge potentials $(q_1, \dots, q_9)$ of Example 1 (0-indexed). -/
def example1Potential : Fin 9 → ℝ → ℝ
  | 0 => fun x ↦ |x - 1| + 1
  | 1 => fun x ↦ Real.exp (-(x - 1 / 2) ^ 2)
  | 2 => fun x ↦ Real.sin (8 * x) + 2 * Real.pi / 3
  | 3 => fun x ↦ Real.cos (9 * x ^ 2) + 2
  | 4 => fun x ↦ 1 / (x + 1 / 10)
  | 5 => fun x ↦ 1 / (x + 1 / 10) ^ 2
  | 6 => fun x ↦ Real.exp x
  | 7 => example1SaddlePotential
  | 8 => fun x ↦ Real.besselJ 0 (9 * x)

/-- Definitional equation for `example1Potential`. -/
theorem example1Potential_def :
    example1Potential = fun i : Fin 9 ↦
      match i with
      | 0 => fun x ↦ |x - 1| + 1
      | 1 => fun x ↦ Real.exp (-(x - 1 / 2) ^ 2)
      | 2 => fun x ↦ Real.sin (8 * x) + 2 * Real.pi / 3
      | 3 => fun x ↦ Real.cos (9 * x ^ 2) + 2
      | 4 => fun x ↦ 1 / (x + 1 / 10)
      | 5 => fun x ↦ 1 / (x + 1 / 10) ^ 2
      | 6 => fun x ↦ Real.exp x
      | 7 => example1SaddlePotential
      | 8 => fun x ↦ Real.besselJ 0 (9 * x) := by rfl

/-- Potential on edge 1: $q_1(x) = |x - 1| + 1$. -/
@[simp]
theorem example1Potential_zero (x : ℝ) : example1Potential 0 x = |x - 1| + 1 := by rfl

/-- Potential on edge 2: $q_2(x) = e^{-(x - 1/2)^2}$. -/
@[simp]
theorem example1Potential_one (x : ℝ) :
    example1Potential 1 x = Real.exp (-(x - 1 / 2) ^ 2) := by rfl

/-- Potential on edge 3: $q_3(x) = \sin(8x) + 2\pi / 3$. -/
@[simp]
theorem example1Potential_two (x : ℝ) :
    example1Potential 2 x = Real.sin (8 * x) + 2 * Real.pi / 3 := by rfl

/-- Potential on edge 4: $q_4(x) = \cos(9x^2) + 2$. -/
@[simp]
theorem example1Potential_three (x : ℝ) :
    example1Potential 3 x = Real.cos (9 * x ^ 2) + 2 := by rfl

/-- Potential on edge 5: $q_5(x) = 1 / (x + 0.1)$. -/
@[simp]
theorem example1Potential_four (x : ℝ) : example1Potential 4 x = 1 / (x + 1 / 10) := by rfl

/-- Potential on edge 6: $q_6(x) = 1 / (x + 0.1)^2$. -/
@[simp]
theorem example1Potential_five (x : ℝ) : example1Potential 5 x = 1 / (x + 1 / 10) ^ 2 := by rfl

/-- Potential on edge 7: $q_7(x) = e^x$. -/
@[simp]
theorem example1Potential_six (x : ℝ) : example1Potential 6 x = Real.exp x := by rfl

/-- Potential on edge 8: $q_8(x)$ is the saddle potential. -/
@[simp]
theorem example1Potential_seven (x : ℝ) :
    example1Potential 7 x = example1SaddlePotential x := by rfl

/-- Potential on edge 9: $q_9(x) = J_0(9x)$. -/
@[simp]
theorem example1Potential_eight (x : ℝ) :
    example1Potential 8 x = Real.besselJ 0 (9 * x) := by rfl

/-- Each of the nine edge potentials in Example 1 is continuous on $[0, L_i]$. -/
theorem continuousOn_example1Potential :
    ∀ i : Fin 9, ContinuousOn (example1Potential i) (Icc 0 (example1Length i)) := by
  intro i
  fin_cases i
  · exact ((continuous_abs.comp (continuous_id.sub continuous_const)).add
      continuous_const).continuousOn
  · exact (Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 2).neg).continuousOn
  · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
      continuous_const).continuousOn
  · exact ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.pow 2))).add
      continuous_const).continuousOn
  · exact continuousOn_const.div (continuous_id.add continuous_const).continuousOn fun x hx ↦ by
      linarith [hx.1]
  · exact continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
  · exact Real.continuous_exp.continuousOn
  · exact continuous_example1SaddlePotential.continuousOn
  · have hb0 : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_int 0
    exact (hb0.comp (continuous_const.mul continuous_id)).continuousOn

/-- Each of the nine edge potentials in Example 1 belongs to $L^2(0, L_i)$. -/
theorem memLp_example1Potential :
    ∀ i : Fin 9, MemLp (example1Potential i) 2 (volume.restrict (Ioo 0 (example1Length i))) := by
  intro i
  exact (continuousOn_example1Potential i).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- The first eight potentials $q_1, \dots, q_8$ (`i ≠ 8`) are nonnegative on $[0, L_i]$. -/
theorem example1Potential_nonneg :
    ∀ i : Fin 9, i ≠ 8 → ∀ x ∈ Icc 0 (example1Length i), 0 ≤ example1Potential i x := by
  intro i hi x hx
  fin_cases i
  · change 0 ≤ |x - 1| + 1
    linarith [abs_nonneg (x - 1)]
  · change 0 ≤ Real.exp (-(x - 1 / 2) ^ 2)
    exact Real.exp_nonneg _
  · change 0 ≤ Real.sin (8 * x) + 2 * Real.pi / 3
    have hsin := Real.neg_one_le_sin (8 * x)
    have hpi := Real.pi_gt_three
    linarith
  · change 0 ≤ Real.cos (9 * x ^ 2) + 2
    have hcos := Real.neg_one_le_cos (9 * x ^ 2)
    linarith
  · change x ∈ Icc 0 (Real.exp 2 / 4) at hx
    change 0 ≤ 1 / (x + 1 / 10)
    have hx' : 0 ≤ x := hx.1
    positivity
  · change 0 ≤ 1 / (x + 1 / 10) ^ 2
    positivity
  · change 0 ≤ Real.exp x
    exact Real.exp_nonneg x
  · change x ∈ Icc 0 1 at hx
    change 0 ≤ example1SaddlePotential x
    exact example1SaddlePotential_nonneg hx.1 hx.2
  · exact absurd rfl hi

/-! ### Assembled star graph `example1Graph`, spectral grids, and pipeline instantiation -/

/-- The nine-edge quantum star graph `StarGraphData 9` of Example 1 (`example1NumEdges = 9`). -/
def example1Graph : StarGraphData 9 :=
  ⟨example1Length, example1Length_pos, example1Potential, memLp_example1Potential⟩

/-- Definitional equation for `example1Graph`. -/
theorem example1Graph_def :
    example1Graph =
      ⟨example1Length, example1Length_pos, example1Potential, memLp_example1Potential⟩ := by
  rfl

/-- Edge lengths of `example1Graph` coincide with `example1Length`. -/
@[simp]
theorem example1Graph_L (i : Fin 9) : example1Graph.L i = example1Length i := by rfl

/-- Edge potentials of `example1Graph` coincide with `example1Potential`. -/
@[simp]
theorem example1Graph_q (i : Fin 9) : example1Graph.q i = example1Potential i := by rfl

noncomputable section

private lemma sq_im_ne_zero_of_re_pos_of_im_eq {z : ℂ} (hre : 0 < z.re)
    (him : z.im = 1 / 10) : (z ^ 2).im ≠ 0 := by
  rw [sq, Complex.mul_im, him]
  nlinarith

/-- Uniform spectral parameter grid of $m$ points on $[1 + 0.1i, 100 + 0.1i]$ for $m > 1$:
$\rho_k = \bigl(1 + \frac{99 k}{m - 1}\bigr) + 0.1 i$. -/
def example1UniformGrid (m : ℕ) (k : Fin m) : ℂ :=
  ((1 + 99 * (k : ℝ) / ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I

theorem example1UniformGrid_def (m : ℕ) (k : Fin m) :
    example1UniformGrid m k =
      ((1 + 99 * (k : ℝ) / ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := by
  rfl

@[simp]
theorem example1UniformGrid_re (m : ℕ) (k : Fin m) :
    (example1UniformGrid m k).re = 1 + 99 * (k : ℝ) / ((m - 1 : ℕ) : ℝ) := by
  simp [example1UniformGrid]

@[simp]
theorem example1UniformGrid_im (m : ℕ) (k : Fin m) :
    (example1UniformGrid m k).im = 1 / 10 := by
  simp [example1UniformGrid]

/-- Every point on `example1UniformGrid` has $1 \le \mathrm{Re}\,\rho_k$ and $\rho_k^2 \notin
\mathbb{R}$. -/
theorem example1UniformGrid_sq_im_ne_zero {m : ℕ} (k : Fin m) :
    ((example1UniformGrid m k) ^ 2).im ≠ 0 := by
  refine sq_im_ne_zero_of_re_pos_of_im_eq ?_ (example1UniformGrid_im m k)
  rw [example1UniformGrid_re]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdiv : 0 ≤ 99 * (k : ℝ) / ((m - 1 : ℕ) : ℝ) := div_nonneg (mul_nonneg (by norm_num) hk) hm
  linarith

/-- Uniform 190-point grid on $[1 + 0.1i, 100 + 0.1i]$ used with $N = 9$, $M_k = 0$ in Figure 1
of Section 7. -/
def example1UniformGrid190 : Fin 190 → ℂ :=
  example1UniformGrid 190

theorem example1UniformGrid190_def :
    example1UniformGrid190 = example1UniformGrid 190 := by rfl

/-- Endpoints of `example1UniformGrid190`: $\rho_0 = 1 + 0.1i$ and $\rho_{189} = 100 + 0.1i$. -/
theorem example1UniformGrid190_endpoints :
    example1UniformGrid190 0 = (1 : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I ∧
      example1UniformGrid190 ⟨189, by omega⟩ = (100 : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := by
  refine ⟨?_, ?_⟩
  · simp [example1UniformGrid190, example1UniformGrid]
  · simp [example1UniformGrid190, example1UniformGrid]
    norm_num

/-- Logarithmically uniform spectral parameter grid $\rho_k = 10^{\alpha_k} + 0.1 i$ with
$\alpha_k$ uniformly distributed on $[a, b]$:
$\alpha_k = a + \frac{(b - a) k}{m - 1}$. -/
def example1LogGrid (m : ℕ) (a b : ℝ) (k : Fin m) : ℂ :=
  (((10 : ℝ) ^ (a + (b - a) * (k : ℝ) / ((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) +
    ((1 / 10 : ℝ) : ℂ) * Complex.I

theorem example1LogGrid_def (m : ℕ) (a b : ℝ) (k : Fin m) :
    example1LogGrid m a b k =
      (((10 : ℝ) ^ (a + (b - a) * (k : ℝ) / ((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) +
        ((1 / 10 : ℝ) : ℂ) * Complex.I := by
  rfl

@[simp]
theorem example1LogGrid_re (m : ℕ) (a b : ℝ) (k : Fin m) :
    (example1LogGrid m a b k).re =
      (10 : ℝ) ^ (a + (b - a) * (k : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  simp [example1LogGrid]

@[simp]
theorem example1LogGrid_im (m : ℕ) (a b : ℝ) (k : Fin m) :
    (example1LogGrid m a b k).im = 1 / 10 := by
  simp [example1LogGrid]

/-- Every point on `example1LogGrid` has $\mathrm{Re}\,\rho_k > 0$ and $\rho_k^2 \notin
\mathbb{R}$. -/
theorem example1LogGrid_sq_im_ne_zero {m : ℕ} (a b : ℝ) (k : Fin m) :
    ((example1LogGrid m a b k) ^ 2).im ≠ 0 := by
  refine sq_im_ne_zero_of_re_pos_of_im_eq ?_ (example1LogGrid_im m a b k)
  rw [example1LogGrid_re]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Logarithmically uniform 90-point grid on $[10^0 + 0.1i, 10^2 + 0.1i]$. -/
def example1LogGrid90 : Fin 90 → ℂ :=
  example1LogGrid 90 0 2

theorem example1LogGrid90_def : example1LogGrid90 = example1LogGrid 90 0 2 := by rfl

/-- Logarithmically uniform 30-point grid on $[10^0 + 0.1i, 10^2 + 0.1i]$ used with $N = 7$ in
Figure 2 of Section 7. -/
def example1LogGrid30 : Fin 30 → ℂ :=
  example1LogGrid 30 0 2

theorem example1LogGrid30_def : example1LogGrid30 = example1LogGrid 30 0 2 := by rfl

/-- Invertibility of `directSystemMatrix` and existence, uniqueness, symmetry, and
Dirichlet-to-Neumann property of `weylMatrix example1Graph` across `example1UniformGrid190`. -/
theorem example1_directSystem_uniform190 (k : Fin 190) :
    IsUnit (directSystemMatrix example1Graph (example1UniformGrid190 k)) ∧
      IsWeylMatrixAt example1Graph (example1UniformGrid190 k)
        (weylMatrix example1Graph (example1UniformGrid190 k)) ∧
      (weylMatrix example1Graph (example1UniformGrid190 k)).IsSymm ∧
      (∀ f : Fin 9 → ℂ,
        let u := ∑ i : Fin 9,
          f i • weylSolution example1Graph (example1UniformGrid190 k)
            (weylMatrix example1Graph (example1UniformGrid190 k)) i
        let u' := ∑ i : Fin 9,
          f i • weylSolutionDeriv example1Graph (example1UniformGrid190 k)
            (weylMatrix example1Graph (example1UniformGrid190 k)) i
        IsGraphSolution example1Graph ((example1UniformGrid190 k) ^ 2) u u' ∧
          (∀ j : Fin 9, u j 0 = f j) ∧
          (∀ j : Fin 9, u' j 0 =
            ((weylMatrix example1Graph (example1UniformGrid190 k)).mulVec f) j)) := by
  have hρ : ((example1UniformGrid190 k) ^ 2).im ≠ 0 := example1UniformGrid_sq_im_ne_zero k
  exact ⟨isUnit_directSystemMatrix hρ, isWeylMatrixAt_weylMatrix hρ, isSymm_weylMatrix hρ,
    dirichletToNeumann_weylMatrix_canonical hρ⟩

/-- Invertibility of `directSystemMatrix` and existence and symmetry of `weylMatrix example1Graph`
at every point of `example1LogGrid m a b`. -/
theorem example1_directSystem_log {m : ℕ} (a b : ℝ) (k : Fin m) :
    IsUnit (directSystemMatrix example1Graph (example1LogGrid m a b k)) ∧
      IsWeylMatrixAt example1Graph (example1LogGrid m a b k)
        (weylMatrix example1Graph (example1LogGrid m a b k)) ∧
      (weylMatrix example1Graph (example1LogGrid m a b k)).IsSymm := by
  have hρ : ((example1LogGrid m a b k) ^ 2).im ≠ 0 := example1LogGrid_sq_im_ne_zero a b k
  exact ⟨isUnit_directSystemMatrix hρ, isWeylMatrixAt_weylMatrix hρ, isSymm_weylMatrix hρ⟩

/-- Overdeterminedness check for the uniform 190-point run ($M_k = 0$, $N = 9$): $3(N+1) = 30 \le
190$. -/
theorem example1_uniform190_threshold :
    Fintype.card (Fin (9 + 1) ⊕ Fin (9 + 1) ⊕ Fin (9 + 1)) = 30 ∧
      Fintype.card (Fin (9 + 1) ⊕ Fin (9 + 1) ⊕ Fin (9 + 1)) ≤ Fintype.card (Fin 190) := by
  refine ⟨by rw [card_type1Unknowns], ?_⟩
  rw [card_type1Unknowns_le_iff]
  norm_num

/-- Overdeterminedness and type-2 count checks for the 30-point log-uniform run ($N = 7$,
comparing $M_k = 0$ and $M_k = 7 = 9 - 2$): $3(7 + 1) = 24 \le 30$, every row has $7$ type-2
equations, and $\lceil (9 + 1)(7 + 1) / (9 - 1) \rceil = 10 \le 30$. -/
theorem example1_log30_thresholds :
    Fintype.card (Fin (7 + 1) ⊕ Fin (7 + 1) ⊕ Fin (7 + 1)) = 24 ∧
      Fintype.card (Fin (7 + 1) ⊕ Fin (7 + 1) ⊕ Fin (7 + 1)) ≤ Fintype.card (Fin 30) ∧
      (∀ i : Fin 9, (type2IndexSet i).card = 7) ∧
      Fintype.card (Fin (7 + 1) ⊕ (Fin 9 × Fin (7 + 1))) = 80 ∧
      Nat.ceil (((9 + 1 : ℚ) * (7 + 1)) / (9 - 1)) = 10 ∧
      Nat.ceil (((9 + 1 : ℚ) * (7 + 1)) / (9 - 1)) ≤ 30 := by
  refine ⟨by rw [card_type1Unknowns], (card_type1Unknowns_le_iff 7 30).mpr (by norm_num),
    fun i ↦ by rw [card_type2IndexSet (by norm_num : 2 ≤ 9) i],
    by rw [card_fullSystemUnknowns], ?_, ?_⟩
  · norm_num
  · norm_num

/-- Instantiation of Theorem 4.1 on every edge $e_i$ of `example1Graph`. -/
theorem example1_theorem_4_1 (i : Fin 9) {x : ℝ} (hx : x ∈ Icc 0 (example1Length i)) :
    (∀ ρ : ℂ,
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgePhiCoeff example1Graph i n x : ℂ) *
        Complex.sphericalBesselJ (2 * n) (ρ * x))
        (edgePhi example1Graph i ρ x - Complex.cos (ρ * x)) ∧
      HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (edgeSinCoeff example1Graph i n x : ℂ) *
        Complex.dividedSphericalBesselJ (2 * n) (ρ * x)))
        (edgeSin example1Graph i ρ x - (x : ℂ) * Complex.sphericalBesselJ 0 (ρ * x))) ∧
    ((edgePhiCoeff example1Graph i 0 x : ℂ) = edgePhi example1Graph i 0 x - 1 ∧
      (x ∈ Ioo 0 (example1Length i) →
        edgePhiDerivCoeff example1Graph i 0 x =
          deriv (fun t ↦ edgePhiCoeff example1Graph i 0 t) x -
            (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, example1Potential i u)) := by
  have h := theorem_4_1_nsbf example1Graph i hx
  exact ⟨fun ρ ↦ ⟨(h.1 ρ).1, (h.1 ρ).2.1⟩, ⟨h.2.2.1.1, fun hx' ↦
    (h.2.2.1.2.2.2.2 (continuousOn_example1Potential i) hx').1⟩⟩

/-- Instantiation of Theorem 6.1 across all nine edges of `example1Graph`. -/
theorem example1_theorem_6_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ i : Fin 9, ∀ N ≥ N₀,
      ((∀ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 ∧ dist w z < ε)) ∧
      ((∀ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 ∧ dist w z < ε)) := by
  obtain ⟨N₀, _, _, _, _, _, _, _, hclose⟩ := theorem_6_1_zeros_close example1Graph hε
  refine ⟨N₀, fun i N hN ↦ ?_⟩
  rcases (hclose i).2.2.2.2.2.2.2.2.2.2.2.2 N hN with ⟨⟨p1, p2, _⟩, ⟨s1, s2, _⟩⟩
  exact ⟨⟨p1, p2⟩, ⟨s1, s2⟩⟩

/-- Instantiation of the full six-step inverse-problem pipeline on `example1Graph` for the
uniform 190-point grid with $M_k = 0$ (`J = fun _ ↦ ∅`), discharging Step (6) continuity via
`continuousOn_example1Potential`. -/
theorem example1_uniform190_inverse_pipeline {K_D K_N : ℕ}
    (μs : Fin 9 → Fin K_D → ℂ)
    (hμ : ∀ i k, edgeSin example1Graph i (μs i k) (example1Length i) = 0)
    (νs : Fin 9 → Fin K_N → ℂ)
    (hν : ∀ i k, edgePhi example1Graph i (νs i k) (example1Length i) = 0)
    (x : Fin 9 → ℝ) (hx : ∀ i : Fin 9, x i ∈ Ioo 0 (example1Length i)) :
    (∀ k : Fin 190, IsWeylMatrixAt example1Graph (example1UniformGrid190 k)
        (weylMatrix example1Graph (example1UniformGrid190 k)) ∧
      (weylMatrix example1Graph (example1UniformGrid190 k)).IsSymm) ∧
    (∀ i : Fin 9,
      Filter.Tendsto (fun N : ℕ ↦
        ‖(type1Matrix example1Graph example1UniformGrid190
            (fun k ↦ weylMatrix example1Graph (example1UniformGrid190 k)) N i).mulVec
            (type1TrueVec example1Graph i N) -
          type1Rhs example1Graph example1UniformGrid190
            (fun k ↦ weylMatrix example1Graph (example1UniformGrid190 k)) i‖)
        Filter.atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ i : Fin 9, ∀ N ≥ N₀,
      ((∀ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 ∧ dist w z < ε)) ∧
      ((∀ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 ∧ dist w z < ε))) ∧
    (∀ i : Fin 9,
      Filter.Tendsto (fun N : ℕ ↦
        ‖(ddTermCoeffMatrix example1Graph i (μs i) N).mulVec
            (ddTermCoeffTrueVec example1Graph i N) -
          ddTermCoeffRhs example1Graph i (μs i)‖) Filter.atTop (nhds 0) ∧
        (∀ k : Fin K_N, edgeMultiplier example1Graph i (νs i k) ≠ 0 ∧
          (edgeMultiplier example1Graph i (νs i k)).im = 0 ∧
          Filter.Tendsto (fun N : ℕ ↦ edgeTermPartial example1Graph i N (νs i k) 0)
            Filter.atTop (nhds (edgeMultiplier example1Graph i (νs i k))⁻¹)) ∧
        Filter.Tendsto (fun N_c : ℕ ↦
          ‖(interiorSystemMatrix example1Graph i (νs i)
              (fun k ↦ edgeMultiplier example1Graph i (νs i k)) (x i) N_c).mulVec
              (interiorTrueVec example1Graph i (x i) N_c) -
            interiorSystemRhs example1Graph i (νs i)
              (fun k ↦ edgeMultiplier example1Graph i (νs i k)) (x i)‖)
          Filter.atTop (nhds 0) ∧
        (edgePhi example1Graph i 0 (x i) ≠ 0 → ∀ N_c : ℕ,
          example1Potential i (x i) =
            deriv (deriv (fun t ↦ (interiorTrueVec example1Graph i t N_c (Sum.inl 0)).re)) (x i) /
              ((interiorTrueVec example1Graph i (x i) N_c (Sum.inl 0)).re + 1))) := by
  rcases inverse_problem_six_step_from_weylMatrix example1Graph (by norm_num)
    example1UniformGrid190 (fun k ↦ example1UniformGrid_sq_im_ne_zero k)
    μs hμ νs hν (fun _ ↦ ∅) (fun _ _ hm ↦ (Finset.notMem_empty _ hm).elim) x hx with
    ⟨h0, h1, h2, h3⟩
  refine ⟨h0, fun i ↦ (h1 i).1, h2, fun i ↦ ?_⟩
  rcases h3 i with ⟨hs3, hs4, hs5, hs6⟩
  exact ⟨hs3, hs4, hs5, fun hphi N_c ↦ hs6 (continuousOn_example1Potential i) hphi N_c⟩

/-- Instantiation of the full six-step inverse-problem pipeline on `example1Graph` for the
30-point log-uniform grid with all type-2 equations ($M_k = 7$, `J = type2IndexSet`),
directly discharging Step (6) continuity via `continuousOn_example1Potential`. -/
theorem example1_log30_full_inverse_pipeline {K_D K_N : ℕ}
    (μs : Fin 9 → Fin K_D → ℂ)
    (hμ : ∀ i k, edgeSin example1Graph i (μs i k) (example1Length i) = 0)
    (νs : Fin 9 → Fin K_N → ℂ)
    (hν : ∀ i k, edgePhi example1Graph i (νs i k) (example1Length i) = 0)
    (x : Fin 9 → ℝ) (hx : ∀ i : Fin 9, x i ∈ Ioo 0 (example1Length i)) :
    (∀ k : Fin 30, IsWeylMatrixAt example1Graph (example1LogGrid30 k)
        (weylMatrix example1Graph (example1LogGrid30 k)) ∧
      (weylMatrix example1Graph (example1LogGrid30 k)).IsSymm) ∧
    (∀ i : Fin 9,
      Filter.Tendsto (fun N : ℕ ↦
        ‖(subsetSystemMatrix example1Graph example1LogGrid30
            (fun k ↦ weylMatrix example1Graph (example1LogGrid30 k)) N i
            (type2IndexSet i)).mulVec
            (fullSystemTrueVec example1Graph i N) -
          subsetSystemRhs example1Graph example1LogGrid30
            (fun k ↦ weylMatrix example1Graph (example1LogGrid30 k)) i (type2IndexSet i)‖)
        Filter.atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ i : Fin 9, ∀ N ≥ N₀,
      ((∀ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgePhiPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgePhi example1Graph i z (example1Length i) = 0 ∧ dist w z < ε)) ∧
      ((∀ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 →
          ∃ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgeSinPartial example1Graph i N w (example1Length i) = 0 →
          ∃ z : ℂ, edgeSin example1Graph i z (example1Length i) = 0 ∧ dist w z < ε))) ∧
    (∀ i : Fin 9,
      Filter.Tendsto (fun N : ℕ ↦
        ‖(ddTermCoeffMatrix example1Graph i (μs i) N).mulVec
            (ddTermCoeffTrueVec example1Graph i N) -
          ddTermCoeffRhs example1Graph i (μs i)‖) Filter.atTop (nhds 0) ∧
        (∀ k : Fin K_N, edgeMultiplier example1Graph i (νs i k) ≠ 0 ∧
          (edgeMultiplier example1Graph i (νs i k)).im = 0 ∧
          Filter.Tendsto (fun N : ℕ ↦ edgeTermPartial example1Graph i N (νs i k) 0)
            Filter.atTop (nhds (edgeMultiplier example1Graph i (νs i k))⁻¹)) ∧
        Filter.Tendsto (fun N_c : ℕ ↦
          ‖(interiorSystemMatrix example1Graph i (νs i)
              (fun k ↦ edgeMultiplier example1Graph i (νs i k)) (x i) N_c).mulVec
              (interiorTrueVec example1Graph i (x i) N_c) -
            interiorSystemRhs example1Graph i (νs i)
              (fun k ↦ edgeMultiplier example1Graph i (νs i k)) (x i)‖)
          Filter.atTop (nhds 0) ∧
        (edgePhi example1Graph i 0 (x i) ≠ 0 → ∀ N_c : ℕ,
          example1Potential i (x i) =
            deriv (deriv (fun t ↦ (interiorTrueVec example1Graph i t N_c (Sum.inl 0)).re)) (x i) /
              ((interiorTrueVec example1Graph i (x i) N_c (Sum.inl 0)).re + 1))) := by
  rcases inverse_problem_six_step_from_weylMatrix example1Graph (by norm_num)
    example1LogGrid30 (fun k ↦ example1LogGrid_sq_im_ne_zero 0 2 k)
    μs hμ νs hν type2IndexSet (fun _ ↦ Subset.rfl) x hx with ⟨h0, h1, h2, h3⟩
  refine ⟨h0, fun i ↦ (h1 i).2, h2, fun i ↦ ?_⟩
  rcases h3 i with ⟨hs3, hs4, hs5, hs6⟩
  exact ⟨hs3, hs4, hs5, fun hphi N_c ↦ hs6 (continuousOn_example1Potential i) hphi N_c⟩

end

end Papers.arxiv_2210_15536

end
