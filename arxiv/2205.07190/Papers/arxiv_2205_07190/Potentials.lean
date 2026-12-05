module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Well and Lennard-Jones-Type Phase-Field Potentials

This module formalizes the local free-energy potentials, their classical derivatives, and the
exact midpoint discrete-difference quotients for the multi-vesicle diffuse-interface model of
cell adhesion and aggregation:

1. **Ginzburg–Landau double-well potential**:
   $W(s) = \frac{1}{4}(s^2 - 1)^2$, its derivatives $W'(s) = (s^2 - 1)s$ and
   $W''(s) = 3s^2 - 1$, and the exact midpoint algebraic difference quotients
   $\frac{1}{4}(a^2 + b^2 - 2)(a + b)$ and $a^2 + b^2 + ab - 1$.
2. **Lennard-Jones-type pair and multi-phase interaction potential**:
   overlap coordinates $d_1(a, b) = (a - 1)(b - 1)$ and $d_2(a, b) = (a + 1)(b + 1)$, the
   two-phase potential
   $H_2(q_1, q_2; a, b) = q_1 (a + 1)^2 (b + 1)^2 - q_2 (a^2 - 1)^2 (b^2 - 1)^2$,
   its multi-phase sum $H(q_1, q_2; \Phi) = \sum_{i < j} H_2(q_1, q_2; \phi_i, \phi_j)$,
   partial derivatives, and chain rules along differentiable trajectories.
3. **Discrete interaction slopes and exact telescoping vs. midpoint discrepancy**:
   both the paper's midpoint-evaluated discrete slope (`discreteMultiInteractionSlope`) and the
   energy-telescoping discrete slope (`telescopingMultiInteractionSlope`) using the arithmetic
   average of the partner potential factors, together with a concrete counterexample showing
   that the midpoint-evaluated form does not telescope to the multi-phase interaction energy
   difference when two phases evolve simultaneously.

## Main declarations

* `Papers.arxiv_2205_07190.doubleWell`, `Papers.arxiv_2205_07190.doubleWellDeriv`,
  `Papers.arxiv_2205_07190.doubleWellDeriv₂`, `Papers.arxiv_2205_07190.doubleWellDiscreteDeriv`,
  `Papers.arxiv_2205_07190.doubleWellDiscreteSecondDeriv`.
* `Papers.arxiv_2205_07190.doubleWellDiscreteDeriv_mul_sub`,
  `Papers.arxiv_2205_07190.doubleWellDiscreteSecondDeriv_mul_sub`,
  `Papers.arxiv_2205_07190.hasDerivAt_doubleWell`,
  `Papers.arxiv_2205_07190.hasDerivAt_doubleWellDeriv`.
* `Papers.arxiv_2205_07190.overlapDist`, `Papers.arxiv_2205_07190.overlapExtent`,
  `Papers.arxiv_2205_07190.pairInteraction`, `Papers.arxiv_2205_07190.pairInteractionDeriv₁`,
  `Papers.arxiv_2205_07190.pairInteractionDeriv₁_def`,
  `Papers.arxiv_2205_07190.pairInteractionDiscreteSlope`.
* `Papers.arxiv_2205_07190.multiInteraction`, `Papers.arxiv_2205_07190.multiInteractionPartial`,
  `Papers.arxiv_2205_07190.multiInteraction_eq_sum_lt`,
  `Papers.arxiv_2205_07190.hasDerivAt_multiInteraction`.
* `Papers.arxiv_2205_07190.discreteCellInteraction`,
  `Papers.arxiv_2205_07190.discreteMultiInteractionSlope`,
  `Papers.arxiv_2205_07190.telescopingMultiInteractionSlope`,
  `Papers.arxiv_2205_07190.sum_telescopingMultiInteractionSlope_mul_sub`,
  `Papers.arxiv_2205_07190.discreteMultiInteraction_midpoint_sum_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.07190`):
* Double-well potential and surface energy density (`\label{free energy phi}`, lines 288–296).
* Overlap coordinates and pair/multi-phase Lennard-Jones-type potential
  (`\label{eq:interact_engy}`, lines 298–341).
* Discrete difference quotients for $f$, $g$, $H_i$, and $f_w$ (lines 648–672).

## Formalization Notes

* For the discrete multi-phase interaction term (`main.tex`, lines 651–652, 661–666, and
  Theorem `\label{energyTh_dis}`), evaluating the partner factor at the midpoint
  $\phi_j^{n+1/2}$ does not telescope to $\sum_{i<j}(H_{ij}^{n+1} - H_{ij}^n)$ (see
  `Papers.arxiv_2205_07190.discreteMultiInteraction_midpoint_sum_ne`); replacing
  $(\phi_j^{n+1/2}+1)^2$ and $((\phi_j^{n+1/2})^2-1)^2$ by the arithmetic averages of their
  time-$n$ and time-$(n+1)$ values restores exact telescoping
  (`Papers.arxiv_2205_07190.sum_telescopingMultiInteractionSlope_mul_sub`).
  See `Papers/arxiv_2205_07190/README.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace Papers.arxiv_2205_07190

/-! ### Double-Well Potential and Algebraic Difference Quotients -/

section DoubleWell

/-- Ginzburg–Landau double-well potential $W(s) = \frac{1}{4}(s^2 - 1)^2$. -/
def doubleWell (s : ℝ) : ℝ :=
  (s ^ 2 - 1) ^ 2 / 4

/-- Unfolding lemma for `doubleWell`. -/
theorem doubleWell_def (s : ℝ) : doubleWell s = (s ^ 2 - 1) ^ 2 / 4 := rfl

/-- First derivative $W'(s) = (s^2 - 1) s$ of the double-well potential. -/
def doubleWellDeriv (s : ℝ) : ℝ :=
  (s ^ 2 - 1) * s

/-- Unfolding lemma for `doubleWellDeriv`. -/
theorem doubleWellDeriv_def (s : ℝ) : doubleWellDeriv s = (s ^ 2 - 1) * s := rfl

/-- Second derivative $W''(s) = 3 s^2 - 1$ of the double-well potential. -/
def doubleWellDeriv₂ (s : ℝ) : ℝ :=
  3 * s ^ 2 - 1

/-- Unfolding lemma for `doubleWellDeriv₂`. -/
theorem doubleWellDeriv₂_def (s : ℝ) : doubleWellDeriv₂ s = 3 * s ^ 2 - 1 := rfl

/-- Exact algebraic difference quotient of `doubleWell`:
$\frac{W(a) - W(b)}{a - b} = \frac{1}{4}(a^2 + b^2 - 2)(a + b)$. -/
def doubleWellDiscreteDeriv (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (a ^ 2 + b ^ 2 - 2) * (a + b)

/-- Unfolding lemma for `doubleWellDiscreteDeriv`. -/
theorem doubleWellDiscreteDeriv_def (a b : ℝ) :
    doubleWellDiscreteDeriv a b = (1 / 4 : ℝ) * (a ^ 2 + b ^ 2 - 2) * (a + b) := rfl

/-- Exact algebraic difference quotient of `doubleWellDeriv`:
$\frac{W'(a) - W'(b)}{a - b} = a^2 + b^2 + a b - 1$. -/
def doubleWellDiscreteSecondDeriv (a b : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + a * b - 1

/-- Unfolding lemma for `doubleWellDiscreteSecondDeriv`. -/
theorem doubleWellDiscreteSecondDeriv_def (a b : ℝ) :
    doubleWellDiscreteSecondDeriv a b = a ^ 2 + b ^ 2 + a * b - 1 := rfl

/-- The double-well potential is nonnegative everywhere. -/
theorem doubleWell_nonneg (s : ℝ) : 0 ≤ doubleWell s := by
  rw [doubleWell_def]
  positivity

/-- The double-well potential equals $\frac{1}{4}(1 - s^2)^2$. -/
theorem doubleWell_eq_one_sub_sq (s : ℝ) : doubleWell s = (1 - s ^ 2) ^ 2 / 4 := by
  rw [doubleWell_def]
  ring

/-- The double-well potential vanishes precisely at $s = \pm 1$. -/
theorem doubleWell_eq_zero_iff (s : ℝ) : doubleWell s = 0 ↔ s = 1 ∨ s = -1 := by
  rw [doubleWell_def]
  constructor
  · intro h
    have hsq : (s ^ 2 - 1) ^ 2 = 0 := by linarith
    have h1 : s ^ 2 = 1 := by nlinarith [sq_eq_zero_iff.mp hsq]
    exact sq_eq_one_iff.mp h1
  · rintro (rfl | rfl) <;> norm_num

@[simp, grind =]
theorem doubleWell_one : doubleWell 1 = 0 := by
  rw [doubleWell_def]; norm_num

@[simp, grind =]
theorem doubleWell_neg_one : doubleWell (-1) = 0 := by
  rw [doubleWell_def]; norm_num

@[simp, grind =]
theorem doubleWellDeriv_one : doubleWellDeriv 1 = 0 := by
  rw [doubleWellDeriv_def]; norm_num

@[simp, grind =]
theorem doubleWellDeriv_neg_one : doubleWellDeriv (-1) = 0 := by
  rw [doubleWellDeriv_def]; norm_num

@[simp, grind =]
theorem doubleWellDeriv_zero : doubleWellDeriv 0 = 0 := by
  rw [doubleWellDeriv_def]; norm_num

/-- Exact product identity for `doubleWellDiscreteDeriv`. -/
theorem doubleWellDiscreteDeriv_mul_sub (a b : ℝ) :
    doubleWellDiscreteDeriv a b * (a - b) = doubleWell a - doubleWell b := by
  rw [doubleWellDiscreteDeriv_def, doubleWell_def, doubleWell_def]
  ring

/-- Symmetry of `doubleWellDiscreteDeriv`. -/
theorem doubleWellDiscreteDeriv_symm (a b : ℝ) :
    doubleWellDiscreteDeriv a b = doubleWellDiscreteDeriv b a := by
  rw [doubleWellDiscreteDeriv_def, doubleWellDiscreteDeriv_def]
  ring

/-- On the diagonal, `doubleWellDiscreteDeriv` recovers `doubleWellDeriv`. -/
@[simp, grind =]
theorem doubleWellDiscreteDeriv_diag (a : ℝ) :
    doubleWellDiscreteDeriv a a = doubleWellDeriv a := by
  rw [doubleWellDiscreteDeriv_def, doubleWellDeriv_def]
  ring

/-- Exact product identity for `doubleWellDiscreteSecondDeriv`. -/
theorem doubleWellDiscreteSecondDeriv_mul_sub (a b : ℝ) :
    doubleWellDiscreteSecondDeriv a b * (a - b) = doubleWellDeriv a - doubleWellDeriv b := by
  rw [doubleWellDiscreteSecondDeriv_def, doubleWellDeriv_def, doubleWellDeriv_def]
  ring

/-- Symmetry of `doubleWellDiscreteSecondDeriv`. -/
theorem doubleWellDiscreteSecondDeriv_symm (a b : ℝ) :
    doubleWellDiscreteSecondDeriv a b = doubleWellDiscreteSecondDeriv b a := by
  rw [doubleWellDiscreteSecondDeriv_def, doubleWellDiscreteSecondDeriv_def]
  ring

/-- On the diagonal, `doubleWellDiscreteSecondDeriv` recovers `doubleWellDeriv₂`. -/
@[simp, grind =]
theorem doubleWellDiscreteSecondDeriv_diag (a : ℝ) :
    doubleWellDiscreteSecondDeriv a a = doubleWellDeriv₂ a := by
  rw [doubleWellDiscreteSecondDeriv_def, doubleWellDeriv₂_def]
  ring

/-- Derivative of `doubleWell` is `doubleWellDeriv`. -/
theorem hasDerivAt_doubleWell (s : ℝ) : HasDerivAt doubleWell (doubleWellDeriv s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * s ^ (2 - 1)) s :=
    (hasDerivAt_pow 2 s).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 / 4)
      ((2 * (s ^ 2 - 1) ^ (2 - 1) * (2 * s ^ (2 - 1))) / 4) s :=
    (h1.pow 2).div_const 4
  exact h2.congr_deriv (by rw [doubleWellDeriv_def]; ring)

/-- Derivative of `doubleWellDeriv` is `doubleWellDeriv₂`. -/
theorem hasDerivAt_doubleWellDeriv (s : ℝ) :
    HasDerivAt doubleWellDeriv (doubleWellDeriv₂ s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * s ^ (2 - 1)) s :=
    (hasDerivAt_pow 2 s).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) * x)
      ((2 * s ^ (2 - 1)) * s + (s ^ 2 - 1) * 1) s :=
    h1.mul (hasDerivAt_id s)
  exact h2.congr_deriv (by rw [doubleWellDeriv₂_def]; ring)

/-- Smoothness of `doubleWell`. -/
theorem contDiff_doubleWell {k : WithTop ℕ∞} : ContDiff ℝ k doubleWell :=
  (((contDiff_id.pow 2).sub contDiff_const).pow 2).div_const 4

/-- Smoothness of `doubleWellDeriv`. -/
theorem contDiff_doubleWellDeriv {k : WithTop ℕ∞} : ContDiff ℝ k doubleWellDeriv :=
  ((contDiff_id.pow 2).sub contDiff_const).mul contDiff_id

/-- Smoothness of `doubleWellDeriv₂`. -/
theorem contDiff_doubleWellDeriv₂ {k : WithTop ℕ∞} : ContDiff ℝ k doubleWellDeriv₂ :=
  (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const

end DoubleWell

/-! ### Pairwise and Multi-Phase Lennard-Jones-Type Interaction Potentials -/

section InteractionPotentials

/-- Phase-space separation coordinate $d_1(a, b) = (a - 1)(b - 1)$. -/
def overlapDist (a b : ℝ) : ℝ :=
  (a - 1) * (b - 1)

/-- Unfolding lemma for `overlapDist`. -/
theorem overlapDist_def (a b : ℝ) : overlapDist a b = (a - 1) * (b - 1) := rfl

/-- Phase-space overlap coordinate $d_2(a, b) = (a + 1)(b + 1)$. -/
def overlapExtent (a b : ℝ) : ℝ :=
  (a + 1) * (b + 1)

/-- Unfolding lemma for `overlapExtent`. -/
theorem overlapExtent_def (a b : ℝ) : overlapExtent a b = (a + 1) * (b + 1) := rfl

/-- For phase values in $[-1, 1]$, the separation coordinate $d_1$ lies in $[0, 4]$. -/
theorem overlapDist_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : overlapDist a b ∈ Set.Icc (0 : ℝ) 4 := by
  rw [overlapDist_def]
  constructor
  · nlinarith [ha.1, ha.2, hb.1, hb.2]
  · nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- For phase values in $[-1, 1]$, the overlap coordinate $d_2$ lies in $[0, 4]$. -/
theorem overlapExtent_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : overlapExtent a b ∈ Set.Icc (0 : ℝ) 4 := by
  rw [overlapExtent_def]
  constructor
  · nlinarith [ha.1, ha.2, hb.1, hb.2]
  · nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- Two-phase Lennard-Jones-type interaction potential
$H_2(q_1, q_2; a, b) = q_1 (a + 1)^2 (b + 1)^2 - q_2 (a^2 - 1)^2 (b^2 - 1)^2$.
With $b = \phi_w$ and $(q_1, q_2) = (q_{w_1}, q_{w_2})$, this also gives the cell-wall
adhesion potential $f_w(\phi_i)$. -/
def pairInteraction (q₁ q₂ a b : ℝ) : ℝ :=
  q₁ * (a + 1) ^ 2 * (b + 1) ^ 2 - q₂ * (a ^ 2 - 1) ^ 2 * (b ^ 2 - 1) ^ 2

/-- Unfolding lemma for `pairInteraction`. -/
theorem pairInteraction_def (q₁ q₂ a b : ℝ) :
    pairInteraction q₁ q₂ a b =
      q₁ * (a + 1) ^ 2 * (b + 1) ^ 2 - q₂ * (a ^ 2 - 1) ^ 2 * (b ^ 2 - 1) ^ 2 := rfl

/-- Expression of `pairInteraction` in terms of `overlapDist` and `overlapExtent`:
$H_2(q_1, q_2; a, b) = (q_1 - q_2 d_1(a, b)^2) d_2(a, b)^2$. -/
theorem pairInteraction_eq_overlap (q₁ q₂ a b : ℝ) :
    pairInteraction q₁ q₂ a b =
      (q₁ - q₂ * overlapDist a b ^ 2) * overlapExtent a b ^ 2 := by
  rw [pairInteraction_def, overlapDist_def, overlapExtent_def]
  ring

/-- Symmetry of the pair interaction potential in its two phase arguments. -/
theorem pairInteraction_symm (q₁ q₂ a b : ℝ) :
    pairInteraction q₁ q₂ a b = pairInteraction q₁ q₂ b a := by
  rw [pairInteraction_def, pairInteraction_def]
  ring

/-- No interaction occurs when the first phase is purely extracellular ($a = -1$). -/
@[simp, grind =]
theorem pairInteraction_neg_one_left (q₁ q₂ b : ℝ) :
    pairInteraction q₁ q₂ (-1) b = 0 := by
  rw [pairInteraction_def]; ring

/-- No interaction occurs when the second phase is purely extracellular ($b = -1$). -/
@[simp, grind =]
theorem pairInteraction_neg_one_right (q₁ q₂ a : ℝ) :
    pairInteraction q₁ q₂ a (-1) = 0 := by
  rw [pairInteraction_def]; ring

/-- Under full overlap ($a = b = 1$), only the repulsive contribution $16 q_1$ remains. -/
@[simp, grind =]
theorem pairInteraction_one_one (q₁ q₂ : ℝ) :
    pairInteraction q₁ q₂ 1 1 = 16 * q₁ := by
  rw [pairInteraction_def]; ring

/-- At membrane contact ($a = b = 0$), the potential equals $q_1 - q_2$, which is negative
whenever the attractive coefficient exceeds the repulsive coefficient. -/
@[simp, grind =]
theorem pairInteraction_zero_zero (q₁ q₂ : ℝ) :
    pairInteraction q₁ q₂ 0 0 = q₁ - q₂ := by
  rw [pairInteraction_def]; ring

/-- Partial derivative of `pairInteraction q₁ q₂ a b` with respect to the first phase argument
$a$: $2 q_1 (a + 1)(b + 1)^2 - 4 q_2 (a^2 - 1) a (b^2 - 1)^2$. -/
def pairInteractionDeriv₁ (q₁ q₂ a b : ℝ) : ℝ :=
  2 * q₁ * (a + 1) * (b + 1) ^ 2 - 4 * q₂ * (a ^ 2 - 1) * a * (b ^ 2 - 1) ^ 2

/-- Unfolding lemma for `pairInteractionDeriv₁`. -/
theorem pairInteractionDeriv₁_def (q₁ q₂ a b : ℝ) :
    pairInteractionDeriv₁ q₁ q₂ a b =
      2 * q₁ * (a + 1) * (b + 1) ^ 2 - 4 * q₂ * (a ^ 2 - 1) * a * (b ^ 2 - 1) ^ 2 := by
  rfl

/-- Derivative of `pairInteraction q₁ q₂ · b` with respect to the first phase argument. -/
theorem hasDerivAt_pairInteraction_left (q₁ q₂ a b : ℝ) :
    HasDerivAt (fun s ↦ pairInteraction q₁ q₂ s b) (pairInteractionDeriv₁ q₁ q₂ a b) a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (a + 1) ^ (2 - 1) * 1) a :=
    ((hasDerivAt_id a).add_const 1).pow 2
  have h1' : HasDerivAt (fun s : ℝ ↦ q₁ * (s + 1) ^ 2 * (b + 1) ^ 2)
      (q₁ * (2 * (a + 1) ^ (2 - 1) * 1) * (b + 1) ^ 2) a :=
    (h1.const_mul q₁).mul_const ((b + 1) ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2)
      (2 * (a ^ 2 - 1) ^ (2 - 1) * (2 * a ^ (2 - 1))) a :=
    ((hasDerivAt_pow 2 a).sub_const 1).pow 2
  have h2' : HasDerivAt (fun s : ℝ ↦ q₂ * (s ^ 2 - 1) ^ 2 * (b ^ 2 - 1) ^ 2)
      (q₂ * (2 * (a ^ 2 - 1) ^ (2 - 1) * (2 * a ^ (2 - 1))) * (b ^ 2 - 1) ^ 2) a :=
    (h2.const_mul q₂).mul_const ((b ^ 2 - 1) ^ 2)
  exact (h1'.sub h2').congr_deriv (by rw [pairInteractionDeriv₁_def]; ring)

/-- Derivative of `pairInteraction q₁ q₂ a ·` with respect to the second phase argument. -/
theorem hasDerivAt_pairInteraction_right (q₁ q₂ a b : ℝ) :
    HasDerivAt (fun s ↦ pairInteraction q₁ q₂ a s) (pairInteractionDeriv₁ q₁ q₂ b a) b := by
  simpa only [pairInteraction_symm q₁ q₂ a] using hasDerivAt_pairInteraction_left q₁ q₂ b a

/-- Chain rule for `pairInteraction` along two differentiable scalar trajectories. -/
theorem hasDerivAt_pairInteraction_comp {q₁ q₂ t : ℝ} {φ₁ φ₂ : ℝ → ℝ} {φ₁' φ₂' : ℝ}
    (h₁ : HasDerivAt φ₁ φ₁' t) (h₂ : HasDerivAt φ₂ φ₂' t) :
    HasDerivAt (fun s ↦ pairInteraction q₁ q₂ (φ₁ s) (φ₂ s))
      (pairInteractionDeriv₁ q₁ q₂ (φ₁ t) (φ₂ t) * φ₁' +
        pairInteractionDeriv₁ q₁ q₂ (φ₂ t) (φ₁ t) * φ₂') t := by
  have ha1 : HasDerivAt (fun s ↦ (φ₁ s + 1) ^ 2) (2 * (φ₁ t + 1) ^ (2 - 1) * φ₁') t :=
    (h₁.add_const 1).pow 2
  have hb1 : HasDerivAt (fun s ↦ (φ₂ s + 1) ^ 2) (2 * (φ₂ t + 1) ^ (2 - 1) * φ₂') t :=
    (h₂.add_const 1).pow 2
  have ha2 : HasDerivAt (fun s ↦ (φ₁ s ^ 2 - 1) ^ 2)
      (2 * (φ₁ t ^ 2 - 1) ^ (2 - 1) * (2 * φ₁ t ^ (2 - 1) * φ₁')) t :=
    ((h₁.pow 2).sub_const 1).pow 2
  have hb2 : HasDerivAt (fun s ↦ (φ₂ s ^ 2 - 1) ^ 2)
      (2 * (φ₂ t ^ 2 - 1) ^ (2 - 1) * (2 * φ₂ t ^ (2 - 1) * φ₂')) t :=
    ((h₂.pow 2).sub_const 1).pow 2
  have hrep := (ha1.const_mul q₁).mul hb1
  have hatt := (ha2.const_mul q₂).mul hb2
  exact (hrep.sub hatt).congr_deriv
    (by rw [pairInteractionDeriv₁_def, pairInteractionDeriv₁_def]; ring)

/-- Exact algebraic difference quotient of `pairInteraction` in its first argument:
$\frac{H_2(q_1, q_2; a_1, b) - H_2(q_1, q_2; a_0, b)}{a_1 - a_0}$. -/
def pairInteractionDiscreteSlope (q₁ q₂ a₁ a₀ b : ℝ) : ℝ :=
  q₁ * (a₁ + a₀ + 2) * (b + 1) ^ 2 -
    q₂ * (a₁ + a₀) * (a₁ ^ 2 + a₀ ^ 2 - 2) * (b ^ 2 - 1) ^ 2

/-- Unfolding lemma for `pairInteractionDiscreteSlope`. -/
theorem pairInteractionDiscreteSlope_def (q₁ q₂ a₁ a₀ b : ℝ) :
    pairInteractionDiscreteSlope q₁ q₂ a₁ a₀ b =
      q₁ * (a₁ + a₀ + 2) * (b + 1) ^ 2 -
        q₂ * (a₁ + a₀) * (a₁ ^ 2 + a₀ ^ 2 - 2) * (b ^ 2 - 1) ^ 2 := rfl

/-- Exact product identity for `pairInteractionDiscreteSlope`. -/
theorem pairInteractionDiscreteSlope_mul_sub (q₁ q₂ a₁ a₀ b : ℝ) :
    pairInteractionDiscreteSlope q₁ q₂ a₁ a₀ b * (a₁ - a₀) =
      pairInteraction q₁ q₂ a₁ b - pairInteraction q₁ q₂ a₀ b := by
  rw [pairInteractionDiscreteSlope_def, pairInteraction_def, pairInteraction_def]
  ring

/-- On the diagonal $a_1 = a_0 = a$, `pairInteractionDiscreteSlope` recovers
`pairInteractionDeriv₁`. -/
@[simp, grind =]
theorem pairInteractionDiscreteSlope_diag (q₁ q₂ a b : ℝ) :
    pairInteractionDiscreteSlope q₁ q₂ a a b = pairInteractionDeriv₁ q₁ q₂ a b := by
  rw [pairInteractionDiscreteSlope_def, pairInteractionDeriv₁_def]
  ring

/-- Multi-phase interaction energy density
$H(q_1, q_2; \Phi) = \frac{1}{2} \sum_{i=1}^N \sum_{j \ne i} H_2(q_1, q_2; \phi_i, \phi_j)
= \sum_{i < j} H_2(q_1, q_2; \phi_i, \phi_j)$. -/
def multiInteraction {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairInteraction q₁ q₂ (φ i) (φ j)

/-- Unfolding lemma for `multiInteraction`. -/
theorem multiInteraction_def {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) :
    multiInteraction q₁ q₂ φ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairInteraction q₁ q₂ (φ i) (φ j) :=
  rfl

/-- Equivalence between the half-off-diagonal sum and the upper-triangular sum $\sum_{i < j}$. -/
theorem multiInteraction_eq_sum_lt {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) :
    multiInteraction q₁ q₂ φ =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then pairInteraction q₁ q₂ (φ i) (φ j) else 0 := by
  rw [multiInteraction_def]
  have hsplit : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, pairInteraction q₁ q₂ (φ i) (φ j) =
        (∑ j : Fin N, if i < j then pairInteraction q₁ q₂ (φ i) (φ j) else 0) +
        (∑ j : Fin N, if j < i then pairInteraction q₁ q₂ (φ i) (φ j) else 0) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne', not_lt.mpr hij.le]
    · simp
    · simp [hji, hji.ne, not_lt.mpr hji.le]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, if j < i then pairInteraction q₁ q₂ (φ i) (φ j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then pairInteraction q₁ q₂ (φ i) (φ j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, pairInteraction_symm]
  rw [hswap]
  ring

/-- Partial derivative $\frac{\partial H}{\partial \phi_i}
= \sum_{j \ne i} \partial_1 H_2(q_1, q_2; \phi_i, \phi_j)$ of the multi-phase interaction energy. -/
def multiInteractionPartial {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, pairInteractionDeriv₁ q₁ q₂ (φ i) (φ j)

/-- Unfolding lemma for `multiInteractionPartial`. -/
theorem multiInteractionPartial_def {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) (i : Fin N) :
    multiInteractionPartial q₁ q₂ φ i =
      ∑ j ∈ Finset.univ.erase i, pairInteractionDeriv₁ q₁ q₂ (φ i) (φ j) := rfl

/-- Chain rule for `multiInteraction` along a differentiable family of $N$ phase trajectories:
$\frac{d}{dt} H(\Phi(t)) = \sum_i \frac{\partial H}{\partial \phi_i}(\Phi(t)) \phi_i'(t)$. -/
theorem hasDerivAt_multiInteraction {N : ℕ} {q₁ q₂ t : ℝ} {φ : ℝ → Fin N → ℝ} {φ' : Fin N → ℝ}
    (hφ : ∀ i : Fin N, HasDerivAt (fun s ↦ φ s i) (φ' i) t) :
    HasDerivAt (fun s ↦ multiInteraction q₁ q₂ (φ s))
      (∑ i : Fin N, multiInteractionPartial q₁ q₂ (φ t) i * φ' i) t := by
  have hsum : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairInteraction q₁ q₂ (φ s i) (φ s j))
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (pairInteractionDeriv₁ q₁ q₂ (φ t i) (φ t j) * φ' i +
          pairInteractionDeriv₁ q₁ q₂ (φ t j) (φ t i) * φ' j)) t := by
    refine HasDerivAt.const_mul (1 / 2 : ℝ) ?_
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact hasDerivAt_pairInteraction_comp (hφ i) (hφ j)
  refine hsum.congr_deriv ?_
  simp_rw [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairInteractionDeriv₁ q₁ q₂ (φ t j) (φ t i) * φ' j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairInteractionDeriv₁ q₁ q₂ (φ t i) (φ t j) * φ' i := by
    have hrewrite : ∀ f : Fin N → Fin N → ℝ,
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then f i j else 0 := fun f ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.filter_ne', Finset.sum_filter]
    rw [hrewrite, hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j <;> simp [h, ne_comm]
  rw [hswap]
  simp_rw [multiInteractionPartial_def, Finset.sum_mul]
  ring

end InteractionPotentials

/-! ### Discrete Multi-Phase Interaction Slopes: Midpoint vs. Energy-Telescoping Forms -/

section DiscreteInteraction

/-- Cell-$i$ discrete interaction potential evaluated at `φ_eval i` against partner values
`φ_mid j` ($j \ne i$), matching $H_i^n$ and $H_i^{n+1}$ in the paper's midpoint scheme. -/
def discreteCellInteraction {N : ℕ} (q₁ q₂ : ℝ) (φ_eval φ_mid : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, pairInteraction q₁ q₂ (φ_eval i) (φ_mid j)

/-- Unfolding lemma for `discreteCellInteraction`. -/
theorem discreteCellInteraction_def {N : ℕ} (q₁ q₂ : ℝ) (φ_eval φ_mid : Fin N → ℝ) (i : Fin N) :
    discreteCellInteraction q₁ q₂ φ_eval φ_mid i =
      ∑ j ∈ Finset.univ.erase i, pairInteraction q₁ q₂ (φ_eval i) (φ_mid j) := rfl

/-- The paper's midpoint-evaluated discrete interaction difference quotient
$\frac{H_i^{n+1} - H_i^n}{\phi_i^{n+1} - \phi_i^n}$ with partner phases evaluated at
$\phi_j^{n+1/2} = (\phi_j^{n+1} + \phi_j^n)/2$. -/
def discreteMultiInteractionSlope {N : ℕ} (q₁ q₂ : ℝ) (φ_next φ_curr : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    pairInteractionDiscreteSlope q₁ q₂ (φ_next i) (φ_curr i) ((φ_next j + φ_curr j) / 2)

/-- Unfolding lemma for `discreteMultiInteractionSlope`. -/
theorem discreteMultiInteractionSlope_def {N : ℕ} (q₁ q₂ : ℝ) (φ_next φ_curr : Fin N → ℝ)
    (i : Fin N) :
    discreteMultiInteractionSlope q₁ q₂ φ_next φ_curr i =
      ∑ j ∈ Finset.univ.erase i,
        pairInteractionDiscreteSlope q₁ q₂ (φ_next i) (φ_curr i) ((φ_next j + φ_curr j) / 2) :=
  rfl

/-- Exact single-component difference identity for `discreteMultiInteractionSlope`. -/
theorem discreteMultiInteractionSlope_mul_sub {N : ℕ} (q₁ q₂ : ℝ) (φ_next φ_curr : Fin N → ℝ)
    (i : Fin N) :
    discreteMultiInteractionSlope q₁ q₂ φ_next φ_curr i * (φ_next i - φ_curr i) =
      discreteCellInteraction q₁ q₂ φ_next (fun j ↦ (φ_next j + φ_curr j) / 2) i -
        discreteCellInteraction q₁ q₂ φ_curr (fun j ↦ (φ_next j + φ_curr j) / 2) i := by
  rw [discreteMultiInteractionSlope_def, discreteCellInteraction_def, discreteCellInteraction_def,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairInteractionDiscreteSlope_mul_sub q₁ q₂ (φ_next i) (φ_curr i) ((φ_next j + φ_curr j) / 2)

/-- Energy-telescoping discrete multi-phase interaction slope obtained by averaging the
partner potential factors $\frac{1}{2}((b_1 + 1)^2 + (b_0 + 1)^2)$ and
$\frac{1}{2}((b_1^2 - 1)^2 + (b_0^2 - 1)^2)$ between time levels $n$ and $n+1$. -/
def telescopingMultiInteractionSlope {N : ℕ} (q₁ q₂ : ℝ) (φ_next φ_curr : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    (q₁ * (φ_next i + φ_curr i + 2) * (((φ_next j + 1) ^ 2 + (φ_curr j + 1) ^ 2) / 2) -
      q₂ * (φ_next i + φ_curr i) * (φ_next i ^ 2 + φ_curr i ^ 2 - 2) *
        (((φ_next j ^ 2 - 1) ^ 2 + (φ_curr j ^ 2 - 1) ^ 2) / 2))

/-- Unfolding lemma for `telescopingMultiInteractionSlope`. -/
theorem telescopingMultiInteractionSlope_def {N : ℕ} (q₁ q₂ : ℝ) (φ_next φ_curr : Fin N → ℝ)
    (i : Fin N) :
    telescopingMultiInteractionSlope q₁ q₂ φ_next φ_curr i =
      ∑ j ∈ Finset.univ.erase i,
        (q₁ * (φ_next i + φ_curr i + 2) * (((φ_next j + 1) ^ 2 + (φ_curr j + 1) ^ 2) / 2) -
          q₂ * (φ_next i + φ_curr i) * (φ_next i ^ 2 + φ_curr i ^ 2 - 2) *
            (((φ_next j ^ 2 - 1) ^ 2 + (φ_curr j ^ 2 - 1) ^ 2) / 2)) := rfl

/-- On the diagonal $\Phi^{n+1} = \Phi^n = \Phi$, `telescopingMultiInteractionSlope` agrees
with `multiInteractionPartial`. -/
@[simp, grind =]
theorem telescopingMultiInteractionSlope_diag {N : ℕ} (q₁ q₂ : ℝ) (φ : Fin N → ℝ) (i : Fin N) :
    telescopingMultiInteractionSlope q₁ q₂ φ φ i = multiInteractionPartial q₁ q₂ φ i := by
  rw [telescopingMultiInteractionSlope_def, multiInteractionPartial_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairInteractionDeriv₁_def]
  ring

/-- Exact discrete telescoping identity: summing `telescopingMultiInteractionSlope` against
$\phi_i^{n+1} - \phi_i^n$ equals the exact multi-phase interaction energy difference
$H(\Phi^{n+1}) - H(\Phi^n)$. -/
theorem sum_telescopingMultiInteractionSlope_mul_sub {N : ℕ} (q₁ q₂ : ℝ)
    (φ_next φ_curr : Fin N → ℝ) :
    ∑ i : Fin N, telescopingMultiInteractionSlope q₁ q₂ φ_next φ_curr i * (φ_next i - φ_curr i) =
      multiInteraction q₁ q₂ φ_next - multiInteraction q₁ q₂ φ_curr := by
  have hterm : ∀ i j : Fin N,
      (q₁ * (φ_next i + φ_curr i + 2) * (((φ_next j + 1) ^ 2 + (φ_curr j + 1) ^ 2) / 2) -
        q₂ * (φ_next i + φ_curr i) * (φ_next i ^ 2 + φ_curr i ^ 2 - 2) *
          (((φ_next j ^ 2 - 1) ^ 2 + (φ_curr j ^ 2 - 1) ^ 2) / 2)) * (φ_next i - φ_curr i) =
      (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_next j) -
          pairInteraction q₁ q₂ (φ_curr i) (φ_curr j)) +
        (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_curr j) -
          pairInteraction q₁ q₂ (φ_curr i) (φ_next j)) := fun i j ↦ by
    rw [pairInteraction_def, pairInteraction_def, pairInteraction_def, pairInteraction_def]
    ring
  simp_rw [telescopingMultiInteractionSlope_def, Finset.sum_mul, hterm, Finset.sum_add_distrib]
  have hskew :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_curr j) -
          pairInteraction q₁ q₂ (φ_curr i) (φ_next j))) = 0 := by
    have hrewrite : ∀ f : Fin N → Fin N → ℝ,
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then f i j else 0 := fun f ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.filter_ne', Finset.sum_filter]
    set S := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_curr j) -
        pairInteraction q₁ q₂ (φ_curr i) (φ_next j))
    have hneg : S = -S := by
      calc S = ∑ i : Fin N, ∑ j : Fin N,
            if j ≠ i then (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_curr j) -
              pairInteraction q₁ q₂ (φ_curr i) (φ_next j)) else 0 := hrewrite _
        _ = ∑ j : Fin N, ∑ i : Fin N,
            if j ≠ i then (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next i) (φ_curr j) -
              pairInteraction q₁ q₂ (φ_curr i) (φ_next j)) else 0 := Finset.sum_comm
        _ = ∑ j : Fin N, ∑ i : Fin N,
            -(if i ≠ j then (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next j) (φ_curr i) -
              pairInteraction q₁ q₂ (φ_curr j) (φ_next i)) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : i = j
          · simp [h]
          · have hji : j ≠ i := Ne.symm h
            rw [ite_eq_left (fun hc ↦ (hji hc).elim), ite_eq_left (fun hc ↦ (h hc).elim),
              pairInteraction_symm q₁ q₂ (φ_next i) (φ_curr j),
              pairInteraction_symm q₁ q₂ (φ_curr i) (φ_next j)]
            ring
        _ = -∑ j : Fin N, ∑ i : Fin N,
            if i ≠ j then (1 / 2 : ℝ) * (pairInteraction q₁ q₂ (φ_next j) (φ_curr i) -
              pairInteraction q₁ q₂ (φ_curr j) (φ_next i)) else 0 := by
          simp_rw [Finset.sum_neg_distrib]
        _ = -S := by rw [← hrewrite]
    linarith
  rw [hskew, add_zero, multiInteraction_def, multiInteraction_def]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Counterexample demonstrating that summing the midpoint-evaluated discrete slope
`discreteMultiInteractionSlope` against $\phi_i^{n+1} - \phi_i^n$ fails to equal the
true multi-phase interaction energy difference $H(\Phi^{n+1}) - H(\Phi^n)$ (and also fails
to equal twice that difference) for $N = 2$ with physical phase values in $[-1, 1]$. -/
theorem discreteMultiInteraction_midpoint_sum_ne :
    let φ₀ : Fin 2 → ℝ := ![0, 0]
    let φ₁ : Fin 2 → ℝ := ![1, 1]
    (∀ i, φ₀ i ∈ Set.Icc (-1 : ℝ) 1 ∧ φ₁ i ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∑ i : Fin 2, discreteMultiInteractionSlope 1 0 φ₁ φ₀ i * (φ₁ i - φ₀ i)) = 27 / 2 ∧
    multiInteraction 1 0 φ₁ - multiInteraction 1 0 φ₀ = 15 ∧
    (∑ i : Fin 2, discreteMultiInteractionSlope 1 0 φ₁ φ₀ i * (φ₁ i - φ₀ i)) ≠
      multiInteraction 1 0 φ₁ - multiInteraction 1 0 φ₀ := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · simp only [Fin.sum_univ_two, discreteMultiInteractionSlope_def,
      pairInteractionDiscreteSlope_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_erase_eq_sub, Finset.mem_univ]
    norm_num
  · simp only [multiInteraction_def, Fin.sum_univ_two, pairInteraction_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_erase_eq_sub, Finset.mem_univ]
    norm_num
  · simp only [Fin.sum_univ_two, discreteMultiInteractionSlope_def,
      pairInteractionDiscreteSlope_def, multiInteraction_def, pairInteraction_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_erase_eq_sub, Finset.mem_univ]
    norm_num

end DiscreteInteraction

end Papers.arxiv_2205_07190
