module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00106.Regularity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Critical-Point Counterexample with Constant Convection and Source Repair

This module formalizes the explicit critical-point counterexample to the strong comparison
principle for one-dimensional degenerate $p$-Laplacian problems ($p > 2$) with constant negative
convection velocity $b < 0$ and zero reaction $\varphi \equiv 0$, together with verified
counterexamples and sharp repairs for two source-paper discrepancies under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».girgSwitchPoint`, `Papers.«arxiv-2202.00106».girgDrift`:
  the switching point $x_{\mathrm{s}} = 1 - 3 / 2^{p/(p-1)} \in (-1/2, 1/4)$ and constant
  convection velocity $b = -(3/2)^{1-p} ((p-2)/(p-1))^{1-p} < 0$.
* `Papers.«arxiv-2202.00106».girgU`, `Papers.«arxiv-2202.00106».girgV`:
  the explicit $C^1([-1, 1])$ Dirichlet profiles coinciding on $(-1, -1/2]$ with common interior
  critical point $u'(-1/2) = v'(-1/2) = 0$ and satisfying $u < v$ on $(-1/2, 1)$.
* `Papers.«arxiv-2202.00106».girgSourceFPrinted`, `Papers.«arxiv-2202.00106».girgSourceGPrinted`,
  `Papers.«arxiv-2202.00106».girgSourceF`, `Papers.«arxiv-2202.00106».girgSourceG`:
  the printed and repaired piecewise right-hand side source functions in $L^\infty(-1, 1)$.
* `Papers.«arxiv-2202.00106».girgSwitchPoint_mem_Ioo`,
  `Papers.«arxiv-2202.00106».girgSwitchPoint_neg_iff`,
  `Papers.«arxiv-2202.00106».girgSwitchPoint_pos_at_five_halves`:
  universal interval bounds $x_{\mathrm{s}} \in (-1/2, 1/4) \subset (-1/2, 1)$ for all $p > 2$
  and exact negativity threshold $x_{\mathrm{s}} < 0 \iff \log 3 / \log(3/2) < p$.
* `Papers.«arxiv-2202.00106».girg_printed_source_not_weak_solution`:
  disproof of the weak-solution property for the printed sources for every $p > 2$.
* `Papers.«arxiv-2202.00106».example_3_6_girg_counterexample`:
  complete verification of the repaired constant-convection counterexample to the strong
  comparison principle for all $p > 2$.

## Source correspondence

* Example `\label{exam-SCP-Girg}`, Figure `\label{fig:counterexample}`, profile definitions
  `\eqref{def_u}` and `\eqref{def_v}`, comparison sets `\eqref{e:x_0<x_0+delta}`, and interval
  partition `\eqref{e:partition}` in `arXiv:2202.00106v1` (§3.2, lines 2108–2350).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Explicit profiles, drift, switching point, and source functions -/

/-- Switching point $x_{\mathrm{s}} = 1 - 3 / 2^{p/(p-1)}$ separating the flat plateau and right
power-law branch of `girgV`. -/
noncomputable def girgSwitchPoint (p : ℝ) : ℝ :=
  1 - 3 / (2 : ℝ) ^ (p / (p - 1))

theorem girgSwitchPoint_def :
    girgSwitchPoint = fun p ↦ 1 - 3 / (2 : ℝ) ^ (p / (p - 1)) := by rfl

@[simp]
theorem girgSwitchPoint_apply (p : ℝ) :
    girgSwitchPoint p = 1 - 3 / (2 : ℝ) ^ (p / (p - 1)) := by rfl

/-- Constant negative convection velocity
$b = -(3/2)^{1-p} ((p-2)/(p-1))^{1-p}$ for the critical-point counterexample. -/
noncomputable def girgDrift (p : ℝ) : ℝ :=
  -((3 / 2 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p))

theorem girgDrift_def :
    girgDrift = fun p ↦ -((3 / 2 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p)) := by rfl

@[simp]
theorem girgDrift_apply (p : ℝ) :
    girgDrift p = -((3 / 2 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p)) := by rfl

/-- Lower explicit Dirichlet solution profile $u$ with quadratic branch on $[-1, -1/2)$ and
power-law decay on $[-1/2, 1]$. -/
noncomputable def girgU (p x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * x * (x + 1)
  else 1 - (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * x + 1) ^ ((p - 1) / (p - 2))

theorem girgU_def :
    girgU = fun p x ↦
      if x < -1 / 2 then -4 * x * (x + 1)
      else 1 - (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * x + 1) ^ ((p - 1) / (p - 2)) := by rfl

@[simp]
theorem girgU_apply (p x : ℝ) :
    girgU p x =
      if x < -1 / 2 then -4 * x * (x + 1)
      else 1 - (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * x + 1) ^ ((p - 1) / (p - 2)) := by rfl

/-- Upper explicit Dirichlet solution profile $v$ coinciding with `girgU` on $[-1, -1/2)$,
constant equal to $1$ on $[-1/2, x_{\mathrm{s}}]$, and decaying on $(x_{\mathrm{s}}, 1]$. -/
noncomputable def girgV (p x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * x * (x + 1)
  else if x ≤ girgSwitchPoint p then 1
  else 1 - (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
    (x - girgSwitchPoint p) ^ ((p - 1) / (p - 2))

theorem girgV_def :
    girgV = fun p x ↦
      if x < -1 / 2 then -4 * x * (x + 1)
      else if x ≤ girgSwitchPoint p then 1
      else 1 - (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
        (x - girgSwitchPoint p) ^ ((p - 1) / (p - 2)) := by rfl

@[simp]
theorem girgV_apply (p x : ℝ) :
    girgV p x =
      if x < -1 / 2 then -4 * x * (x + 1)
      else if x ≤ girgSwitchPoint p then 1
      else 1 - (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
        (x - girgSwitchPoint p) ^ ((p - 1) / (p - 2)) := by rfl

/-- Lower source formula as printed in the source text, with coefficient $12$ in place of
$4 \cdot 3^{1-p}$ on $(-1, -1/2)$. -/
noncomputable def girgSourceFPrinted (p x : ℝ) : ℝ :=
  if x < -1 / 2 then
    (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
      12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
  else 0

theorem girgSourceFPrinted_def :
    girgSourceFPrinted = fun p x ↦
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else 0 := by rfl

@[simp]
theorem girgSourceFPrinted_apply (p x : ℝ) :
    girgSourceFPrinted p x =
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else 0 := by rfl

/-- Upper source formula as printed in the source text, with coefficient $12$ in place of
$4 \cdot 3^{1-p}$ on $(-1, -1/2)$. -/
noncomputable def girgSourceGPrinted (p x : ℝ) : ℝ :=
  if x < -1 / 2 then
    (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
      12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
  else if x ≤ girgSwitchPoint p then 0
  else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
    ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2))

theorem girgSourceGPrinted_def :
    girgSourceGPrinted = fun p x ↦
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by rfl

@[simp]
theorem girgSourceGPrinted_apply (p x : ℝ) :
    girgSourceGPrinted p x =
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          12 * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by rfl

/-- Repaired lower source function $f \in L^\infty(-1, 1)$ matching
$-(|u'|^{p-2} u')' - b u'$ for `girgU` and `girgDrift`. -/
noncomputable def girgSourceF (p x : ℝ) : ℝ :=
  if x < -1 / 2 then
    (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
      4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
  else 0

theorem girgSourceF_def :
    girgSourceF = fun p x ↦
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else 0 := by rfl

@[simp]
theorem girgSourceF_apply (p x : ℝ) :
    girgSourceF p x =
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else 0 := by rfl

/-- Repaired upper source function $g \in L^\infty(-1, 1)$ matching
$-(|v'|^{p-2} v')' - b v'$ for `girgV` and `girgDrift`. -/
noncomputable def girgSourceG (p x : ℝ) : ℝ :=
  if x < -1 / 2 then
    (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
      4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
  else if x ≤ girgSwitchPoint p then 0
  else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
    ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2))

theorem girgSourceG_def :
    girgSourceG = fun p x ↦
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by rfl

@[simp]
theorem girgSourceG_apply (p x : ℝ) :
    girgSourceG p x =
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by rfl

/-! ### Switching-point bounds, sign threshold, and drift monotonicity -/

private lemma conj_exp_mem_Ioo {p : ℝ} (hp : 2 < p) :
    1 < p / (p - 1) ∧ p / (p - 1) < 2 := by
  have hp1 : 0 < p - 1 := by linarith
  exact ⟨(one_lt_div hp1).mpr (by linarith), (div_lt_iff₀ hp1).mpr (by linarith)⟩

private lemma two_lt_two_rpow_conj {p : ℝ} (hp : 2 < p) :
    2 < (2 : ℝ) ^ (p / (p - 1)) ∧ (2 : ℝ) ^ (p / (p - 1)) < 4 := by
  obtain ⟨h1, h2⟩ := conj_exp_mem_Ioo hp
  refine ⟨?_, ?_⟩
  · simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
  · calc
      (2 : ℝ) ^ (p / (p - 1)) < (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two h2
      _ = 4 := by norm_num

/-- Sharp two-sided bounds $-1/2 < x_{\mathrm{s}} < 1/4$ for the switching point when $p > 2$. -/
theorem girgSwitchPoint_bounds {p : ℝ} (hp : 2 < p) :
    -1 / 2 < girgSwitchPoint p ∧ girgSwitchPoint p < 1 / 4 := by
  obtain ⟨hlow, hhigh⟩ := two_lt_two_rpow_conj hp
  have hpos : 0 < (2 : ℝ) ^ (p / (p - 1)) := by linarith
  rw [girgSwitchPoint_apply]
  have hd1 : 3 / (2 : ℝ) ^ (p / (p - 1)) < 3 / 2 :=
    (div_lt_div_iff₀ hpos two_pos).mpr (by linarith)
  have hd2 : 3 / 4 < 3 / (2 : ℝ) ^ (p / (p - 1)) :=
    (div_lt_div_iff₀ (by norm_num) hpos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- For every $p > 2$, the switching point lies strictly inside $(-1/2, 1)$. -/
theorem girgSwitchPoint_mem_Ioo {p : ℝ} (hp : 2 < p) :
    girgSwitchPoint p ∈ Set.Ioo (-1 / 2) 1 := by
  obtain ⟨h1, h2⟩ := girgSwitchPoint_bounds hp
  exact ⟨h1, by linarith⟩

/-- Exact sign threshold for $x_{\mathrm{s}}$ when $p > 2$: $x_{\mathrm{s}} < 0$ holds if and
only if $\log 3 / \log(3/2) < p$. -/
theorem girgSwitchPoint_neg_iff {p : ℝ} (hp : 2 < p) :
    girgSwitchPoint p < 0 ↔ Real.log 3 / Real.log (3 / 2) < p := by
  have hp1 : 0 < p - 1 := by linarith
  have hpow_pos : 0 < (2 : ℝ) ^ (p / (p - 1)) := Real.rpow_pos_of_pos two_pos _
  have hlog32_eq : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [girgSwitchPoint_apply, sub_neg, one_lt_div hpow_pos,
    Real.rpow_lt_iff_lt_log two_pos (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ hp1,
    div_lt_iff₀ hlog32_pos, hlog32_eq]
  constructor <;> intro h <;> linarith

/-- At $p = 4$, the switching point lies in $(-1/2, 0)$. -/
theorem girgSwitchPoint_four_mem_Ioo : girgSwitchPoint 4 ∈ Set.Ioo (-1 / 2) 0 := by
  refine ⟨(girgSwitchPoint_bounds (by norm_num)).1, ?_⟩
  rw [girgSwitchPoint_apply, sub_neg, one_lt_div (Real.rpow_pos_of_pos two_pos _)]
  by_contra hle
  push Not at hle
  have hpow := Real.rpow_le_rpow (by norm_num) hle (by norm_num : (0 : ℝ) ≤ 3)
  rw [← Real.rpow_mul zero_le_two] at hpow
  norm_num at hpow

/-- Counterexample at $p = 5/2 > 2$ showing $x_{\mathrm{s}}(5/2) > 0$, so $x_{\mathrm{s}}$ does
not lie in $(-1/2, 0)$ for all $p > 2$. -/
theorem girgSwitchPoint_pos_at_five_halves : 0 < girgSwitchPoint (5 / 2) := by
  rw [girgSwitchPoint_apply, sub_pos, div_lt_one (Real.rpow_pos_of_pos two_pos _)]
  by_contra hle
  push Not at hle
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hle (by norm_num : (0 : ℝ) ≤ 3)
  rw [← Real.rpow_mul zero_le_two] at hpow
  norm_num at hpow

/-- At $p = 5/2 > 2$, the switching point does not belong to $(-1/2, 0)$. -/
theorem girgSwitchPoint_five_halves_notMem_Ioo :
    girgSwitchPoint (5 / 2) ∉ Set.Ioo (-1 / 2) 0 := by
  intro h
  linarith [h.2, girgSwitchPoint_pos_at_five_halves]

/-- Strict negativity of the constant convection velocity $b$ for $p > 2$. -/
theorem girgDrift_neg {p : ℝ} (hp : 2 < p) : girgDrift p < 0 := by
  rw [girgDrift_apply, neg_lt_zero]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)

/-- Structural monotonicity hypothesis `HypothesisM` holds for constant drift `girgDrift p` and
vanishing reaction. -/
theorem hypothesisM_girgDrift (p : ℝ) :
    HypothesisM (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) :=
  hypothesisM_const_zero (girgDrift p)

/-! ### Piecewise gluing, $C^1$ regularity, boundary values, and derivatives -/

private lemma continuous_of_eqOn_Iic_Ici {x₀ : ℝ} {h f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Iic x₀)) (hg : ContinuousOn g (Set.Ici x₀))
    (heq_f : Set.EqOn h f (Set.Iic x₀)) (heq_g : Set.EqOn h g (Set.Ici x₀)) :
    Continuous h := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := x₀)]
  exact (hf.congr heq_f).union_of_isClosed (hg.congr heq_g) isClosed_Iic isClosed_Ici

private lemma hasDerivAt_of_eqOn_Iic_Ici {x₀ : ℝ} {h f g d : ℝ → ℝ}
    (hf : ∀ x ≤ x₀, HasDerivAt f (d x) x) (hg : ∀ x ≥ x₀, HasDerivAt g (d x) x)
    (heq_f : Set.EqOn h f (Set.Iic x₀)) (heq_g : Set.EqOn h g (Set.Ici x₀)) (x : ℝ) :
    HasDerivAt h (d x) x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact (hf x hlt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ heq_f hy.le)
  · have h1 : HasDerivWithinAt h (d x) (Set.Iic x) x :=
      (hf x le_rfl).hasDerivWithinAt.congr heq_f (heq_f le_rfl)
    have h2 : HasDerivWithinAt h (d x) (Set.Ici x) x :=
      (hg x le_rfl).hasDerivWithinAt.congr heq_g (heq_g le_rfl)
    simpa [Set.Iic_union_Ici] using h1.union h2
  · exact (hg x hgt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ heq_g hy.le)

private noncomputable def girgUDeriv (p x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * (2 * x + 1)
  else -2 * ((p - 1) / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
    (2 * x + 1) ^ (1 / (p - 2))

private noncomputable def girgVPlateau (x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * x * (x + 1) else 1

private noncomputable def girgVPlateauDeriv (x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * (2 * x + 1) else 0

private noncomputable def girgVDeriv (p x : ℝ) : ℝ :=
  if x < -1 / 2 then -4 * (2 * x + 1)
  else if x ≤ girgSwitchPoint p then 0
  else -((p - 1) / (p - 2)) * (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
    (x - girgSwitchPoint p) ^ (1 / (p - 2))

private lemma hasDerivAt_quad (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -4 * t * (t + 1)) (-4 * (2 * x + 1)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (-4 * t) * (t + 1))
      ((-4 * 1) * (x + 1) + (-4 * x) * 1) x :=
    ((hasDerivAt_id x).const_mul (-4)).mul ((hasDerivAt_id x).add_const 1)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_girgU_all {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (girgU p) (girgUDeriv p x) x := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα : 1 ≤ (p - 1) / (p - 2) := (one_le_div hp2).mpr (by linarith)
  have hexp_sub : (p - 1) / (p - 2) - 1 = 1 / (p - 2) := by field_simp; ring
  refine hasDerivAt_of_eqOn_Iic_Ici (x₀ := -1 / 2)
    (f := fun t ↦ -4 * t * (t + 1))
    (g := fun t ↦ 1 - (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * t + 1) ^ ((p - 1) / (p - 2)))
    (d := girgUDeriv p) ?_ ?_ ?_ ?_ x
  · intro t ht
    dsimp only [girgUDeriv]
    split_ifs with hlt
    · exact hasDerivAt_quad t
    · have ht_eq : t = -1 / 2 := by linarith
      subst ht_eq
      refine (hasDerivAt_quad (-1 / 2)).congr_deriv ?_
      rw [show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num,
        Real.zero_rpow (one_div_ne_zero hp2.ne')]
      ring
  · intro t ht
    dsimp only [girgUDeriv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t :=
      (((hasDerivAt_id t).const_mul 2).add_const 1).congr_deriv (by norm_num)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((p - 1) / (p - 2)))
        (((p - 1) / (p - 2)) * (2 * t + 1) ^ (1 / (p - 2))) (2 * t + 1) := by
      rw [← hexp_sub]
      exact Real.hasDerivAt_rpow_const (Or.inr hα)
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ 1 - (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * s + 1) ^ ((p - 1) / (p - 2)))
        (0 - (3 : ℝ) ^ ((1 - p) / (p - 2)) *
          (((p - 1) / (p - 2)) * (2 * t + 1) ^ (1 / (p - 2)) * 2)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub
        ((hrpow.comp t hlin).const_mul ((3 : ℝ) ^ ((1 - p) / (p - 2))))
    exact hcomp.congr_deriv (by ring)
  · intro t (ht : t ≤ -1 / 2)
    rw [girgU_apply]
    split_ifs with hlt
    · rfl
    · have ht_eq : t = -1 / 2 := by linarith
      subst ht_eq
      rw [show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num,
        Real.zero_rpow (by positivity)]
      norm_num
  · intro t (ht : -1 / 2 ≤ t)
    rw [girgU_apply, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]

private lemma continuous_girgUDeriv {p : ℝ} (hp : 2 < p) : Continuous (girgUDeriv p) := by
  have hp2 : 0 < p - 2 := by linarith
  refine continuous_of_eqOn_Iic_Ici (x₀ := -1 / 2)
    (f := fun t ↦ -4 * (2 * t + 1))
    (g := fun t ↦ -2 * ((p - 1) / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
      (2 * t + 1) ^ (1 / (p - 2)))
    (continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
    (continuous_const.mul (((continuous_const.mul continuous_id).add
      continuous_const).rpow_const fun _ ↦ Or.inr (by positivity))).continuousOn ?_ ?_
  · intro t (ht : t ≤ -1 / 2)
    dsimp only [girgUDeriv]
    split_ifs with hlt
    · rfl
    · have ht_eq : t = -1 / 2 := by linarith
      subst ht_eq
      rw [show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num,
        Real.zero_rpow (one_div_ne_zero hp2.ne')]
      norm_num
  · intro t (ht : -1 / 2 ≤ t)
    dsimp only [girgUDeriv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]

private lemma hasDerivAt_girgVPlateau (x : ℝ) :
    HasDerivAt girgVPlateau (girgVPlateauDeriv x) x := by
  refine hasDerivAt_of_eqOn_Iic_Ici (x₀ := -1 / 2)
    (f := fun t ↦ -4 * t * (t + 1)) (g := fun _ ↦ 1) (d := girgVPlateauDeriv) ?_ ?_ ?_ ?_ x
  · intro t ht
    dsimp only [girgVPlateauDeriv]
    split_ifs with hlt
    · exact hasDerivAt_quad t
    · have ht_eq : t = -1 / 2 := by linarith
      subst ht_eq
      exact (hasDerivAt_quad (-1 / 2)).congr_deriv (by norm_num)
  · intro t ht
    dsimp only [girgVPlateauDeriv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]
    exact hasDerivAt_const t 1
  · intro t (ht : t ≤ -1 / 2)
    dsimp only [girgVPlateau]
    split_ifs with hlt
    · rfl
    · have ht_eq : t = -1 / 2 := by linarith
      subst ht_eq
      norm_num
  · intro t (ht : -1 / 2 ≤ t)
    dsimp only [girgVPlateau]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]

private lemma hasDerivAt_girgV_all {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (girgV p) (girgVDeriv p x) x := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  have hα : 1 ≤ (p - 1) / (p - 2) := (one_le_div hp2).mpr (by linarith)
  have hexp_sub : (p - 1) / (p - 2) - 1 = 1 / (p - 2) := by field_simp; ring
  refine hasDerivAt_of_eqOn_Iic_Ici (x₀ := girgSwitchPoint p)
    (f := girgVPlateau)
    (g := fun t ↦ 1 - (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
      (t - girgSwitchPoint p) ^ ((p - 1) / (p - 2)))
    (d := girgVDeriv p) ?_ ?_ ?_ ?_ x
  · intro t ht
    have hd : girgVDeriv p t = girgVPlateauDeriv t := by
      dsimp only [girgVDeriv, girgVPlateauDeriv]
      split_ifs <;> rfl
    rw [hd]
    exact hasDerivAt_girgVPlateau t
  · intro t (ht : girgSwitchPoint p ≤ t)
    have hnotlt : ¬ t < -1 / 2 := not_lt.mpr (hxs.le.trans ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ s - girgSwitchPoint p) 1 t :=
      (hasDerivAt_id t).sub_const (girgSwitchPoint p)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((p - 1) / (p - 2)))
        (((p - 1) / (p - 2)) * (t - girgSwitchPoint p) ^ (1 / (p - 2)))
        (t - girgSwitchPoint p) := by
      rw [← hexp_sub]
      exact Real.hasDerivAt_rpow_const (Or.inr hα)
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ 1 - (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
          (s - girgSwitchPoint p) ^ ((p - 1) / (p - 2)))
        (0 - ((2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2))) *
          (((p - 1) / (p - 2)) * (t - girgSwitchPoint p) ^ (1 / (p - 2)) * 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub
        ((hrpow.comp t hlin).const_mul
          ((2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2))))
    dsimp only [girgVDeriv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt)]
    split_ifs with hle
    · have ht_eq : t = girgSwitchPoint p := le_antisymm hle ht
      subst ht_eq
      refine hcomp.congr_deriv ?_
      rw [sub_self, Real.zero_rpow (one_div_ne_zero hp2.ne')]
      ring
    · exact hcomp.congr_deriv (by ring)
  · intro t (ht : t ≤ girgSwitchPoint p)
    rw [girgV_apply]
    dsimp only [girgVPlateau]
    split_ifs <;> rfl
  · intro t (ht : girgSwitchPoint p ≤ t)
    have hnotlt : ¬ t < -1 / 2 := not_lt.mpr (hxs.le.trans ht)
    rw [girgV_apply, ite_eq_right_of_eq_false _ _ (eq_false hnotlt)]
    split_ifs with hle
    · have ht_eq : t = girgSwitchPoint p := le_antisymm hle ht
      subst ht_eq
      dsimp only
      rw [sub_self, Real.zero_rpow (by positivity)]
      ring
    · rfl

private lemma continuous_girgVDeriv {p : ℝ} (hp : 2 < p) : Continuous (girgVDeriv p) := by
  have hp2 : 0 < p - 2 := by linarith
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  have hplat : Continuous girgVPlateauDeriv := by
    refine continuous_of_eqOn_Iic_Ici (x₀ := -1 / 2)
      (f := fun t ↦ -4 * (2 * t + 1)) (g := fun _ ↦ 0)
      (continuous_const.mul ((continuous_const.mul continuous_id).add
        continuous_const)).continuousOn continuousOn_const ?_ ?_
    · intro t (ht : t ≤ -1 / 2)
      dsimp only [girgVPlateauDeriv]
      split_ifs with hlt
      · rfl
      · have ht_eq : t = -1 / 2 := by linarith
        subst ht_eq
        norm_num
    · intro t (ht : -1 / 2 ≤ t)
      dsimp only [girgVPlateauDeriv]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht))]
  refine continuous_of_eqOn_Iic_Ici (x₀ := girgSwitchPoint p)
    (f := girgVPlateauDeriv)
    (g := fun t ↦ -((p - 1) / (p - 2)) * (2 : ℝ) ^ (p / (p - 2)) *
      (3 : ℝ) ^ ((1 - p) / (p - 2)) * (t - girgSwitchPoint p) ^ (1 / (p - 2)))
    hplat.continuousOn
    (continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ ↦ Or.inr (by positivity))).continuousOn ?_ ?_
  · intro t (ht : t ≤ girgSwitchPoint p)
    dsimp only [girgVDeriv, girgVPlateauDeriv]
    split_ifs <;> rfl
  · intro t (ht : girgSwitchPoint p ≤ t)
    have hnotlt : ¬ t < -1 / 2 := not_lt.mpr (hxs.le.trans ht)
    dsimp only [girgVDeriv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt)]
    split_ifs with hle
    · have ht_eq : t = girgSwitchPoint p := le_antisymm hle ht
      subst ht_eq
      rw [sub_self, Real.zero_rpow (one_div_ne_zero hp2.ne')]
      ring
    · rfl

/-- Continuous differentiability $u \in C^1([-1, 1])$ of `girgU p` for $p > 2$. -/
theorem contDiffOn_girgU {p : ℝ} (hp : 2 < p) :
    ContDiffOn ℝ 1 (girgU p) (Set.Icc (-1) 1) := by
  have hc1 : ContDiff ℝ 1 (girgU p) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_girgU_all hp x).differentiableAt,
      (funext fun x ↦ (hasDerivAt_girgU_all hp x).deriv) ▸ continuous_girgUDeriv hp⟩
  exact hc1.contDiffOn

/-- Continuous differentiability $v \in C^1([-1, 1])$ of `girgV p` for $p > 2$. -/
theorem contDiffOn_girgV {p : ℝ} (hp : 2 < p) :
    ContDiffOn ℝ 1 (girgV p) (Set.Icc (-1) 1) := by
  have hc1 : ContDiff ℝ 1 (girgV p) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_girgV_all hp x).differentiableAt,
      (funext fun x ↦ (hasDerivAt_girgV_all hp x).deriv) ▸ continuous_girgVDeriv hp⟩
  exact hc1.contDiffOn

/-- Homogeneous left boundary value $u(-1) = 0$. -/
theorem girgU_neg_one (p : ℝ) : girgU p (-1) = 0 := by
  rw [girgU_apply, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num))]
  norm_num

/-- Homogeneous right boundary value $u(1) = 0$ for $p > 2$. -/
theorem girgU_one {p : ℝ} (hp : 2 < p) : girgU p 1 = 0 := by
  have hp2 : p - 2 ≠ 0 := by linarith
  rw [girgU_apply, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num))]
  rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show (1 - p) / (p - 2) + (p - 1) / (p - 2) = 0 by field_simp; ring,
    Real.rpow_zero, sub_self]

/-- Homogeneous left boundary value $v(-1) = 0$. -/
theorem girgV_neg_one (p : ℝ) : girgV p (-1) = 0 := by
  rw [girgV_apply, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num))]
  norm_num

/-- Homogeneous right boundary value $v(1) = 0$ for $p > 2$. -/
theorem girgV_one {p : ℝ} (hp : 2 < p) : girgV p 1 = 0 := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hxs_lt : girgSwitchPoint p < 1 := (girgSwitchPoint_mem_Ioo hp).2
  rw [girgV_apply, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hxs_lt))]
  have hdiff : 1 - girgSwitchPoint p = 3 * (2 : ℝ) ^ (-(p / (p - 1))) := by
    rw [girgSwitchPoint_apply, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    ring
  rw [hdiff, Real.mul_rpow (by norm_num) (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_mul zero_le_two]
  have hexp2 : p / (p - 2) + -(p / (p - 1)) * ((p - 1) / (p - 2)) = 0 := by
    field_simp
    ring
  have hexp3 : (1 - p) / (p - 2) + (p - 1) / (p - 2) = 0 := by
    field_simp
    ring
  have hprod : (2 : ℝ) ^ (p / (p - 2)) * (3 : ℝ) ^ ((1 - p) / (p - 2)) *
      ((3 : ℝ) ^ ((p - 1) / (p - 2)) *
        (2 : ℝ) ^ (-(p / (p - 1)) * ((p - 1) / (p - 2)))) =
      ((2 : ℝ) ^ (p / (p - 2)) * (2 : ℝ) ^ (-(p / (p - 1)) * ((p - 1) / (p - 2)))) *
        ((3 : ℝ) ^ ((1 - p) / (p - 2)) * (3 : ℝ) ^ ((p - 1) / (p - 2))) := by ring
  rw [hprod, ← Real.rpow_add two_pos, ← Real.rpow_add (by norm_num), hexp2, hexp3,
    Real.rpow_zero, Real.rpow_zero]
  norm_num

/-- Common interior critical derivative $u'(-1/2) = 0$ for $p > 2$. -/
theorem deriv_girgU_neg_half {p : ℝ} (hp : 2 < p) : deriv (girgU p) (-1 / 2) = 0 := by
  have hp2 : 0 < p - 2 := by linarith
  rw [(hasDerivAt_girgU_all hp (-1 / 2)).deriv]
  dsimp only [girgUDeriv]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num, Real.zero_rpow (one_div_ne_zero hp2.ne'),
    mul_zero]

/-- Common interior critical derivative $v'(-1/2) = 0$ for $p > 2$. -/
theorem deriv_girgV_neg_half {p : ℝ} (hp : 2 < p) : deriv (girgV p) (-1 / 2) = 0 := by
  have hxs : -1 / 2 ≤ girgSwitchPoint p := (girgSwitchPoint_bounds hp).1.le
  rw [(hasDerivAt_girgV_all hp (-1 / 2)).deriv]
  dsimp only [girgVDeriv]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    ite_eq_left_of_eq_true _ _ (eq_true hxs)]

/-- Explicit value $u(-3/4) = 3/4$ on the coincidence subinterval. -/
theorem girgU_neg_three_quarters (p : ℝ) : girgU p (-3 / 4) = 3 / 4 := by
  rw [girgU_apply, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num))]
  norm_num

/-- Explicit value $v(-3/4) = 3/4$ on the coincidence subinterval. -/
theorem girgV_neg_three_quarters (p : ℝ) : girgV p (-3 / 4) = 3 / 4 := by
  rw [girgV_apply, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num))]
  norm_num

/-- Nonvanishing interior derivative $u'(-3/4) = 2$ on the coincidence subinterval. -/
theorem deriv_girgU_neg_three_quarters (p : ℝ) : deriv (girgU p) (-3 / 4) = 2 := by
  have hev : girgU p =ᶠ[𝓝 (-3 / 4)] fun t ↦ -4 * t * (t + 1) :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (-3 / 4 : ℝ) < -1 / 2))
      fun y (hy : y < -1 / 2) ↦ by rw [girgU_apply, ite_eq_left_of_eq_true _ _ (eq_true hy)]
  rw [((hasDerivAt_quad (-3 / 4)).congr_of_eventuallyEq hev).deriv]
  norm_num

/-- Nonvanishing interior derivative $v'(-3/4) = 2$ on the coincidence subinterval. -/
theorem deriv_girgV_neg_three_quarters (p : ℝ) : deriv (girgV p) (-3 / 4) = 2 := by
  have hev : girgV p =ᶠ[𝓝 (-3 / 4)] fun t ↦ -4 * t * (t + 1) :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (-3 / 4 : ℝ) < -1 / 2))
      fun y (hy : y < -1 / 2) ↦ by rw [girgV_apply, ite_eq_left_of_eq_true _ _ (eq_true hy)]
  rw [((hasDerivAt_quad (-3 / 4)).congr_of_eventuallyEq hev).deriv]
  norm_num

/-! ### Source continuity, $L^\infty$ bounds, and `HypothesisH0` -/

private lemma continuous_leftSourceBranch {p : ℝ} (hp : 2 < p) (c : ℝ) :
    Continuous fun x : ℝ ↦
      if x < -1 / 2 then
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) -
          c * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1))
      else 0 := by
  have hp2 : 0 < p - 2 := by linarith
  refine continuous_of_eqOn_Iic_Ici (x₀ := -1 / 2)
    (f := fun x ↦ (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ p * (p - 1) * |2 * x + 1| ^ (p - 2) -
      c * ((p - 2) / (p - 1)) ^ (1 - p) * (2 * x + 1)))
    (g := fun _ ↦ 0)
    (continuous_const.mul ((continuous_const.mul
      (((continuous_const.mul continuous_id).add continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hp2.le)).sub
      (continuous_const.mul ((continuous_const.mul continuous_id).add
        continuous_const)))).continuousOn
    continuousOn_const ?_ ?_
  · intro x (hx : x ≤ -1 / 2)
    dsimp only
    split_ifs with hlt
    · rw [abs_of_neg (by linarith)]
    · have hx_eq : x = -1 / 2 := by linarith
      subst hx_eq
      rw [show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num, abs_zero, Real.zero_rpow hp2.ne']
      ring
  · intro x (hx : -1 / 2 ≤ x)
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx))]

private lemma continuous_rightSourceTail {p : ℝ} (hp : 2 < p) :
    Continuous fun x : ℝ ↦
      if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by
  have hp2 : 0 < p - 2 := by linarith
  refine continuous_of_eqOn_Iic_Ici (x₀ := girgSwitchPoint p) (f := fun _ ↦ 0)
    (g := fun x ↦ (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) *
      (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) * ((p - 1) / (p - 2)) ^ p *
      |x - girgSwitchPoint p| ^ (1 / (p - 2)))
    continuousOn_const
    (continuous_const.mul (((continuous_id.sub continuous_const).abs).rpow_const
      fun _ ↦ Or.inr (by positivity))).continuousOn ?_ ?_
  · intro x (hx : x ≤ girgSwitchPoint p)
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
  · intro x (hx : girgSwitchPoint p ≤ x)
    dsimp only
    split_ifs with hle
    · have hx_eq : x = girgSwitchPoint p := le_antisymm hle hx
      subst hx_eq
      rw [sub_self, abs_zero, Real.zero_rpow (one_div_ne_zero hp2.ne'), mul_zero]
    · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))]

private lemma continuous_girgSourceF {p : ℝ} (hp : 2 < p) : Continuous (girgSourceF p) := by
  rw [funext (girgSourceF_apply p)]
  exact continuous_leftSourceBranch hp (4 * (3 : ℝ) ^ (1 - p))

private lemma continuous_girgSourceFPrinted {p : ℝ} (hp : 2 < p) :
    Continuous (girgSourceFPrinted p) := by
  rw [funext (girgSourceFPrinted_apply p)]
  exact continuous_leftSourceBranch hp 12

private lemma girgSourceG_eq_add {p : ℝ} (hp : 2 < p) (x : ℝ) :
    girgSourceG p x = girgSourceF p x +
      if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  rw [girgSourceG_apply, girgSourceF_apply]
  split_ifs <;> linarith

private lemma girgSourceGPrinted_eq_add {p : ℝ} (hp : 2 < p) (x : ℝ) :
    girgSourceGPrinted p x = girgSourceFPrinted p x +
      if x ≤ girgSwitchPoint p then 0
      else (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) * (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) *
        ((p - 1) / (p - 2)) ^ p * (x - girgSwitchPoint p) ^ (1 / (p - 2)) := by
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  rw [girgSourceGPrinted_apply, girgSourceFPrinted_apply]
  split_ifs <;> linarith

private lemma continuous_girgSourceG {p : ℝ} (hp : 2 < p) : Continuous (girgSourceG p) := by
  rw [funext (girgSourceG_eq_add hp)]
  exact (continuous_girgSourceF hp).add (continuous_rightSourceTail hp)

private lemma continuous_girgSourceGPrinted {p : ℝ} (hp : 2 < p) :
    Continuous (girgSourceGPrinted p) := by
  rw [funext (girgSourceGPrinted_eq_add hp)]
  exact (continuous_girgSourceFPrinted hp).add (continuous_rightSourceTail hp)

/-- Essential boundedness $f \in L^\infty(-1, 1)$ of the repaired source `girgSourceF p` for
$p > 2$. -/
theorem memLp_girgSourceF {p : ℝ} (hp : 2 < p) :
    MemLp (girgSourceF p) ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
  (continuous_girgSourceF hp).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

/-- Essential boundedness $g \in L^\infty(-1, 1)$ of the repaired source `girgSourceG p` for
$p > 2$. -/
theorem memLp_girgSourceG {p : ℝ} (hp : 2 < p) :
    MemLp (girgSourceG p) ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
  (continuous_girgSourceG hp).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

private lemma memLp_girgSourceFPrinted {p : ℝ} (hp : 2 < p) :
    MemLp (girgSourceFPrinted p) ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
  (continuous_girgSourceFPrinted hp).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

private lemma memLp_girgSourceGPrinted {p : ℝ} (hp : 2 < p) :
    MemLp (girgSourceGPrinted p) ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
  (continuous_girgSourceGPrinted hp).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

/-- Nonnegativity $0 \le f(x)$ of `girgSourceF p` everywhere on $\mathbb{R}$ for $p > 2$. -/
theorem girgSourceF_nonneg {p : ℝ} (hp : 2 < p) (x : ℝ) : 0 ≤ girgSourceF p x := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rw [girgSourceF_apply]
  split_ifs with hlt
  · have hneg : 0 < -(2 * x + 1) := by linarith
    have ht1 : 0 ≤ (2 : ℝ) ^ p * (p - 1) * (-(2 * x + 1)) ^ (p - 2) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hp1.le)
        (Real.rpow_nonneg hneg.le _)
    have ht2 : 0 ≤ 4 * (3 : ℝ) ^ (1 - p) * ((p - 2) / (p - 1)) ^ (1 - p) * (-(2 * x + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by positivity) _)) hneg.le
    exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith)
  · exact le_rfl

/-- Agreement $f(x) = g(x)$ of `girgSourceF p` and `girgSourceG p` on $(-\infty, x_{\mathrm{s}}]$
for $p > 2$. -/
theorem girgSourceF_eq_girgSourceG_of_le {p x : ℝ} (hp : 2 < p) (hx : x ≤ girgSwitchPoint p) :
    girgSourceF p x = girgSourceG p x := by
  rw [girgSourceG_eq_add hp, ite_eq_left_of_eq_true _ _ (eq_true hx), add_zero]

/-- Strict inequality $0 = f(x) < g(x)$ on $(x_{\mathrm{s}}, \infty)$ for $p > 2$. -/
theorem girgSourceF_lt_girgSourceG_of_gt {p x : ℝ} (hp : 2 < p) (hx : girgSwitchPoint p < x) :
    0 = girgSourceF p x ∧ girgSourceF p x < girgSourceG p x := by
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  have h0 : girgSourceF p x = 0 := by
    rw [girgSourceF_apply, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (hxs.trans hx).le))]
  refine ⟨h0.symm, ?_⟩
  rw [girgSourceG_eq_add hp, h0, zero_add, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx))]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hx) _)

/-- Pointwise comparison $f(x) \le g(x)$ everywhere on $\mathbb{R}$ for $p > 2$. -/
theorem girgSourceF_le_girgSourceG {p : ℝ} (hp : 2 < p) (x : ℝ) :
    girgSourceF p x ≤ girgSourceG p x := by
  rcases le_or_gt x (girgSwitchPoint p) with hle | hgt
  · exact (girgSourceF_eq_girgSourceG_of_le hp hle).le
  · exact (girgSourceF_lt_girgSourceG_of_gt hp hgt).2.le

/-- Global source comparison hypothesis `HypothesisH0` holds for `girgSourceF p` and
`girgSourceG p` when $p > 2$. -/
theorem hypothesisH0_girgSource {p : ℝ} (hp : 2 < p) :
    HypothesisH0 (girgSourceF p) (girgSourceG p) := by
  have hxs : girgSwitchPoint p ∈ Set.Ioo (-1 / 2) 1 := girgSwitchPoint_mem_Ioo hp
  rw [hypothesisH0_iff]
  refine ⟨memLp_girgSourceF hp, memLp_girgSourceG hp,
    Filter.Eventually.of_forall fun x ↦ ⟨girgSourceF_nonneg hp x, girgSourceF_le_girgSourceG hp x⟩,
    ?_⟩
  have hsub : Set.Ioo (girgSwitchPoint p) 1 ⊆
      {x ∈ Set.Ioo (-1) 1 | girgSourceF p x < girgSourceG p x} := fun x hx ↦
    ⟨⟨by linarith [hxs.1, hx.1], hx.2⟩, (girgSourceF_lt_girgSourceG_of_gt hp hx.1).2⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxs.2)

/-! ### Classical ODE verification, weak solutions, and Erratum 1a disproof -/

private lemma neg_girgDrift_eq {p : ℝ} (hp : 2 < p) :
    -girgDrift p =
      (2 : ℝ) ^ (p - 1) * (3 : ℝ) ^ (1 - p) * ((p - 1) / (p - 2)) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h32 : (3 / 2 : ℝ) ^ (1 - p) = (3 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, show -(1 - p) = p - 1 by ring]
  have hpq : ((p - 2) / (p - 1)) ^ (1 - p) = ((p - 1) / (p - 2)) ^ (p - 1) := by
    rw [show (p - 2) / (p - 1) = ((p - 1) / (p - 2))⁻¹ by field_simp,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(1 - p) = p - 1 by ring]
  rw [girgDrift_apply, neg_neg, h32, hpq]
  ring

private lemma hasDerivAt_flux_quad_branch {p x : ℝ} (hp : 2 < p) (hx : x < -1 / 2) :
    HasDerivAt (fun t ↦ pLaplaceFlux p (-4 * (2 * t + 1)))
      (-girgDrift p * (-4 * (2 * x + 1)) - girgSourceF p x) x := by
  have hp1 : 1 < p := by linarith
  have hneg_x : 0 < -(2 * x + 1) := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ -(2 * t + 1)) (-2) x :=
    (((hasDerivAt_id x).const_mul 2).add_const 1).neg.congr_deriv (by norm_num)
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1))
      ((p - 1) * (-(2 * x + 1)) ^ (p - 2)) (-(2 * x + 1)) :=
    (Real.hasDerivAt_rpow_const (Or.inl hneg_x.ne')).congr_deriv (by ring_nf)
  have hcomp : HasDerivAt (fun t : ℝ ↦ (4 : ℝ) ^ (p - 1) * (-(2 * t + 1)) ^ (p - 1))
      ((4 : ℝ) ^ (p - 1) * ((p - 1) * (-(2 * x + 1)) ^ (p - 2) * (-2))) x :=
    (hrpow.comp x hlin).const_mul ((4 : ℝ) ^ (p - 1))
  have hev : (fun t ↦ pLaplaceFlux p (-4 * (2 * t + 1))) =ᶠ[𝓝 x]
      fun t ↦ (4 : ℝ) ^ (p - 1) * (-(2 * t + 1)) ^ (p - 1) := by
    filter_upwards [Iio_mem_nhds hx] with t (ht : t < -1 / 2)
    have hpos : 0 ≤ -4 * (2 * t + 1) := by linarith
    rw [pLaplaceFlux_of_nonneg hp1 hpos,
      show -4 * (2 * t + 1) = 4 * (-(2 * t + 1)) by ring,
      Real.mul_rpow (by norm_num) (by linarith)]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have h4 : (4 : ℝ) ^ (p - 1) * (-2) = -((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ p) := by
    have h42 : (4 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_add two_pos, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two]
      ring_nf
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      rw [← Real.rpow_add_one two_pos.ne']
      ring_nf
    calc
      (4 : ℝ) ^ (p - 1) * (-2) = -((2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * 2)) := by
        rw [h42]; ring
      _ = -((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ p) := by rw [h2p]
  have hb : -girgDrift p = (2 : ℝ) ^ (p - 1) * (3 : ℝ) ^ (1 - p) *
      ((p - 2) / (p - 1)) ^ (1 - p) := by
    rw [girgDrift_apply, neg_neg, Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, show -(1 - p) = p - 1 by ring]
    ring
  rw [girgSourceF_apply, ite_eq_left_of_eq_true _ _ (eq_true hx), hb]
  calc
    (4 : ℝ) ^ (p - 1) * ((p - 1) * (-(2 * x + 1)) ^ (p - 2) * (-2)) =
        ((4 : ℝ) ^ (p - 1) * (-2)) * ((p - 1) * (-(2 * x + 1)) ^ (p - 2)) := by ring
    _ = -((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ p) * ((p - 1) * (-(2 * x + 1)) ^ (p - 2)) := by rw [h4]
    _ = _ := by ring

private lemma hasDerivAt_flux_girgU_right {p x : ℝ} (hp : 2 < p) (hx : -1 / 2 < x) :
    HasDerivAt (fun t ↦ pLaplaceFlux p (girgUDeriv p t))
      (-girgDrift p * girgUDeriv p x) x := by
  have hp1 : 1 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hpos_x : 0 < 2 * x + 1 := by linarith
  set C := (2 : ℝ) ^ (p - 1) * ((p - 1) / (p - 2)) ^ (p - 1) *
    (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2)))
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x :=
    (((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by norm_num)
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((p - 1) / (p - 2)))
      (((p - 1) / (p - 2)) * (2 * x + 1) ^ (1 / (p - 2))) (2 * x + 1) := by
    refine (Real.hasDerivAt_rpow_const (Or.inl hpos_x.ne')).congr_deriv ?_
    congr 2; field_simp; ring
  have hcomp : HasDerivAt (fun t : ℝ ↦ -C * (2 * t + 1) ^ ((p - 1) / (p - 2)))
      (-C * (((p - 1) / (p - 2)) * (2 * x + 1) ^ (1 / (p - 2)) * 2)) x :=
    (hrpow.comp x hlin).const_mul (-C)
  have hev : (fun t ↦ pLaplaceFlux p (girgUDeriv p t)) =ᶠ[𝓝 x]
      fun t ↦ -C * (2 * t + 1) ^ ((p - 1) / (p - 2)) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : -1 / 2 < t)
    have hpos_t : 0 < 2 * t + 1 := by linarith
    have hdu : girgUDeriv p t = -(2 * ((p - 1) / (p - 2)) *
        (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * t + 1) ^ (1 / (p - 2))) := by
      dsimp only [girgUDeriv]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht.le))]
      ring
    have hnn : 0 ≤ 2 * ((p - 1) / (p - 2)) *
        (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * t + 1) ^ (1 / (p - 2)) := by positivity
    have hnonpos : girgUDeriv p t ≤ 0 := by rw [hdu]; linarith
    rw [pLaplaceFlux_of_nonpos hp1 hnonpos, hdu, neg_neg,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hpos_t.le,
      show (1 - p) / (p - 2) * (p - 1) = -((p - 1) ^ 2 / (p - 2)) by field_simp; ring,
      show 1 / (p - 2) * (p - 1) = (p - 1) / (p - 2) by ring]
    dsimp only [C]; ring
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [neg_girgDrift_eq hp]
  dsimp only [girgUDeriv, C]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx.le))]
  have h3 : (3 : ℝ) ^ (1 - p) * (3 : ℝ) ^ ((1 - p) / (p - 2)) =
      (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; field_simp; ring
  rw [← h3]
  ring

private lemma hasDerivAt_flux_girgV_right {p x : ℝ} (hp : 2 < p) (hx : girgSwitchPoint p < x) :
    HasDerivAt (fun t ↦ pLaplaceFlux p (girgVDeriv p t))
      (-girgDrift p * girgVDeriv p x - girgSourceG p x) x := by
  have hp1 : 1 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  have hpos_x : 0 < x - girgSwitchPoint p := sub_pos.mpr hx
  set C := (2 : ℝ) ^ (p * (p - 1) / (p - 2)) * ((p - 1) / (p - 2)) ^ (p - 1) *
    (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2)))
  have hlin : HasDerivAt (fun t : ℝ ↦ t - girgSwitchPoint p) 1 x :=
    (hasDerivAt_id x).sub_const (girgSwitchPoint p)
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((p - 1) / (p - 2)))
      (((p - 1) / (p - 2)) * (x - girgSwitchPoint p) ^ (1 / (p - 2)))
      (x - girgSwitchPoint p) := by
    refine (Real.hasDerivAt_rpow_const (Or.inl hpos_x.ne')).congr_deriv ?_
    congr 2; field_simp; ring
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ -C * (t - girgSwitchPoint p) ^ ((p - 1) / (p - 2)))
      (-C * (((p - 1) / (p - 2)) * (x - girgSwitchPoint p) ^ (1 / (p - 2)) * 1)) x :=
    (hrpow.comp x hlin).const_mul (-C)
  have hev : (fun t ↦ pLaplaceFlux p (girgVDeriv p t)) =ᶠ[𝓝 x]
      fun t ↦ -C * (t - girgSwitchPoint p) ^ ((p - 1) / (p - 2)) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : girgSwitchPoint p < t)
    have hpos_t : 0 < t - girgSwitchPoint p := sub_pos.mpr ht
    have hdv : girgVDeriv p t = -(((p - 1) / (p - 2)) * (2 : ℝ) ^ (p / (p - 2)) *
        (3 : ℝ) ^ ((1 - p) / (p - 2)) * (t - girgSwitchPoint p) ^ (1 / (p - 2))) := by
      dsimp only [girgVDeriv]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (hxs.trans ht).le)),
        ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht))]
      ring
    have hnn : 0 ≤ ((p - 1) / (p - 2)) * (2 : ℝ) ^ (p / (p - 2)) *
        (3 : ℝ) ^ ((1 - p) / (p - 2)) * (t - girgSwitchPoint p) ^ (1 / (p - 2)) := by positivity
    have hnonpos : girgVDeriv p t ≤ 0 := by rw [hdv]; linarith
    rw [pLaplaceFlux_of_nonpos hp1 hnonpos, hdv, neg_neg,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hpos_t.le,
      show p / (p - 2) * (p - 1) = p * (p - 1) / (p - 2) by ring,
      show (1 - p) / (p - 2) * (p - 1) = -((p - 1) ^ 2 / (p - 2)) by field_simp; ring,
      show 1 / (p - 2) * (p - 1) = (p - 1) / (p - 2) by ring]
    dsimp only [C]; ring
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [neg_girgDrift_eq hp, girgSourceG_apply,
    ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (hxs.trans hx).le)),
    ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx))]
  dsimp only [girgVDeriv, C]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (hxs.trans hx).le)),
    ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx))]
  have h2a : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p / (p - 2)) =
      (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) := by
    rw [← Real.rpow_add two_pos]
    congr 1; field_simp; ring
  have h2b : (2 : ℝ) ^ (p * (p - 1) / (p - 2)) =
      2 * (2 : ℝ) ^ (((p - 1) ^ 2 + 1) / (p - 2)) := by
    rw [mul_comm 2, ← Real.rpow_add_one two_pos.ne']
    congr 1; field_simp; ring
  have h3 : (3 : ℝ) ^ (1 - p) * (3 : ℝ) ^ ((1 - p) / (p - 2)) =
      (3 : ℝ) ^ (-((p - 1) ^ 2 / (p - 2))) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; field_simp; ring
  have hpq : ((p - 1) / (p - 2)) ^ (p - 1) * ((p - 1) / (p - 2)) =
      ((p - 1) / (p - 2)) ^ p := by
    rw [← Real.rpow_add_one (by positivity)]
    ring_nf
  rw [h2b, ← h2a, ← h3, ← hpq]
  ring

/-- `girgU p` is a homogeneous Dirichlet weak solution for `girgDrift p`, zero reaction, and the
repaired source `girgSourceF p` whenever $p > 2$. -/
theorem isDirichletWeakSolution_girgU {p : ℝ} (hp : 2 < p) :
    IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceF p) (girgU p) := by
  rw [isDirichletWeakSolution_iff]
  refine ⟨?_, girgU_neg_one p, girgU_one hp⟩
  refine isWeakSolutionOn_of_hasDerivAt_off_countable (S := {-1 / 2}) (by norm_num)
    (by linarith) continuousOn_const continuousOn_const (memLp_girgSourceF hp)
    (contDiffOn_girgU hp) (Set.countable_singleton _) fun x hx ↦ ?_
  have hderiv_eq : deriv (girgU p) = girgUDeriv p :=
    funext fun t ↦ (hasDerivAt_girgU_all hp t).deriv
  rw [hderiv_eq, add_zero]
  have hx_ne : x ≠ -1 / 2 := hx.2
  rcases hx_ne.lt_or_gt with hlt | hgt
  · have hev : (fun t ↦ pLaplaceFlux p (girgUDeriv p t)) =ᶠ[𝓝 x]
        fun t ↦ pLaplaceFlux p (-4 * (2 * t + 1)) := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < -1 / 2)
      dsimp only [girgUDeriv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    have hdx : girgUDeriv p x = -4 * (2 * x + 1) := by
      dsimp only [girgUDeriv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [hdx]
    exact (hasDerivAt_flux_quad_branch hp hlt).congr_of_eventuallyEq hev
  · have hf0 : girgSourceF p x = 0 := by
      rw [girgSourceF_apply, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hgt.le))]
    rw [hf0, sub_zero]
    exact hasDerivAt_flux_girgU_right hp hgt

/-- `girgV p` is a homogeneous Dirichlet weak solution for `girgDrift p`, zero reaction, and the
repaired source `girgSourceG p` whenever $p > 2$. -/
theorem isDirichletWeakSolution_girgV {p : ℝ} (hp : 2 < p) :
    IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceG p) (girgV p) := by
  rw [isDirichletWeakSolution_iff]
  refine ⟨?_, girgV_neg_one p, girgV_one hp⟩
  refine isWeakSolutionOn_of_hasDerivAt_off_countable (S := {-1 / 2, girgSwitchPoint p})
    (by norm_num) (by linarith) continuousOn_const continuousOn_const (memLp_girgSourceG hp)
    (contDiffOn_girgV hp) ((Set.finite_singleton _).insert _).countable fun x hx ↦ ?_
  have hderiv_eq : deriv (girgV p) = girgVDeriv p :=
    funext fun t ↦ (hasDerivAt_girgV_all hp t).deriv
  rw [hderiv_eq, add_zero]
  have hx1 : x ≠ -1 / 2 := fun h ↦ hx.2 (Or.inl h)
  have hx2 : x ≠ girgSwitchPoint p := fun h ↦ hx.2 (Or.inr h)
  rcases hx1.lt_or_gt with hlt | hgt1
  · have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
    have hev : (fun t ↦ pLaplaceFlux p (girgVDeriv p t)) =ᶠ[𝓝 x]
        fun t ↦ pLaplaceFlux p (-4 * (2 * t + 1)) := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < -1 / 2)
      dsimp only [girgVDeriv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    have hdx : girgVDeriv p x = -4 * (2 * x + 1) := by
      dsimp only [girgVDeriv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hg_eq : girgSourceG p x = girgSourceF p x :=
      (girgSourceF_eq_girgSourceG_of_le hp (hlt.trans hxs).le).symm
    rw [hdx, hg_eq]
    exact (hasDerivAt_flux_quad_branch hp hlt).congr_of_eventuallyEq hev
  · rcases hx2.lt_or_gt with hlt2 | hgt2
    · have hev : (fun t ↦ pLaplaceFlux p (girgVDeriv p t)) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with t (ht : t ∈ Set.Ioo (-1 / 2) _)
        dsimp only [girgVDeriv]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr ht.1.le)),
          ite_eq_left_of_eq_true _ _ (eq_true ht.2.le), pLaplaceFlux_zero]
      have hg0 : girgSourceG p x = 0 := by
        rw [girgSourceG_apply, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hgt1.le)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt2.le)]
      have hdv0 : girgVDeriv p x = 0 := by
        dsimp only [girgVDeriv]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hgt1.le)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt2.le)]
      rw [hdv0, hg0, mul_zero, sub_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · exact hasDerivAt_flux_girgV_right hp hgt2

private lemma girgSourceF_ne_printed_at_neg_three_quarters {p : ℝ} (hp : 2 < p) :
    girgSourceF p (-3 / 4) ≠ girgSourceFPrinted p (-3 / 4) := by
  intro heq
  rw [girgSourceF_apply, girgSourceFPrinted_apply,
    ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (-3 / 4 : ℝ) < -1 / 2)),
    ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (-3 / 4 : ℝ) < -1 / 2))] at heq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos two_pos _
  have hqpos : (0 : ℝ) < ((p - 2) / (p - 1)) ^ (1 - p) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hmul := mul_left_cancel₀ h2pos.ne' heq
  have hdiff : (4 * (3 : ℝ) ^ (1 - p) - 12) * ((p - 2) / (p - 1)) ^ (1 - p) = 0 := by linarith
  have h3eq : (3 : ℝ) ^ (1 - p) = 3 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exact absurd h hqpos.ne'
  have h3lt : (3 : ℝ) ^ (1 - p) < (3 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_one] at h3lt
  linarith

/-- Disproof of the weak-solution property for the printed source formulas: for every $p > 2$,
neither `girgU p` with `girgSourceFPrinted p` nor `girgV p` with `girgSourceGPrinted p` satisfies
`IsWeakSolution`. -/
theorem girg_printed_source_not_weak_solution {p : ℝ} (hp : 2 < p) :
    ¬ IsWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceFPrinted p) (girgU p) ∧
      ¬ IsWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceGPrinted p) (girgV p) := by
  refine ⟨fun hF ↦ ?_, fun hG ↦ ?_⟩
  · have hsolU := (isDirichletWeakSolution_iff.mp (isDirichletWeakSolution_girgU hp)).1
    rw [isWeakSolution_iff] at hF
    have hae := hsolU.source_ae_eq_of_eqOn hF (memLp_girgSourceF hp)
      (memLp_girgSourceFPrinted hp) (Set.eqOn_refl _ _)
    have heqOn := MeasureTheory.Measure.eqOn_of_ae_eq hae
      (continuous_girgSourceF hp).continuousOn (continuous_girgSourceFPrinted hp).continuousOn
      (by simpa [interior_Ioo] using subset_closure)
    exact girgSourceF_ne_printed_at_neg_three_quarters hp
      (heqOn ⟨by norm_num, by norm_num⟩)
  · have hsolV := (isDirichletWeakSolution_iff.mp (isDirichletWeakSolution_girgV hp)).1
    rw [isWeakSolution_iff] at hG
    have hae := hsolV.source_ae_eq_of_eqOn hG (memLp_girgSourceG hp)
      (memLp_girgSourceGPrinted hp) (Set.eqOn_refl _ _)
    have heqOn := MeasureTheory.Measure.eqOn_of_ae_eq hae
      (continuous_girgSourceG hp).continuousOn (continuous_girgSourceGPrinted hp).continuousOn
      (by simpa [interior_Ioo] using subset_closure)
    have hxs : -3 / 4 ≤ girgSwitchPoint p := by linarith [(girgSwitchPoint_bounds hp).1]
    have heval := heqOn (x := -3 / 4) ⟨by norm_num, by norm_num⟩
    rw [← girgSourceF_eq_girgSourceG_of_le hp hxs,
      girgSourceGPrinted_eq_add hp, ite_eq_left_of_eq_true _ _ (eq_true hxs), add_zero] at heval
    exact girgSourceF_ne_printed_at_neg_three_quarters hp heval

/-! ### Coincidence set, strict comparison set, and packaged counterexample -/

private lemma girgU_eq_girgV_of_le_neg_half {p x : ℝ} (hp : 2 < p) (hx : x ≤ -1 / 2) :
    girgU p x = girgV p x := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hxs : -1 / 2 < girgSwitchPoint p := (girgSwitchPoint_bounds hp).1
  rcases hx.eq_or_lt with rfl | hlt
  · rw [girgU_apply, girgV_apply,
      ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
      ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
      ite_eq_left_of_eq_true _ _ (eq_true hxs.le),
      show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num,
      Real.zero_rpow (by positivity), mul_zero, sub_zero]
  · rw [girgU_apply, girgV_apply,
      ite_eq_left_of_eq_true _ _ (eq_true hlt),
      ite_eq_left_of_eq_true _ _ (eq_true hlt)]

private lemma girgU_lt_girgV_of_mem_Ioo {p x : ℝ} (hp : 2 < p) (hx : x ∈ Set.Ioo (-1 / 2) 1) :
    girgU p x < girgV p x := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp2_ne : p - 2 ≠ 0 := hp2.ne'
  have hα : 0 < (p - 1) / (p - 2) := div_pos (by linarith) hp2
  have hnotlt : ¬ x < -1 / 2 := not_lt.mpr hx.1.le
  have h2x1 : 0 < 2 * x + 1 := by linarith [hx.1]
  rcases le_or_gt x (girgSwitchPoint p) with hle | hgt
  · rw [girgU_apply, girgV_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
      ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
      ite_eq_left_of_eq_true _ _ (eq_true hle)]
    have hpos : 0 < (3 : ℝ) ^ ((1 - p) / (p - 2)) * (2 * x + 1) ^ ((p - 1) / (p - 2)) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos h2x1 _)
    linarith
  · rw [girgU_apply, girgV_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
      ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hgt))]
    set q := (2 : ℝ) ^ (p / (p - 1))
    have hq_gt_two : 2 < q := (two_lt_two_rpow_conj hp).1
    have hq_pos : 0 < q := by linarith
    have hq_ne : (2 : ℝ) ^ (p / (p - 1)) ≠ 0 := hq_pos.ne'
    have hsub_pos : 0 < x - girgSwitchPoint p := sub_pos.mpr hgt
    have hqx : q * (x - girgSwitchPoint p) < 2 * x + 1 := by
      have hxs_eq : q * girgSwitchPoint p = q - 3 := by
        dsimp only [q]
        rw [girgSwitchPoint_apply]
        field_simp
      have hlin_id : (2 * x + 1) - q * (x - girgSwitchPoint p) = (q - 2) * (1 - x) := by
        linear_combination hxs_eq
      have hrhs_pos : 0 < (q - 2) * (1 - x) := mul_pos (by linarith) (by linarith [hx.2])
      linarith
    have h2pow : (2 : ℝ) ^ (p / (p - 2)) * (x - girgSwitchPoint p) ^ ((p - 1) / (p - 2)) =
        (q * (x - girgSwitchPoint p)) ^ ((p - 1) / (p - 2)) := by
      rw [Real.mul_rpow hq_pos.le hsub_pos.le]
      congr 1
      dsimp only [q]
      rw [← Real.rpow_mul zero_le_two]
      congr 1; field_simp
    have hrpow_lt : (2 : ℝ) ^ (p / (p - 2)) * (x - girgSwitchPoint p) ^ ((p - 1) / (p - 2)) <
        (2 * x + 1) ^ ((p - 1) / (p - 2)) := by
      rw [h2pow]
      exact Real.rpow_lt_rpow (mul_nonneg hq_pos.le hsub_pos.le) hqx hα
    have h3pos : 0 < (3 : ℝ) ^ ((1 - p) / (p - 2)) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul_lt := mul_lt_mul_of_pos_left hrpow_lt h3pos
    linarith

/-- Interior coincidence set $P_0 = (-1, -1/2]$ for `girgU p` and `girgV p` when $p > 2$. -/
theorem coincidenceSet_girgU_girgV {p : ℝ} (hp : 2 < p) :
    coincidenceSet (girgU p) (girgV p) = Set.Ioc (-1) (-1 / 2) := by
  ext x
  rw [mem_coincidenceSet_iff, Set.mem_Ioc, Set.mem_Ioo]
  refine ⟨fun ⟨⟨h1, h2⟩, heq⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, hle⟩ ↦
    ⟨⟨h1, by linarith⟩, girgU_eq_girgV_of_le_neg_half hp hle⟩⟩
  by_contra hgt
  push Not at hgt
  exact (girgU_lt_girgV_of_mem_Ioo hp ⟨hgt, h2⟩).ne heq

/-- Interior strict comparison set $P_1 = (-1/2, 1)$ for `girgU p` and `girgV p` when $p > 2$. -/
theorem strictComparisonSet_girgU_girgV {p : ℝ} (hp : 2 < p) :
    strictComparisonSet (girgU p) (girgV p) = Set.Ioo (-1 / 2) 1 := by
  ext x
  rw [mem_strictComparisonSet_iff, Set.mem_Ioo, Set.mem_Ioo]
  refine ⟨fun ⟨⟨_, h2⟩, hlt⟩ ↦ ⟨?_, h2⟩, fun ⟨hgt, h2⟩ ↦
    ⟨⟨by linarith, h2⟩, girgU_lt_girgV_of_mem_Ioo hp ⟨hgt, h2⟩⟩⟩
  by_contra hle
  push Not at hle
  exact hlt.ne (girgU_eq_girgV_of_le_neg_half hp hle)

/-- Repaired constant-convection counterexample to the strong comparison principle for all
$p > 2$: `girgDrift p < 0` satisfies `HypothesisM`, the repaired sources satisfy `HypothesisH0`
with equality up to $x_{\mathrm{s}}$ and $0 = f < g$ above $x_{\mathrm{s}}$, `girgU p` and
`girgV p` are homogeneous Dirichlet weak solutions with common interior critical point
$u'(-1/2) = v'(-1/2) = 0$, $P_0 = (-1, -1/2]$, and $P_1 = (-1/2, 1)$. -/
theorem example_3_6_girg_counterexample {p : ℝ} (hp : 2 < p) :
    girgDrift p < 0 ∧
      HypothesisM (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) ∧
      HypothesisH0 (girgSourceF p) (girgSourceG p) ∧
      (∀ x ≤ girgSwitchPoint p, girgSourceF p x = girgSourceG p x) ∧
      (∀ x, girgSwitchPoint p < x → 0 = girgSourceF p x ∧ girgSourceF p x < girgSourceG p x) ∧
      IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceF p) (girgU p) ∧
      IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceG p) (girgV p) ∧
      deriv (girgU p) (-1 / 2) = 0 ∧
      deriv (girgV p) (-1 / 2) = 0 ∧
      coincidenceSet (girgU p) (girgV p) = Set.Ioc (-1) (-1 / 2) ∧
      strictComparisonSet (girgU p) (girgV p) = Set.Ioo (-1 / 2) 1 :=
  ⟨girgDrift_neg hp,
    hypothesisM_girgDrift p,
    hypothesisH0_girgSource hp,
    fun _ hx ↦ girgSourceF_eq_girgSourceG_of_le hp hx,
    fun _ hx ↦ girgSourceF_lt_girgSourceG_of_gt hp hx,
    isDirichletWeakSolution_girgU hp,
    isDirichletWeakSolution_girgV hp,
    deriv_girgU_neg_half hp,
    deriv_girgV_neg_half hp,
    coincidenceSet_girgU_girgV hp,
    strictComparisonSet_girgU_girgV hp⟩

end Papers.arxiv_2202_00106
