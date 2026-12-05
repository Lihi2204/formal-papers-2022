module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04444.TrigBasic
public import Papers.arxiv_2212_04444.TrigInequalities
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Basic

/-!
# Case II Angle Decomposition and Pairing Estimates for Planar Frame Potentials

This module formalizes the Case II angle decomposition (Case IIa and Case IIb), the Type I and
Type II interval estimates for $\Delta_p$ and $E_p$, and the bipartite finite-set pairing step
from Section 2 of `arXiv:2212.04444v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04444.typeOneSet`, `Papers.arxiv_2212_04444.typeTwoSet`: the Type I
  angle interval $[\pi / 2 + \rho, \pi]$ and Type II angle interval $[2\rho, \pi / 2 - \rho]$.
* `Papers.arxiv_2212_04444.deltaP`, `Papers.arxiv_2212_04444.funcEp`: the two-point potential
  contributions $\Delta_p$ and $E_p$ with respect to the reference angle pairs.
* `Papers.arxiv_2212_04444.lem_caseIIa_a_ge_one_add`, `Papers.arxiv_2212_04444.lem_caseIIa_a`,
  `Papers.arxiv_2212_04444.lem_caseIIa_a_gt_one`, `Papers.arxiv_2212_04444.lem_caseIIa_b`,
  `Papers.arxiv_2212_04444.lem_caseIIa_b_gt_two`: single-angle and Type I/Type II pair bounds
  for $\Delta_p$ in Case IIa.
* `Papers.arxiv_2212_04444.lem_type2_ge_one_add`, `Papers.arxiv_2212_04444.lem_type2`,
  `Papers.arxiv_2212_04444.lem_type2_all_pos`, `Papers.arxiv_2212_04444.lem_type2_gt_one`,
  `Papers.arxiv_2212_04444.funcEp_pair_ge_two`,
  `Papers.arxiv_2212_04444.funcEp_zero_add_cross_gt_one`: single-angle, Type I/Type II pair,
  and cross-term bounds for $E_p$ in Case IIb.
* `Papers.arxiv_2212_04444.caseIIa_sum_ge`,
  `Papers.arxiv_2212_04444.caseTwo_exists_pair_strict_excess`: finite-set bipartite pairing
  estimates establishing strict inductive excess whenever $0 < \rho < \pi / 6$ and
  $0 < p \le \log 3 / \log 2$.

## Source correspondence

* Section 2 Case II setup and Equation `\label{diff}`: `typeOneSet`, `typeTwoSet`,
  `caseIIa_sum_ge`, `caseTwo_exists_pair_strict_excess`.
* Lemma `\label{caseIIa}`: `deltaP`, `lem_caseIIa_a_ge_one_add`, `lem_caseIIa_a`,
  `lem_caseIIa_a_gt_one`, `deltaP_pair_ge_one_add`, `lem_caseIIa_b`, `lem_caseIIa_b_gt_two`.
* Lemma `\label{lem:type2}` and Equation `\label{eqIIb}`: `funcEp`, `lem_type2_ge_one_add`,
  `lem_type2`, `lem_type2_all_pos`, `lem_type2_gt_one`, `funcEp_pair_ge_eqIIb`,
  `funcEp_pair_ge_two`, `funcEp_zero_add_cross_gt_one`.

## Formalization Notes

* `errata_eq_diff_caseIIb`: at $N = 5$ and $p = \log 3 / \log 2$, there exists
  $\rho \in (0, \pi / 6)$ such that the configuration
  $(\theta_1, \ldots, \theta_5) = (0, \pi / 2 + \rho, 2\rho, 2\rho, \pi)$ satisfies every
  standing Case IIb hypothesis while Equation `\label{diff}` without the cross-term
  $|\cos(\theta_2 - \theta_3)|^p$ strictly fails ($< 3$) for $\{i_0, j_0\} = \{2, 3\}$. Retaining
  the cross-term already present in the inductive potential decomposition yields strict excess
  ($> N - 2$) in all subcases (`caseTwo_exists_pair_strict_excess`).
-/

public section

namespace Papers.arxiv_2212_04444

/-! ### Type I and Type II angle intervals and auxiliary functions `deltaP`, `funcEp` -/

/-- The Type I angle interval $[\pi / 2 + \rho, \pi]$. -/
noncomputable def typeOneSet (ρ : ℝ) : Set ℝ := Set.Icc (Real.pi / 2 + ρ) Real.pi

/-- Definitional formula for `typeOneSet`. -/
theorem typeOneSet_def (ρ : ℝ) : typeOneSet ρ = Set.Icc (Real.pi / 2 + ρ) Real.pi := by rfl

/-- Membership characterization for `typeOneSet`. -/
@[simp]
theorem mem_typeOneSet_iff {ρ θ : ℝ} :
    θ ∈ typeOneSet ρ ↔ Real.pi / 2 + ρ ≤ θ ∧ θ ≤ Real.pi :=
  Set.mem_Icc

/-- The right endpoint $\pi$ belongs to `typeOneSet ρ` whenever $\rho \le \pi / 2$. -/
theorem pi_mem_typeOneSet {ρ : ℝ} (hρ : ρ ≤ Real.pi / 2) : Real.pi ∈ typeOneSet ρ :=
  mem_typeOneSet_iff.mpr ⟨by linarith, le_rfl⟩

/-- The Type II angle interval $[2\rho, \pi / 2 - \rho]$. -/
noncomputable def typeTwoSet (ρ : ℝ) : Set ℝ := Set.Icc (2 * ρ) (Real.pi / 2 - ρ)

/-- Definitional formula for `typeTwoSet`. -/
theorem typeTwoSet_def (ρ : ℝ) : typeTwoSet ρ = Set.Icc (2 * ρ) (Real.pi / 2 - ρ) := by rfl

/-- Membership characterization for `typeTwoSet`. -/
@[simp]
theorem mem_typeTwoSet_iff {ρ θ : ℝ} :
    θ ∈ typeTwoSet ρ ↔ 2 * ρ ≤ θ ∧ θ ≤ Real.pi / 2 - ρ :=
  Set.mem_Icc

/-- For $0 < \rho$, the Type I and Type II intervals are disjoint. -/
theorem disjoint_typeOneSet_typeTwoSet {ρ : ℝ} (hρ : 0 < ρ) :
    Disjoint (typeOneSet ρ) (typeTwoSet ρ) := by
  refine Set.disjoint_left.mpr fun θ h₁ h₂ ↦ ?_
  rw [mem_typeOneSet_iff] at h₁
  rw [mem_typeTwoSet_iff] at h₂
  linarith

/-- The Case IIa potential contribution
$\Delta_p(\theta) = |\cos(\theta - (\pi / 2 + \rho))|^p + |\cos \theta|^p$ relative to
$\theta_1 = 0$ and $\theta_2 = \pi / 2 + \rho$. -/
noncomputable def deltaP (p ρ θ : ℝ) : ℝ :=
  |Real.cos (θ - (Real.pi / 2 + ρ))| ^ p + |Real.cos θ| ^ p

/-- Definitional formula for `deltaP`. -/
theorem deltaP_def (p ρ θ : ℝ) :
    deltaP p ρ θ = |Real.cos (θ - (Real.pi / 2 + ρ))| ^ p + |Real.cos θ| ^ p := by rfl

/-- Antitonicity of `deltaP` in the exponent $p$ for $0 < p \le q$. -/
theorem deltaP_anti_exp {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ρ θ : ℝ) :
    deltaP q ρ θ ≤ deltaP p ρ θ := by
  rw [deltaP_def, deltaP_def]
  exact add_le_add
    (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_cos_le_one _) hp.le hpq)
    (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_cos_le_one _) hp.le hpq)

/-- The Case IIb potential contribution
$E_p(\theta) = |\cos(\theta - (\pi / 2 + \rho))|^p + |\cos(\theta - (2\rho + \alpha))|^p$
relative to $\theta_2 = \pi / 2 + \rho$ and $\theta_3 = 2\rho + \alpha$. -/
noncomputable def funcEp (p ρ α θ : ℝ) : ℝ :=
  |Real.cos (θ - (Real.pi / 2 + ρ))| ^ p + |Real.cos (θ - (2 * ρ + α))| ^ p

/-- Definitional formula for `funcEp`. -/
theorem funcEp_def (p ρ α θ : ℝ) :
    funcEp p ρ α θ =
      |Real.cos (θ - (Real.pi / 2 + ρ))| ^ p + |Real.cos (θ - (2 * ρ + α))| ^ p := by rfl

/-- Antitonicity of `funcEp` in the exponent $p$ for $0 < p \le q$. -/
theorem funcEp_anti_exp {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ρ α θ : ℝ) :
    funcEp q ρ α θ ≤ funcEp p ρ α θ := by
  rw [funcEp_def, funcEp_def]
  exact add_le_add
    (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_cos_le_one _) hp.le hpq)
    (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_cos_le_one _) hp.le hpq)

/-- Periodicity identity $E_p(0) = E_p(\pi)$, allowing $\theta_1 = 0$ to be treated as the Type I
endpoint $\pi$. -/
theorem funcEp_zero_eq_pi (p ρ α : ℝ) : funcEp p ρ α 0 = funcEp p ρ α Real.pi := by
  rw [funcEp_def, funcEp_def, zero_sub, zero_sub, Real.cos_neg, Real.cos_neg, Real.cos_pi_sub,
    Real.cos_pi_sub, abs_neg, abs_neg]

/-! ### Case IIa single-angle and pair inequalities -/

/-- On the Type I interval $[\pi / 2 + \rho, \pi]$ with $0 \le \rho$, $\Delta_p(\theta)$ coincides
with $K_{p,\rho}(\theta - (\pi / 2 + \rho))$. -/
theorem deltaP_eq_funcK_of_mem_typeOneSet {p ρ θ : ℝ} (hρ₀ : 0 ≤ ρ) (hθ : θ ∈ typeOneSet ρ) :
    deltaP p ρ θ = funcK p ρ (θ - (Real.pi / 2 + ρ)) := by
  rw [mem_typeOneSet_iff] at hθ
  set φ : ℝ := θ - (Real.pi / 2 + ρ)
  have hc₁ : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by unfold φ; linarith [hθ.1, Real.pi_pos], by unfold φ; linarith [hθ.2, hρ₀]⟩
  have hc₂ : 0 ≤ Real.cos (Real.pi / 2 - ρ - φ) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by unfold φ; linarith [hθ.2, Real.pi_pos], by unfold φ; linarith [hθ.1, hρ₀]⟩
  have hcosθ : |Real.cos θ| = Real.cos (Real.pi / 2 - ρ - φ) := by
    rw [show θ = Real.pi - (Real.pi / 2 - ρ - φ) by unfold φ; ring, Real.cos_pi_sub, abs_neg,
      abs_of_nonneg hc₂]
  rw [deltaP_def, funcK_def, abs_of_nonneg hc₁, hcosθ]

/-- Strengthened Type I bound: for $1 \le p \le 2$, $0 \le \rho$, and $\theta \in T_1$,
$1 + \sin^p(\rho) \le \Delta_p(\theta)$. -/
theorem lem_caseIIa_a_ge_one_add {p ρ θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hθ : θ ∈ typeOneSet ρ) :
    1 + (Real.sin ρ) ^ p ≤ deltaP p ρ θ := by
  rw [deltaP_eq_funcK_of_mem_typeOneSet hρ₀ hθ]
  rw [mem_typeOneSet_iff] at hθ
  exact lem_KK_ge hp₁ hp₂ hρ₀ (by linarith [hθ.1, hθ.2]) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Type I lower bound: for $0 < p \le 2$, $0 \le \rho$, and $\theta \in T_1$,
$1 \le \Delta_p(\theta)$. -/
theorem lem_caseIIa_a {p ρ θ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hθ : θ ∈ typeOneSet ρ) :
    1 ≤ deltaP p ρ θ := by
  have hρ_le : ρ ≤ Real.pi / 2 := by rw [mem_typeOneSet_iff] at hθ; linarith
  have hsin_nonneg : 0 ≤ Real.sin ρ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hρ₀ (by linarith [Real.pi_pos])
  rcases le_or_gt 1 p with hp_ge1 | hp_lt1
  · linarith [lem_caseIIa_a_ge_one_add hp_ge1 hp₂ hρ₀ hθ, Real.rpow_nonneg hsin_nonneg p]
  · have h1 := lem_caseIIa_a_ge_one_add le_rfl (by norm_num) hρ₀ hθ
    rw [Real.rpow_one] at h1
    exact (by linarith : (1 : ℝ) ≤ deltaP 1 ρ θ).trans (deltaP_anti_exp hp₁ hp_lt1.le ρ θ)

/-- Strict Type I lower bound: for $0 < p \le 2$, $0 < \rho$, and $\theta \in T_1$,
$1 < \Delta_p(\theta)$. -/
theorem lem_caseIIa_a_gt_one {p ρ θ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ 2) (hρ₀ : 0 < ρ)
    (hθ : θ ∈ typeOneSet ρ) :
    1 < deltaP p ρ θ := by
  have hρ_le : ρ ≤ Real.pi / 2 := by rw [mem_typeOneSet_iff] at hθ; linarith
  have hsin_pos : 0 < Real.sin ρ := Real.sin_pos_of_mem_Ioo ⟨hρ₀, by linarith [Real.pi_pos]⟩
  rcases le_or_gt 1 p with hp_ge1 | hp_lt1
  · linarith [lem_caseIIa_a_ge_one_add hp_ge1 hp₂ hρ₀.le hθ, Real.rpow_pos_of_pos hsin_pos p]
  · have h1 := lem_caseIIa_a_ge_one_add le_rfl (by norm_num) hρ₀.le hθ
    rw [Real.rpow_one] at h1
    exact lt_of_lt_of_le (by linarith) (deltaP_anti_exp hp₁ hp_lt1.le ρ θ)

/-- On the Type II interval $[2\rho, \pi / 2 - \rho]$ with $0 \le \rho$,
$\Delta_p(\theta) = \sin^p(\theta - \rho) + \cos^p(\theta)$. -/
theorem deltaP_eq_of_mem_typeTwoSet {p ρ θ : ℝ} (hρ₀ : 0 ≤ ρ) (hθ : θ ∈ typeTwoSet ρ) :
    deltaP p ρ θ = (Real.sin (θ - ρ)) ^ p + (Real.cos θ) ^ p := by
  rw [mem_typeTwoSet_iff] at hθ
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hρ₀, Real.pi_pos], by linarith [hθ.2, hρ₀]⟩
  have hs : 0 ≤ Real.sin (θ - ρ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, hρ₀])
      (by linarith [hθ.2, hρ₀, Real.pi_pos])
  rw [deltaP_def, show θ - (Real.pi / 2 + ρ) = -(Real.pi / 2 - (θ - ρ)) by ring, Real.cos_neg,
    Real.cos_pi_div_two_sub, abs_of_nonneg hs, abs_of_nonneg hc]

/-- Intermediate minimization over the Type I variable in Case IIa: for $1 \le p \le 2$,
$0 \le \rho$, $\theta_1 \in T_1$, and $\theta_2 \in T_2$,
$1 + \sin^p(\rho) + \cos^p(\theta_2) + \sin^p(\theta_2 - \rho) \le
\Delta_p(\theta_1) + \Delta_p(\theta_2)$. -/
theorem deltaP_pair_ge_one_add {p ρ θ₁ θ₂ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hθ₁ : θ₁ ∈ typeOneSet ρ) (hθ₂ : θ₂ ∈ typeTwoSet ρ) :
    1 + (Real.sin ρ) ^ p + (Real.cos θ₂) ^ p + (Real.sin (θ₂ - ρ)) ^ p ≤
      deltaP p ρ θ₁ + deltaP p ρ θ₂ := by
  have h₁ := lem_caseIIa_a_ge_one_add hp₁ hp₂ hρ₀ hθ₁
  rw [deltaP_eq_of_mem_typeTwoSet hρ₀ hθ₂]
  linarith

/-- Type I/Type II pair inequality in Case IIa: for $0 < p \le \log 3 / \log 2$, $0 \le \rho$,
$\theta_1 \in T_1$, and $\theta_2 \in T_2$, $2 \le \Delta_p(\theta_1) + \Delta_p(\theta_2)$. -/
theorem lem_caseIIa_b {p ρ θ₁ θ₂ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 ≤ ρ)
    (hθ₁ : θ₁ ∈ typeOneSet ρ) (hθ₂ : θ₂ ∈ typeTwoSet ρ) :
    2 ≤ deltaP p ρ θ₁ + deltaP p ρ θ₂ := by
  have hanti := add_le_add (deltaP_anti_exp hp₁ hp₂ ρ θ₁) (deltaP_anti_exp hp₁ hp₂ ρ θ₂)
  have hstep := deltaP_pair_ge_one_add one_le_pCrit pCrit_lt_two.le hρ₀ hθ₁ hθ₂
  have htrig := sin_rpow_add_cos_rpow_add_sin_sub_ge_one pCrit_pos le_rfl hρ₀ hθ₂
  linarith

/-- Strict Type I/Type II pair inequality in Case IIa: for $0 < p \le \log 3 / \log 2$,
$0 < \rho < \pi / 6$, $\theta_1 \in T_1$, and $\theta_2 \in T_2$,
$2 < \Delta_p(\theta_1) + \Delta_p(\theta_2)$. -/
theorem lem_caseIIa_b_gt_two {p ρ θ₁ θ₂ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < Real.pi / 6) (hθ₁ : θ₁ ∈ typeOneSet ρ) (hθ₂ : θ₂ ∈ typeTwoSet ρ) :
    2 < deltaP p ρ θ₁ + deltaP p ρ θ₂ := by
  have hanti := add_le_add (deltaP_anti_exp hp₁ hp₂ ρ θ₁) (deltaP_anti_exp hp₁ hp₂ ρ θ₂)
  have hstep := deltaP_pair_ge_one_add one_le_pCrit pCrit_lt_two.le hρ₀.le hθ₁ hθ₂
  have htrig := sin_rpow_add_cos_rpow_add_sin_sub_gt_one pCrit_pos le_rfl hρ₀ hρ₁ hθ₂
  linarith

/-! ### Case IIb Type II single-angle, pair, and cross-term inequalities -/

/-- On $[2\rho + \alpha, \pi / 2 - \rho]$ with $0 \le \rho$ and $0 \le \alpha$, $E_p(\theta)$
coincides with $K_{p,\rho + \alpha}(\theta - (2\rho + \alpha))$. -/
theorem funcEp_eq_funcK_of_mem_Icc {p ρ α θ : ℝ} (hρ₀ : 0 ≤ ρ) (hα₀ : 0 ≤ α)
    (hθ : θ ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    funcEp p ρ α θ = funcK p (ρ + α) (θ - (2 * ρ + α)) := by
  set β : ℝ := θ - (2 * ρ + α)
  have hc₁ : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by unfold β; linarith [hθ.1, Real.pi_pos], by unfold β; linarith [hθ.2, hρ₀, hα₀]⟩
  have hc₂ : 0 ≤ Real.cos (Real.pi / 2 - (ρ + α) - β) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by unfold β; linarith [hθ.2, hρ₀, Real.pi_pos], by unfold β; linarith [hθ.1, hρ₀, hα₀]⟩
  rw [funcEp_def, funcK_def, show θ - (Real.pi / 2 + ρ) = -(Real.pi / 2 - (ρ + α) - β) by
    unfold β; ring, Real.cos_neg, abs_of_nonneg hc₂, abs_of_nonneg hc₁, add_comm]

/-- Strengthened Type II lower bound in Case IIb: for $1 \le p \le 2$, $0 \le \rho$,
$0 \le \alpha$, and $\theta \in [2\rho + \alpha, \pi / 2 - \rho]$,
$1 + \sin^p(\rho + \alpha) \le E_p(\theta)$. -/
theorem lem_type2_ge_one_add {p ρ α θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hα₀ : 0 ≤ α) (hθ : θ ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    1 + (Real.sin (ρ + α)) ^ p ≤ funcEp p ρ α θ := by
  rw [funcEp_eq_funcK_of_mem_Icc hρ₀ hα₀ hθ]
  exact lem_KK_ge hp₁ hp₂ (by positivity) (by linarith [hθ.1, hθ.2])
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Type II lower bound in Case IIb for $1 \le p \le 2$: every angle
$\theta \in [2\rho + \alpha, \pi / 2 - \rho]$ satisfies $1 \le E_p(\theta)$. -/
theorem lem_type2 {p ρ α θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ) (hα₀ : 0 ≤ α)
    (hθ : θ ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    1 ≤ funcEp p ρ α θ := by
  have hsin_nonneg : 0 ≤ Real.sin (ρ + α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [hθ.1, hθ.2, hρ₀, Real.pi_pos])
  linarith [lem_type2_ge_one_add hp₁ hp₂ hρ₀ hα₀ hθ, Real.rpow_nonneg hsin_nonneg p]

/-- Extended Type II lower bound in Case IIb for all $0 < p \le 2$: every angle
$\theta \in [2\rho + \alpha, \pi / 2 - \rho]$ satisfies $1 \le E_p(\theta)$. -/
theorem lem_type2_all_pos {p ρ α θ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hα₀ : 0 ≤ α) (hθ : θ ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    1 ≤ funcEp p ρ α θ := by
  rcases le_or_gt 1 p with hp_ge1 | hp_lt1
  · exact lem_type2 hp_ge1 hp₂ hρ₀ hα₀ hθ
  · exact (lem_type2 le_rfl (by norm_num) hρ₀ hα₀ hθ).trans
      (funcEp_anti_exp hp₁ hp_lt1.le ρ α θ)

/-- Strict Type II lower bound in Case IIb: for $0 < p \le 2$, $0 < \rho$, $0 \le \alpha$, and
$\theta \in [2\rho + \alpha, \pi / 2 - \rho]$, $1 < E_p(\theta)$. -/
theorem lem_type2_gt_one {p ρ α θ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ 2) (hρ₀ : 0 < ρ)
    (hα₀ : 0 ≤ α) (hθ : θ ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    1 < funcEp p ρ α θ := by
  have hsin_pos : 0 < Real.sin (ρ + α) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ.1, hθ.2, Real.pi_pos]⟩
  rcases le_or_gt 1 p with hp_ge1 | hp_lt1
  · linarith [lem_type2_ge_one_add hp_ge1 hp₂ hρ₀.le hα₀ hθ, Real.rpow_pos_of_pos hsin_pos p]
  · have h1 := lem_type2_ge_one_add le_rfl (by norm_num) hρ₀.le hα₀ hθ
    rw [Real.rpow_one] at h1
    exact lt_of_lt_of_le (by linarith) (funcEp_anti_exp hp₁ hp_lt1.le ρ α θ)

/-- Intermediate minimization over the Type II variable in Case IIb: for $1 \le p \le 2$,
$0 \le \rho$, $0 \le \alpha$, $\theta_{\mathrm{II}} \in [2\rho + \alpha, \pi / 2 - \rho]$, and
$\theta_{\mathrm{I}} \in T_1$, writing $\gamma = \alpha + \rho$ and
$\theta = \theta_{\mathrm{I}} - (\pi / 2 + \rho)$ yields
$1 + \sin^p(\gamma) + \cos^p(\theta) + |\cos(\pi / 2 + \gamma - \theta)|^p \le
E_p(\theta_{\mathrm{II}}) + E_p(\theta_{\mathrm{I}})$. -/
theorem funcEp_pair_ge_eqIIb {p ρ α θ_II θ_I : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hρ₀ : 0 ≤ ρ)
    (hα₀ : 0 ≤ α) (hθ₂ : θ_II ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ))
    (hθ₁ : θ_I ∈ typeOneSet ρ) :
    1 + (Real.sin (α + ρ)) ^ p + (Real.cos (θ_I - (Real.pi / 2 + ρ))) ^ p +
        |Real.cos (Real.pi / 2 + (α + ρ) - (θ_I - (Real.pi / 2 + ρ)))| ^ p ≤
      funcEp p ρ α θ_II + funcEp p ρ α θ_I := by
  have h₂ := lem_type2_ge_one_add hp₁ hp₂ hρ₀ hα₀ hθ₂
  rw [add_comm ρ α] at h₂
  rw [mem_typeOneSet_iff] at hθ₁
  set θ : ℝ := θ_I - (Real.pi / 2 + ρ)
  have hcθ : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by unfold θ; linarith [hθ₁.1, Real.pi_pos], by unfold θ; linarith [hθ₁.2, hρ₀]⟩
  rw [funcEp_def p ρ α θ_I, abs_of_nonneg hcθ,
    show θ_I - (2 * ρ + α) = Real.pi - (Real.pi / 2 + (α + ρ) - θ) by unfold θ; ring,
    Real.cos_pi_sub, abs_neg]
  linarith

/-- Case IIb Type II/Type I pair inequality: for $0 < p \le \log 3 / \log 2$, $0 \le \rho$,
$0 \le \alpha$, $\theta_{\mathrm{II}} \in [2\rho + \alpha, \pi / 2 - \rho]$, and
$\theta_{\mathrm{I}} \in T_1$, $2 \le E_p(\theta_{\mathrm{II}}) + E_p(\theta_{\mathrm{I}})$. -/
theorem funcEp_pair_ge_two {p ρ α θ_II θ_I : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 ≤ ρ)
    (hα₀ : 0 ≤ α) (hθ₂ : θ_II ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ))
    (hθ₁ : θ_I ∈ typeOneSet ρ) :
    2 ≤ funcEp p ρ α θ_II + funcEp p ρ α θ_I := by
  have hanti := add_le_add (funcEp_anti_exp hp₁ hp₂ ρ α θ_II) (funcEp_anti_exp hp₁ hp₂ ρ α θ_I)
  suffices hcrit : 2 ≤ funcEp pCrit ρ α θ_II + funcEp pCrit ρ α θ_I by linarith
  have heq := funcEp_pair_ge_eqIIb one_le_pCrit pCrit_lt_two.le hρ₀ hα₀ hθ₂ hθ₁
  rw [mem_typeOneSet_iff] at hθ₁
  set γ : ℝ := α + ρ
  set θ : ℝ := θ_I - (Real.pi / 2 + ρ)
  have hγ₀ : 0 ≤ γ := by unfold γ; positivity
  have hγ₁ : γ ≤ Real.pi / 2 := by unfold γ; linarith [hθ₂.1, hθ₂.2]
  have hθ₀ : 0 ≤ θ := by unfold θ; linarith [hθ₁.1]
  have hθ_ub : θ ≤ Real.pi / 2 - ρ := by unfold θ; linarith [hθ₁.2]
  rcases le_or_gt γ θ with hle | hlt
  · -- Case IIb.1: γ ≤ θ, write δ = θ - γ and apply the three-angle power-sine inequality.
    set δ : ℝ := θ - γ
    have hδ₀ : 0 ≤ δ := by unfold δ; linarith
    have hrem₀ : 0 ≤ Real.pi / 2 - γ - δ := by unfold δ; linarith [hθ_ub, hρ₀]
    have hsδ : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hδ₀ (by linarith [hrem₀, hγ₀, Real.pi_pos])
    rw [show Real.pi / 2 + γ - θ = Real.pi / 2 - δ by unfold δ; ring, Real.cos_pi_div_two_sub,
      abs_of_nonneg hsδ, show θ = Real.pi / 2 - (Real.pi / 2 - γ - δ) by unfold δ; ring,
      Real.cos_pi_div_two_sub] at heq
    linarith [lem_eps pCrit_pos le_rfl hγ₀ hδ₀ hrem₀ (by ring)]
  · -- Case IIb.2: θ < γ, apply endpoint minimization of `funcK` to `θ` and `π / 2 - γ`.
    have hkk := lem_KK_ge one_le_pCrit pCrit_lt_two.le (ν := γ - θ) (θ := θ)
      (by linarith) (by linarith) ⟨hθ₀, by linarith⟩
    rw [funcK_def, show Real.pi / 2 - (γ - θ) - θ = Real.pi / 2 - γ by ring,
      Real.cos_pi_div_two_sub] at hkk
    have hs_nonneg : 0 ≤ (Real.sin (γ - θ)) ^ pCrit :=
      Real.rpow_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) _
    linarith [Real.rpow_nonneg (abs_nonneg (Real.cos (Real.pi / 2 + γ - θ))) pCrit]

/-- Case IIb pair bound with $\theta_1 = 0$: for $0 < p \le \log 3 / \log 2$, $0 \le \rho$,
$0 \le \alpha$, and $\theta_{\mathrm{II}} \in [2\rho + \alpha, \pi / 2 - \rho]$,
$2 \le E_p(\theta_{\mathrm{II}}) + E_p(0)$. -/
theorem funcEp_pair_zero_ge_two {p ρ α θ_II : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 ≤ ρ)
    (hα₀ : 0 ≤ α) (hθ₂ : θ_II ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ)) :
    2 ≤ funcEp p ρ α θ_II + funcEp p ρ α 0 := by
  rw [funcEp_zero_eq_pi]
  exact funcEp_pair_ge_two hp₁ hp₂ hρ₀ hα₀ hθ₂
    (pi_mem_typeOneSet (by linarith [hθ₂.1, hθ₂.2]))

/-- Trigonometric simplification of $E_p(0) + |\cos((\pi / 2 + \rho) - (2\rho + \alpha))|^p$
for $0 \le \rho$ and $0 \le \alpha \le \pi / 2 - 3\rho$. -/
theorem funcEp_zero_add_cross_eq (p : ℝ) {ρ α : ℝ} (hρ₀ : 0 ≤ ρ) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ Real.pi / 2 - 3 * ρ) :
    funcEp p ρ α 0 + |Real.cos ((Real.pi / 2 + ρ) - (2 * ρ + α))| ^ p =
      (Real.sin ρ) ^ p + (Real.cos (2 * ρ + α)) ^ p + (Real.sin ((2 * ρ + α) - ρ)) ^ p := by
  have hsρ : 0 ≤ Real.sin ρ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hρ₀ (by linarith [Real.pi_pos])
  have hcβ : 0 ≤ Real.cos (2 * ρ + α) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs_sub : 0 ≤ Real.sin ((2 * ρ + α) - ρ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [funcEp_def, zero_sub, zero_sub, Real.cos_neg, Real.cos_neg]
  rw [show Real.pi / 2 + ρ - (2 * ρ + α) = Real.pi / 2 - ((2 * ρ + α) - ρ) by ring,
    Real.cos_pi_div_two_sub, abs_of_nonneg hs_sub,
    show Real.pi / 2 + ρ = Real.pi - (Real.pi / 2 - ρ) by ring, Real.cos_pi_sub, abs_neg,
    Real.cos_pi_div_two_sub, abs_of_nonneg hsρ, abs_of_nonneg hcβ]

/-- Strict Case IIb cross-term inequality combining $\theta_1 = 0$ with the reference cross-term
$|\cos(\theta_2 - \theta_3)|^p$: for $0 < p \le \log 3 / \log 2$, $0 < \rho < \pi / 6$, and
$0 \le \alpha \le \pi / 2 - 3\rho$,
$1 < E_p(0) + |\cos((\pi / 2 + \rho) - (2\rho + \alpha))|^p$. -/
theorem funcEp_zero_add_cross_gt_one {p ρ α : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < Real.pi / 6) (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi / 2 - 3 * ρ) :
    1 < funcEp p ρ α 0 + |Real.cos ((Real.pi / 2 + ρ) - (2 * ρ + α))| ^ p := by
  rw [funcEp_zero_add_cross_eq p hρ₀.le hα₀ hα₁]
  exact sin_rpow_add_cos_rpow_add_sin_sub_gt_one hp₁ hp₂ hρ₀ hρ₁ ⟨by linarith, by linarith⟩

/-! ### Finite-set bipartite pairing combinatorics and complete Case II excess -/

private lemma sum_bipartite_ge {ι : Type*} (g : ι → ℝ) :
    ∀ (B A : Finset ι), B.card ≤ A.card → (∀ a ∈ A, 1 ≤ g a) →
      (∀ a ∈ A, ∀ b ∈ B, 2 ≤ g a + g b) →
      ((A.card + B.card : ℕ) : ℝ) ≤ (∑ a ∈ A, g a) + (∑ b ∈ B, g b) := by
  classical
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro A _ ha _
    simp only [Finset.card_empty, add_zero, Finset.sum_empty]
    exact (by simp : (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ)).trans_le (Finset.sum_le_sum ha)
  | insert b B hbB ih =>
    intro A hcard ha hab
    rw [Finset.card_insert_of_notMem hbB] at hcard ⊢
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hrec := ih (A.erase a) (by rw [Finset.card_erase_of_mem haA]; omega)
      (fun x hx ↦ ha x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy ↦ hab x (Finset.mem_of_mem_erase hx) y (Finset.mem_insert_of_mem hy))
    have hpair : 2 ≤ g a + g b := hab a haA b (Finset.mem_insert_self b B)
    have hcast :
        ((A.card + (B.card + 1) : ℕ) : ℝ) = (((A.erase a).card + B.card : ℕ) : ℝ) + 2 := by
      rw [Finset.card_erase_of_mem haA]
      have hpos : 1 ≤ A.card := by omega
      push_cast [Nat.cast_sub hpos]; ring
    rw [← Finset.add_sum_erase A g haA, Finset.sum_insert hbB, hcast]
    linarith

private lemma sum_partition_ge_card {ι : Type*} [DecidableEq ι] {S A B : Finset ι} {g : ι → ℝ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = S) (hcard : B.card ≤ A.card)
    (ha : ∀ a ∈ A, 1 ≤ g a) (hab : ∀ a ∈ A, ∀ b ∈ B, 2 ≤ g a + g b) :
    (S.card : ℝ) ≤ ∑ x ∈ S, g x := by
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj]
  exact sum_bipartite_ge g B A hcard ha hab

private lemma fin_zero_ne_one (m : ℕ) : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := by simp

private lemma card_univ_erase_zero_one (m : ℕ) :
    (((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1).card = m := by
  have h1 : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
    Finset.mem_erase.mpr ⟨(fin_zero_ne_one m).symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

private lemma partition_erase_zero_one {ρ : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ} (hρ₀ : 0 < ρ)
    (hθ : ∀ k : Fin m, θ k.succ.succ ∈ typeOneSet ρ ∪ typeTwoSet ρ)
    [DecidablePred fun i ↦ θ i ∈ typeOneSet ρ]
    [DecidablePred fun i ↦ θ i ∈ typeTwoSet ρ] :
    let S := ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1
    Disjoint (S.filter fun i ↦ θ i ∈ typeOneSet ρ) (S.filter fun i ↦ θ i ∈ typeTwoSet ρ) ∧
      (S.filter fun i ↦ θ i ∈ typeOneSet ρ) ∪ (S.filter fun i ↦ θ i ∈ typeTwoSet ρ) = S := by
  intro S
  refine ⟨Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    Set.disjoint_left.mp (disjoint_typeOneSet_typeTwoSet hρ₀)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2, ?_⟩
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hiS ↦ ?_⟩
  have hi1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hiS).1 (Fin.ext (by simp [h]))
  have hi0 : i.1 ≠ 0 := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1 (Fin.ext h)
  have hik : (⟨i.1 - 2, by omega⟩ : Fin m).succ.succ = i := by
    ext; simp only [Fin.val_succ]; omega
  rcases hik ▸ hθ ⟨i.1 - 2, by omega⟩ with hk1 | hk2
  · exact Or.inl ⟨hiS, hk1⟩
  · exact Or.inr ⟨hiS, hk2⟩

/-- Non-strict Case IIa pairing bound: when the Type I count among
$\{\theta_3, \ldots, \theta_N\}$ is at least the Type II count, the reference pair
$(i_0, j_0) = (0, 1)$ satisfies
$m \le \sum_{i \neq 0, 1} (|\cos(\theta_i - \theta_0)|^p + |\cos(\theta_i - \theta_1)|^p)$. -/
theorem caseIIa_sum_ge {p ρ : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ}
    (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 < ρ)
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = Real.pi / 2 + ρ)
    (hθ : ∀ k : Fin m, θ k.succ.succ ∈ typeOneSet ρ ∪ typeTwoSet ρ)
    [DecidablePred fun i ↦ θ i ∈ typeOneSet ρ]
    [DecidablePred fun i ↦ θ i ∈ typeTwoSet ρ]
    (hcard :
      ((((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1).filter
          (fun i ↦ θ i ∈ typeTwoSet ρ)).card ≤
        ((((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1).filter
          (fun i ↦ θ i ∈ typeOneSet ρ)).card) :
    (m : ℝ) ≤
      ∑ i ∈ ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1,
        (|Real.cos (θ i - θ 0)| ^ p + |Real.cos (θ i - θ 1)| ^ p) := by
  set S : Finset (Fin (m + 2)) := ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1
  obtain ⟨hdisj, hunion⟩ := partition_erase_zero_one hρ₀ hθ
  have hsum_eq :
      ∑ i ∈ S, (|Real.cos (θ i - θ 0)| ^ p + |Real.cos (θ i - θ 1)| ^ p) =
        ∑ i ∈ S, deltaP p ρ (θ i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hθ₀, hθ₁, sub_zero, deltaP_def, add_comm]
  have hcardS : (S.card : ℝ) = m := by exact_mod_cast card_univ_erase_zero_one m
  rw [← hcardS, hsum_eq]
  exact sum_partition_ge_card hdisj hunion hcard
    (fun a ha ↦ lem_caseIIa_a hp₁ (hp₂.trans pCrit_lt_two.le) hρ₀.le (Finset.mem_filter.mp ha).2)
    (fun a ha b hb ↦ lem_caseIIa_b hp₁ hp₂ hρ₀.le (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2)

/-- Complete Case II strict inductive excess (covering both Case IIa and Case IIb): for
$0 < p \le \log 3 / \log 2$, $0 < \rho < \pi / 6$, $\theta_0 = 0$,
$\theta_1 = \pi / 2 + \rho$, and $\theta_{k + 2} \in T_1 \cup T_2$ for all $k : \mathrm{Fin}\, m$,
there exist distinct indices $i_0 \neq j_0$ in $\mathrm{Fin}(m + 2)$ such that
$m < \sum_{i \neq i_0, j_0} (|\cos(\theta_i - \theta_{i_0})|^p +
|\cos(\theta_i - \theta_{j_0})|^p) + |\cos(\theta_{i_0} - \theta_{j_0})|^p$. -/
theorem caseTwo_exists_pair_strict_excess {p ρ : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ}
    (hp₁ : 0 < p) (hp₂ : p ≤ pCrit) (hρ₀ : 0 < ρ) (hρ₁ : ρ < Real.pi / 6)
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = Real.pi / 2 + ρ)
    (hθ : ∀ k : Fin m, θ k.succ.succ ∈ typeOneSet ρ ∪ typeTwoSet ρ) :
    ∃ i₀ j₀ : Fin (m + 2), i₀ ≠ j₀ ∧
      (m : ℝ) <
        (∑ i ∈ (Finset.univ.erase i₀).erase j₀,
          (|Real.cos (θ i - θ i₀)| ^ p + |Real.cos (θ i - θ j₀)| ^ p)) +
        |Real.cos (θ i₀ - θ j₀)| ^ p := by
  classical
  set S : Finset (Fin (m + 2)) := ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase 1
  set T₁ : Finset (Fin (m + 2)) := S.filter (fun i ↦ θ i ∈ typeOneSet ρ)
  set T₂ : Finset (Fin (m + 2)) := S.filter (fun i ↦ θ i ∈ typeTwoSet ρ)
  obtain ⟨hdisj, hunion⟩ := partition_erase_zero_one hρ₀ hθ
  have hT₁_def : T₁ = S.filter (fun i ↦ θ i ∈ typeOneSet ρ) := rfl
  have hT₂_def : T₂ = S.filter (fun i ↦ θ i ∈ typeTwoSet ρ) := rfl
  have hunion' : T₁ ∪ T₂ = S := hunion
  have hdisj' : Disjoint T₁ T₂ := hdisj
  rcases le_or_gt T₂.card T₁.card with hIIa | hIIb
  · -- Case IIa: `#T₂ ≤ #T₁`; choose `(i₀, j₀) = (0, 1)` and add the positive cross-term.
    refine ⟨0, 1, fin_zero_ne_one m, ?_⟩
    have hsum := caseIIa_sum_ge hp₁ hp₂ hρ₀ hθ₀ hθ₁ hθ hIIa
    have hsin_pos : 0 < Real.sin ρ := Real.sin_pos_of_mem_Ioo ⟨hρ₀, by linarith [Real.pi_pos]⟩
    have hcross : 0 < |Real.cos (θ 0 - θ 1)| ^ p := by
      rw [hθ₀, hθ₁, zero_sub, Real.cos_neg,
        show Real.pi / 2 + ρ = Real.pi - (Real.pi / 2 - ρ) by ring, Real.cos_pi_sub, abs_neg,
        Real.cos_pi_div_two_sub, abs_of_pos hsin_pos]
      exact Real.rpow_pos_of_pos hsin_pos p
    linarith
  · -- Case IIb: `#T₁ < #T₂`; choose `i₀ = 1` and `j₀ ∈ T₂` minimizing `θ`.
    have hT₂_ne : (T₂ : Set (Fin (m + 2))).Nonempty :=
      Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
      (T₂ : Set (Fin (m + 2))).exists_min_image θ T₂.finite_toSet hT₂_ne
    rw [Finset.mem_coe] at hj₀_mem
    have hj₀S : j₀ ∈ S := (Finset.mem_filter.mp hj₀_mem).1
    have hj₀T₂ : θ j₀ ∈ typeTwoSet ρ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_ne_1 : j₀ ≠ 1 := (Finset.mem_erase.mp hj₀S).1
    have hj₀_ne_0 : j₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₀S).2).1
    refine ⟨1, j₀, hj₀_ne_1.symm, ?_⟩
    rw [mem_typeTwoSet_iff] at hj₀T₂
    set α : ℝ := θ j₀ - 2 * ρ
    have hα₀ : 0 ≤ α := by unfold α; linarith [hj₀T₂.1]
    have hα₁ : α ≤ Real.pi / 2 - 3 * ρ := by unfold α; linarith [hj₀T₂.2]
    have hθj₀ : θ j₀ = 2 * ρ + α := by unfold α; ring
    set U : Finset (Fin (m + 2)) := (Finset.univ.erase 1).erase j₀
    have h0_mem_U : (0 : Fin (m + 2)) ∈ U :=
      Finset.mem_erase.mpr ⟨hj₀_ne_0.symm,
        Finset.mem_erase.mpr ⟨fin_zero_ne_one m, Finset.mem_univ _⟩⟩
    have hU_erase : U.erase 0 = S.erase j₀ := by
      ext x; simp only [U, S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hsum_split :
        (∑ i ∈ U, (|Real.cos (θ i - θ 1)| ^ p + |Real.cos (θ i - θ j₀)| ^ p)) =
          funcEp p ρ α 0 + ∑ i ∈ S.erase j₀, funcEp p ρ α (θ i) := by
      rw [← Finset.add_sum_erase U _ h0_mem_U, hU_erase]
      congr 1
      · rw [hθ₀, hθ₁, hθj₀, funcEp_def]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ₁, hθj₀, funcEp_def]
    have hj₀_not_T₁ : j₀ ∉ T₁ := Finset.disjoint_right.mp hdisj' hj₀_mem
    have hpart_union : (T₂.erase j₀) ∪ T₁ = S.erase j₀ := by
      rw [← hunion']
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      refine ⟨fun h ↦ h.elim (fun hx ↦ ⟨hx.1, Or.inr hx.2⟩)
        (fun hx1 ↦ ⟨fun hxj ↦ hj₀_not_T₁ (hxj ▸ hx1), Or.inl hx1⟩), fun hx ↦ ?_⟩
      rcases hx.2 with hx1 | hx2
      · exact Or.inr hx1
      · exact Or.inl ⟨hx.1, hx2⟩
    have h_Icc : ∀ a ∈ T₂.erase j₀, θ a ∈ Set.Icc (2 * ρ + α) (Real.pi / 2 - ρ) := fun a ha ↦ by
      have haT₂ : a ∈ T₂ := Finset.mem_of_mem_erase ha
      exact ⟨hθj₀.symm.trans_le (hj₀_min a (Finset.mem_coe.mpr haT₂)),
        (mem_typeTwoSet_iff.mp (Finset.mem_filter.mp haT₂).2).2⟩
    have hpart_card : T₁.card ≤ (T₂.erase j₀).card := by
      rw [Finset.card_erase_of_mem hj₀_mem]
      exact Nat.le_sub_one_of_lt hIIb
    have hS_erase_ge :
        (((S.erase j₀).card : ℕ) : ℝ) ≤ ∑ i ∈ S.erase j₀, funcEp p ρ α (θ i) :=
      sum_partition_ge_card (hdisj'.symm.mono_left (Finset.erase_subset j₀ T₂)) hpart_union
        hpart_card
        (fun a ha ↦ lem_type2_all_pos hp₁ (hp₂.trans pCrit_lt_two.le) hρ₀.le hα₀ (h_Icc a ha))
        (fun a ha b hb ↦ funcEp_pair_ge_two hp₁ hp₂ hρ₀.le hα₀ (h_Icc a ha)
          (Finset.mem_filter.mp hb).2)
    have hm_pos : 1 ≤ m := by
      have hposS : 0 < S.card := Finset.card_pos.mpr ⟨j₀, hj₀S⟩
      linarith [card_univ_erase_zero_one m]
    rw [Finset.card_erase_of_mem hj₀S, card_univ_erase_zero_one m, Nat.cast_sub hm_pos,
      Nat.cast_one] at hS_erase_ge
    have hcross_gt : 1 < funcEp p ρ α 0 + |Real.cos (θ 1 - θ j₀)| ^ p := by
      rw [hθ₁, hθj₀]
      exact funcEp_zero_add_cross_gt_one hp₁ hp₂ hρ₀ hρ₁ hα₀ hα₁
    rw [hsum_split]
    linarith

/-! ### Errata counterexample for the Case IIb pairing inequality without cross-term -/

/-- Counterexample showing that at $N = 5$ and $p = \log 3 / \log 2$, there exists
$\rho \in (0, \pi / 6)$ such that $\theta = (0, \pi / 2 + \rho, 2\rho, 2\rho, \pi)$ satisfies
every Case IIb assumption (including minimal angular proximity $\rho$ to $\pi / 2$ across all
distinct pairs, strictly more Type II than Type I angles among $\{\theta_2, \theta_3, \theta_4\}$,
and $\theta_2 = 2\rho$ minimizing $\theta$ among Type II angles), while the sum over
$i \notin \{1, 2\}$ (corresponding to $1$-indexed $\{2, 3\}$) without the cross-term
$|\cos(\theta_1 - \theta_2)|^p$ is strictly less than $N - 2 = 3$. -/
theorem errata_eq_diff_caseIIb :
    ∃ ρ ∈ Set.Ioo 0 (Real.pi / 6),
      ∃ θ : Fin 5 → ℝ,
        θ 0 = 0 ∧ θ 1 = Real.pi / 2 + ρ ∧ θ 2 = 2 * ρ ∧ θ 3 = 2 * ρ ∧ θ 4 = Real.pi ∧
          (∀ k : Fin 3, θ k.succ.succ ∈ typeOneSet ρ ∪ typeTwoSet ρ) ∧
          (∀ i j : Fin 5, i ≠ j → Real.sin ρ ≤ |Real.cos (θ i - θ j)|) ∧
          θ 2 ∈ typeTwoSet ρ ∧ θ 3 ∈ typeTwoSet ρ ∧ θ 4 ∈ typeOneSet ρ ∧
          θ 2 ∉ typeOneSet ρ ∧ θ 3 ∉ typeOneSet ρ ∧ θ 4 ∉ typeTwoSet ρ ∧
          (∀ k : Fin 3, θ k.succ.succ ∈ typeTwoSet ρ → θ 2 ≤ θ k.succ.succ) ∧
          (∑ i ∈ (Finset.univ.erase (1 : Fin 5)).erase 2,
            (|Real.cos (θ i - θ 1)| ^ pCrit + |Real.cos (θ i - θ 2)| ^ pCrit)) < 3 := by
  set g : ℝ → ℝ := fun r ↦
    1 + 3 * |Real.sin r| ^ pCrit + 2 * |Real.cos (2 * r)| ^ pCrit
  have hg_cont : Continuous g := by
    unfold g
    exact (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr pCrit_pos.le))).add
      (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).abs.rpow_const fun _ ↦ Or.inr pCrit_pos.le))
  have hg_pi6 : g (Real.pi / 6) = 8 / 3 := by
    unfold g
    rw [Real.sin_pi_div_six, show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), half_rpow_pCrit]
    norm_num
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (1 / 3) (by norm_num)
  set ε : ℝ := min (δ / 2) (Real.pi / 12)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by positivity)
  have hε_le_pi12 : ε ≤ Real.pi / 12 := min_le_right _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  set ρ : ℝ := Real.pi / 6 - ε
  have hρ₀ : 0 < ρ := by unfold ρ; linarith [Real.pi_pos]
  have hρ₁ : ρ < Real.pi / 6 := by unfold ρ; linarith
  have hg_lt : g ρ < 3 := by
    have hdist : dist (g ρ) (g (Real.pi / 6)) < 1 / 3 := by
      refine hδ ?_
      rw [Real.dist_eq, show ρ - Real.pi / 6 = -ε by unfold ρ; ring, abs_neg, abs_of_pos hε_pos]
      exact hε_lt_δ
    rw [hg_pi6, Real.dist_eq, abs_lt] at hdist
    linarith
  let θ : Fin 5 → ℝ := ![0, Real.pi / 2 + ρ, 2 * ρ, 2 * ρ, Real.pi]
  have hθ0 : θ 0 = 0 := rfl
  have hθ1 : θ 1 = Real.pi / 2 + ρ := rfl
  have hθ2 : θ 2 = 2 * ρ := rfl
  have hθ3 : θ 3 = 2 * ρ := rfl
  have hθ4 : θ 4 = Real.pi := rfl
  have h2_T₂ : 2 * ρ ∈ typeTwoSet ρ := mem_typeTwoSet_iff.mpr ⟨le_rfl, by linarith⟩
  have hpi_T₁ : Real.pi ∈ typeOneSet ρ :=
    mem_typeOneSet_iff.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩
  have h2_not_T₁ : 2 * ρ ∉ typeOneSet ρ := by
    rw [mem_typeOneSet_iff]; intro h; linarith [h.1]
  have hpi_not_T₂ : Real.pi ∉ typeTwoSet ρ := by
    rw [mem_typeTwoSet_iff]; intro h; linarith [h.2, Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin ρ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hρ₀.le (by linarith [Real.pi_pos])
  have hcos2ρ_nonneg : 0 ≤ Real.cos (2 * ρ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_eq_1 : |Real.cos (0 - (Real.pi / 2 + ρ))| = Real.sin ρ := by
    rw [zero_sub, Real.cos_neg, show Real.pi / 2 + ρ = Real.pi - (Real.pi / 2 - ρ) by ring,
      Real.cos_pi_sub, abs_neg, Real.cos_pi_div_two_sub, abs_of_nonneg hsin_nonneg]
  have hsin_eq_2 : |Real.cos ((Real.pi / 2 + ρ) - 2 * ρ)| = Real.sin ρ := by
    rw [show (Real.pi / 2 + ρ) - 2 * ρ = Real.pi / 2 - ρ by ring, Real.cos_pi_div_two_sub,
      abs_of_nonneg hsin_nonneg]
  have hsin_eq_3 : |Real.cos ((Real.pi / 2 + ρ) - Real.pi)| = Real.sin ρ := by
    rw [show (Real.pi / 2 + ρ) - Real.pi = -(Real.pi / 2 - ρ) by ring, Real.cos_neg,
      Real.cos_pi_div_two_sub, abs_of_nonneg hsin_nonneg]
  have hsymm : ∀ x y : ℝ, |Real.cos (x - y)| = |Real.cos (y - x)| := fun x y ↦ by
    rw [← neg_sub y x, Real.cos_neg]
  refine ⟨ρ, ⟨hρ₀, hρ₁⟩, θ, hθ0, hθ1, hθ2, hθ3, hθ4, ?_, ?_,
    hθ2.symm ▸ h2_T₂, hθ3.symm ▸ h2_T₂, hθ4.symm ▸ hpi_T₁,
    hθ2.symm ▸ h2_not_T₁, hθ3.symm ▸ h2_not_T₁, hθ4.symm ▸ hpi_not_T₂, ?_, ?_⟩
  · intro k; fin_cases k
    · exact Or.inr h2_T₂
    · exact Or.inr h2_T₂
    · exact Or.inl hpi_T₁
  · have hcos2ρ_ge : Real.sin ρ ≤ |Real.cos (2 * ρ)| := by
      rw [abs_of_nonneg hcos2ρ_nonneg, ← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hval : ∀ i : Fin 5,
        θ i = 0 ∨ θ i = Real.pi / 2 + ρ ∨ θ i = 2 * ρ ∨ θ i = Real.pi := fun i ↦ by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    intro i j hij
    rcases hval i with hi | hi | hi | hi <;> rcases hval j with hj | hj | hj | hj <;>
      rw [hi, hj]
    all_goals try (rw [sub_self, Real.cos_zero, abs_one]; exact Real.sin_le_one ρ)
    · rw [hsin_eq_1]
    · rw [zero_sub, Real.cos_neg]; exact hcos2ρ_ge
    · rw [zero_sub, Real.cos_neg, Real.cos_pi, abs_neg, abs_one]; exact Real.sin_le_one ρ
    · rw [hsymm, hsin_eq_1]
    · rw [hsin_eq_2]
    · rw [hsin_eq_3]
    · rw [sub_zero]; exact hcos2ρ_ge
    · rw [hsymm, hsin_eq_2]
    · rw [hsymm, Real.cos_pi_sub, abs_neg]; exact hcos2ρ_ge
    · rw [sub_zero, Real.cos_pi, abs_neg, abs_one]; exact Real.sin_le_one ρ
    · rw [hsymm, hsin_eq_3]
    · rw [Real.cos_pi_sub, abs_neg]; exact hcos2ρ_ge
  · intro k hk; fin_cases k
    · exact le_rfl
    · exact le_rfl
    · exact (hpi_not_T₂ hk).elim
  · have hset :
        ((Finset.univ : Finset (Fin 5)).erase 1).erase 2 = ({0, 3, 4} : Finset (Fin 5)) := by
      decide
    rw [hset]
    have hsum :
        (∑ i ∈ ({0, 3, 4} : Finset (Fin 5)),
          (|Real.cos (θ i - θ 1)| ^ pCrit + |Real.cos (θ i - θ 2)| ^ pCrit)) = g ρ := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hθ0, hθ1, hθ2, hθ3, hθ4, hsin_eq_1, zero_sub, Real.cos_neg, hsymm (2 * ρ), hsin_eq_2,
        sub_self, Real.cos_zero, abs_one, Real.one_rpow, hsymm Real.pi (Real.pi / 2 + ρ),
        hsin_eq_3, Real.cos_pi_sub, abs_neg]
      unfold g
      rw [abs_of_nonneg hsin_nonneg]
      ring
    rw [hsum]
    exact hg_lt

end Papers.arxiv_2212_04444

end
