module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Bara, Paolo Turrini, Giulia
   Andrighetto, "Enabling Imitation-Based Cooperation in Dynamic Social Networks",
   arXiv:2202.03972 (v1), https://arxiv.org/abs/2202.03972. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2202_03972.UpdateRules

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed-Strategy Exact Solutions, Core-Periphery Structure, and Dynamical Flows

Formalization of Section 5.1 ("Fixed Strategy") and Appendix B ("Dynamical Systems") of
*Enabling Imitation-Based Cooperation in Dynamic Social Networks* (`arXiv:2202.03972v1`).

## Main declarations

* `extremePopAdjSol`: Analytical ODE solution $\tilde{a}_{ij}(t)$ under Extreme Popularity
  (`hasDerivAt_extremePopAdjSol`, `extremePopAdjSol_unique`, `extremePopAdjSol_mem_Icc`,
  `tendsto_extremePopAdjSol`).
* `offDiagDegree`, `extremePopDegSol_eq`, `tendsto_extremePopDegSol`: Exact evolution and limit
  of off-diagonal vertex degrees $k_i(t)$.
* `expectedAvgPayoffOffDiag`, `extremePopSteadyAvgPayoff`, `extremePopAvgPayoff_eq`,
  `tendsto_extremePopAvgPayoff`: Exact evolution and steady-state limit $\bar{\pi}_*$ of
  average payoff.
* `ccGraphEdgeCount`, `cdGraphEdgeCount`, `avgPayoff_eq_edgeCounts`,
  `avgPayoff_eq_steady_iff`: Graph edge-count characterization $4X + 2Y = (N + C - 2)C$
  and CCDP steady-state counts.
* `extremePopFlow`, `extremePopFlow_isForwardInvariant`: Realization of Extreme Popularity as a
  `Mathlib.Dynamics.Flow` on `Matrix V V ℝ` and forward invariance of `[0, 1]^{V × V}`.
* `errata_flow_zero_axiom_collapses`: Counterexample documenting the Appendix B `Φ(x, 0) = 0`
  flow axiom discrepancy.
* `expectedCCEdges`, `expectedCDEdges`, `expectedDDEdges`, `maxCCEdges`, `maxCDEdges`,
  `maxDDEdges`, `activeLinking_hasDerivAt_X`, `activeLinking_hasDerivAt_Y`,
  `activeLinking_hasDerivAt_Z`, `linearRelaxSol`, `activeLinkingSteadyCount`,
  `activeLinkingFlow`: Active Linking edge-type ODEs, steady states, and flow realization.

## Source correspondence

* `extremePopAdjSol`, `extremePopDegSol_eq`, `extremePopAvgPayoff_eq`,
  `extremePopSteadyAvgPayoff`: `main.tex`
  (`eq:aij_extreme_popularity`, `eq:pi_t_extreme_popularity`, `eq:pistar_extreme_popularity`).
* `avgPayoff_eq_steady_iff`: `main.tex` (Section 5.1, line 362;
  CCDP structure in `fig:core-periphery`).
* `activeLinking_hasDerivAt_X`, `activeLinking_hasDerivAt_Y`, `activeLinking_hasDerivAt_Z`,
  `activeLinkingSteadyCount`: `main.tex` (Section 5.1, lines
  364–378).
* `extremePopFlow`, `errata_flow_zero_axiom_collapses`:
  `main.tex` (Appendix B, Definition of Flow).

## Formalization Notes

In Appendix B (Definition of Flow, `main.tex:493-499`), the identity axiom is printed as
`Φ(x, 0) = 0` rather than `Φ(x, 0) = x`. As shown in `errata_flow_zero_axiom_collapses`,
`Φ(x, 0) = 0` together with the semigroup law forces `Φ(x, t) = Φ(0, t)`, excluding
nontrivial linear flows such as `x ↦ x * exp (-t)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_03972

open Filter Finset Matrix
open scoped Topology

private lemma sum_filter_ne_add_self {W : Type*} [Fintype W] [DecidableEq W]
    (i : W) (f : W → ℝ) :
    (∑ j ∈ Finset.univ.filter (· ≠ i), f j) + f i = ∑ j : W, f j := by
  have hfilt : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := by
    ext j
    simp [and_comm]
  rw [hfilt, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private lemma card_filter_ne_eq {W : Type*} [Fintype W] [DecidableEq W] (i : W) :
    (Finset.univ.filter (· ≠ i)).card = Fintype.card W - 1 := by
  have hfilt : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := by
    ext j
    simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-! ## Scalar Linear Relaxation ODE Helper -/

section LinearRelaxation

/-- Exact solution $y(t) = (y_0 - y_*) e^{-r t} + y_*$ to the linear relaxation ODE
$y'(t) = r (y_* - y(t))$ with $y(0) = y_0$. -/
def linearRelaxSol (r y₀ yStar t : ℝ) : ℝ :=
  (y₀ - yStar) * Real.exp (-r * t) + yStar

theorem linearRelaxSol_def (r y₀ yStar t : ℝ) :
    linearRelaxSol r y₀ yStar t = (y₀ - yStar) * Real.exp (-r * t) + yStar :=
  rfl

@[simp]
theorem linearRelaxSol_zero (r y₀ yStar : ℝ) :
    linearRelaxSol r y₀ yStar 0 = y₀ := by
  simp [linearRelaxSol_def]

theorem hasDerivAt_linearRelaxSol (r y₀ yStar t : ℝ) :
    HasDerivAt (linearRelaxSol r y₀ yStar) (r * (yStar - linearRelaxSol r y₀ yStar t)) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-r * τ)) (Real.exp (-r * t) * (-r)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -r * τ) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    exact (Real.hasDerivAt_exp (-r * t)).comp t hlin
  have hfull : HasDerivAt (fun τ : ℝ ↦ (y₀ - yStar) * Real.exp (-r * τ) + yStar)
      ((y₀ - yStar) * (Real.exp (-r * t) * (-r))) t := by
    simpa using (hexp.const_mul (y₀ - yStar)).add_const yStar
  have hfun : linearRelaxSol r y₀ yStar = fun τ ↦ (y₀ - yStar) * Real.exp (-r * τ) + yStar := by
    ext τ
    rfl
  rw [hfun]
  convert hfull using 1
  dsimp only
  ring

/-- Uniqueness of solutions to $y'(t) = r (y_* - y(t))$, $y(0) = y_0$. -/
theorem linearRelaxSol_unique {r y₀ yStar : ℝ} {γ : ℝ → ℝ}
    (hγ0 : γ 0 = y₀) (hγd : ∀ t : ℝ, HasDerivAt γ (r * (yStar - γ t)) t) (t : ℝ) :
    γ t = linearRelaxSol r y₀ yStar t := by
  let g : ℝ → ℝ := fun τ ↦ (γ τ - yStar) * Real.exp (r * τ)
  have hgd : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦ by
    have h1 : HasDerivAt (fun u ↦ γ u - yStar) (r * (yStar - γ τ)) τ :=
      (hγd τ).sub_const yStar
    have h2 : HasDerivAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * τ) * r) τ := by
      have hlin : HasDerivAt (fun u : ℝ ↦ r * u) r τ := by
        simpa using (hasDerivAt_id τ).const_mul r
      exact (Real.hasDerivAt_exp (r * τ)).comp τ hlin
    convert h1.mul h2 using 1
    ring
  have hdiff : Differentiable ℝ g := fun τ ↦ (hgd τ).differentiableAt
  have hzero : ∀ τ : ℝ, deriv g τ = 0 := fun τ ↦ (hgd τ).deriv
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hdiff hzero t 0
  simp only [g, mul_zero, Real.exp_zero, mul_one, hγ0] at hconst
  have hmul : γ t - yStar = (y₀ - yStar) * Real.exp (-r * t) := by
    calc
      γ t - yStar = ((γ t - yStar) * Real.exp (r * t)) * Real.exp (-r * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : r * t + -r * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ = (y₀ - yStar) * Real.exp (-r * t) := by rw [hconst]
  rw [linearRelaxSol_def]
  linarith

theorem tendsto_linearRelaxSol {r : ℝ} (hr : 0 < r) (y₀ yStar : ℝ) :
    Tendsto (linearRelaxSol r y₀ yStar) atTop (𝓝 yStar) := by
  have hbot : Tendsto (fun t : ℝ ↦ r * t) atTop atTop := tendsto_id.const_mul_atTop hr
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hbot).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  have hfun : linearRelaxSol r y₀ yStar = fun t ↦ (y₀ - yStar) * Real.exp (-r * t) + yStar := by
    ext t
    rfl
  rw [hfun]
  simpa using (tendsto_const_nhds.mul hlim).add tendsto_const_nhds

theorem linearRelaxSol_mem_Icc {r y₀ yStar M t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) M) (hyStar : yStar ∈ Set.Icc (0 : ℝ) M) :
    linearRelaxSol r y₀ yStar t ∈ Set.Icc (0 : ℝ) M := by
  have hexp0 : 0 ≤ Real.exp (-r * t) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [linearRelaxSol_def]
  have hconv : (y₀ - yStar) * Real.exp (-r * t) + yStar =
      Real.exp (-r * t) * y₀ + (1 - Real.exp (-r * t)) * yStar := by ring
  rw [hconv]
  constructor
  · exact add_nonneg (mul_nonneg hexp0 hy₀.1) (mul_nonneg (sub_nonneg.mpr hexp1) hyStar.1)
  · nlinarith [hy₀.2, hyStar.2]

end LinearRelaxation

/-! ## Section 5.1: Extreme Popularity with Fixed Strategies -/

section ExtremePopFixed

variable {V : Type*}

/-- Analytical ODE solution $\tilde{a}_{ij}(t) =
(\alpha_{ij} - \frac{s_i + s_j}{2}) e^{-t/\tau_g} + \frac{s_i + s_j}{2}$
for Extreme Popularity with fixed strategies `s` (Eq. `eq:aij_extreme_popularity`). -/
def extremePopAdjSol (τg : ℝ) (s : V → ℝ) (α : Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ linearRelaxSol (1 / τg) (α i j) ((s i + s j) / 2) t

theorem extremePopAdjSol_apply (τg : ℝ) (s : V → ℝ) (α : Matrix V V ℝ) (t : ℝ) (i j : V) :
    extremePopAdjSol τg s α t i j =
      (α i j - (s i + s j) / 2) * Real.exp (-t / τg) + (s i + s j) / 2 := by
  simp only [extremePopAdjSol, Matrix.of_apply, linearRelaxSol_def]
  ring_nf

@[simp]
theorem extremePopAdjSol_zero (τg : ℝ) (s : V → ℝ) (α : Matrix V V ℝ) :
    extremePopAdjSol τg s α 0 = α := by
  ext i j
  simp [extremePopAdjSol_apply]

theorem extremePopAdjSol_isSymm (τg : ℝ) (s : V → ℝ) {α : Matrix V V ℝ}
    (hα : α.IsSymm) (t : ℝ) : (extremePopAdjSol τg s α t).IsSymm := by
  ext i j
  have hij : α j i = α i j := by
    have h := congr_fun (congr_fun hα.eq i) j
    simpa [Matrix.transpose_apply] using h
  simp only [Matrix.transpose_apply, extremePopAdjSol_apply, hij]
  ring

theorem hasDerivAt_extremePopAdjSol {τg : ℝ} (hτ : τg ≠ 0) (s : V → ℝ) (α : Matrix V V ℝ)
    (i j : V) (t : ℝ) :
    HasDerivAt (fun τ ↦ extremePopAdjSol τg s α τ i j)
      (extremePopField τg (s i) (s j) (extremePopAdjSol τg s α t i j)) t := by
  have hd := hasDerivAt_linearRelaxSol (1 / τg) (α i j) ((s i + s j) / 2) t
  have hfun : (fun τ ↦ extremePopAdjSol τg s α τ i j) =
      linearRelaxSol (1 / τg) (α i j) ((s i + s j) / 2) := by
    ext τ
    simp only [extremePopAdjSol_apply, linearRelaxSol_def]
    ring_nf
  rw [hfun]
  convert hd using 1
  simp only [extremePopField_def, extremePopAdjSol_apply]
  have hrel : linearRelaxSol (1 / τg) (α i j) ((s i + s j) / 2) t =
      (α i j - (s i + s j) / 2) * Real.exp (-t / τg) + (s i + s j) / 2 := by
    rw [linearRelaxSol_def]
    ring_nf
  rw [hrel]
  field_simp [hτ]

/-- Each coordinate $\tilde{a}_{ij}(t)$ is an integral curve of `extremePopField`. -/
theorem isIntegralCurve_extremePopAdjSol {τg : ℝ} (hτ : τg ≠ 0) (s : V → ℝ)
    (α : Matrix V V ℝ) (i j : V) :
    IsIntegralCurve (fun t ↦ extremePopAdjSol τg s α t i j)
      (fun _ x ↦ extremePopField τg (s i) (s j) x) := by
  rw [← isIntegralCurveOn_univ]
  intro t _
  exact (hasDerivAt_extremePopAdjSol hτ s α i j t).hasDerivWithinAt

/-- Uniqueness of solutions to the Extreme Popularity ODE. -/
theorem extremePopAdjSol_unique (τg : ℝ) {s : V → ℝ} {α : Matrix V V ℝ}
    {γ : ℝ → ℝ} (i j : V) (hγ0 : γ 0 = α i j)
    (hγd : ∀ t : ℝ, HasDerivAt γ (extremePopField τg (s i) (s j) (γ t)) t) (t : ℝ) :
    γ t = extremePopAdjSol τg s α t i j := by
  have hrew : ∀ τ : ℝ, HasDerivAt γ (1 / τg * ((s i + s j) / 2 - γ τ)) τ := fun τ ↦ by
    convert hγd τ using 1
    rw [extremePopField_def]
    ring
  have hu := linearRelaxSol_unique hγ0 hrew t
  rw [hu, extremePopAdjSol_apply, linearRelaxSol_def]
  ring_nf

/-- Forward `[0, 1]` invariance of `extremePopAdjSol` for $\tau_g > 0$. -/
theorem extremePopAdjSol_mem_Icc {τg : ℝ} (hτ : 0 < τg) {s : V → ℝ} (hs : InUnitIntervalVec s)
    {α : Matrix V V ℝ} (hα : InUnitIntervalMat α) {t : ℝ} (ht : 0 ≤ t) :
    InUnitIntervalMat (extremePopAdjSol τg s α t) := fun i j ↦ by
  have hmid : (s i + s j) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [(hs i).1, (hs i).2, (hs j).1, (hs j).2]
  have hmem := linearRelaxSol_mem_Icc (r := 1 / τg) (by positivity) ht (hα i j) hmid
  simpa [extremePopAdjSol] using hmem

/-- Exponential convergence $\tilde{a}_{ij}(t) \to \frac{s_i + s_j}{2}$ as $t \to \infty$. -/
theorem tendsto_extremePopAdjSol {τg : ℝ} (hτ : 0 < τg) (s : V → ℝ) (α : Matrix V V ℝ)
    (i j : V) :
    Tendsto (fun t ↦ extremePopAdjSol τg s α t i j) atTop (𝓝 ((s i + s j) / 2)) := by
  have hlim := tendsto_linearRelaxSol (r := 1 / τg) (by positivity) (α i j) ((s i + s j) / 2)
  simpa [extremePopAdjSol] using hlim

variable [Fintype V]

/-- Off-diagonal degree sum $k_i = \sum_{j \neq i} \tilde{a}_{ij}$ (no self-loops). -/
def offDiagDegree [DecidableEq V] (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≠ i), A i j

theorem offDiagDegree_def [DecidableEq V] (A : Matrix V V ℝ) (i : V) :
    offDiagDegree A i = ∑ j ∈ Finset.univ.filter (· ≠ i), A i j :=
  rfl

theorem offDiagDegree_eq_meanDegree_of_zero_diag [DecidableEq V] {A : Matrix V V ℝ}
    (hdiag : ∀ i : V, A i i = 0) (i : V) :
    offDiagDegree A i = meanDegree A i := by
  rw [offDiagDegree_def, meanDegree_def]
  have hsplit := sum_filter_ne_add_self i (fun j ↦ A i j)
  rw [hdiag i, add_zero] at hsplit
  exact hsplit

/-- Exact time evolution of off-diagonal degree $k_i(t)$ under Extreme Popularity (Eq. 21):
$k_i(t) = (\kappa_i - \frac{N s_i + C - 2 s_i}{2}) e^{-t/\tau_g} +
\frac{N s_i + C - 2 s_i}{2}$. -/
theorem extremePopDegSol_eq [DecidableEq V] (τg : ℝ) (s : V → ℝ) (α : Matrix V V ℝ)
    (i : V) (t : ℝ) :
    let kStar := ((Fintype.card V : ℝ) * s i + cooperatorCount s - 2 * s i) / 2
    offDiagDegree (extremePopAdjSol τg s α t) i =
      (offDiagDegree α i - kStar) * Real.exp (-t / τg) + kStar := by
  intro kStar
  rw [offDiagDegree_def, offDiagDegree_def]
  simp_rw [extremePopAdjSol_apply, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have hsum : ∑ j ∈ Finset.univ.filter (· ≠ i), (s i + s j) / 2 = kStar := by
    have hcard : (Finset.univ.filter (· ≠ i)).card = Fintype.card V - 1 := card_filter_ne_eq i
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hsj : ∑ j ∈ Finset.univ.filter (· ≠ i), s j = cooperatorCount s - s i := by
      have hsplit := sum_filter_ne_add_self i s
      rw [← cooperatorCount_def] at hsplit
      linarith
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
      hcard, Nat.cast_sub hpos, Nat.cast_one, hsj]
    simp only [kStar]
    ring
  rw [hsum]

theorem tendsto_extremePopDegSol [DecidableEq V] {τg : ℝ} (hτ : 0 < τg) (s : V → ℝ)
    (α : Matrix V V ℝ) (i : V) :
    Tendsto (fun t ↦ offDiagDegree (extremePopAdjSol τg s α t) i) atTop
      (𝓝 (((Fintype.card V : ℝ) * s i + cooperatorCount s - 2 * s i) / 2)) := by
  have hbot : Tendsto (fun t : ℝ ↦ t / τg) atTop atTop := tendsto_id.atTop_div_const hτ
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t / τg)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hbot).congr fun t ↦ by
      simp only [Function.comp_apply, neg_div]
  simp_rw [extremePopDegSol_eq]
  simpa using (tendsto_const_nhds.mul hlim).add tendsto_const_nhds

/-- Off-diagonal expected average payoff
$\bar{\pi} = \frac{b - c}{|V|} \sum_{i \neq j} \tilde{a}_{ij} s_j$ (no self-loops). -/
def expectedAvgPayoffOffDiag [DecidableEq V] (A : Matrix V V ℝ) (b c : ℝ) (s : V → ℝ) : ℝ :=
  (b - c) / (Fintype.card V : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), A i j * s j

theorem expectedAvgPayoffOffDiag_def [DecidableEq V] (A : Matrix V V ℝ) (b c : ℝ) (s : V → ℝ) :
    expectedAvgPayoffOffDiag A b c s =
      (b - c) / (Fintype.card V : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), A i j * s j :=
  rfl

theorem expectedAvgPayoffOffDiag_eq_expectedAvgPayoff_of_zero_diag [DecidableEq V]
    {A : Matrix V V ℝ} (hdiag : ∀ i : V, A i i = 0) (b c : ℝ) (s : V → ℝ) :
    expectedAvgPayoffOffDiag A b c s = expectedAvgPayoff A b c s := by
  rw [expectedAvgPayoffOffDiag_def, expectedAvgPayoff_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit := sum_filter_ne_add_self i (fun j ↦ A i j * s j)
  rw [hdiag i, zero_mul, add_zero] at hsplit
  exact hsplit

/-- Steady-state average payoff $\bar{\pi}_* = \frac{b - c}{2 N}(N + C - 2) C$ under
Extreme Popularity with fixed binary strategies (Eq. `eq:pistar_extreme_popularity`). -/
def extremePopSteadyAvgPayoff (N : ℕ) (b c C : ℝ) : ℝ :=
  (b - c) / (2 * (N : ℝ)) * ((N : ℝ) + C - 2) * C

theorem extremePopSteadyAvgPayoff_def (N : ℕ) (b c C : ℝ) :
    extremePopSteadyAvgPayoff N b c C =
      (b - c) / (2 * (N : ℝ)) * ((N : ℝ) + C - 2) * C :=
  rfl

private lemma sum_offDiag_mul_self_row {W : Type*} [Fintype W] [DecidableEq W]
    {s : W → ℝ} (hs : IsBinaryVec s) (i : W) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j = s i * cooperatorCount s - s i := by
  have hsp := sum_filter_ne_add_self i (fun j ↦ s i * s j)
  have hprod : ∑ j : W, s i * s j = s i * cooperatorCount s := by
    rw [← Finset.mul_sum, cooperatorCount_def]
  rw [hs.mul_self i, hprod] at hsp
  linarith

/-- Closed-form evolution of average payoff $\bar{\pi}(t) = (\bar{\pi}(0) - \bar{\pi}_*)
e^{-t/\tau_g} + \bar{\pi}_*$ under Extreme Popularity for fixed binary strategies
(Eqs. `eq:pi_t_extreme_popularity` and `eq:pistar_extreme_popularity`). -/
theorem extremePopAvgPayoff_eq [DecidableEq V] (τg b c : ℝ) {s : V → ℝ} (hs : IsBinaryVec s)
    (α : Matrix V V ℝ) (t : ℝ) :
    let piStar := extremePopSteadyAvgPayoff (Fintype.card V) b c (cooperatorCount s)
    expectedAvgPayoffOffDiag (extremePopAdjSol τg s α t) b c s =
      (expectedAvgPayoffOffDiag α b c s - piStar) * Real.exp (-t / τg) + piStar := by
  intro piStar
  have hsteadySum :
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), ((s i + s j) / 2) * s j =
        ((Fintype.card V : ℝ) + cooperatorCount s - 2) * cooperatorCount s / 2 := by
    have hsplit :
        ∀ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), ((s i + s j) / 2) * s j =
          ((∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j) +
            ∑ j ∈ Finset.univ.filter (· ≠ i), s j) / 2 := fun i ↦ by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : s j * s j = s j := hs.mul_self j
      linear_combination (1 / 2 : ℝ) * hsq
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
    have hA : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j =
        cooperatorCount s * cooperatorCount s - cooperatorCount s := by
      simp_rw [sum_offDiag_mul_self_row hs, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← cooperatorCount_def]
    have hB : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s j =
        ((Fintype.card V : ℝ) - 1) * cooperatorCount s := by
      have hrow : ∀ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s j =
          cooperatorCount s - s i := fun i ↦ by
        have hsp := sum_filter_ne_add_self i s
        rw [← cooperatorCount_def] at hsp
        linarith
      simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← cooperatorCount_def]
      ring
    rw [hA, hB]
    ring
  have hpiStar :
      (b - c) / (Fintype.card V : ℝ) *
          ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), ((s i + s j) / 2) * s j =
        piStar := by
    rw [hsteadySum]
    simp only [piStar, extremePopSteadyAvgPayoff_def]
    ring
  simp only [expectedAvgPayoffOffDiag_def]
  have hexp :
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), extremePopAdjSol τg s α t i j * s j =
        ((∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), α i j * s j) -
          ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), ((s i + s j) / 2) * s j) *
          Real.exp (-t / τg) +
        ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), ((s i + s j) / 2) * s j := by
    have hstep :
        ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), extremePopAdjSol τg s α t i j * s j =
          ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
            ((α i j * s j - ((s i + s j) / 2) * s j) * Real.exp (-t / τg) +
              ((s i + s j) / 2) * s j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extremePopAdjSol_apply]
      ring
    rw [hstep]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [hexp, ← hpiStar]
  ring

theorem tendsto_extremePopAvgPayoff [DecidableEq V] {τg : ℝ} (hτ : 0 < τg) (b c : ℝ)
    {s : V → ℝ} (hs : IsBinaryVec s) (α : Matrix V V ℝ) :
    Tendsto (fun t ↦ expectedAvgPayoffOffDiag (extremePopAdjSol τg s α t) b c s) atTop
      (𝓝 (extremePopSteadyAvgPayoff (Fintype.card V) b c (cooperatorCount s))) := by
  have hbot : Tendsto (fun t : ℝ ↦ t / τg) atTop atTop := tendsto_id.atTop_div_const hτ
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t / τg)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hbot).congr fun t ↦ by
      simp only [Function.comp_apply, neg_div]
  simp_rw [extremePopAvgPayoff_eq τg b c hs α]
  simpa using (tendsto_const_nhds.mul hlim).add tendsto_const_nhds

/-! ## Core-Periphery Edge-Count Characterization (`main.tex:362`) -/

/-- Number of CC-edges (edges between two cooperators) in a simple graph `G`. -/
def ccGraphEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i * s j)) / 2

/-- Number of CD-edges (edges between a cooperator and a defector) in a simple graph `G`. -/
def cdGraphEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i + s j - 2 * s i * s j)) / 2

theorem ccGraphEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → ℝ) :
    ccGraphEdgeCount G s = (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i * s j)) / 2 :=
  rfl

theorem cdGraphEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → ℝ) :
    cdGraphEdgeCount G s =
      (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i + s j - 2 * s i * s j)) / 2 :=
  rfl

/-- On any simple graph `G`, `avgPayoff G b c s = (b - c)/N * (2X + Y)`. -/
theorem avgPayoff_eq_edgeCounts [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c : ℝ) (s : V → ℝ) :
    avgPayoff G b c s =
      (b - c) / (Fintype.card V : ℝ) * (2 * ccGraphEdgeCount G s + cdGraphEdgeCount G s) := by
  have hsymm : ∀ i j : V, G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := fun i j ↦ by
    have h := congr_fun (congr_fun (G.isSymm_adjMatrix (α := ℝ)).eq j) i
    simpa [Matrix.transpose_apply] using h
  have hsi :
      ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s i = ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm i j]
  rw [avgPayoff_eq_sum_adjMatrix, ccGraphEdgeCount_def, cdGraphEdgeCount_def]
  have hcomb :
      2 * ((∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i * s j)) / 2) +
          (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i + s j - 2 * s i * s j)) / 2 =
        ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s j := by
    have hsum :
        2 * (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i * s j)) +
            ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (s i + s j - 2 * s i * s j) =
          (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s i) +
            ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith [hsum, hsi]
  rw [hcomb]

/-- Edge-count characterization (`main.tex:362`): when `b ≠ c` and `V` is nonempty,
$\bar{\pi} = \bar{\pi}_*$ holds iff $4 X + 2 Y = (N + C - 2) C$. -/
theorem avgPayoff_eq_steady_iff [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {b c : ℝ} (hbc : b ≠ c) (s : V → ℝ) :
    avgPayoff G b c s = extremePopSteadyAvgPayoff (Fintype.card V) b c (cooperatorCount s) ↔
      4 * ccGraphEdgeCount G s + 2 * cdGraphEdgeCount G s =
        ((Fintype.card V : ℝ) + cooperatorCount s - 2) * cooperatorCount s := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff : b - c ≠ 0 := sub_ne_zero.mpr hbc
  rw [avgPayoff_eq_edgeCounts, extremePopSteadyAvgPayoff_def]
  constructor
  · intro h
    have h1 : (b - c) * (2 * ccGraphEdgeCount G s + cdGraphEdgeCount G s) =
        (b - c) * (((Fintype.card V : ℝ) + cooperatorCount s - 2) * cooperatorCount s / 2) := by
      field_simp [hN] at h
      calc
        (b - c) * (2 * ccGraphEdgeCount G s + cdGraphEdgeCount G s)
            = (2 * (2 * ccGraphEdgeCount G s + cdGraphEdgeCount G s)) * (b - c) / 2 := by ring
        _ = (cooperatorCount s * ((Fintype.card V : ℝ) + cooperatorCount s - 2)) *
              (b - c) / 2 := by rw [h]
        _ = (b - c) * (((Fintype.card V : ℝ) + cooperatorCount s - 2) *
              cooperatorCount s / 2) := by ring
    have h2 := mul_left_cancel₀ hdiff h1
    linarith
  · intro h
    have h1 : 2 * ccGraphEdgeCount G s + cdGraphEdgeCount G s =
        ((Fintype.card V : ℝ) + cooperatorCount s - 2) * cooperatorCount s / 2 := by
      linarith
    rw [h1]
    ring

end ExtremePopFixed

/-! ## Appendix B: Dynamical Flows and Axiom Discrepancy -/

section Flows

variable {V : Type*}

/-- Realization of Extreme Popularity with fixed strategies `s` as a continuous global
`Flow ℝ (Matrix V V ℝ)` (Appendix B). -/
def extremePopFlow (τg : ℝ) (s : V → ℝ) : Flow ℝ (Matrix V V ℝ) where
  toFun t α := extremePopAdjSol τg s α t
  cont' := by
    change Continuous fun p : ℝ × Matrix V V ℝ ↦ extremePopAdjSol τg s p.2 p.1
    apply continuous_matrix
    intro i j
    have hfun : (fun p : ℝ × Matrix V V ℝ ↦ extremePopAdjSol τg s p.2 p.1 i j) =
        fun p ↦ (p.2 i j - (s i + s j) / 2) * Real.exp (-p.1 / τg) + (s i + s j) / 2 := by
      ext p
      simp [extremePopAdjSol_apply]
    rw [hfun]
    have hcomp : Continuous (fun p : ℝ × Matrix V V ℝ ↦ p.2 i j) :=
      continuous_snd.matrix_elem i j
    fun_prop
  map_add' t₁ t₂ α := by
    ext i j
    simp only [extremePopAdjSol_apply]
    have hmul : Real.exp (-(t₁ + t₂) / τg) = Real.exp (-t₁ / τg) * Real.exp (-t₂ / τg) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul]
    ring
  map_zero' α := extremePopAdjSol_zero τg s α

theorem extremePopFlow_apply (τg : ℝ) (s : V → ℝ) (t : ℝ) (α : Matrix V V ℝ) :
    extremePopFlow τg s t α = extremePopAdjSol τg s α t :=
  rfl

/-- Forward invariance of the expected-adjacency cube `[0, 1]^{V × V}` under `extremePopFlow`
when $\tau_g > 0$ and $s_i \in [0, 1]$. -/
theorem extremePopFlow_isForwardInvariant {τg : ℝ} (hτ : 0 < τg) {s : V → ℝ}
    (hs : InUnitIntervalVec s) :
    IsForwardInvariant (extremePopFlow τg s) {A : Matrix V V ℝ | InUnitIntervalMat A} :=
  fun _ ht _ hA ↦ extremePopAdjSol_mem_Icc hτ hs hA ht

/-- Counterexample for the Appendix B Flow definition (`main.tex:493-499`):
requiring `Φ x 0 = 0` together with the semigroup law forces `Φ x t = Φ 0 t` for every `x, t`
on `ℝ`, excluding standard linear flows such as `x ↦ x * Real.exp (-t)`. -/
theorem errata_flow_zero_axiom_collapses :
    (∀ Φ : ℝ → ℝ → ℝ, (∀ x, Φ x 0 = 0) → (∀ x s t, Φ (Φ x t) s = Φ x (t + s)) →
      ∀ x t, Φ x t = Φ 0 t) ∧
    (∃ Φ : Flow ℝ ℝ, (∀ t x, Φ t x = x * Real.exp (-t)) ∧ Φ 0 1 ≠ 0) := by
  refine ⟨fun Φ h0 hadd x t ↦ ?_, ⟨⟨fun t x ↦ x * Real.exp (-t), by fun_prop, fun t₁ t₂ x ↦ by
    have hexp : Real.exp (-(t₁ + t₂)) = Real.exp (-t₂) * Real.exp (-t₁) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring, fun x ↦ by simp⟩, fun t x ↦ rfl, by simp⟩⟩
  calc
    Φ x t = Φ x (0 + t) := by ring_nf
    _ = Φ (Φ x 0) t := (hadd x t 0).symm
    _ = Φ 0 t := by rw [h0 x]

end Flows

/-! ## Section 5.1: Active Linking Edge-Type Aggregation and Steady State -/

section ActiveLinkingFixed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected CC-edge count $X = \frac{1}{2}\sum_{i \neq j} s_i s_j \tilde{a}_{ij}$. -/
def expectedCCEdges (A : Matrix V V ℝ) (s : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j * A i j) / 2

/-- Expected CD-edge count
$Y = \frac{1}{2}\sum_{i \neq j} (s_i + s_j - 2 s_i s_j) \tilde{a}_{ij}$. -/
def expectedCDEdges (A : Matrix V V ℝ) (s : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (s i + s j - 2 * s i * s j) * A i j) / 2

/-- Expected DD-edge count $Z = \frac{1}{2}\sum_{i \neq j} (1 - s_i)(1 - s_j) \tilde{a}_{ij}$. -/
def expectedDDEdges (A : Matrix V V ℝ) (s : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (1 - s i) * (1 - s j) * A i j) / 2

theorem expectedCCEdges_def (A : Matrix V V ℝ) (s : V → ℝ) :
    expectedCCEdges A s =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j * A i j) / 2 :=
  rfl

theorem expectedCDEdges_def (A : Matrix V V ℝ) (s : V → ℝ) :
    expectedCDEdges A s =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (s i + s j - 2 * s i * s j) * A i j) / 2 :=
  rfl

theorem expectedDDEdges_def (A : Matrix V V ℝ) (s : V → ℝ) :
    expectedDDEdges A s =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (1 - s i) * (1 - s j) * A i j) / 2 :=
  rfl

/-- Maximum possible CC-edge count $X_m = C(C - 1)/2$. -/
def maxCCEdges (C : ℝ) : ℝ := C * (C - 1) / 2

/-- Maximum possible CD-edge count $Y_m = C(N - C)$. -/
def maxCDEdges (N C : ℝ) : ℝ := C * (N - C)

/-- Maximum possible DD-edge count $Z_m = (N - C)(N - C - 1)/2$. -/
def maxDDEdges (N C : ℝ) : ℝ := (N - C) * (N - C - 1) / 2

theorem maxCCEdges_def (C : ℝ) : maxCCEdges C = C * (C - 1) / 2 := rfl

theorem maxCDEdges_def (N C : ℝ) : maxCDEdges N C = C * (N - C) := rfl

theorem maxDDEdges_def (N C : ℝ) : maxDDEdges N C = (N - C) * (N - C - 1) / 2 := rfl

/-- Total maximum edge counts sum to $N(N - 1)/2$. -/
theorem maxEdges_sum (N C : ℝ) :
    maxCCEdges C + maxCDEdges N C + maxDDEdges N C = N * (N - 1) / 2 := by
  rw [maxCCEdges_def, maxCDEdges_def, maxDDEdges_def]
  ring

private lemma sum_offDiag_cc_eq {s : V → ℝ} (hs : IsBinaryVec s) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j) / 2 =
      maxCCEdges (cooperatorCount s) := by
  simp_rw [sum_offDiag_mul_self_row hs, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← cooperatorCount_def, maxCCEdges_def]
  ring

private lemma sum_offDiag_cd_eq {s : V → ℝ} (hs : IsBinaryVec s) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (s i + s j - 2 * s i * s j)) / 2 =
      maxCDEdges (Fintype.card V : ℝ) (cooperatorCount s) := by
  have hcc : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j =
      cooperatorCount s * (cooperatorCount s - 1) := by
    have h := sum_offDiag_cc_eq hs
    rw [maxCCEdges_def] at h
    linarith
  have hsi : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i =
      ((Fintype.card V : ℝ) - 1) * cooperatorCount s := by
    have hcard : ∀ i : V, (Finset.univ.filter (· ≠ i)).card = Fintype.card V - 1 :=
      card_filter_ne_eq
    have hpos : ∀ i : V, 1 ≤ Fintype.card V := fun i ↦ Fintype.card_pos_iff.mpr ⟨i⟩
    have hrow : ∀ i : V, ∑ _j ∈ Finset.univ.filter (· ≠ i), s i =
        ((Fintype.card V : ℝ) - 1) * s i := fun i ↦ by
      rw [Finset.sum_const, hcard i, nsmul_eq_mul, Nat.cast_sub (hpos i), Nat.cast_one]
    simp_rw [hrow, ← Finset.mul_sum, ← cooperatorCount_def]
  have hsj : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s j =
      ((Fintype.card V : ℝ) - 1) * cooperatorCount s := by
    have hrow : ∀ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s j = cooperatorCount s - s i :=
      fun i ↦ by
        have hsplit := sum_filter_ne_add_self i s
        rw [← cooperatorCount_def] at hsplit
        linarith
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← cooperatorCount_def]
    ring
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
  have hneg : ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), -(2 * s i * s j) =
      -2 * ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), s i * s j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hneg, hcc, hsi, hsj, maxCDEdges_def]
  ring

private lemma sum_offDiag_dd_eq {s : V → ℝ} (hs : IsBinaryVec s) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i), (1 - s i) * (1 - s j)) / 2 =
      maxDDEdges (Fintype.card V : ℝ) (cooperatorCount s) := by
  let t : V → ℝ := fun i ↦ 1 - s i
  have ht : IsBinaryVec t := fun i ↦ by
    rcases hs i with h | h <;> simp [t, h]
  have hct : cooperatorCount t = (Fintype.card V : ℝ) - cooperatorCount s := by
    simp only [t, cooperatorCount_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hcc := sum_offDiag_cc_eq ht
  rw [maxCCEdges_def, hct] at hcc
  rw [maxDDEdges_def]
  simpa [t] using hcc

private lemma sum_nested_sub_const_mul {W : Type*} [Fintype W] (s : W → Finset W)
    (a b : ℝ) (f g : W → W → ℝ) :
    ∑ i : W, ∑ j ∈ s i, (a * f i j - b * g i j) =
      a * (∑ i : W, ∑ j ∈ s i, f i j) - b * (∑ i : W, ∑ j ∈ s i, g i j) := by
  calc
    ∑ i : W, ∑ j ∈ s i, (a * f i j - b * g i j)
        = ∑ i : W, ((∑ j ∈ s i, a * f i j) - ∑ j ∈ s i, b * g i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
    _ = (∑ i : W, ∑ j ∈ s i, a * f i j) - ∑ i : W, ∑ j ∈ s i, b * g i j :=
          Finset.sum_sub_distrib _ _
    _ = a * (∑ i : W, ∑ j ∈ s i, f i j) - b * (∑ i : W, ∑ j ∈ s i, g i j) := by
          congr 1
          · exact (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm).trans
              (Finset.mul_sum ..).symm
          · exact (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm).trans
              (Finset.mul_sum ..).symm

/-- Active Linking ODE for expected CC-edges:
$dX/dt = \alpha_C^2 (X_m - X) - \beta_{CC} X$. -/
theorem activeLinking_hasDerivAt_X {A : ℝ → Matrix V V ℝ} {s : V → ℝ} (hs : IsBinaryVec s)
    (αC αD βCC βCD βDD : ℝ) {t : ℝ}
    (hA : ∀ i j : V, i ≠ j →
      HasDerivAt (fun τ ↦ A τ i j)
        (activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) t) :
    HasDerivAt (fun τ ↦ expectedCCEdges (A τ) s)
      (αC ^ 2 * (maxCCEdges (cooperatorCount s) - expectedCCEdges (A t) s) -
        βCC * expectedCCEdges (A t) s) t := by
  have hd : HasDerivAt (fun τ ↦ expectedCCEdges (A τ) s)
      ((∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
        s i * s j * activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) / 2) t := by
    simp only [expectedCCEdges_def]
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j hj ↦ ?_).div_const 2
    exact (hA i j (Finset.mem_filter.mp hj).2.symm).const_mul (s i * s j)
  convert hd using 1
  have hpt :
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          s i * s j * activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j) =
        ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (αC ^ 2 * (s i * s j) - (αC ^ 2 + βCC) * (s i * s j * A t i j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨h1, _, _, h12, h13, _⟩ := activeLinking_indicators_of_binary (hs i) (hs j)
    rw [activeLinkingField_def]
    have hmul1 : s i * s j * (s i * s j * (αC ^ 2 * (1 - A t i j) - βCC * A t i j)) =
        (s i * s j * (s i * s j)) * (αC ^ 2 * (1 - A t i j) - βCC * A t i j) := by ring
    have hmul2 : s i * s j * ((s i + s j - 2 * s i * s j) *
        (αC * αD * (1 - A t i j) - βCD * A t i j)) =
        ((s i * s j) * (s i + s j - 2 * s i * s j)) *
          (αC * αD * (1 - A t i j) - βCD * A t i j) := by ring
    have hmul3 : s i * s j * ((1 - s i) * (1 - s j) *
        (αD ^ 2 * (1 - A t i j) - βDD * A t i j)) =
        ((s i * s j) * ((1 - s i) * (1 - s j))) *
          (αD ^ 2 * (1 - A t i j) - βDD * A t i j) := by ring
    rw [mul_add, mul_add, hmul1, hmul2, hmul3, h1, h12, h13]
    ring
  rw [hpt, sum_nested_sub_const_mul, ← sum_offDiag_cc_eq hs, expectedCCEdges_def]
  ring

/-- Active Linking ODE for expected CD-edges:
$dY/dt = \alpha_C \alpha_D (Y_m - Y) - \beta_{CD} Y$. -/
theorem activeLinking_hasDerivAt_Y {A : ℝ → Matrix V V ℝ} {s : V → ℝ} (hs : IsBinaryVec s)
    (αC αD βCC βCD βDD : ℝ) {t : ℝ}
    (hA : ∀ i j : V, i ≠ j →
      HasDerivAt (fun τ ↦ A τ i j)
        (activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) t) :
    HasDerivAt (fun τ ↦ expectedCDEdges (A τ) s)
      (αC * αD * (maxCDEdges (Fintype.card V : ℝ) (cooperatorCount s) -
        expectedCDEdges (A t) s) - βCD * expectedCDEdges (A t) s) t := by
  have hd : HasDerivAt (fun τ ↦ expectedCDEdges (A τ) s)
      ((∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
        (s i + s j - 2 * s i * s j) *
          activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) / 2) t := by
    simp only [expectedCDEdges_def]
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j hj ↦ ?_).div_const 2
    exact (hA i j (Finset.mem_filter.mp hj).2.symm).const_mul (s i + s j - 2 * s i * s j)
  convert hd using 1
  have hpt :
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (s i + s j - 2 * s i * s j) *
            activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j) =
        ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (αC * αD * (s i + s j - 2 * s i * s j) -
            (αC * αD + βCD) * ((s i + s j - 2 * s i * s j) * A t i j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, h2, _, h12, _, h23⟩ := activeLinking_indicators_of_binary (hs i) (hs j)
    have h21 : (s i + s j - 2 * s i * s j) * (s i * s j) = 0 := by linarith [h12]
    rw [activeLinkingField_def]
    have hmul1 : (s i + s j - 2 * s i * s j) *
        (s i * s j * (αC ^ 2 * (1 - A t i j) - βCC * A t i j)) =
        ((s i + s j - 2 * s i * s j) * (s i * s j)) *
          (αC ^ 2 * (1 - A t i j) - βCC * A t i j) := by ring
    have hmul2 : (s i + s j - 2 * s i * s j) *
        ((s i + s j - 2 * s i * s j) * (αC * αD * (1 - A t i j) - βCD * A t i j)) =
        ((s i + s j - 2 * s i * s j) * (s i + s j - 2 * s i * s j)) *
          (αC * αD * (1 - A t i j) - βCD * A t i j) := by ring
    have hmul3 : (s i + s j - 2 * s i * s j) *
        ((1 - s i) * (1 - s j) * (αD ^ 2 * (1 - A t i j) - βDD * A t i j)) =
        ((s i + s j - 2 * s i * s j) * ((1 - s i) * (1 - s j))) *
          (αD ^ 2 * (1 - A t i j) - βDD * A t i j) := by ring
    rw [mul_add, mul_add, hmul1, hmul2, hmul3, h21, h2, h23]
    ring
  rw [hpt, sum_nested_sub_const_mul, ← sum_offDiag_cd_eq hs, expectedCDEdges_def]
  ring

/-- Active Linking ODE for expected DD-edges:
$dZ/dt = \alpha_D^2 (Z_m - Z) - \beta_{DD} Z$. -/
theorem activeLinking_hasDerivAt_Z {A : ℝ → Matrix V V ℝ} {s : V → ℝ} (hs : IsBinaryVec s)
    (αC αD βCC βCD βDD : ℝ) {t : ℝ}
    (hA : ∀ i j : V, i ≠ j →
      HasDerivAt (fun τ ↦ A τ i j)
        (activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) t) :
    HasDerivAt (fun τ ↦ expectedDDEdges (A τ) s)
      (αD ^ 2 * (maxDDEdges (Fintype.card V : ℝ) (cooperatorCount s) -
        expectedDDEdges (A t) s) - βDD * expectedDDEdges (A t) s) t := by
  have hd : HasDerivAt (fun τ ↦ expectedDDEdges (A τ) s)
      ((∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
        (1 - s i) * (1 - s j) *
          activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j)) / 2) t := by
    simp only [expectedDDEdges_def]
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j hj ↦ ?_).div_const 2
    exact (hA i j (Finset.mem_filter.mp hj).2.symm).const_mul ((1 - s i) * (1 - s j))
  convert hd using 1
  have hpt :
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (1 - s i) * (1 - s j) *
            activeLinkingField αC αD βCC βCD βDD (s i) (s j) (A t i j) =
        ∑ i : V, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (αD ^ 2 * ((1 - s i) * (1 - s j)) -
            (αD ^ 2 + βDD) * ((1 - s i) * (1 - s j) * A t i j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, _, h3, _, h13, h23⟩ := activeLinking_indicators_of_binary (hs i) (hs j)
    have h31 : (1 - s i) * (1 - s j) * (s i * s j) = 0 := by linarith [h13]
    have h32 : (1 - s i) * (1 - s j) * (s i + s j - 2 * s i * s j) = 0 := by linarith [h23]
    rw [activeLinkingField_def]
    have hmul1 : (1 - s i) * (1 - s j) *
        (s i * s j * (αC ^ 2 * (1 - A t i j) - βCC * A t i j)) =
        ((1 - s i) * (1 - s j) * (s i * s j)) *
          (αC ^ 2 * (1 - A t i j) - βCC * A t i j) := by ring
    have hmul2 : (1 - s i) * (1 - s j) *
        ((s i + s j - 2 * s i * s j) * (αC * αD * (1 - A t i j) - βCD * A t i j)) =
        ((1 - s i) * (1 - s j) * (s i + s j - 2 * s i * s j)) *
          (αC * αD * (1 - A t i j) - βCD * A t i j) := by ring
    have hmul3 : (1 - s i) * (1 - s j) *
        ((1 - s i) * (1 - s j) * (αD ^ 2 * (1 - A t i j) - βDD * A t i j)) =
        (((1 - s i) * (1 - s j)) * ((1 - s i) * (1 - s j))) *
          (αD ^ 2 * (1 - A t i j) - βDD * A t i j) := by ring
    rw [mul_add, mul_add, hmul1, hmul2, hmul3, h31, h32, h3]
    ring
  rw [hpt, sum_nested_sub_const_mul, ← sum_offDiag_dd_eq hs, expectedDDEdges_def]
  ring

/-- Steady-state edge count $\frac{a M}{a + \beta}$ in Active Linking (`main.tex:372-374`). -/
def activeLinkingSteadyCount (a β M : ℝ) : ℝ :=
  a * M / (a + β)

theorem activeLinkingSteadyCount_def (a β M : ℝ) :
    activeLinkingSteadyCount a β M = a * M / (a + β) :=
  rfl

theorem activeLinkingSteadyCount_eq_zero_rhs {a β M : ℝ} (hden : a + β ≠ 0) :
    a * (M - activeLinkingSteadyCount a β M) - β * activeLinkingSteadyCount a β M = 0 := by
  rw [activeLinkingSteadyCount_def]
  field_simp [hden]
  ring

theorem activeLinkingSteadyCount_mem_Icc {a β M : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    activeLinkingSteadyCount a β M ∈ Set.Icc (0 : ℝ) M := by
  rw [activeLinkingSteadyCount_def]
  by_cases hden : a + β = 0
  · have ha0 : a = 0 := by linarith
    simp [ha0, hM]
  · have hpos : 0 < a + β := lt_of_le_of_ne (add_nonneg ha hβ) (Ne.symm hden)
    refine ⟨div_nonneg (mul_nonneg ha hM) hpos.le, ?_⟩
    rw [div_le_iff₀ hpos]
    nlinarith

theorem activeLinkingScalarSol_eq {a β M x₀ : ℝ} (hden : a + β ≠ 0)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = x₀)
    (hγd : ∀ t : ℝ, HasDerivAt γ (a * (M - γ t) - β * γ t) t) (t : ℝ) :
    γ t = linearRelaxSol (a + β) x₀ (activeLinkingSteadyCount a β M) t := by
  refine linearRelaxSol_unique hγ0 (fun τ ↦ ?_) t
  convert hγd τ using 1
  rw [activeLinkingSteadyCount_def]
  field_simp [hden]
  ring

theorem tendsto_activeLinkingScalarSol {a β M x₀ : ℝ} (hpos : 0 < a + β) :
    Tendsto (linearRelaxSol (a + β) x₀ (activeLinkingSteadyCount a β M)) atTop
      (𝓝 (activeLinkingSteadyCount a β M)) :=
  tendsto_linearRelaxSol hpos x₀ (activeLinkingSteadyCount a β M)

/-- Realization of the decoupled `(X, Y, Z)` Active Linking macro-ODEs as a global
`Flow ℝ (ℝ × ℝ × ℝ)`. -/
def activeLinkingFlow (αC αD βCC βCD βDD Xm Ym Zm : ℝ) : Flow ℝ (ℝ × ℝ × ℝ) where
  toFun t p :=
    (linearRelaxSol (αC ^ 2 + βCC) p.1 (activeLinkingSteadyCount (αC ^ 2) βCC Xm) t,
     linearRelaxSol (αC * αD + βCD) p.2.1 (activeLinkingSteadyCount (αC * αD) βCD Ym) t,
     linearRelaxSol (αD ^ 2 + βDD) p.2.2 (activeLinkingSteadyCount (αD ^ 2) βDD Zm) t)
  cont' := by
    simp only [linearRelaxSol_def]
    fun_prop
  map_add' t₁ t₂ p := by
    have hexp : ∀ r : ℝ, Real.exp (-r * (t₁ + t₂)) = Real.exp (-r * t₁) * Real.exp (-r * t₂) :=
      fun r ↦ by
        rw [← Real.exp_add]
        congr 1
        ring
    ext <;> simp only [linearRelaxSol_def, hexp] <;> ring
  map_zero' p := by ext <;> simp

theorem activeLinkingFlow_apply (αC αD βCC βCD βDD Xm Ym Zm t : ℝ) (p : ℝ × ℝ × ℝ) :
    activeLinkingFlow αC αD βCC βCD βDD Xm Ym Zm t p =
      (linearRelaxSol (αC ^ 2 + βCC) p.1 (activeLinkingSteadyCount (αC ^ 2) βCC Xm) t,
       linearRelaxSol (αC * αD + βCD) p.2.1 (activeLinkingSteadyCount (αC * αD) βCD Ym) t,
       linearRelaxSol (αD ^ 2 + βDD) p.2.2 (activeLinkingSteadyCount (αD ^ 2) βDD Zm) t) :=
  rfl

end ActiveLinkingFixed

end Papers.arxiv_2202_03972
