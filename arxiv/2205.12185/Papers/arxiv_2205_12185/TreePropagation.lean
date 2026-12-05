module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Munro Krull, Christoph Börgers, "Why
   strengthening gap junctions may hinder action potential propagation", arXiv:2205.12185,
   https://arxiv.org/abs/2205.12185. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12185.CubicModel
public import Mathlib.Topology.Defs.Basic

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed

/-!
# Propagation Through a Tree Network and Persistent Propagation Boundary

This module formalizes Section 3 of Erin Munro Krull and Christoph Börgers, *Why strengthening gap
junctions may hinder action potential propagation* (`arXiv:2205.12185`), in Lean with standard
axioms.

## Main declarations

- `psiMap`, `phiMap`, `chainIterate`: the equilibrium-inverse map
  $\psi(v_\infty) = -F(v_\infty)/g + (k + 1) v_\infty$, the single-step propagation map
  $\varphi(v_u) = v_\infty$, and the chain voltage iterates $v_0 = 1$, $v_{j+1} = \varphi(v_j)$,
  with monotonicity (`monotoneOn_phiMap`, `strictMonoOn_phiMap`), antitone iteration
  (`antitone_chainIterate`), and fiber inversion (`psiMap_phiMap`, `phiMap_eq_sInf_fiber`).
- `vMinus`, `vPlus`: the positive solutions $v_- \in [v_T, v_E]$ and $v_+ \in [v_E, 1]$ of
  $F(v) = g k v$ when $g k \le F'(v_E)$, together with the exact factorization
  $F(v) - G_+(v) = (v_+ - v)(g + v(v - v_-))$ and critical-segment location $v_- / 2$.
- `LineThroughVPlusBelowOrTangent`, `LineThroughVPlusStrictBelow`, `gMinTree`: geometric
  conditions on the line $G_+$ through $(v_+, F(v_+))$ of slope $g(k + 1)$ relative to the
  critical segment $[v_{\min}, v_i]$, and characterization of $g_{\min} = v_T^2 / 4$ as the
  negated vertical intercept of the unique tangent to $F$ on $[v_{\min}, v_i]$ through $(1, 0)$
  (`gMinTree_eq_tangent_intercept`).
- Convergence dichotomy (`tendsto_chainIterate_zero_or_vPlus`,
  `tendsto_chainIterate_vPlus_iff`, `tendsto_chainIterate_zero_of_gt_restCollapseDeriv`,
  `tendsto_chainIterate_vPlus_of_strictBelow`, `tendsto_chainIterate_vPlus_of_tangent_of_pos`,
  `tendsto_chainIterate_zero_of_not_belowOrTangent`) and the exact tangency boundary
  counterexample `chainIterate_at_gMinTree_zero_tendsto_zero` at $(g_{\min}, 0)$.
- `HasPersistentPropagation`, `gPropSwitch`, `gOptTree`, `kProp`, `hasPersistentPropagation_iff`:
  exact persistent propagation region $g > g_{\min}$, $0 \le k \le k_{\mathrm{prop}}(g)$,
  continuity (`continuousOn_kProp`), tangency characterization (`kProp_tangency_iff`), strict
  unimodality (`kProp_strictMonoOn_left`, `kProp_strictAntiOn_right`, `kProp_max_eq_gOptTree`),
  large-$g$ asymptotics (`tendsto_kProp_atTop`), and a rational benchmark at $v_T = 1/5$.

## Source correspondence

- Section 3.1–3.2: `psiMap`, `phiMap`, `chainIterate`, `vMinus`, `vPlus`, `gMinTree`,
  `LineThroughVPlusBelowOrTangent`, `LineThroughVPlusStrictBelow`, and the convergence dichotomy
  for .
- Section 3.3: `HasPersistentPropagation`, `gPropSwitch`, `gOptTree`,
  `kProp`, `hasPersistentPropagation_iff`, and unimodality / optimality of `gOptTree`.

## Formalization Notes

- At the boundary $(g, k) = (v_T^2 / 4, 0)$, the line through $(v_+, F(v_+)) = (1, 0)$ of slope $g$
  touches the critical segment tangentially at $v_T / 2$, yet `chainIterate vT (gMinTree vT) 0 1`
  equals $v_T / 2$ and the iterates converge to $0$ rather than $v_+ = 1$. Consequently, in the
  $(g, k)$-plane the persistent propagation region satisfies the strict inequality $g > g_{\min}$
  rather than $g \ge g_{\min}$. See `chainIterate_at_gMinTree_zero_tendsto_zero` and
  `hasPersistentPropagation_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2205_12185

open Filter Set
open scoped Topology

/-! ### 1. Equilibrium-Inverse Map `psiMap`, Propagation Map `phiMap`, and `chainIterate` -/

/-- The equilibrium-inverse map $\psi(v) = -F(v)/g + (k + 1)v$ sending an equilibrium voltage $v$
of a cell to the upstream voltage $v_u$ that induces it. -/
noncomputable def psiMap (vT g k v : ℝ) : ℝ :=
  -(firingCurrent vT v) / g + (k + 1) * v

/-- Unfolding lemma for `psiMap`. -/
theorem psiMap_def (vT g k v : ℝ) :
    psiMap vT g k v = -(firingCurrent vT v) / g + (k + 1) * v := rfl

/-- Evaluation $\psi(0) = 0$ at the resting voltage. -/
@[simp]
theorem psiMap_zero (vT g k : ℝ) : psiMap vT g k 0 = 0 := by simp [psiMap]

/-- Evaluation $\psi(1) = k + 1$ at the isolated peak voltage. -/
@[simp]
theorem psiMap_one (vT g k : ℝ) : psiMap vT g k 1 = k + 1 := by simp [psiMap]

/-- The equilibrium-inverse map $\psi$ is continuous on $\mathbb{R}$. -/
theorem continuous_psiMap (vT g k : ℝ) : Continuous (psiMap vT g k) :=
  ((continuous_firingCurrent vT).neg.div_const g).add (continuous_const.mul continuous_id)

/-- Relation $F(v) - G(v) = g(v_u - \psi(v))$ between the single-cell vector field and $\psi$. -/
theorem cellRhs_eq_mul_sub_psiMap {vT g k vu v : ℝ} (hg : g ≠ 0) :
    cellRhs vT g k vu v = g * (vu - psiMap vT g k v) := by
  rw [cellRhs_def, gapCurrent_def, psiMap_def]; field_simp [hg]; ring

/-- When $g \ne 0$, equilibria of the single-cell vector field coincide with the $\psi$-fiber of
$v_u$. -/
theorem cellRhs_eq_zero_iff_psiMap_eq {vT g k vu v : ℝ} (hg : g ≠ 0) :
    cellRhs vT g k vu v = 0 ↔ psiMap vT g k v = vu := by
  rw [cellRhs_eq_mul_sub_psiMap hg, mul_eq_zero]
  exact ⟨fun h ↦ by rcases h with rfl | h <;> [exact absurd rfl hg; linarith],
    fun h ↦ Or.inr (by linarith)⟩

/-- The single-step tree propagation map $\varphi(v_u) = v_\infty$ mapping upstream voltage $v_u$
to the smallest nonnegative equilibrium voltage of the downstream cell. -/
noncomputable def phiMap (vT g k vu : ℝ) : ℝ :=
  vInfty vT g k vu

/-- Unfolding lemma for `phiMap`. -/
theorem phiMap_def (vT g k vu : ℝ) : phiMap vT g k vu = vInfty vT g k vu := rfl

/-- At rest upstream ($v_u = 0$), the propagation map satisfies $\varphi(0) = 0$. -/
@[simp]
theorem phiMap_zero (vT g k : ℝ) : phiMap vT g k 0 = 0 :=
  vInfty_vu_zero vT g k

/-- For admissible parameters and $v_u \in [0, 1]$, we have $\varphi(v_u) \in [0, 1]$. -/
theorem phiMap_mem_Icc {vT g k vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : vu ∈ Set.Icc 0 1) :
    phiMap vT g k vu ∈ Set.Icc 0 1 :=
  vInfty_mem_Icc_one hvT0 hvT1 hg hk hvu.1 hvu.2

/-- When $v_u > 0$, the propagation map image $\varphi(v_u)$ is strictly positive. -/
theorem phiMap_pos_of_vu_pos {vT g k vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu) :
    0 < phiMap vT g k vu :=
  vInfty_pos_of_vu_pos hvT0 hvT1 hg hk hvu

/-- Right-inversion identity $\psi(\varphi(v_u)) = v_u$ for nonnegative $v_u$. -/
theorem psiMap_phiMap {vT g k vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    psiMap vT g k (phiMap vT g k vu) = vu :=
  (cellRhs_eq_zero_iff_psiMap_eq hg.ne').mp (cellRhs_vInfty hvT0 hvT1 hg hk hvu)

/-- Fiber infimum characterization $\varphi(v_u) = \inf \{v \ge 0 \mid \psi(v) = v_u\}$ when
$g \ne 0$. -/
theorem phiMap_eq_sInf_fiber_of_ne_zero {vT g k vu : ℝ} (hg : g ≠ 0) :
    phiMap vT g k vu = sInf {v : ℝ | 0 ≤ v ∧ psiMap vT g k v = vu} := by
  rw [phiMap_def, vInfty_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cellRhs_eq_zero_iff_psiMap_eq hg]

/-- Fiber infimum characterization $\varphi(v_u) = \inf \{v \ge 0 \mid \psi(v) = v_u\}$ for
$g > 0$. -/
theorem phiMap_eq_sInf_fiber {vT g k vu : ℝ} (hg : 0 < g) :
    phiMap vT g k vu = sInf {v : ℝ | 0 ≤ v ∧ psiMap vT g k v = vu} :=
  phiMap_eq_sInf_fiber_of_ne_zero hg.ne'

private theorem phiMap_le_of_cellRhs_nonpos {vT g k vu u : ℝ} (hg : 0 < g) (hvu : 0 ≤ vu)
    (hu : 0 ≤ u) (hcell : cellRhs vT g k vu u ≤ 0) :
    phiMap vT g k vu ≤ u := by
  have h0 : 0 ≤ cellRhs vT g k vu 0 := by rw [cellRhs_zero]; exact mul_nonneg hg.le hvu
  obtain ⟨w, hw_mem, hw_zero⟩ := intermediate_value_Icc' hu
    (continuous_cellRhs vT g k vu).continuousOn ⟨hcell, h0⟩
  have hbdd : BddBelow {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0} := ⟨0, fun _ hv ↦ hv.1⟩
  exact (csInf_le hbdd ⟨hw_mem.1, hw_zero⟩).trans hw_mem.2

private theorem lt_phiMap_of_cellRhs_pos {vT g k vu u : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) (hpos : ∀ v ∈ Set.Icc 0 u, 0 < cellRhs vT g k vu v) :
    u < phiMap vT g k vu := by
  by_contra hle
  have h1 := hpos (phiMap vT g k vu) ⟨(vInfty_mem_Icc hvT0 hvT1 hg hk hvu).1, not_lt.mp hle⟩
  have h2 : cellRhs vT g k vu (phiMap vT g k vu) = 0 := cellRhs_vInfty hvT0 hvT1 hg hk hvu
  linarith

private theorem le_phiMap_of_cellRhs_pos_Ico {vT g k vu u : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) (hpos : ∀ v ∈ Set.Ico 0 u, 0 < cellRhs vT g k vu v) :
    u ≤ phiMap vT g k vu := by
  by_contra hlt
  have h1 := hpos (phiMap vT g k vu) ⟨(vInfty_mem_Icc hvT0 hvT1 hg hk hvu).1, not_le.mp hlt⟩
  have h2 : cellRhs vT g k vu (phiMap vT g k vu) = 0 := cellRhs_vInfty hvT0 hvT1 hg hk hvu
  linarith

/-- The propagation map $\varphi$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_phiMap {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    MonotoneOn (phiMap vT g k) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  set w : ℝ := phiMap vT g k y
  have hw_nn : 0 ≤ w := (vInfty_mem_Icc hvT0 hvT1 hg hk hy).1
  have hw_y : cellRhs vT g k y w = 0 := cellRhs_vInfty hvT0 hvT1 hg hk hy
  have hshift : cellRhs vT g k x w = cellRhs vT g k y w - g * (y - x) := by
    simp only [cellRhs_def, gapCurrent_def]; ring
  have hcell_np : cellRhs vT g k x w ≤ 0 := by rw [hshift, hw_y, zero_sub]; nlinarith
  exact phiMap_le_of_cellRhs_nonpos hg hx hw_nn hcell_np

/-- The propagation map $\varphi$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_phiMap {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    StrictMonoOn (phiMap vT g k) (Set.Ici 0) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotoneOn_phiMap hvT0 hvT1 hg hk hx hy hxy.le) fun heq ↦ ?_
  have h1 := psiMap_phiMap hvT0 hvT1 hg hk hx
  have h2 := psiMap_phiMap hvT0 hvT1 hg hk hy
  rw [heq] at h1
  linarith

/-- Voltage sequence $v_0 = 1$, $v_{j+1} = \varphi(v_j)$ along an infinite collapsed tree. -/
noncomputable def chainIterate (vT g k : ℝ) (j : ℕ) : ℝ :=
  (phiMap vT g k)^[j] 1

/-- Unfolding lemma for `chainIterate`. -/
theorem chainIterate_def (vT g k : ℝ) (j : ℕ) :
    chainIterate vT g k j = (phiMap vT g k)^[j] 1 := rfl

/-- Initial trigger voltage $v_0 = 1$ at the root of the tree. -/
@[simp]
theorem chainIterate_zero (vT g k : ℝ) : chainIterate vT g k 0 = 1 := rfl

/-- Recurrence $v_{j+1} = \varphi(v_j)$ for successive cells down the tree. -/
theorem chainIterate_succ (vT g k : ℝ) (j : ℕ) :
    chainIterate vT g k (j + 1) = phiMap vT g k (chainIterate vT g k j) :=
  Function.iterate_succ_apply' (phiMap vT g k) j 1

/-- Every chain iterate $v_j$ stays within $[0, 1]$. -/
theorem chainIterate_mem_Icc {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (j : ℕ) :
    chainIterate vT g k j ∈ Set.Icc 0 1 := by
  induction j with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ j ih =>
      rw [chainIterate_succ]
      exact phiMap_mem_Icc hvT0 hvT1 hg hk ih

/-- The sequence of chain iterates $j \mapsto v_j$ is antitone (nonincreasing). -/
theorem antitone_chainIterate {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    Antitone (chainIterate vT g k) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  induction j with
  | zero =>
      rw [chainIterate_zero, chainIterate_succ, chainIterate_zero]
      exact (phiMap_mem_Icc hvT0 hvT1 hg hk ⟨zero_le_one, le_rfl⟩).2
  | succ j ih =>
      have h1 : chainIterate vT g k (j + 1) ∈ Set.Ici (0 : ℝ) :=
        (chainIterate_mem_Icc hvT0 hvT1 hg hk (j + 1)).1
      have h0 : chainIterate vT g k j ∈ Set.Ici (0 : ℝ) :=
        (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1
      have hle := monotoneOn_phiMap hvT0 hvT1 hg hk h1 h0 ih
      rwa [← chainIterate_succ, ← chainIterate_succ] at hle

private theorem tendsto_chainIterate_fixedPoint {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    ∃ L ∈ Set.Icc 0 1,
      (∀ j : ℕ, L ≤ chainIterate vT g k j) ∧
      Tendsto (chainIterate vT g k) atTop (nhds L) ∧
      firingCurrent vT L - g * k * L = 0 := by
  let f := chainIterate vT g k
  have hanti : Antitone f := antitone_chainIterate hvT0 hvT1 hg hk
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1⟩
  let L : ℝ := ⨅ j, f j
  have hL_le_all : ∀ j : ℕ, L ≤ f j := fun j ↦ ciInf_le hbdd j
  have hL_mem : L ∈ Set.Icc 0 1 :=
    ⟨le_ciInf fun j ↦ (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1, by simpa [f] using hL_le_all 0⟩
  have htend : Tendsto f atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have htend_psi : Tendsto (fun j ↦ psiMap vT g k (f (j + 1))) atTop (nhds (psiMap vT g k L)) :=
    (continuous_psiMap vT g k).continuousAt.tendsto.comp (htend.comp (tendsto_add_atTop_nat 1))
  have hpsi_eq_f : (fun j ↦ psiMap vT g k (f (j + 1))) = f := by
    ext j
    dsimp [f]
    rw [chainIterate_succ]
    exact psiMap_phiMap hvT0 hvT1 hg hk (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1
  rw [hpsi_eq_f] at htend_psi
  have hfixed : psiMap vT g k L = L := tendsto_nhds_unique htend_psi htend
  have hcell : cellRhs vT g k L L = 0 := (cellRhs_eq_zero_iff_psiMap_eq hg.ne').mpr hfixed
  rw [cellRhs_vu] at hcell
  exact ⟨L, hL_mem, hL_le_all, htend, hcell⟩

/-! ### 2. Positive Equilibria `vMinus` and `vPlus` of $F(v) = g k v$ -/

/-- The smaller positive solution $v_- = (1 + v_T - \sqrt{(1 - v_T)^2 - 4 g k}) / 2$ of
$F(v) = g k v$ when $g k \le F'(v_E)$. -/
noncomputable def vMinus (vT g k : ℝ) : ℝ :=
  (1 + vT - Real.sqrt ((1 - vT) ^ 2 - 4 * g * k)) / 2

/-- Unfolding lemma for `vMinus`. -/
theorem vMinus_def (vT g k : ℝ) :
    vMinus vT g k = (1 + vT - Real.sqrt ((1 - vT) ^ 2 - 4 * g * k)) / 2 := rfl

/-- The larger positive solution $v_+ = (1 + v_T + \sqrt{(1 - v_T)^2 - 4 g k}) / 2$ of
$F(v) = g k v$ when $g k \le F'(v_E)$. -/
noncomputable def vPlus (vT g k : ℝ) : ℝ :=
  (1 + vT + Real.sqrt ((1 - vT) ^ 2 - 4 * g * k)) / 2

/-- Unfolding lemma for `vPlus`. -/
theorem vPlus_def (vT g k : ℝ) :
    vPlus vT g k = (1 + vT + Real.sqrt ((1 - vT) ^ 2 - 4 * g * k)) / 2 := rfl

private theorem disc_tree_nonneg {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    0 ≤ (1 - vT) ^ 2 - 4 * g * k := by
  rw [restCollapsePoint_deriv_eq] at hgk
  linarith

private theorem sqrt_disc_tree_sq {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) ^ 2 = (1 - vT) ^ 2 - 4 * g * k :=
  Real.sq_sqrt (disc_tree_nonneg hgk)

private theorem vMinus_zero_eq {vT g : ℝ} (hvT1 : vT ≤ 1) : vMinus vT g 0 = vT := by
  rw [vMinus_def]
  have hsq : Real.sqrt ((1 - vT) ^ 2 - 4 * g * 0) = 1 - vT := by
    simpa using Real.sqrt_sq (sub_nonneg.mpr hvT1)
  linarith

/-- Always $v_- \le v_+$. -/
theorem vMinus_le_vPlus (vT g k : ℝ) : vMinus vT g k ≤ vPlus vT g k := by
  rw [vMinus_def, vPlus_def]
  linarith [Real.sqrt_nonneg ((1 - vT) ^ 2 - 4 * g * k)]

/-- Sum identity $v_- + v_+ = 1 + v_T$. -/
theorem vMinus_add_vPlus (vT g k : ℝ) : vMinus vT g k + vPlus vT g k = 1 + vT := by
  rw [vMinus_def, vPlus_def]; ring

/-- Product identity $v_- v_+ = v_T + g k$ when $g k \le F'(v_E)$. -/
theorem vMinus_mul_vPlus {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vMinus vT g k * vPlus vT g k = vT + g * k := by
  rw [vMinus_def, vPlus_def]
  have hsq := sqrt_disc_tree_sq hgk
  nlinarith

private theorem sqrt_disc_tree_le {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) ≤ 1 - vT := by
  have hs_nn : 0 ≤ Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) ^ 2 ≤ (1 - vT) ^ 2 := by
    rw [sqrt_disc_tree_sq hgk]; nlinarith [mul_nonneg hg.le hk]
  nlinarith

/-- When $v_T < 1$, $g > 0$, $k \ge 0$, and $g k \le F'(v_E)$, we have $v_- \in [v_T, v_E]$. -/
theorem vMinus_mem_Icc {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vMinus vT g k ∈ Set.Icc vT (restCollapsePoint vT) := by
  rw [vMinus_def, restCollapsePoint_def]
  have hs_nn : 0 ≤ Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) := Real.sqrt_nonneg _
  have hs_le := sqrt_disc_tree_le hvT1 hg hk hgk
  constructor <;> linarith

/-- When $v_T < 1$, $g > 0$, $k \ge 0$, and $g k \le F'(v_E)$, we have $v_+ \in [v_E, 1]$. -/
theorem vPlus_mem_Icc {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vPlus vT g k ∈ Set.Icc (restCollapsePoint vT) 1 := by
  rw [vPlus_def, restCollapsePoint_def]
  have hs_nn : 0 ≤ Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) := Real.sqrt_nonneg _
  have hs_le := sqrt_disc_tree_le hvT1 hg hk hgk
  constructor <;> linarith

/-- When $v_T < 1$ and $g > 0$, $v_+ = 1$ holds if and only if $k = 0$. -/
theorem vPlus_eq_one_iff {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) :
    vPlus vT g k = 1 ↔ k = 0 := by
  rw [vPlus_def]
  constructor
  · intro heq
    have hsqrt : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) = 1 - vT := by linarith
    have hnn : 0 ≤ (1 - vT) ^ 2 - 4 * g * k := by
      by_contra hlt
      have h0 : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (not_le.mp hlt).le
      linarith
    have hsq : (1 - vT) ^ 2 - 4 * g * k = (1 - vT) ^ 2 := by rw [← Real.sq_sqrt hnn, hsqrt]
    exact (mul_eq_zero.mp (by linarith : g * k = 0)).resolve_left hg.ne'
  · rintro rfl
    have h0 : Real.sqrt ((1 - vT) ^ 2 - 4 * g * 0) = 1 - vT := by
      simpa using Real.sqrt_sq (by linarith : 0 ≤ 1 - vT)
    linarith

/-- When $v_T < 1$, $g > 0$, $k > 0$, and $g k \le F'(v_E)$, we have $v_+ < 1$. -/
theorem vPlus_lt_one_of_pos {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 < k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vPlus vT g k < 1 :=
  lt_of_le_of_ne (vPlus_mem_Icc hvT1 hg hk.le hgk).2 fun h ↦
    hk.ne' ((vPlus_eq_one_iff hvT1 hg).mp h)

/-- When $v_T < 1$, $g > 0$, $k > 0$, and $g k \le F'(v_E)$, we have $v_T < v_-$. -/
theorem vT_lt_vMinus_of_pos {vT g k : ℝ} (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 < k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vT < vMinus vT g k := by
  rw [vMinus_def]
  have hsq : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) ^ 2 < (1 - vT) ^ 2 := by
    rw [sqrt_disc_tree_sq hgk]; nlinarith [mul_pos hg hk]
  have hs_lt : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) < 1 - vT := by
    nlinarith [Real.sqrt_nonneg ((1 - vT) ^ 2 - 4 * g * k)]
  linarith

/-- When $g k \le F'(v_E)$, coalescence $v_- = v_+$ holds if and only if $g k = F'(v_E)$. -/
theorem vMinus_eq_vPlus_iff {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vMinus vT g k = vPlus vT g k ↔ g * k = firingCurrentDeriv vT (restCollapsePoint vT) := by
  have hsq := sqrt_disc_tree_sq hgk
  rw [vMinus_def, vPlus_def, restCollapsePoint_deriv_eq]
  constructor
  · intro heq
    have hs0 : Real.sqrt ((1 - vT) ^ 2 - 4 * g * k) = 0 := by linarith
    rw [hs0] at hsq
    linarith
  · intro heq
    have h0 : (1 - vT) ^ 2 - 4 * g * k = 0 := by linarith
    simp [h0]

/-- Exact factorization $F(v) - g k v = -v (v - v_-)(v - v_+)$ when $g k \le F'(v_E)$. -/
theorem firingCurrent_sub_mul_eq_factor {vT g k v : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrent vT v - g * k * v = -v * (v - vMinus vT g k) * (v - vPlus vT g k) := by
  have hsum := vMinus_add_vPlus vT g k
  have hprod := vMinus_mul_vPlus hgk
  rw [firingCurrent_def]
  linear_combination -v ^ 2 * hsum + v * hprod

/-- Value $F(v_-) = g k v_-$ when $g k \le F'(v_E)$. -/
theorem firingCurrent_vMinus_eq {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrent vT (vMinus vT g k) = g * k * vMinus vT g k := by
  have h := firingCurrent_sub_mul_eq_factor (v := vMinus vT g k) hgk
  linarith [show -vMinus vT g k * (vMinus vT g k - vMinus vT g k) *
    (vMinus vT g k - vPlus vT g k) = 0 by ring]

/-- Value $F(v_+) = g k v_+$ when $g k \le F'(v_E)$. -/
theorem firingCurrent_vPlus_eq {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrent vT (vPlus vT g k) = g * k * vPlus vT g k := by
  have h := firingCurrent_sub_mul_eq_factor (v := vPlus vT g k) hgk
  linarith [show -vPlus vT g k * (vPlus vT g k - vMinus vT g k) *
    (vPlus vT g k - vPlus vT g k) = 0 by ring]

/-- Completed-square factorization for $F(v) - g k v$ showing no nonzero roots exist when
$F'(v_E) < g k$. -/
theorem firingCurrent_sub_mul_eq_collapse {vT g k v : ℝ} :
    firingCurrent vT v - g * k * v =
      -v * ((v - restCollapsePoint vT) ^ 2 -
        (firingCurrentDeriv vT (restCollapsePoint vT) - g * k)) := by
  rw [firingCurrent_def, restCollapsePoint_deriv_eq, restCollapsePoint_def]
  ring

/-- Factorization $F(v) - G_+(v) = (v_+ - v)(g + v(v - v_-))$ for the gap-junction load line
through $(v_+, F(v_+))$ when $g k \le F'(v_E)$. -/
theorem cellRhs_vPlus_eq_factor {vT g k v : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrent vT v - gapCurrent g k (vPlus vT g k) v =
      (vPlus vT g k - v) * (g + v * (v - vMinus vT g k)) := by
  have h1 : firingCurrent vT v - gapCurrent g k (vPlus vT g k) v =
      (firingCurrent vT v - g * k * v) + g * (vPlus vT g k - v) := by
    rw [gapCurrent_def]; ring
  rw [h1, firingCurrent_sub_mul_eq_factor hgk]
  ring

/-- Factorization $F(v) - G_-(v) = (v_- - v)(g + v(v - v_+))$ for the gap-junction load line
through $(v_-, F(v_-))$ when $g k \le F'(v_E)$. -/
theorem cellRhs_vMinus_eq_factor {vT g k v : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrent vT v - gapCurrent g k (vMinus vT g k) v =
      (vMinus vT g k - v) * (g + v * (v - vPlus vT g k)) := by
  have h1 : firingCurrent vT v - gapCurrent g k (vMinus vT g k) v =
      (firingCurrent vT v - g * k * v) + g * (vMinus vT g k - v) := by
    rw [gapCurrent_def]; ring
  rw [h1, firingCurrent_sub_mul_eq_factor hgk]
  ring

/-- Evaluation $G_+(v_+) = F(v_+)$ showing the load line $G_+$ passes through $(v_+, F(v_+))$. -/
theorem gapCurrent_vPlus_at_vPlus {vT g k : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    gapCurrent g k (vPlus vT g k) (vPlus vT g k) = firingCurrent vT (vPlus vT g k) := by
  rw [gapCurrent_def, firingCurrent_vPlus_eq hgk]; ring

/-- For $0 < v_T < 1/2$, $g > 0$, $k \ge 0$, and $g k \le F'(v_E)$, the quadratic minimizer
$v_- / 2$ always lies strictly inside the critical segment $(v_{\min}, v_i)$. -/
theorem half_vMinus_mem_interior_criticalSegment {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    localMinPoint vT < vMinus vT g k / 2 ∧ vMinus vT g k / 2 < inflectionPoint vT := by
  have hvMinus := vMinus_mem_Icc (by linarith) hg hk hgk
  have hmin_lt_half : localMinPoint vT < vT / 2 := by
    rw [localMinPoint_def]
    have hdisc : Real.sqrt (vT ^ 2 - vT + 1) ^ 2 = vT ^ 2 - vT + 1 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (vT - 1 / 2)])
    have hsqrt_pos : 0 < Real.sqrt (vT ^ 2 - vT + 1) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (vT - 1 / 2)])
    have hlt : 2 - vT < 2 * Real.sqrt (vT ^ 2 - vT + 1) := by
      have hsq : (2 - vT) ^ 2 < (2 * Real.sqrt (vT ^ 2 - vT + 1)) ^ 2 := by
        nlinarith [hdisc, sq_pos_of_pos hvT0]
      nlinarith
    linarith
  have hhalf_lt_inf : restCollapsePoint vT / 2 < inflectionPoint vT := by
    rw [restCollapsePoint_def, inflectionPoint_def]; linarith
  exact ⟨hmin_lt_half.trans_le (by linarith [hvMinus.1]),
    (by linarith [hvMinus.2] : vMinus vT g k / 2 ≤ restCollapsePoint vT / 2).trans_lt hhalf_lt_inf⟩

/-- For $0 < v_T < 1/2$, $g > 0$, $k \ge 0$, and $g k \le F'(v_E)$, the quadratic minimizer
$v_- / 2$ lies in the critical segment $[v_{\min}, v_i]$. -/
theorem half_vMinus_mem_criticalSegment {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vMinus vT g k / 2 ∈ criticalSegment vT := by
  have h := half_vMinus_mem_interior_criticalSegment hvT0 hvT2 hg hk hgk
  exact ⟨h.1.le, h.2.le⟩

/-! ### 3. Geometric Conditions on $G_+$, Tangency Threshold $g_{\min}$, and Dichotomy -/

/-- Condition that the line $G_+(v) = g(k + 1)v - g v_+$ through $(v_+, F(v_+))$ of slope
$g(k + 1)$ lies below or touches the critical segment $[v_{\min}, v_i]$. -/
def LineThroughVPlusBelowOrTangent (vT g k : ℝ) : Prop :=
  ∀ v ∈ criticalSegment vT, gapCurrent g k (vPlus vT g k) v ≤ firingCurrent vT v

/-- Unfolding lemma for `LineThroughVPlusBelowOrTangent`. -/
theorem lineThroughVPlusBelowOrTangent_def (vT g k : ℝ) :
    LineThroughVPlusBelowOrTangent vT g k ↔
      ∀ v ∈ criticalSegment vT, gapCurrent g k (vPlus vT g k) v ≤ firingCurrent vT v := Iff.rfl

/-- Condition that the line $G_+(v) = g(k + 1)v - g v_+$ lies strictly below the critical
segment $[v_{\min}, v_i]$. -/
def LineThroughVPlusStrictBelow (vT g k : ℝ) : Prop :=
  ∀ v ∈ criticalSegment vT, gapCurrent g k (vPlus vT g k) v < firingCurrent vT v

/-- Unfolding lemma for `LineThroughVPlusStrictBelow`. -/
theorem lineThroughVPlusStrictBelow_def (vT g k : ℝ) :
    LineThroughVPlusStrictBelow vT g k ↔
      ∀ v ∈ criticalSegment vT, gapCurrent g k (vPlus vT g k) v < firingCurrent vT v := Iff.rfl

/-- Strict positioning below the critical segment implies weak positioning below or tangent. -/
theorem lineThroughVPlusBelowOrTangent_of_strictBelow {vT g k : ℝ}
    (h : LineThroughVPlusStrictBelow vT g k) :
    LineThroughVPlusBelowOrTangent vT g k :=
  fun v hv ↦ (h v hv).le

private theorem criticalSegment_lt_vPlus {vT g k v : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT))
    (hv : v ∈ criticalSegment vT) :
    v < vPlus vT g k :=
  lt_of_le_of_lt hv.2
    ((inflectionPoint_lt_restCollapsePoint hvT0).trans_le (vPlus_mem_Icc hvT1 hg hk hgk).1)

/-- Algebraic characterization: `LineThroughVPlusBelowOrTangent` holds if and only if
$v_-^2 \le 4 g$. -/
theorem lineThroughVPlusBelowOrTangent_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    LineThroughVPlusBelowOrTangent vT g k ↔ vMinus vT g k ^ 2 ≤ 4 * g := by
  have hvT1 : vT < 1 := by linarith
  constructor
  · intro h
    have hmem := half_vMinus_mem_criticalSegment hvT0 hvT2 hg hk hgk
    have hpos := sub_pos.mpr (criticalSegment_lt_vPlus hvT0 hvT1 hg hk hgk hmem)
    have hdiff : 0 ≤ firingCurrent vT (vMinus vT g k / 2) -
        gapCurrent g k (vPlus vT g k) (vMinus vT g k / 2) := sub_nonneg.mpr (h _ hmem)
    rw [cellRhs_vPlus_eq_factor hgk] at hdiff
    linarith [nonneg_of_mul_nonneg_right hdiff hpos]
  · intro hle v hv
    have hpos := (sub_pos.mpr (criticalSegment_lt_vPlus hvT0 hvT1 hg hk hgk hv)).le
    have hquad : 0 ≤ g + v * (v - vMinus vT g k) := by linarith [sq_nonneg (v - vMinus vT g k / 2)]
    have hprod : 0 ≤ firingCurrent vT v - gapCurrent g k (vPlus vT g k) v := by
      rw [cellRhs_vPlus_eq_factor hgk]; exact mul_nonneg hpos hquad
    linarith

/-- Algebraic characterization: `LineThroughVPlusStrictBelow` holds if and only if
$v_-^2 < 4 g$. -/
theorem lineThroughVPlusStrictBelow_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    LineThroughVPlusStrictBelow vT g k ↔ vMinus vT g k ^ 2 < 4 * g := by
  have hvT1 : vT < 1 := by linarith
  constructor
  · intro h
    have hmem := half_vMinus_mem_criticalSegment hvT0 hvT2 hg hk hgk
    have hpos := sub_pos.mpr (criticalSegment_lt_vPlus hvT0 hvT1 hg hk hgk hmem)
    have hdiff : 0 < firingCurrent vT (vMinus vT g k / 2) -
        gapCurrent g k (vPlus vT g k) (vMinus vT g k / 2) := sub_pos.mpr (h _ hmem)
    rw [cellRhs_vPlus_eq_factor hgk] at hdiff
    linarith [pos_of_mul_pos_right hdiff hpos.le]
  · intro hlt v hv
    have hpos := sub_pos.mpr (criticalSegment_lt_vPlus hvT0 hvT1 hg hk hgk hv)
    have hquad : 0 < g + v * (v - vMinus vT g k) := by linarith [sq_nonneg (v - vMinus vT g k / 2)]
    have hprod : 0 < firingCurrent vT v - gapCurrent g k (vPlus vT g k) v := by
      rw [cellRhs_vPlus_eq_factor hgk]; exact mul_pos hpos hquad
    linarith

private theorem cellRhs_vPlus_deriv_eq {vT g k v : ℝ}
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    firingCurrentDeriv vT v - g * (k + 1) =
      -(g + v * (v - vMinus vT g k)) + (vPlus vT g k - v) * (2 * v - vMinus vT g k) := by
  have hsum := vMinus_add_vPlus vT g k
  have hprod := vMinus_mul_vPlus hgk
  rw [firingCurrentDeriv_def]
  linear_combination -2 * v * hsum + hprod

/-- Tangency characterization: the line $G_+$ through $(v_+, F(v_+))$ with slope $g(k + 1)$ is
tangent to the critical segment $[v_{\min}, v_i]$ if and only if $v_-^2 = 4 g$ (with unique
tangency point $v_- / 2 = \sqrt{g}$). -/
theorem tangent_vPlus_criticalSegment_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    (∃ w ∈ criticalSegment vT,
        gapCurrent g k (vPlus vT g k) w = firingCurrent vT w ∧
        firingCurrentDeriv vT w = g * (k + 1)) ↔
      vMinus vT g k ^ 2 = 4 * g := by
  have hvT1 : vT < 1 := by linarith
  constructor
  · rintro ⟨w, hw_mem, hval, hder⟩
    have hpos : 0 < vPlus vT g k - w :=
      sub_pos.mpr (criticalSegment_lt_vPlus hvT0 hvT1 hg hk hgk hw_mem)
    have hdiff : firingCurrent vT w - gapCurrent g k (vPlus vT g k) w = 0 :=
      sub_eq_zero.mpr hval.symm
    rw [cellRhs_vPlus_eq_factor hgk, mul_eq_zero] at hdiff
    have hquad : g + w * (w - vMinus vT g k) = 0 := hdiff.resolve_left hpos.ne'
    have hd : firingCurrentDeriv vT w - g * (k + 1) = 0 := sub_eq_zero.mpr hder
    rw [cellRhs_vPlus_deriv_eq hgk, hquad, neg_zero, zero_add, mul_eq_zero] at hd
    have hw_eq : w = vMinus vT g k / 2 := by
      have : 2 * w - vMinus vT g k = 0 := hd.resolve_left hpos.ne'
      linarith
    rw [hw_eq] at hquad
    linarith
  · intro hsq
    refine ⟨vMinus vT g k / 2, half_vMinus_mem_criticalSegment hvT0 hvT2 hg hk hgk, ?_, ?_⟩
    · have h0 : firingCurrent vT (vMinus vT g k / 2) -
          gapCurrent g k (vPlus vT g k) (vMinus vT g k / 2) = 0 := by
        rw [cellRhs_vPlus_eq_factor hgk]
        have hq : g + vMinus vT g k / 2 * (vMinus vT g k / 2 - vMinus vT g k) = 0 := by linarith
        rw [hq, mul_zero]
      linarith
    · have h0 : firingCurrentDeriv vT (vMinus vT g k / 2) - g * (k + 1) = 0 := by
        rw [cellRhs_vPlus_deriv_eq hgk]
        have hq : g + vMinus vT g k / 2 * (vMinus vT g k / 2 - vMinus vT g k) = 0 := by linarith
        rw [hq]; ring
      linarith

/-- The minimal tree conductance $g_{\min} = v_T^2 / 4$ obtained by setting $k = 0$ and requiring
the tangent to the critical segment through $(1, 0)$ to have vertical intercept $-g_{\min}$. -/
noncomputable def gMinTree (vT : ℝ) : ℝ :=
  vT ^ 2 / 4

/-- Unfolding lemma for `gMinTree`. -/
theorem gMinTree_def (vT : ℝ) : gMinTree vT = vT ^ 2 / 4 := rfl

/-- When $v_T > 0$, the minimal tree conductance $g_{\min}$ is strictly positive. -/
theorem gMinTree_pos {vT : ℝ} (hvT0 : 0 < vT) : 0 < gMinTree vT := by
  rw [gMinTree_def]; positivity

private theorem tangent_through_one_identity (vT w : ℝ) :
    firingCurrent vT w + firingCurrentDeriv vT w * (1 - w) = (1 - w) ^ 2 * (2 * w - vT) := by
  rw [firingCurrent_def, firingCurrentDeriv_def]; ring

/-- Along the critical segment $[v_{\min}, v_i]$, the tangent line to $F$ at $w$ passes through
$(1, 0)$ if and only if $w = v_T / 2$. -/
theorem tangent_through_one_iff {vT w : ℝ} (hvT2 : vT < 1 / 2) (hw : w ∈ criticalSegment vT) :
    firingCurrent vT w + firingCurrentDeriv vT w * (1 - w) = 0 ↔ w = vT / 2 := by
  rw [tangent_through_one_identity, mul_eq_zero]
  have hw_lt1 : w < 1 := hw.2.trans_lt (by rw [inflectionPoint_def]; linarith)
  have h1w : (1 - w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw_lt1.ne')
  constructor
  · rintro (h | h)
    · exact absurd h h1w
    · linarith
  · intro h; right; linarith

/-- Characterization of $g_{\min} = v_T^2 / 4$ as the negated vertical intercept of the tangent
to $F$ along the critical segment passing through $(1, 0)$. -/
theorem gMinTree_eq_tangent_intercept {vT g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    g = gMinTree vT ↔
      ∃ w ∈ criticalSegment vT,
        firingCurrent vT w + firingCurrentDeriv vT w * (1 - w) = 0 ∧
        firingCurrent vT w - firingCurrentDeriv vT w * w = -g := by
  have hgk0 : gMinTree vT * 0 ≤ firingCurrentDeriv vT (restCollapsePoint vT) := by
    rw [mul_zero, restCollapsePoint_deriv_eq]; positivity
  have hhalf_mem : vT / 2 ∈ criticalSegment vT := by
    have h := half_vMinus_mem_criticalSegment hvT0 hvT2 (gMinTree_pos hvT0) le_rfl hgk0
    rwa [vMinus_zero_eq (by linarith)] at h
  constructor
  · rintro rfl
    refine ⟨vT / 2, hhalf_mem, ?_, ?_⟩
    · rw [tangent_through_one_identity]; ring
    · rw [firingCurrent_def, firingCurrentDeriv_def, gMinTree_def]; ring
  · rintro ⟨w, hw_mem, h1, h0⟩
    have hw_eq : w = vT / 2 := (tangent_through_one_iff hvT2 hw_mem).mp h1
    rw [hw_eq, firingCurrent_def, firingCurrentDeriv_def] at h0
    rw [gMinTree_def]; linarith

/-- Existence and uniqueness of the critical-segment point $w = v_T / 2$ whose tangent line
passes through $(1, 0)$, with vertical intercept $-g_{\min}$. -/
theorem existsUnique_tangent_through_one {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    ∃! w : ℝ, w ∈ criticalSegment vT ∧
      firingCurrent vT w + firingCurrentDeriv vT w * (1 - w) = 0 ∧
      firingCurrent vT w - firingCurrentDeriv vT w * w = -gMinTree vT := by
  obtain ⟨w, hw_mem, hw1, hw0⟩ := (gMinTree_eq_tangent_intercept hvT0 hvT2).mp rfl
  refine ⟨w, ⟨hw_mem, hw1, hw0⟩, fun y ⟨hy_mem, hy1, _⟩ ↦ ?_⟩
  have hw_eq := (tangent_through_one_iff hvT2 hw_mem).mp hw1
  have hy_eq := (tangent_through_one_iff hvT2 hy_mem).mp hy1
  linarith

/-- When $F'(v_E) < g k$, the chain voltage iterates converge to $0$. -/
theorem tendsto_chainIterate_zero_of_gt_restCollapseDeriv {vT g k : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k)
    (hgt : firingCurrentDeriv vT (restCollapsePoint vT) < g * k) :
    Tendsto (chainIterate vT g k) atTop (nhds 0) := by
  obtain ⟨L, _, _, htend, hfixed⟩ := tendsto_chainIterate_fixedPoint hvT0 hvT1 hg hk
  rw [firingCurrent_sub_mul_eq_collapse, mul_eq_zero, neg_eq_zero] at hfixed
  have hpos : 0 < (L - restCollapsePoint vT) ^ 2 -
      (firingCurrentDeriv vT (restCollapsePoint vT) - g * k) := by
    nlinarith [sq_nonneg (L - restCollapsePoint vT)]
  exact (hfixed.resolve_right hpos.ne') ▸ htend

private theorem tendsto_chainIterate_vPlus_of_ge {vT g k : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT))
    (hge : ∀ j : ℕ, vPlus vT g k ≤ chainIterate vT g k j) :
    Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) := by
  obtain ⟨L, _, _, htend, hfixed⟩ := tendsto_chainIterate_fixedPoint hvT0 hvT1 hg hk
  have hvPlus_le_L : vPlus vT g k ≤ L := ge_of_tendsto htend (Eventually.of_forall hge)
  have hvPlus_pos : 0 < vPlus vT g k :=
    (hvT0.trans_le (vMinus_mem_Icc hvT1 hg hk hgk).1).trans_le (vMinus_le_vPlus vT g k)
  rw [firingCurrent_sub_mul_eq_factor hgk, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero,
    sub_eq_zero] at hfixed
  rcases hfixed with (rfl | rfl) | rfl
  · linarith
  · exact (le_antisymm (vMinus_le_vPlus vT g k) hvPlus_le_L) ▸ htend
  · exact htend

private theorem cellRhs_shift_vPlus (vT g k vu v : ℝ) :
    cellRhs vT g k vu v =
      (firingCurrent vT v - gapCurrent g k (vPlus vT g k) v) + g * (vu - vPlus vT g k) := by
  simp only [cellRhs_def, gapCurrent_def]; ring

/-- When $g k \le F'(v_E)$ and the line $G_+$ lies strictly below the critical segment, the chain
voltage iterates converge to $v_+$. -/
theorem tendsto_chainIterate_vPlus_of_strictBelow {vT g k : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT))
    (hstrict : LineThroughVPlusStrictBelow vT g k) :
    Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) := by
  have hvT1 : vT < 1 := by linarith
  have hsq : vMinus vT g k ^ 2 < 4 * g :=
    (lineThroughVPlusStrictBelow_iff hvT0 hvT2 hg hk hgk).mp hstrict
  refine tendsto_chainIterate_vPlus_of_ge hvT0 hvT1 hg hk hgk fun j ↦ ?_
  induction j with
  | zero => rw [chainIterate_zero]; exact (vPlus_mem_Icc hvT1 hg hk hgk).2
  | succ j ih =>
      rw [chainIterate_succ]
      have hj_nn : 0 ≤ chainIterate vT g k j := (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1
      refine le_phiMap_of_cellRhs_pos_Ico hvT0 hvT1 hg hk hj_nn fun v hv ↦ ?_
      rw [cellRhs_shift_vPlus, cellRhs_vPlus_eq_factor hgk]
      have hvp : 0 < vPlus vT g k - v := sub_pos.mpr hv.2
      have hquad : 0 < g + v * (v - vMinus vT g k) := by
        have hsq0 : 0 ≤ (v - vMinus vT g k / 2) ^ 2 := sq_nonneg _; linarith
      have hgap : 0 ≤ g * (chainIterate vT g k j - vPlus vT g k) :=
        mul_nonneg hg.le (sub_nonneg.mpr ih)
      linarith [mul_pos hvp hquad]

/-- When $g k \le F'(v_E)$, $k > 0$, and the line $G_+$ lies below or touches the critical segment
tangentially, the chain voltage iterates converge to $v_+$. -/
theorem tendsto_chainIterate_vPlus_of_tangent_of_pos {vT g k : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hg : 0 < g) (hk : 0 < k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT))
    (hbelow : LineThroughVPlusBelowOrTangent vT g k) :
    Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) := by
  have hvT1 : vT < 1 := by linarith
  have hsq : vMinus vT g k ^ 2 ≤ 4 * g :=
    (lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg hk.le hgk).mp hbelow
  refine tendsto_chainIterate_vPlus_of_ge hvT0 hvT1 hg hk.le hgk fun j ↦ ?_
  suffices h : vPlus vT g k < chainIterate vT g k j from h.le
  induction j with
  | zero => rw [chainIterate_zero]; exact vPlus_lt_one_of_pos hvT1 hg hk hgk
  | succ j ih =>
      rw [chainIterate_succ]
      have hj_nn : 0 ≤ chainIterate vT g k j := (chainIterate_mem_Icc hvT0 hvT1 hg hk.le j).1
      refine lt_phiMap_of_cellRhs_pos hvT0 hvT1 hg hk.le hj_nn fun v hv ↦ ?_
      rw [cellRhs_shift_vPlus, cellRhs_vPlus_eq_factor hgk]
      have hvp : 0 ≤ vPlus vT g k - v := sub_nonneg.mpr hv.2
      have hquad : 0 ≤ g + v * (v - vMinus vT g k) := by
        have hsq0 : 0 ≤ (v - vMinus vT g k / 2) ^ 2 := sq_nonneg _; linarith
      have hgap : 0 < g * (chainIterate vT g k j - vPlus vT g k) := mul_pos hg (sub_pos.mpr ih)
      linarith [mul_nonneg hvp hquad]

/-- When $g k \le F'(v_E)$ and the line $G_+$ crosses strictly above the critical segment at some
point, the chain voltage iterates converge to $0$. -/
theorem tendsto_chainIterate_zero_of_not_belowOrTangent {vT g k : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hg : 0 < g) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT))
    (hnot : ¬ LineThroughVPlusBelowOrTangent vT g k) :
    Tendsto (chainIterate vT g k) atTop (nhds 0) := by
  have hvT1 : vT < 1 := by linarith
  have hlt : 4 * g < vMinus vT g k ^ 2 := by
    by_contra hle
    exact hnot ((lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg hk hgk).mpr (not_lt.mp hle))
  obtain ⟨L, _, hL_le, htend, hfixed⟩ := tendsto_chainIterate_fixedPoint hvT0 hvT1 hg hk
  have hvMinus_pos : 0 < vMinus vT g k := hvT0.trans_le (vMinus_mem_Icc hvT1 hg hk hgk).1
  have hcell_neg : ∀ {u : ℝ}, (u = vMinus vT g k ∨ u = vPlus vT g k) →
      cellRhs vT g k u (vMinus vT g k / 2) < 0 := by
    intro u hu
    rw [cellRhs_def]
    rcases hu with rfl | rfl
    · rw [cellRhs_vMinus_eq_factor hgk]
      have hle : vMinus vT g k / 2 - vPlus vT g k ≤ vMinus vT g k / 2 - vMinus vT g k := by
        linarith [vMinus_le_vPlus vT g k]
      have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ vMinus vT g k / 2)
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · rw [cellRhs_vPlus_eq_factor hgk]
      exact mul_neg_of_pos_of_neg (by linarith [vMinus_le_vPlus vT g k]) (by linarith)
  have hL_zero : L = 0 := by
    rw [firingCurrent_sub_mul_eq_factor hgk, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero,
      sub_eq_zero] at hfixed
    rcases hfixed with (h0 | hu) | hu
    · exact h0
    all_goals
      exfalso
      have hneg := hcell_neg (by first | exact Or.inl hu | exact Or.inr hu)
      have hc : Continuous (fun u : ℝ ↦ cellRhs vT g k u (vMinus vT g k / 2)) := by
        change Continuous (fun u : ℝ ↦
          firingCurrent vT (vMinus vT g k / 2) - (g * (k + 1) * (vMinus vT g k / 2) - g * u))
        exact continuous_const.sub (continuous_const.sub (continuous_const.mul continuous_id))
      obtain ⟨j, hj_neg⟩ := ((hc.continuousAt.tendsto.comp htend).eventually
        (gt_mem_nhds hneg)).exists
      have hstep : chainIterate vT g k (j + 1) ≤ vMinus vT g k / 2 := by
        rw [chainIterate_succ]
        exact phiMap_le_of_cellRhs_nonpos hg (chainIterate_mem_Icc hvT0 hvT1 hg hk j).1
          (by linarith) hj_neg.le
      linarith [hL_le (j + 1), vMinus_le_vPlus vT g k]
  exact hL_zero ▸ htend

/-- Boundary counterexample at $(g, k) = (g_{\min}, 0)$: here $g k \le F'(v_E)$ and the line
$G_+$ touches the critical segment tangentially at $v_T / 2$, yet $v_1 = v_T / 2$ and the
iterates converge to $0$ rather than $v_+ = 1$. -/
theorem chainIterate_at_gMinTree_zero_tendsto_zero {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    gMinTree vT * 0 ≤ firingCurrentDeriv vT (restCollapsePoint vT) ∧
      LineThroughVPlusBelowOrTangent vT (gMinTree vT) 0 ∧
      vPlus vT (gMinTree vT) 0 = 1 ∧
      chainIterate vT (gMinTree vT) 0 1 = vT / 2 ∧
      Tendsto (chainIterate vT (gMinTree vT) 0) atTop (nhds 0) ∧
      (0 : ℝ) ≠ vPlus vT (gMinTree vT) 0 := by
  have hvT1 : vT < 1 := by linarith
  have hg_pos : 0 < gMinTree vT := gMinTree_pos hvT0
  have hgk : gMinTree vT * 0 ≤ firingCurrentDeriv vT (restCollapsePoint vT) := by
    rw [mul_zero, restCollapsePoint_deriv_eq]; positivity
  have hvMinus0 : vMinus vT (gMinTree vT) 0 = vT := vMinus_zero_eq hvT1.le
  have hvPlus1 : vPlus vT (gMinTree vT) 0 = 1 := (vPlus_eq_one_iff hvT1 hg_pos).mpr rfl
  have hbelow : LineThroughVPlusBelowOrTangent vT (gMinTree vT) 0 := by
    rw [lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg_pos le_rfl hgk, hvMinus0, gMinTree_def]
    linarith
  have h1_eq : chainIterate vT (gMinTree vT) 0 1 = vT / 2 := by
    rw [chainIterate_succ, chainIterate_zero, phiMap_def, vInfty_def]
    have hfac : ∀ v : ℝ, cellRhs vT (gMinTree vT) 0 1 v = (1 - v) * (v - vT / 2) ^ 2 := by
      intro v; rw [cellRhs_def, firingCurrent_def, gapCurrent_def, gMinTree_def]; ring
    have hset : {v : ℝ | 0 ≤ v ∧ cellRhs vT (gMinTree vT) 0 1 v = 0} =
        {v : ℝ | 0 ≤ v ∧ (1 - v) * (v - vT / 2) ^ 2 = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, hfac]
    rw [hset]
    have hmem_half : vT / 2 ∈ {v : ℝ | 0 ≤ v ∧ (1 - v) * (v - vT / 2) ^ 2 = 0} :=
      ⟨by linarith, by ring⟩
    have hbdd : BddBelow {v : ℝ | 0 ≤ v ∧ (1 - v) * (v - vT / 2) ^ 2 = 0} := ⟨0, fun _ h ↦ h.1⟩
    refine le_antisymm (csInf_le hbdd hmem_half) (le_csInf ⟨vT / 2, hmem_half⟩ fun v hv ↦ ?_)
    have hv_eq := hv.2
    rw [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hv_eq
    rcases hv_eq with h1 | hhalf <;> linarith
  have htend : Tendsto (chainIterate vT (gMinTree vT) 0) atTop (nhds 0) := by
    obtain ⟨L, _, hL_le, htend, hfixed⟩ := tendsto_chainIterate_fixedPoint hvT0 hvT1 hg_pos le_rfl
    have hL_le_half : L ≤ vT / 2 := by simpa [h1_eq] using hL_le 1
    rw [firingCurrent_sub_mul_eq_factor hgk, hvMinus0, hvPlus1, mul_eq_zero, mul_eq_zero,
      neg_eq_zero, sub_eq_zero, sub_eq_zero] at hfixed
    have hL0 : L = 0 := by rcases hfixed with (h0 | hvT_eq) | h1_eq' <;> linarith
    exact hL0 ▸ htend
  exact ⟨hgk, hbelow, hvPlus1, h1_eq, htend, by linarith⟩

/-- Dichotomy for chain iterates when $g k \le F'(v_E)$: the sequence $v_j$ converges either to
$0$ or to $v_+$. -/
theorem tendsto_chainIterate_zero_or_vPlus {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    Tendsto (chainIterate vT g k) atTop (nhds 0) ∨
      Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) := by
  by_cases hbelow : LineThroughVPlusBelowOrTangent vT g k
  · rcases eq_or_lt_of_le hk with rfl | hk_pos
    · have hvMinus0 : vMinus vT g 0 = vT := vMinus_zero_eq (by linarith)
      have hsq : vT ^ 2 ≤ 4 * g := by
        have h := (lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg le_rfl hgk).mp hbelow
        rwa [hvMinus0] at h
      rcases eq_or_lt_of_le hsq with hsq_eq | hsq_lt
      · have hg_eq : g = gMinTree vT := by rw [gMinTree_def]; linarith
        rw [hg_eq]
        exact Or.inl (chainIterate_at_gMinTree_zero_tendsto_zero hvT0 hvT2).2.2.2.2.1
      · refine Or.inr (tendsto_chainIterate_vPlus_of_strictBelow hvT0 hvT2 hg le_rfl hgk ?_)
        rw [lineThroughVPlusStrictBelow_iff hvT0 hvT2 hg le_rfl hgk, hvMinus0]
        exact hsq_lt
    · exact Or.inr (tendsto_chainIterate_vPlus_of_tangent_of_pos hvT0 hvT2 hg hk_pos hgk hbelow)
  · exact Or.inl (tendsto_chainIterate_zero_of_not_belowOrTangent hvT0 hvT2 hg hk hgk hbelow)

/-- Sharp convergence criterion for the tree chain iterates: when $g k \le F'(v_E)$, the chain
iterates converge to $v_+$ if and only if $G_+$ lies below or touches the critical segment
tangentially and $(g, k) \ne (g_{\min}, 0)$. -/
theorem tendsto_chainIterate_vPlus_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) ↔
      LineThroughVPlusBelowOrTangent vT g k ∧ ¬ (g = gMinTree vT ∧ k = 0) := by
  have hvT1 : vT < 1 := by linarith
  constructor
  · intro htend
    have hvPlus_pos : 0 < vPlus vT g k := by
      have := (vPlus_mem_Icc hvT1 hg hk hgk).1; rw [restCollapsePoint_def] at this; linarith
    have hnot_zero : ¬ Tendsto (chainIterate vT g k) atTop (nhds 0) := fun hz ↦ by
      have h0eq : (0 : ℝ) = vPlus vT g k := tendsto_nhds_unique hz htend; linarith
    refine ⟨?_, ?_⟩
    · by_contra hnot
      exact hnot_zero (tendsto_chainIterate_zero_of_not_belowOrTangent hvT0 hvT2 hg hk hgk hnot)
    · rintro ⟨rfl, rfl⟩
      exact hnot_zero (chainIterate_at_gMinTree_zero_tendsto_zero hvT0 hvT2).2.2.2.2.1
  · rintro ⟨hbelow, hne⟩
    rcases eq_or_lt_of_le hk with rfl | hk_pos
    · have hg_ne : g ≠ gMinTree vT := fun hg_eq ↦ hne ⟨hg_eq, rfl⟩
      have hsq : vT ^ 2 ≤ 4 * g := by
        have h := (lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg le_rfl hgk).mp hbelow
        rwa [vMinus_zero_eq hvT1.le] at h
      have hlt : vT ^ 2 < 4 * g := lt_of_le_of_ne hsq fun h_eq ↦
        hg_ne (by rw [gMinTree_def]; linarith)
      refine tendsto_chainIterate_vPlus_of_strictBelow hvT0 hvT2 hg le_rfl hgk ?_
      rw [lineThroughVPlusStrictBelow_iff hvT0 hvT2 hg le_rfl hgk, vMinus_zero_eq hvT1.le]
      exact hlt
    · exact tendsto_chainIterate_vPlus_of_tangent_of_pos hvT0 hvT2 hg hk_pos hgk hbelow

/-! ### 4. Region of Persistent Propagation, Boundary Curve `kProp`, and `gOptTree` -/

/-- Persistent propagation through the infinite collapsed tree occurs when $g k \le F'(v_E)$ and
the voltage sequence $v_j$ converges to the positive upper equilibrium $v_+$. -/
def HasPersistentPropagation (vT g k : ℝ) : Prop :=
  g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT) ∧
    Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k))

/-- Unfolding lemma for `HasPersistentPropagation`. -/
theorem hasPersistentPropagation_def (vT g k : ℝ) :
    HasPersistentPropagation vT g k ↔
      g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT) ∧
        Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k)) := Iff.rfl

/-- Switching conductance $g_{\mathrm{sw}} = v_E^2 / 4 = (1 + v_T)^2 / 16$ where the persistent
propagation boundary switches from the tangency branch to $F'(v_E) / g$. -/
noncomputable def gPropSwitch (vT : ℝ) : ℝ :=
  restCollapsePoint vT ^ 2 / 4

/-- Unfolding lemma for `gPropSwitch`. -/
theorem gPropSwitch_def (vT : ℝ) : gPropSwitch vT = restCollapsePoint vT ^ 2 / 4 := rfl

/-- Explicit expression $g_{\mathrm{sw}} = (1 + v_T)^2 / 16$. -/
theorem gPropSwitch_eq (vT : ℝ) : gPropSwitch vT = (1 + vT) ^ 2 / 16 := by
  rw [gPropSwitch_def, restCollapsePoint_def]; ring

/-- The switching conductance $g_{\mathrm{sw}}$ is strictly positive for $0 < v_T$. -/
theorem gPropSwitch_pos {vT : ℝ} (hvT0 : 0 < vT) : 0 < gPropSwitch vT := by
  rw [gPropSwitch_eq]; positivity

/-- For $0 < v_T < 1/2$, we have $g_{\min} < g_{\mathrm{sw}}$. -/
theorem gMinTree_lt_gPropSwitch {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    gMinTree vT < gPropSwitch vT := by
  rw [gMinTree_def, gPropSwitch_eq]; nlinarith

/-- The maximal downstream conductance ratio $k_{\mathrm{prop}}(g)$ allowing persistent
propagation across an infinite tree. -/
noncomputable def kProp (vT g : ℝ) : ℝ :=
  if g ≤ gPropSwitch vT then 2 * (1 + vT) / Real.sqrt g - 4 - vT / g
  else firingCurrentDeriv vT (restCollapsePoint vT) / g

/-- Unfolding lemma for `kProp`. -/
theorem kProp_def (vT g : ℝ) :
    kProp vT g =
      if g ≤ gPropSwitch vT then 2 * (1 + vT) / Real.sqrt g - 4 - vT / g
      else firingCurrentDeriv vT (restCollapsePoint vT) / g := rfl

/-- On $g \le g_{\mathrm{sw}}$, `kProp` is given by the tangency formula. -/
theorem kProp_eq_left {vT g : ℝ} (hg : g ≤ gPropSwitch vT) :
    kProp vT g = 2 * (1 + vT) / Real.sqrt g - 4 - vT / g := by
  rw [kProp_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hg h

/-- On $g > g_{\mathrm{sw}}$, `kProp` equals $F'(v_E) / g$. -/
theorem kProp_eq_right {vT g : ℝ} (hg : gPropSwitch vT < g) :
    kProp vT g = firingCurrentDeriv vT (restCollapsePoint vT) / g := by
  rw [kProp_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hg)

private theorem g_kProp_eq_left {vT g : ℝ} (hg0 : 0 < g) (hg_sw : g ≤ gPropSwitch vT) :
    g * kProp vT g = 2 * (1 + vT) * Real.sqrt g - 4 * g - vT := by
  rw [kProp_eq_left hg_sw]
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
  have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
  have hdiv : g / Real.sqrt g = Real.sqrt g := (div_eq_iff hsqrt_ne).mpr (by rw [← sq, hsq])
  calc g * (2 * (1 + vT) / Real.sqrt g - 4 - vT / g)
      = (g / Real.sqrt g) * (2 * (1 + vT)) - 4 * g - g * (vT / g) := by ring
    _ = Real.sqrt g * (2 * (1 + vT)) - 4 * g - vT := by rw [hdiv, mul_div_cancel₀ _ hg0.ne']
    _ = 2 * (1 + vT) * Real.sqrt g - 4 * g - vT := by ring

/-- At $g = g_{\min} = v_T^2 / 4$, the propagation boundary satisfies $k_{\mathrm{prop}}(g_{\min}) =
0$. -/
theorem kProp_gMinTree {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    kProp vT (gMinTree vT) = 0 := by
  rw [kProp_eq_left (gMinTree_lt_gPropSwitch hvT0 hvT2).le, gMinTree_def]
  have hsqrt : Real.sqrt (vT ^ 2 / 4) = vT / 2 := by
    rw [show vT ^ 2 / 4 = (vT / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hsqrt]; field_simp [hvT0.ne']; ring

/-- At $g = g_{\mathrm{sw}}$, the tangency branch and the $F'(v_E) / g$ branch agree. -/
theorem kProp_switch_eq {vT : ℝ} (hvT0 : 0 < vT) :
    2 * (1 + vT) / Real.sqrt (gPropSwitch vT) - 4 - vT / gPropSwitch vT =
      firingCurrentDeriv vT (restCollapsePoint vT) / gPropSwitch vT ∧
      kProp vT (gPropSwitch vT) =
        firingCurrentDeriv vT (restCollapsePoint vT) / gPropSwitch vT := by
  have hpos : 0 < 1 + vT := by linarith
  have hsqrt : Real.sqrt (gPropSwitch vT) = (1 + vT) / 4 := by
    rw [gPropSwitch_eq, show (1 + vT) ^ 2 / 16 = ((1 + vT) / 4) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have heq : 2 * (1 + vT) / Real.sqrt (gPropSwitch vT) - 4 - vT / gPropSwitch vT =
      firingCurrentDeriv vT (restCollapsePoint vT) / gPropSwitch vT := by
    rw [hsqrt, gPropSwitch_eq, restCollapsePoint_deriv_eq]; field_simp [hpos.ne']; ring
  exact ⟨heq, by rw [kProp_eq_left le_rfl, heq]⟩

/-- For every $g > 0$, we have $g \, k_{\mathrm{prop}}(g) \le F'(v_E)$. -/
theorem mul_kProp_le_restCollapseDeriv {vT g : ℝ} (hg : 0 < g) :
    g * kProp vT g ≤ firingCurrentDeriv vT (restCollapsePoint vT) := by
  by_cases hsw : g ≤ gPropSwitch vT
  · rw [g_kProp_eq_left hg hsw, restCollapsePoint_deriv_eq]
    nlinarith [Real.sq_sqrt hg.le, sq_nonneg ((1 + vT) / 2 - 2 * Real.sqrt g)]
  · rw [kProp_eq_right (not_le.mp hsw), mul_div_cancel₀ _ hg.ne']

/-- For $g > g_{\min}$, the propagation boundary satisfies $k_{\mathrm{prop}}(g) > 0$. -/
theorem kProp_pos {vT g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hg : gMinTree vT < g) :
    0 < kProp vT g := by
  have hg_pos : 0 < g := (gMinTree_pos hvT0).trans hg
  by_cases hsw : g ≤ gPropSwitch vT
  · have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
    have hnn : 0 ≤ Real.sqrt g := Real.sqrt_nonneg g
    have hlo : vT / 2 < Real.sqrt g := by rw [gMinTree_def] at hg; nlinarith
    have hhi : Real.sqrt g ≤ (1 + vT) / 4 := by rw [gPropSwitch_eq] at hsw; nlinarith
    have hfac : 2 * (1 + vT) * Real.sqrt g - 4 * g - vT =
        (2 * Real.sqrt g - vT) * (1 - 2 * Real.sqrt g) := by nlinarith [hsq]
    have hprod_pos : 0 < 2 * (1 + vT) * Real.sqrt g - 4 * g - vT :=
      hfac ▸ mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right (by linarith [g_kProp_eq_left hg_pos hsw, hprod_pos]) hg_pos.le
  · rw [kProp_eq_right (not_le.mp hsw), restCollapsePoint_deriv_eq]
    exact div_pos (div_pos (sq_pos_of_pos (by linarith)) (by norm_num)) hg_pos

/-- For $0 < g < g_{\min}$, the propagation boundary satisfies $k_{\mathrm{prop}}(g) < 0$. -/
theorem kProp_neg_of_lt_gMinTree {vT g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg0 : 0 < g) (hg : g < gMinTree vT) :
    kProp vT g < 0 := by
  have hsw : g ≤ gPropSwitch vT := (hg.trans (gMinTree_lt_gPropSwitch hvT0 hvT2)).le
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
  have hlt : Real.sqrt g < vT / 2 := by rw [gMinTree_def] at hg; nlinarith
  have hfac : 2 * (1 + vT) * Real.sqrt g - 4 * g - vT =
      (2 * Real.sqrt g - vT) * (1 - 2 * Real.sqrt g) := by nlinarith [hsq]
  have hprod_neg : 2 * (1 + vT) * Real.sqrt g - 4 * g - vT < 0 :=
    hfac ▸ mul_neg_of_neg_of_pos (by linarith) (by linarith)
  exact neg_of_mul_neg_right (by linarith [g_kProp_eq_left hg0 hsw, hprod_neg]) hg0.le

/-- Continuity of $k_{\mathrm{prop}}$ on $[g_{\min}, \infty)$. -/
theorem continuousOn_kProp {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    ContinuousOn (kProp vT) (Set.Ici (gMinTree vT)) := by
  have hg_lt := gMinTree_lt_gPropSwitch hvT0 hvT2
  have hg_pos := gMinTree_pos hvT0
  have hk1 : ContinuousOn (kProp vT) (Set.Icc (gMinTree vT) (gPropSwitch vT)) := by
    have hne : ∀ g ∈ Set.Icc (gMinTree vT) (gPropSwitch vT), g ≠ 0 :=
      fun g hg ↦ (hg_pos.trans_le hg.1).ne'
    have hsne : ∀ g ∈ Set.Icc (gMinTree vT) (gPropSwitch vT), Real.sqrt g ≠ 0 :=
      fun g hg ↦ (Real.sqrt_pos.mpr (hg_pos.trans_le hg.1)).ne'
    exact (((continuousOn_const.div Real.continuous_sqrt.continuousOn hsne).sub
      continuousOn_const).sub (continuousOn_const.div continuousOn_id hne)).congr
      fun g hg ↦ kProp_eq_left hg.2
  have hk2 : ContinuousOn (kProp vT) (Set.Ici (gPropSwitch vT)) := by
    have hf2 : ContinuousOn (fun g : ℝ ↦ firingCurrentDeriv vT (restCollapsePoint vT) / g)
        (Set.Ici (gPropSwitch vT)) :=
      continuousOn_const.div continuousOn_id fun g hg ↦ ((gPropSwitch_pos hvT0).trans_le hg).ne'
    refine hf2.congr fun g hg ↦ ?_
    rcases eq_or_lt_of_le hg with rfl | hgt
    · exact (kProp_switch_eq hvT0).2
    · exact kProp_eq_right hgt
  rw [← Set.Icc_union_Ici_eq_Ici hg_lt.le]
  exact hk1.union_of_isClosed hk2 isClosed_Icc isClosed_Ici

private theorem two_sqrt_quad_eq {vT g k : ℝ} (hg : 0 < g)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    (2 * Real.sqrt g - vMinus vT g k) * (2 * Real.sqrt g - vPlus vT g k) =
      4 * g - 2 * (1 + vT) * Real.sqrt g + vT + g * k := by
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  have hsum := vMinus_add_vPlus vT g k
  have hprod := vMinus_mul_vPlus hgk
  linear_combination 4 * hsq - (2 * Real.sqrt g) * hsum + hprod

private theorem cubic_tangent_intercept_bound {vT w : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hw : w ∈ criticalSegment vT) (hle : w ^ 2 * (1 + vT - 2 * w) ≤ (1 + vT) ^ 3 / 32) :
    w ≤ (1 + vT) / 4 := by
  let a : ℝ := (1 + vT) / 4
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hw_pos : 0 < w := (localMinPoint_pos hvT0).trans_le hw.1
  have hw_le_vi : w ≤ (4 / 3) * a := by
    have := hw.2; rw [inflectionPoint_def] at this; dsimp [a]; linarith
  have hfac : (1 + vT) ^ 3 / 32 - w ^ 2 * (1 + vT - 2 * w) =
      2 * (a - w) * (((4 / 3) * a - w) * (w + (1 / 3) * a) + (5 / 9) * a ^ 2) := by
    dsimp [a]; ring
  have hpos_quad : 0 < ((4 / 3) * a - w) * (w + (1 / 3) * a) + (5 / 9) * a ^ 2 := by
    have h1 : 0 ≤ (4 / 3) * a - w := by linarith
    have h2 : 0 < w + (1 / 3) * a := by linarith
    have h3 : 0 < (5 / 9) * a ^ 2 := by positivity
    linarith [mul_nonneg h1 h2.le]
  have hdiff_nn : 0 ≤ (1 + vT) ^ 3 / 32 - w ^ 2 * (1 + vT - 2 * w) := sub_nonneg.mpr hle
  rw [hfac] at hdiff_nn
  have h_amw : 0 ≤ a - w := by nlinarith [mul_pos (by norm_num : (0 : ℝ) < 2) hpos_quad]
  dsimp [a] at h_amw; linarith

private theorem le_restCollapseDeriv_of_tangent_on_left {vT g k w : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hg0 : 0 < g) (hg_sw : g ≤ gPropSwitch vT)
    (hw_mem : w ∈ criticalSegment vT) (hval : gapCurrent g k (vPlus vT g k) w = firingCurrent vT w)
    (hder : firingCurrentDeriv vT w = g * (k + 1)) :
    g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT) := by
  by_contra hgt
  have hgt' : firingCurrentDeriv vT (restCollapsePoint vT) < g * k := not_le.mp hgt
  have hdisc_neg : (1 - vT) ^ 2 - 4 * g * k < 0 := by
    rw [restCollapsePoint_deriv_eq] at hgt'; linarith
  have hvPlus_eq : vPlus vT g k = restCollapsePoint vT := by
    rw [vPlus_def, Real.sqrt_eq_zero_of_nonpos hdisc_neg.le, add_zero, restCollapsePoint_def]
  rw [hvPlus_eq] at hval
  have hpoly : ∀ v : ℝ, firingCurrent vT v - gapCurrent g k (restCollapsePoint vT) v =
      -(v - w) ^ 2 * (v - (1 + vT - 2 * w)) := by
    intro v
    have hc : firingCurrent vT w - firingCurrentDeriv vT w * w = -g * restCollapsePoint vT := by
      have := hval; rw [gapCurrent_def] at this; linear_combination -this - w * hder
    rw [firingCurrent_def] at hc ⊢
    rw [firingCurrentDeriv_def] at hder hc
    rw [gapCurrent_def]
    linear_combination hc + v * hder
  have h0 := hpoly 0
  rw [firingCurrent_zero, gapCurrent_zero] at h0
  have hle : w ^ 2 * (1 + vT - 2 * w) ≤ (1 + vT) ^ 3 / 32 := by
    rw [gPropSwitch_eq] at hg_sw
    nlinarith [show 0 < (1 + vT) / 2 by linarith,
      show g * restCollapsePoint vT = w ^ 2 * (1 + vT - 2 * w) by linarith,
      restCollapsePoint_def vT]
  have hw_le := cubic_tangent_intercept_bound hvT0 hvT2 hw_mem hle
  have hvE := hpoly (restCollapsePoint vT)
  rw [gapCurrent_def, firingCurrent_restCollapsePoint, restCollapsePoint_def] at hvE
  have hvE_neg := mul_neg_of_neg_of_pos (sub_neg.mpr hgt') (by linarith : 0 < (1 + vT) / 2)
  have hvE_nn : 0 ≤ -((1 + vT) / 2 - w) ^ 2 * ((1 + vT) / 2 - (1 + vT - 2 * w)) := by
    have h1 : 0 ≤ ((1 + vT) / 2 - w) ^ 2 := sq_nonneg _
    have h2 : (1 + vT) / 2 - (1 + vT - 2 * w) ≤ 0 := by linarith
    nlinarith
  have heq : (firingCurrentDeriv vT (restCollapsePoint vT) - g * k) * ((1 + vT) / 2) =
      -((1 + vT) / 2 - w) ^ 2 * ((1 + vT) / 2 - (1 + vT - 2 * w)) := by
    rw [← hvE, restCollapsePoint_def]; ring
  linarith

private theorem vMinus_sq_le_four_mul_iff_k_le {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg_gt : gMinTree vT < g) (hg_sw : g ≤ gPropSwitch vT) (hk : 0 ≤ k)
    (hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT)) :
    vMinus vT g k ^ 2 ≤ 4 * g ↔ k ≤ kProp vT g := by
  have hg_pos : 0 < g := (gMinTree_pos hvT0).trans hg_gt
  have hgk_prop := g_kProp_eq_left hg_pos hg_sw
  have hquad := two_sqrt_quad_eq hg_pos hgk
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
  have hnn : 0 ≤ Real.sqrt g := Real.sqrt_nonneg g
  have hvMinus_nn : 0 ≤ vMinus vT g k :=
    hvT0.le.trans (vMinus_mem_Icc (by linarith) hg_pos hk hgk).1
  rcases eq_or_lt_of_le hg_sw with rfl | hg_lt
  · rw [(kProp_switch_eq hvT0).2, le_div_iff₀ hg_pos, mul_comm k (gPropSwitch vT)]
    have hsqrt_sw : Real.sqrt (gPropSwitch vT) = (1 + vT) / 4 := by
      rw [gPropSwitch_eq, show (1 + vT) ^ 2 / 16 = ((1 + vT) / 4) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hvMinus_le : vMinus vT (gPropSwitch vT) k ≤ 2 * Real.sqrt (gPropSwitch vT) := by
      have hvM := (vMinus_mem_Icc (by linarith) hg_pos hk hgk).2
      rw [restCollapsePoint_def] at hvM; linarith [hsqrt_sw]
    exact ⟨fun _ ↦ hgk, fun _ ↦ by nlinarith⟩
  · have hvPlus_gt : 2 * Real.sqrt g < vPlus vT g k := by
      rw [gPropSwitch_eq] at hg_lt
      have h1 : 2 * Real.sqrt g < (1 + vT) / 2 := by nlinarith
      have h2 : (1 + vT) / 2 ≤ vPlus vT g k := by
        rw [vPlus_def]; linarith [Real.sqrt_nonneg ((1 - vT) ^ 2 - 4 * g * k)]
      exact h1.trans_le h2
    constructor
    · intro hle
      have hle' : vMinus vT g k ≤ 2 * Real.sqrt g := by nlinarith
      have hprod_le := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hle') (sub_nonpos.mpr hvPlus_gt.le)
      exact le_of_mul_le_mul_left (by linarith [hquad, hgk_prop, hprod_le]) hg_pos
    · intro hk_le
      have hgk_le : g * k ≤ g * kProp vT g := mul_le_mul_of_nonneg_left hk_le hg_pos.le
      have hprod_le : (2 * Real.sqrt g - vMinus vT g k) * (2 * Real.sqrt g - vPlus vT g k) ≤ 0 := by
        linarith [hquad, hgk_prop, hgk_le]
      have hle' : vMinus vT g k ≤ 2 * Real.sqrt g := by
        have := nonneg_of_mul_nonpos_left hprod_le (sub_neg.mpr hvPlus_gt); linarith
      nlinarith

private theorem vMinus_eq_two_sqrt_of_kProp {vT g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg_lo : gMinTree vT ≤ g) (hg_hi : g ≤ gPropSwitch vT) :
    vMinus vT g (kProp vT g) = 2 * Real.sqrt g := by
  have hg_pos : 0 < g := (gMinTree_pos hvT0).trans_le hg_lo
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
  have hk_nn : 0 ≤ kProp vT g := by
    rcases eq_or_lt_of_le hg_lo with rfl | hg_lt
    · simp [kProp_gMinTree hvT0 hvT2]
    · exact (kProp_pos hvT0 hvT2 hg_lt).le
  have hgk := mul_kProp_le_restCollapseDeriv (vT := vT) hg_pos
  have hquad := two_sqrt_quad_eq hg_pos hgk
  have hgk_prop := g_kProp_eq_left hg_pos hg_hi
  have hprod0 : (2 * Real.sqrt g - vMinus vT g (kProp vT g)) *
      (2 * Real.sqrt g - vPlus vT g (kProp vT g)) = 0 := by linarith
  rw [mul_eq_zero] at hprod0
  rcases hprod0 with h | h
  · linarith
  · have hvP_ge := (vPlus_mem_Icc (by linarith) hg_pos hk_nn hgk).1
    have hsqrt_le : Real.sqrt g ≤ (1 + vT) / 4 := by rw [gPropSwitch_eq] at hg_hi; nlinarith
    have h2sqrt' : 2 * Real.sqrt g = (1 + vT) / 2 := by
      rw [restCollapsePoint_def] at hvP_ge; linarith
    have hg_sw : g = gPropSwitch vT := by rw [gPropSwitch_eq]; nlinarith [hsq, h2sqrt']
    have hgk_eq : g * kProp vT g = firingCurrentDeriv vT (restCollapsePoint vT) := by
      rw [hg_sw, (kProp_switch_eq hvT0).2, mul_div_cancel₀ _ (gPropSwitch_pos hvT0).ne']
    rw [(vMinus_eq_vPlus_iff hgk).mpr hgk_eq]
    linarith [h]

/-- Tangency criterion on $[g_{\min}, g_{\mathrm{sw}}]$: for $k \ge 0$, we have
$k = k_{\mathrm{prop}}(g)$ if and only if the line $G_+$ is tangent to the critical segment
$[v_{\min}, v_i]$. -/
theorem kProp_tangency_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg_lo : gMinTree vT ≤ g) (hg_hi : g ≤ gPropSwitch vT) (hk : 0 ≤ k) :
    k = kProp vT g ↔
      ∃ w ∈ criticalSegment vT,
        gapCurrent g k (vPlus vT g k) w = firingCurrent vT w ∧
        firingCurrentDeriv vT w = g * (k + 1) := by
  have hg_pos : 0 < g := (gMinTree_pos hvT0).trans_le hg_lo
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
  constructor
  · rintro rfl
    have hgk := mul_kProp_le_restCollapseDeriv (vT := vT) hg_pos
    rw [tangent_vPlus_criticalSegment_iff hvT0 hvT2 hg_pos hk hgk,
      vMinus_eq_two_sqrt_of_kProp hvT0 hvT2 hg_lo hg_hi]
    nlinarith
  · rintro ⟨w, hw_mem, hval, hder⟩
    have hgk := le_restCollapseDeriv_of_tangent_on_left hvT0 hvT2 hg_pos hg_hi hw_mem hval hder
    have hsq_eq := (tangent_vPlus_criticalSegment_iff hvT0 hvT2 hg_pos hk hgk).mp
      ⟨w, hw_mem, hval, hder⟩
    have hvMinus_nn := hvT0.le.trans (vMinus_mem_Icc (by linarith) hg_pos hk hgk).1
    have hvMinus_eq : vMinus vT g k = 2 * Real.sqrt g := by nlinarith [Real.sqrt_nonneg g]
    have hquad := two_sqrt_quad_eq hg_pos hgk
    rw [hvMinus_eq, sub_self, zero_mul] at hquad
    exact mul_left_cancel₀ hg_pos.ne' (by linarith [g_kProp_eq_left hg_pos hg_hi, hquad])

/-- Explicit tangency witness: at $k = k_{\mathrm{prop}}(g)$ for
$g \in [g_{\min}, g_{\mathrm{sw}}]$, the unique tangency point on the critical segment is
$w = \sqrt{g}$. -/
theorem kProp_tangency_at_sqrt {vT g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg_lo : gMinTree vT ≤ g) (hg_hi : g ≤ gPropSwitch vT) :
    Real.sqrt g ∈ criticalSegment vT ∧
      gapCurrent g (kProp vT g) (vPlus vT g (kProp vT g)) (Real.sqrt g) =
        firingCurrent vT (Real.sqrt g) ∧
      firingCurrentDeriv vT (Real.sqrt g) = g * (kProp vT g + 1) := by
  have hg_pos : 0 < g := (gMinTree_pos hvT0).trans_le hg_lo
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
  have hk_nn : 0 ≤ kProp vT g := by
    rcases eq_or_lt_of_le hg_lo with rfl | hg_lt
    · simp [kProp_gMinTree hvT0 hvT2]
    · exact (kProp_pos hvT0 hvT2 hg_lt).le
  have hgk := mul_kProp_le_restCollapseDeriv (vT := vT) hg_pos
  have hvMinus_eq := vMinus_eq_two_sqrt_of_kProp hvT0 hvT2 hg_lo hg_hi
  have hmem : Real.sqrt g ∈ criticalSegment vT := by
    rw [show Real.sqrt g = vMinus vT g (kProp vT g) / 2 by linarith]
    exact half_vMinus_mem_criticalSegment hvT0 hvT2 hg_pos hk_nn hgk
  have hq : g + Real.sqrt g * (Real.sqrt g - 2 * Real.sqrt g) = 0 := by nlinarith [hsq]
  refine ⟨hmem, ?_, ?_⟩
  · have h0 : firingCurrent vT (Real.sqrt g) -
        gapCurrent g (kProp vT g) (vPlus vT g (kProp vT g)) (Real.sqrt g) = 0 := by
      rw [cellRhs_vPlus_eq_factor hgk, hvMinus_eq, hq, mul_zero]
    linarith
  · have h0 : firingCurrentDeriv vT (Real.sqrt g) - g * (kProp vT g + 1) = 0 := by
      rw [cellRhs_vPlus_deriv_eq hgk, hvMinus_eq, hq]; ring
    linarith

/-- Complete characterization of the persistent propagation region in the $(g, k)$-plane:
for $0 < v_T < 1/2$, $g > 0$, and $k \ge 0$, persistent propagation holds if and only if
$g > g_{\min}$ and $k \le k_{\mathrm{prop}}(g)$. -/
theorem hasPersistentPropagation_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) :
    HasPersistentPropagation vT g k ↔ gMinTree vT < g ∧ k ≤ kProp vT g := by
  have hvT1 : vT < 1 := by linarith
  constructor
  · rintro ⟨hgk, htend⟩
    obtain ⟨hbelow, hne⟩ := (tendsto_chainIterate_vPlus_iff hvT0 hvT2 hg hk hgk).mp htend
    have hsq := (lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg hk hgk).mp hbelow
    have hg_gt : gMinTree vT < g := by
      rw [gMinTree_def]
      rcases eq_or_lt_of_le hk with rfl | hk_pos
      · have hv0 := vMinus_zero_eq (g := g) hvT1.le
        rw [hv0] at hsq
        exact lt_of_le_of_ne (by linarith) fun h_eq ↦
          hne ⟨by rw [gMinTree_def]; linarith, rfl⟩
      · have hv_lt := vT_lt_vMinus_of_pos hvT1 hg hk_pos hgk
        nlinarith [hvT0]
    refine ⟨hg_gt, ?_⟩
    by_cases hsw : g ≤ gPropSwitch vT
    · exact (vMinus_sq_le_four_mul_iff_k_le hvT0 hvT2 hg_gt hsw hk hgk).mp hsq
    · rw [kProp_eq_right (not_le.mp hsw), le_div_iff₀ hg, mul_comm]; exact hgk
  · rintro ⟨hg_gt, hk_le⟩
    have hgk : g * k ≤ firingCurrentDeriv vT (restCollapsePoint vT) :=
      (mul_le_mul_of_nonneg_left hk_le hg.le).trans (mul_kProp_le_restCollapseDeriv hg)
    have hbelow : LineThroughVPlusBelowOrTangent vT g k := by
      rw [lineThroughVPlusBelowOrTangent_iff hvT0 hvT2 hg hk hgk]
      by_cases hsw : g ≤ gPropSwitch vT
      · exact (vMinus_sq_le_four_mul_iff_k_le hvT0 hvT2 hg_gt hsw hk hgk).mpr hk_le
      · have hvM := vMinus_mem_Icc hvT1 hg hk hgk
        have hsw_lt : gPropSwitch vT < g := not_le.mp hsw
        rw [gPropSwitch_def] at hsw_lt; nlinarith [hvT0.le.trans hvM.1, hvM.2]
    exact ⟨hgk, (tendsto_chainIterate_vPlus_iff hvT0 hvT2 hg hk hgk).mpr
      ⟨hbelow, fun h ↦ by linarith [h.1]⟩⟩

/-- Optimal tree conductance $g_{\mathrm{opt}} = (v_T / (1 + v_T))^2$ maximizing
$k_{\mathrm{prop}}(g)$. -/
noncomputable def gOptTree (vT : ℝ) : ℝ :=
  (vT / (1 + vT)) ^ 2

/-- Unfolding lemma for `gOptTree`. -/
theorem gOptTree_def (vT : ℝ) : gOptTree vT = (vT / (1 + vT)) ^ 2 := rfl

/-- For $0 < v_T < 1/2$, we have $g_{\min} < g_{\mathrm{opt}}$. -/
theorem gMinTree_lt_gOptTree {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    gMinTree vT < gOptTree vT := by
  rw [gMinTree_def, gOptTree_def]
  have h1 : 0 < 1 + vT := by linarith
  have hlt : vT / 2 < vT / (1 + vT) := by rw [div_lt_div_iff₀ (by norm_num) h1]; nlinarith
  nlinarith [div_pos hvT0 h1]

/-- For $0 < v_T < 1/2$, we have $g_{\mathrm{opt}} < g_{\mathrm{sw}}$. -/
theorem gOptTree_lt_gPropSwitch {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    gOptTree vT < gPropSwitch vT := by
  rw [gOptTree_def, gPropSwitch_eq]
  have h1 : 0 < 1 + vT := by linarith
  have hlt : vT / (1 + vT) < (1 + vT) / 4 := by
    rw [div_lt_div_iff₀ h1 (by norm_num)]; nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - vT)]
  nlinarith [div_pos hvT0 h1]

private theorem kProp_eq_sq_form {vT g : ℝ} (hvT0 : 0 < vT) (hg0 : 0 < g)
    (hg_sw : g ≤ gPropSwitch vT) :
    kProp vT g = (1 - vT) ^ 2 / vT - vT * (1 / Real.sqrt g - (1 + vT) / vT) ^ 2 := by
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
  have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
  have h1 : vT * Real.sqrt g * (1 / Real.sqrt g - (1 + vT) / vT) =
      vT - (1 + vT) * Real.sqrt g := by
    field_simp [hvT0.ne', hsqrt_ne]
  have h2 : vT * g * (vT * (1 / Real.sqrt g - (1 + vT) / vT) ^ 2) =
      (vT - (1 + vT) * Real.sqrt g) ^ 2 := by
    rw [← h1]
    linear_combination -(vT ^ 2 * (1 / Real.sqrt g - (1 + vT) / vT) ^ 2) * hsq
  have h3 : vT * g * ((1 - vT) ^ 2 / vT - vT * (1 / Real.sqrt g - (1 + vT) / vT) ^ 2) =
      g * (1 - vT) ^ 2 - (vT - (1 + vT) * Real.sqrt g) ^ 2 := by
    rw [mul_sub, h2, mul_comm vT g, mul_assoc, mul_div_cancel₀ _ hvT0.ne']
  have hmul : vT * g * kProp vT g =
      vT * g * ((1 - vT) ^ 2 / vT - vT * (1 / Real.sqrt g - (1 + vT) / vT) ^ 2) := by
    rw [h3, mul_assoc, g_kProp_eq_left hg0 hg_sw]; nlinarith [hsq]
  exact mul_left_cancel₀ (mul_ne_zero hvT0.ne' hg0.ne') hmul

/-- Value $k_{\mathrm{prop}}(g_{\mathrm{opt}}) = (1 - v_T)^2 / v_T$ at the optimal conductance. -/
theorem kProp_gOptTree {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    kProp vT (gOptTree vT) = (1 - vT) ^ 2 / vT := by
  have hg_pos : 0 < gOptTree vT := (gMinTree_pos hvT0).trans (gMinTree_lt_gOptTree hvT0 hvT2)
  rw [kProp_eq_sq_form hvT0 hg_pos (gOptTree_lt_gPropSwitch hvT0 hvT2).le]
  have hsqrt : Real.sqrt (gOptTree vT) = vT / (1 + vT) := by
    rw [gOptTree_def, Real.sqrt_sq (div_nonneg hvT0.le (by linarith))]
  have h0 : 1 / Real.sqrt (gOptTree vT) - (1 + vT) / vT = 0 := by
    rw [hsqrt, one_div_div]; ring
  rw [h0]; ring

/-- On $[g_{\min}, g_{\mathrm{opt}}]$, the boundary curve $k_{\mathrm{prop}}$ is strictly
increasing. -/
theorem kProp_strictMonoOn_left {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    StrictMonoOn (kProp vT) (Set.Icc (gMinTree vT) (gOptTree vT)) := by
  intro g1 hg1 g2 hg2 hlt
  have hopt_sw := (gOptTree_lt_gPropSwitch hvT0 hvT2).le
  have hg1_pos : 0 < g1 := (gMinTree_pos hvT0).trans_le hg1.1
  have hg2_pos : 0 < g2 := hg1_pos.trans hlt
  rw [kProp_eq_sq_form hvT0 hg1_pos (hg1.2.trans hopt_sw),
    kProp_eq_sq_form hvT0 hg2_pos (hg2.2.trans hopt_sw)]
  have hsqrt_opt : Real.sqrt (gOptTree vT) = vT / (1 + vT) := by
    rw [gOptTree_def, Real.sqrt_sq (div_nonneg hvT0.le (by linarith))]
  have hinv_lt : 1 / Real.sqrt g2 < 1 / Real.sqrt g1 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hg1_pos) (Real.sqrt_lt_sqrt hg1_pos.le hlt)
  have hinv_ge : (1 + vT) / vT ≤ 1 / Real.sqrt g2 := by
    have h2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hg2_pos)
      (hsqrt_opt ▸ Real.sqrt_le_sqrt hg2.2)
    rwa [one_div_div] at h2
  have hd2_nn : 0 ≤ 1 / Real.sqrt g2 - (1 + vT) / vT := sub_nonneg.mpr hinv_ge
  have hsq_lt : (1 / Real.sqrt g2 - (1 + vT) / vT) ^ 2 <
      (1 / Real.sqrt g1 - (1 + vT) / vT) ^ 2 := by nlinarith
  nlinarith

/-- On $[g_{\mathrm{opt}}, \infty)$, the boundary curve $k_{\mathrm{prop}}$ is strictly
decreasing. -/
theorem kProp_strictAntiOn_right {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    StrictAntiOn (kProp vT) (Set.Ici (gOptTree vT)) := by
  have hopt_pos : 0 < gOptTree vT := (gMinTree_pos hvT0).trans (gMinTree_lt_gOptTree hvT0 hvT2)
  have hopt_sw := gOptTree_lt_gPropSwitch hvT0 hvT2
  have hleft : StrictAntiOn (kProp vT) (Set.Icc (gOptTree vT) (gPropSwitch vT)) := by
    intro g1 hg1 g2 hg2 hlt
    have hg1_pos : 0 < g1 := hopt_pos.trans_le hg1.1
    have hg2_pos : 0 < g2 := hg1_pos.trans hlt
    rw [kProp_eq_sq_form hvT0 hg1_pos hg1.2, kProp_eq_sq_form hvT0 hg2_pos hg2.2]
    have hsqrt_opt : Real.sqrt (gOptTree vT) = vT / (1 + vT) := by
      rw [gOptTree_def, Real.sqrt_sq (div_nonneg hvT0.le (by linarith))]
    have hinv_lt : 1 / Real.sqrt g2 < 1 / Real.sqrt g1 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hg1_pos) (Real.sqrt_lt_sqrt hg1_pos.le hlt)
    have hinv_le : 1 / Real.sqrt g1 ≤ (1 + vT) / vT := by
      have h2 := one_div_le_one_div_of_le (div_pos hvT0 (by linarith))
        (hsqrt_opt ▸ Real.sqrt_le_sqrt hg1.1)
      rwa [one_div_div] at h2
    have ha_nn : 0 ≤ (1 + vT) / vT - 1 / Real.sqrt g1 := sub_nonneg.mpr hinv_le
    have hsq_lt : (1 / Real.sqrt g1 - (1 + vT) / vT) ^ 2 <
        (1 / Real.sqrt g2 - (1 + vT) / vT) ^ 2 := by nlinarith
    nlinarith
  have hright : StrictAntiOn (kProp vT) (Set.Ici (gPropSwitch vT)) := by
    intro g1 hg1 g2 hg2 hlt
    have hk1 : kProp vT g1 = firingCurrentDeriv vT (restCollapsePoint vT) / g1 := by
      rcases eq_or_lt_of_le hg1 with rfl | hgt
      · exact (kProp_switch_eq hvT0).2
      · exact kProp_eq_right hgt
    rw [hk1, kProp_eq_right (hg1.trans_lt hlt), restCollapsePoint_deriv_eq]
    exact div_lt_div_of_pos_left (div_pos (sq_pos_of_pos (by linarith)) (by norm_num))
      ((gPropSwitch_pos hvT0).trans_le hg1) hlt
  intro g1 hg1 g2 hg2 hlt
  by_cases h2 : g2 ≤ gPropSwitch vT
  · exact hleft ⟨hg1, hlt.le.trans h2⟩ ⟨hlt.le.trans' hg1, h2⟩ hlt
  · have h2_gt : gPropSwitch vT < g2 := not_le.mp h2
    by_cases h1 : gPropSwitch vT ≤ g1
    · exact hright h1 h2_gt.le hlt
    · have h1_lt : g1 < gPropSwitch vT := not_le.mp h1
      exact (hright le_rfl h2_gt.le h2_gt).trans
        (hleft ⟨hg1, h1_lt.le⟩ ⟨hopt_sw.le, le_rfl⟩ h1_lt)

/-- Global unique maximum: over $g \ge g_{\min}$, $k_{\mathrm{prop}}$ attains its maximum
$(1 - v_T)^2 / v_T$ uniquely at $g_{\mathrm{opt}} = (v_T / (1 + v_T))^2$. -/
theorem kProp_max_eq_gOptTree {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    (∀ g ∈ Set.Ici (gMinTree vT), kProp vT g ≤ kProp vT (gOptTree vT)) ∧
      (∀ g ∈ Set.Ici (gMinTree vT), g ≠ gOptTree vT →
        kProp vT g < kProp vT (gOptTree vT)) := by
  have hlt1 := gMinTree_lt_gOptTree hvT0 hvT2
  have hstrict : ∀ g ∈ Set.Ici (gMinTree vT), g ≠ gOptTree vT →
      kProp vT g < kProp vT (gOptTree vT) := by
    intro g hg hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact kProp_strictMonoOn_left hvT0 hvT2 ⟨hg, hlt.le⟩ ⟨hlt1.le, le_rfl⟩ hlt
    · exact kProp_strictAntiOn_right hvT0 hvT2 le_rfl hgt.le hgt
  refine ⟨fun g hg ↦ ?_, hstrict⟩
  rcases eq_or_ne g (gOptTree vT) with rfl | hne
  · exact le_rfl
  · exact (hstrict g hg hne).le

/-- Asymptotic decay $\lim_{g \to \infty} k_{\mathrm{prop}}(g) = 0$. -/
theorem tendsto_kProp_atTop (vT : ℝ) : Tendsto (kProp vT) atTop (nhds 0) := by
  have htend : Tendsto (fun g : ℝ ↦ firingCurrentDeriv vT (restCollapsePoint vT) / g)
      atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (gPropSwitch vT)] with g hg
  exact (kProp_eq_right hg).symm

/-- Rational benchmark witness at $v_T = 1 / 5$: explicit threshold conductances, optimal peak
ratio $k_{\mathrm{prop}}(1/36) = 16/5$, persistence at $(1/25, 3)$ on the tangency boundary, and
extinction at the $(g_{\min}, 0)$ boundary as well as for $k = 4$ and $k = 5$. -/
theorem benchmark_tree_propagation_vT_oneFifth :
    gMinTree (1 / 5) = 1 / 100 ∧ gOptTree (1 / 5) = 1 / 36 ∧ gPropSwitch (1 / 5) = 9 / 100 ∧
    kProp (1 / 5) (1 / 36) = 16 / 5 ∧ kProp (1 / 5) (1 / 25) = 3 ∧
    HasPersistentPropagation (1 / 5) (1 / 25) 3 ∧ ¬ HasPersistentPropagation (1 / 5) (1 / 100) 0 ∧
    ¬ HasPersistentPropagation (1 / 5) (1 / 25) 4 ∧
    ¬ HasPersistentPropagation (1 / 5) (1 / 25) 5 := by
  have hvT0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hvT2 : (1 / 5 : ℝ) < 1 / 2 := by norm_num
  have hgMin : gMinTree (1 / 5) = 1 / 100 := by rw [gMinTree_def]; norm_num
  have hgOpt : gOptTree (1 / 5) = 1 / 36 := by rw [gOptTree_def]; norm_num
  have hgSw : gPropSwitch (1 / 5) = 9 / 100 := by rw [gPropSwitch_eq]; norm_num
  have hkOpt : kProp (1 / 5) (1 / 36) = 16 / 5 := by
    rw [← hgOpt, kProp_gOptTree hvT0 hvT2]; norm_num
  have hk25 : kProp (1 / 5) (1 / 25) = 3 := by
    rw [kProp_eq_left (by rw [hgSw]; norm_num),
      show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hgMin, hgOpt, hgSw, hkOpt, hk25, ?_, ?_, ?_, ?_⟩
  · rw [hasPersistentPropagation_iff hvT0 hvT2 (by norm_num) (by norm_num), hgMin, hk25]; norm_num
  · rw [hasPersistentPropagation_iff hvT0 hvT2 (by norm_num) le_rfl, hgMin]; norm_num
  · rw [hasPersistentPropagation_iff hvT0 hvT2 (by norm_num) (by norm_num), hgMin, hk25]; norm_num
  · rw [hasPersistentPropagation_iff hvT0 hvT2 (by norm_num) (by norm_num), hgMin, hk25]; norm_num

end Papers.arxiv_2205_12185
