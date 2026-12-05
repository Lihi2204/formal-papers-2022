module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00647.ProblemAndLyapunov
public import Papers.arxiv_2205_00647.AlgorithmsAndMaxEdge
public import Papers.arxiv_2205_00647.SubgradientConvergence
public import Papers.arxiv_2205_00647.ContractionProperty
public import Papers.arxiv_2205_00647.ConvergenceRate
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

This module provides constructive counterexamples for the three repairable source discrepancies
documented in `README.md#formalization-notes`, together with non-degenerate joint
non-vacuity witnesses for the main theorems in Verma–Vasconcelos–Mitra–Touri (`arXiv:2205.00647`),
using only standard Lean axioms:

1. **Exponent-1 counterexample (`lemma:converge_f_xbar`, `thm:convergence_rate_f`)**: on the
   2-node complete graph in `ℝ¹` with `f_i(w) = ‖w‖`, `α(t) = 1 / √t`, Global Max-Gossip, and
   initial consensus state `x_i(0) = 100`, all standing hypotheses hold while the literal
   exponent-1 right-hand sides strictly understate the expected suboptimality at `t = 1`.
2. **Load-balancing constant counterexample (`cor:constantsRate`)**: on the 3-node complete graph
   with `δ = 1 / (2 * (n - 1)^2)`, the rate constant `rateConst lam` strictly exceeds
   `(n - 1)^3 * diam(G)^2` (demonstrating the necessity of the repaired factor of `2`).
3. **Randomized-gossip constant counterexample (`cor:constantsRate`)**: on the 3-node path graph
   `pathGraph3` with an asymmetric neighbor-selection matrix having `minEdgeProb = 1 / 1000`,
   `rateConst lam` strictly exceeds `n^2 * (n - 1) * diam(G)^2` (demonstrating the necessity of
   the hypothesis `1 / n ≤ P_*`).
4. **Non-degenerate joint non-vacuity witnesses**: on `pathGraph3` (`n = 3`, `diam = 2`) in `ℝ²`
   with distinct non-constant convex objectives `f_i(w) = (i + 1) * ‖w‖` and non-consensus initial
   state (`lyapunovV X₀ > 0`), we instantiate Load-Balancing necessity/sufficiency, almost sure
   convergence under Global Max-Gossip, and the finite-time agent convergence rate bound.

## Main declarations

* `pathGraph3`, `pathGraph3_def`, `pathGraph3_adj`, `pathGraph3_connected`, `pathGraph3_diam`:
  the 3-node path graph on `Fin 3`, its connectedness, and diameter `2`.
* `counterexample_convergence_rate_exponent_one`: refutation of the literal exponent-1 bounds in
  `lemma:converge_f_xbar` and `thm:convergence_rate_f`.
* `counterexample_constantsRate_loadBalancing`: refutation of the literal Load-Balancing constant
  bound `(n - 1)^3 * diam(G)^2` in `cor:constantsRate`.
* `counterexample_constantsRate_randomizedGossip`: refutation of the unguarded Randomized Gossip
  constant bound `n^2 * (n - 1) * diam(G)^2` in `cor:constantsRate`.
* `witness_loadBalancing_necessity_and_sufficiency`, `witness_main_convergence_globalMaxGossip`,
  `witness_convergence_rate_agent_obj`: non-degenerate joint non-vacuity witnesses on `pathGraph3`
  in `ℝ²`.

## Source correspondence

* `convergence_rate.tex:75,115`:
  `counterexample_convergence_rate_exponent_one`.
* `convergence_rate.tex:149,154` (, Load Balancing):
  `counterexample_constantsRate_loadBalancing`.
* `convergence_rate.tex:149,152` (, Randomized Gossip):
  `counterexample_constantsRate_randomizedGossip`.
* , , ,
  : non-vacuity witnesses on `pathGraph3`.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set SimpleGraph
open PaperLib.Optimization
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_00647

/-! ### 1. The 3-Node Path Graph and Shared Private Helpers -/

section PathGraphAndHelpers

/-- The 3-node path graph `0 — 1 — 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Definitional expansion of `pathGraph3`. -/
theorem pathGraph3_def :
    pathGraph3.Adj = fun i j : Fin 3 ↦
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- Adjacency characterization for `pathGraph3`. -/
@[simp, grind =]
theorem pathGraph3_adj (i j : Fin 3) :
    pathGraph3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected := by
  have h01 : pathGraph3.Reachable 0 1 := Adj.reachable (by simp [pathGraph3_adj])
  have h21 : pathGraph3.Reachable 2 1 := Adj.reachable (by simp [pathGraph3_adj])
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hu : pathGraph3.Reachable u 1 := by
    fin_cases u
    · exact h01
    · exact Reachable.refl 1
    · exact h21
  have hv : pathGraph3.Reachable v 1 := by
    fin_cases v
    · exact h01
    · exact Reachable.refl 1
    · exact h21
  exact hu.trans hv.symm

/-- The diameter of `pathGraph3` is `2`. -/
theorem pathGraph3_diam : pathGraph3.diam = 2 := by
  have hediam_le : pathGraph3.ediam ≤ 2 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    have h01 : pathGraph3.Adj 0 1 := by simp [pathGraph3_adj]
    have h12 : pathGraph3.Adj 1 2 := by simp [pathGraph3_adj]
    have h02 : pathGraph3.edist 0 2 ≤ 2 := by
      calc pathGraph3.edist 0 2
          ≤ pathGraph3.edist 0 1 + pathGraph3.edist 1 2 := pathGraph3.edist_triangle
        _ = 1 + 1 := by rw [pathGraph3.edist_eq_one_iff_adj.mpr h01,
            pathGraph3.edist_eq_one_iff_adj.mpr h12]
        _ = 2 := by norm_num
    fin_cases u <;> fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp
    · change pathGraph3.edist 0 1 ≤ 2
      rw [pathGraph3.edist_eq_one_iff_adj.mpr h01]; norm_num
    · exact h02
    · change pathGraph3.edist 1 0 ≤ 2
      rw [pathGraph3.edist_eq_one_iff_adj.mpr h01.symm]; norm_num
    · simp
    · change pathGraph3.edist 1 2 ≤ 2
      rw [pathGraph3.edist_eq_one_iff_adj.mpr h12]; norm_num
    · rw [pathGraph3.edist_comm]; exact h02
    · change pathGraph3.edist 2 1 ≤ 2
      rw [pathGraph3.edist_eq_one_iff_adj.mpr h12.symm]; norm_num
    · simp
  have hediam_ge : (2 : ℕ∞) ≤ pathGraph3.ediam := by
    have hne : (0 : Fin 3) ≠ 2 := by decide
    have hnadj : ¬ pathGraph3.Adj 0 2 := by simp [pathGraph3_adj]
    have h0 : pathGraph3.edist 0 2 ≠ 0 := by
      rw [ne_eq, pathGraph3.edist_eq_zero_iff]; exact hne
    have h1 : pathGraph3.edist 0 2 ≠ 1 := by
      rw [ne_eq, pathGraph3.edist_eq_one_iff_adj]; exact hnadj
    have hfin : pathGraph3.edist 0 2 ≠ ⊤ :=
      pathGraph3.edist_ne_top_iff_reachable.mpr (pathGraph3_connected 0 2)
    have hge : (2 : ℕ∞) ≤ pathGraph3.edist 0 2 := by
      cases hd : pathGraph3.edist 0 2 with
      | top => exact absurd hd hfin
      | coe k =>
        have hk0 : k ≠ 0 := by intro hk; apply h0; simp [hd, hk]
        have hk1 : k ≠ 1 := by intro hk; apply h1; simp [hd, hk]
        exact_mod_cast (show 2 ≤ k by omega)
    exact hge.trans (pathGraph3.edist_le_ediam)
  have hediam_eq : pathGraph3.ediam = 2 := le_antisymm hediam_le hediam_ge
  rw [SimpleGraph.diam, hediam_eq]
  rfl

private lemma top_diam_eq_one {n : ℕ} (hn : 1 < n) : (⊤ : SimpleGraph (Fin n)).diam = 1 := by
  have hediam_le : (⊤ : SimpleGraph (Fin n)).ediam ≤ 1 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · rw [(⊤ : SimpleGraph (Fin n)).edist_eq_one_iff_adj.mpr huv]
  have hediam_ge : (1 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin n)).ediam := by
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, hn⟩
    have huv : (⊤ : SimpleGraph (Fin n)).Adj u v := by simp [u, v]
    have h1 : (⊤ : SimpleGraph (Fin n)).edist u v = 1 :=
      (⊤ : SimpleGraph (Fin n)).edist_eq_one_iff_adj.mpr huv
    rw [← h1]
    exact (⊤ : SimpleGraph (Fin n)).edist_le_ediam
  have hediam_eq : (⊤ : SimpleGraph (Fin n)).ediam = 1 := le_antisymm hediam_le hediam_ge
  rw [SimpleGraph.diam, hediam_eq]
  rfl

private noncomputable def unitSubgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) : E :=
  if ‖w‖ = 0 then 0 else ‖w‖⁻¹ • w

private lemma smul_unitSubgrad_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (w : E) :
    c • unitSubgrad w ∈ hilbertSubdiff (fun z : E ↦ c * ‖z‖) w := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  unfold unitSubgrad
  split_ifs with hw
  · simp [hw, mul_nonneg hc (norm_nonneg y)]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    rw [inner_smul_left, inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    have hcs : ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
    have hcalc : c * ‖w‖ + c * (‖w‖⁻¹ * (⟪w, y⟫_ℝ - ‖w‖ ^ 2)) = c * (‖w‖⁻¹ * ⟪w, y⟫_ℝ) := by
      field_simp [hw]
      ring
    rw [hcalc]
    have hle : ‖w‖⁻¹ * ⟪w, y⟫_ℝ ≤ ‖y‖ := by
      calc ‖w‖⁻¹ * ⟪w, y⟫_ℝ
          ≤ ‖w‖⁻¹ * (‖w‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hw_pos.le)
        _ = ‖y‖ := by field_simp [hw]
    exact mul_le_mul_of_nonneg_left hle hc

private lemma norm_le_of_mem_hilbertSubdiff_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) {w g : E}
    (hg : g ∈ hilbertSubdiff (fun z : E ↦ c * ‖z‖) w) : ‖g‖ ≤ c := by
  have h1 := (mem_hilbertSubdiff_iff.mp hg) (w + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have h2 : c * ‖w + g‖ ≤ c * (‖w‖ + ‖g‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le w g) hc
  have hsq : ‖g‖ ^ 2 ≤ c * ‖g‖ := by linarith
  by_cases hg0 : ‖g‖ = 0
  · linarith
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    nlinarith

private noncomputable def gmgState {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (α : ℕ → ℝ) (gChoice : Fin n → E → E) (X₀ : PiLp 2 (fun _ : Fin n ↦ E)) :
    ℕ → PiLp 2 (fun _ : Fin n ↦ E)
  | 0 => X₀
  | t + 1 =>
    let x := gmgState G hconn hn α gChoice X₀ t
    let e := maxEdge G hconn hn x
    let w := gossipAction (gossipMatrix e.1 e.2) x
    let g := WithLp.toLp 2 (fun i ↦ gChoice i (w i))
    w - α (t + 1) • g

private def constUnitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma isSubgradDynamics_gmgState {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (f : Fin n → E → ℝ) (α : ℕ → ℝ) (gChoice : Fin n → E → E)
    (hg : ∀ i w, gChoice i w ∈ hilbertSubdiff (f i) w)
    (X₀ : PiLp 2 (fun _ : Fin n ↦ E)) :
    let X : ℕ → Unit → PiLp 2 (fun _ : Fin n ↦ E) := fun t _ ↦ gmgState G hconn hn α gChoice X₀ t
    let A : ℕ → Unit → Matrix (Fin n) (Fin n) ℝ := fun t ω ↦
      gossipMatrix (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2
    let W : ℕ → Unit → PiLp 2 (fun _ : Fin n ↦ E) := fun t ω ↦
      match t with
      | 0 => X₀
      | k + 1 => gossipAction (A k ω) (X k ω)
    let Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin n ↦ E) := fun t ω ↦
      match t with
      | 0 => 0
      | k + 1 => WithLp.toLp 2 (fun i ↦ gChoice i (W (k + 1) ω i))
    IsSubgradDynamics f α A W X Gsub constUnitFiltration ∧ IsGlobalMaxGossip G hconn hn A X := by
  refine ⟨isSubgradDynamics_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t; exact stronglyMeasurable_const
  · intro t; exact stronglyMeasurable_const
  · intro t; exact stronglyMeasurable_const
  · intro t _; exact gossipMatrix_mem_doublyStochastic _ _
  · intro t _; rfl
  · intro t _; rfl
  · intro t _ i; exact hg i _
  · exact isGlobalMaxGossip_iff.mpr fun _ _ ↦ rfl

private noncomputable def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

private lemma norm_vec1 (c : ℝ) : ‖vec1 c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simpa [vec1] using Real.sqrt_sq_eq_abs c

private lemma vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  ext i; simp [vec1]

private lemma vec1_smul (a b : ℝ) : a • vec1 b = vec1 (a * b) := by
  ext i; simp [vec1]

private lemma unitSubgrad_vec1_of_pos {c : ℝ} (hc : 0 < c) : unitSubgrad (vec1 c) = vec1 1 := by
  unfold unitSubgrad
  rw [norm_vec1, abs_of_pos hc, ite_eq_right_iff.mpr (fun h ↦ absurd h hc.ne'), vec1_smul,
    inv_mul_cancel₀ hc.ne']

private lemma gossipAction_gossipMatrix_const {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (i j : Fin n) (x : E) :
    gossipAction (gossipMatrix i j) (WithLp.toLp 2 (fun _ : Fin n ↦ x)) =
      WithLp.toLp 2 (fun _ : Fin n ↦ x) := by
  have hds := gossipMatrix_mem_doublyStochastic i j
  ext k
  rw [gossipAction_apply, ← Finset.sum_smul]
  have hrow : ∑ l : Fin n, gossipMatrix i j k l = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (mem_doublyStochastic.mp hds).2.1 k
  rw [hrow, one_smul]

end PathGraphAndHelpers

/-! ### 2. Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

section Counterexamples

/-- Case-1 counterexample for `lemma:converge_f_xbar` and `thm:convergence_rate_f`
(`convergence_rate.tex:75,115`): the literal exponent-1 right-hand sides fail strictly on a
2-node complete graph in `ℝ¹` with `f_i(w) = ‖w‖`, `α(t) = 1 / √t`, Global Max-Gossip,
`lam = 1 / 4`, and initial consensus state `x_i(0) = 100` at `t = 1`. -/
theorem counterexample_convergence_rate_exponent_one :
    ∃ (G : SimpleGraph (Fin 2)) (hconn : G.Connected)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (L : Fin 2 → ℝ) (α : ℕ → ℝ)
      (A : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (W X Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (lam : ℝ) (wStar : EuclideanSpace ℝ (Fin 1)),
      let μ : Measure Unit := Measure.dirac ()
      G.diam = 1 ∧
      IsSubgradDynamics f α A W X Gsub ℱ ∧
      IsGlobalMaxGossip G hconn (by decide) A X ∧
      0 < lam ∧
      IsContractingWith A X ℱ μ lam ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      BoundedSubgradients f L ∧
      wStar ∈ optSet f ∧
      (∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1)) ∧
      Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ ∧
      ((2 : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ∂μ) / Real.sqrt ((1 : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((1 : ℝ) + 1)) /
          (2 * (2 : ℝ) * Real.sqrt ((1 : ℝ) + 1)) +
        2 * totalSubgradBound L * Real.sqrt (2 : ℝ) * rateConst lam /
          Real.sqrt ((1 : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        2 * totalSubgradBound L ^ 2 * rateConst lam * Real.sqrt (2 : ℝ) *
          ((1 + Real.log (1 : ℝ)) / Real.sqrt ((1 : ℝ) + 1)) <
        ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) 1) - totalObj f wStar) ∂μ) ∧
      ((2 : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ∂μ) / Real.sqrt ((1 : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((1 : ℝ) + 1)) /
          (2 * (2 : ℝ) * Real.sqrt ((1 : ℝ) + 1)) +
        totalSubgradBound L * (2 * Real.sqrt (2 : ℝ) + 1) * rateConst lam /
          Real.sqrt ((1 : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L ^ 2 * rateConst lam * (2 * Real.sqrt (2 : ℝ) + 1) *
          ((1 + Real.log (1 : ℝ)) / Real.sqrt ((1 : ℝ) + 1)) <
        ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) 0 1) - totalObj f wStar) ∂μ) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hdiam : G.diam = 1 := top_diam_eq_one (by decide)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ ‖w‖
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let gChoice : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ w ↦ unitSubgrad w
  have hg : ∀ i w, gChoice i w ∈ hilbertSubdiff (f i) w := fun _ w ↦ by
    simpa [f, gChoice] using smul_unitSubgrad_mem_hilbertSubdiff (show (0 : ℝ) ≤ 1 by norm_num) w
  let X₀ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ vec1 100)
  let X : ℕ → Unit → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
    fun t _ ↦ gmgState G hconn (by decide) sqrtStepSize gChoice X₀ t
  let A : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun t ω ↦
    gossipMatrix (maxEdge G hconn (by decide) (X t ω)).1
      (maxEdge G hconn (by decide) (X t ω)).2
  let W : ℕ → Unit → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) := fun t ω ↦
    match t with
    | 0 => X₀
    | k + 1 => gossipAction (A k ω) (X k ω)
  let Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) := fun t ω ↦
    match t with
    | 0 => 0
    | k + 1 => WithLp.toLp 2 (fun i ↦ gChoice i (W (k + 1) ω i))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := constUnitFiltration
  let μ : Measure Unit := Measure.dirac ()
  obtain ⟨hdyn, hgmg⟩ := isSubgradDynamics_gmgState G hconn (by decide) f sqrtStepSize gChoice hg X₀
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun _ ↦ convexOn_univ_norm
  have hL : BoundedSubgradients f L := boundedSubgradients_iff.mpr fun _ w g hgmem ↦ by
    have hgmem' : g ∈ hilbertSubdiff (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * ‖z‖) w := by
      simpa [f] using hgmem
    exact norm_le_of_mem_hilbertSubdiff_mul_norm (by norm_num) hgmem'
  have hopt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ optSet f :=
    mem_optSet_iff.mpr fun v ↦ by simp [totalObj_apply, f, norm_nonneg]
  have hα : ∀ k : ℕ, sqrtStepSize (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1) := fun k ↦ by
    simp [sqrtStepSize_apply]
  have hX0_int : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by
    change Integrable (fun _ ↦ ‖X₀‖ ^ 2) μ
    exact integrable_const _
  have hcon0 : IsContractingWith A X ℱ μ (contractionFactor 2 G.diam (1 / 2)) :=
    isContractingWith_globalMaxGossip hconn (by decide) (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn hL hX0_int) hgmg
  have hcf0 : contractionFactor 2 G.diam (1 / 2) = 0 := by
    rw [contractionFactor_def, hdiam]; norm_num
  have hcon : IsContractingWith A X ℱ μ (1 / 4) := by
    refine isContractingWith_iff.mpr ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    filter_upwards [(isContractingWith_iff.mp hcon0).2.2 t] with ω hω
    rw [hcf0, zero_mul] at hω
    exact hω.trans (mul_nonneg (by norm_num) (lyapunovV_nonneg _))
  have hrate : rateConst (1 / 4) = 1 := by
    rw [rateConst_def]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hLsum : totalSubgradBound L = 2 := by
    rw [totalSubgradBound_def]; simp [L]
  have hX0_eq : X 0 () = WithLp.toLp 2 (fun _ : Fin 2 ↦ vec1 100) := rfl
  have hmean0 : meanState (X 0 ()) = vec1 100 := by
    rw [hX0_eq]; exact meanState_const (vec1 100)
  have hcenter0 : X 0 () - centerState (X 0 ()) = 0 := by
    ext i j
    change (X 0 () i : EuclideanSpace ℝ (Fin 1)) j - (centerState (X 0 ()) i) j = 0
    rw [centerState_apply, hmean0, hX0_eq]
    simp [vec1]
  have hW1 : W 1 () = WithLp.toLp 2 (fun _ : Fin 2 ↦ vec1 100) := by
    change gossipAction (A 0 ()) (X 0 ()) = _
    rw [hX0_eq]
    exact gossipAction_gossipMatrix_const _ _ (vec1 100)
  have hX1 : X 1 () = WithLp.toLp 2 (fun _ : Fin 2 ↦ vec1 99) := by
    have hstep : X 1 () = W 1 () - sqrtStepSize 1 • Gsub 1 () :=
      (isSubgradDynamics_iff.mp hdyn).2.2.2.2.2.1 0 ()
    rw [hstep]
    refine PiLp.ext fun i ↦ ?_
    have hWi : W 1 () i = vec1 100 := by rw [hW1]
    have hGi : Gsub 1 () i = vec1 1 := by
      change unitSubgrad (W 1 () i) = vec1 1
      rw [hWi]
      exact unitSubgrad_vec1_of_pos (by norm_num)
    have hα1 : sqrtStepSize 1 = 1 := by simp [sqrtStepSize_apply]
    change W 1 () i - sqrtStepSize 1 • Gsub 1 () i = vec1 99
    rw [hWi, hGi, hα1, one_smul]
    ext j
    simp [vec1]
    norm_num
  have hmean1 : meanState (X 1 ()) = vec1 99 := by
    rw [hX1]; exact meanState_const (vec1 99)
  have hW2 : W 2 () = WithLp.toLp 2 (fun _ : Fin 2 ↦ vec1 99) := by
    change gossipAction (A 1 ()) (X 1 ()) = _
    rw [hX1]
    exact gossipAction_gossipMatrix_const _ _ (vec1 99)
  have hS_eq : stepSum sqrtStepSize 1 = 1 + 1 / Real.sqrt 2 := by
    rw [stepSum_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sqrtStepSize_apply]
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hS_pos : 0 < stepSum sqrtStepSize 1 := by rw [hS_eq]; positivity
  have havg_eq : timeAvgMean sqrtStepSize (fun k ↦ X k ()) 1 =
      vec1 ((stepSum sqrtStepSize 1)⁻¹ * (100 + 99 / Real.sqrt 2)) := by
    rw [timeAvgMean_def, Finset.sum_range_succ, Finset.sum_range_one, hmean0, hmean1]
    have hα1 : sqrtStepSize 1 = 1 := by simp [sqrtStepSize_apply]
    have hα2 : sqrtStepSize 2 = 1 / Real.sqrt 2 := by simp [sqrtStepSize_apply]
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, hα1, hα2, one_smul,
      vec1_smul, vec1_add, vec1_smul]
    congr 1
    ring
  have hagent_eq : timeAvgAgent sqrtStepSize (fun k ↦ W k ()) 0 1 =
      timeAvgMean sqrtStepSize (fun k ↦ X k ()) 1 := by
    rw [timeAvgAgent_def, timeAvgMean_def]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    have hW10 : W 1 () 0 = vec1 100 := by rw [hW1]
    have hW20 : W 2 () 0 = vec1 99 := by rw [hW2]
    simp only [hW10, hW20, hmean0, hmean1]
  have hc_gt : (99 : ℝ) < (stepSum sqrtStepSize 1)⁻¹ * (100 + 99 / Real.sqrt 2) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hS_pos, hS_eq, mul_add, mul_one, mul_one_div]
    linarith
  have hobj_gt : (198 : ℝ) < totalObj f (timeAvgMean sqrtStepSize (fun k ↦ X k ()) 1) -
      totalObj f 0 := by
    rw [havg_eq]
    simp only [totalObj_apply, f, Fin.sum_univ_two, norm_vec1, norm_zero, add_zero, sub_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hnorm0 : ‖meanState (X 0 ()) - 0‖ = 100 := by
    rw [sub_zero, hmean0, norm_vec1, abs_of_pos (by norm_num)]
  refine ⟨G, hconn, f, L, sqrtStepSize, A, W, X, Gsub, ℱ, 1 / 4, 0,
    hdiam, hdyn, hgmg, by norm_num, hcon, hconv, hL, hopt, hα, hX0_int, ?_, ?_⟩
  · simp only [integral_dirac, hnorm0, hcenter0, norm_zero, hLsum, hrate, Real.log_one,
      add_zero, mul_zero, show (1 : ℝ) + 1 = 2 by norm_num]
    have hdiv1 : (101 + Real.log 2) / Real.sqrt 2 ≤ 102 := by
      rw [div_le_iff₀ hsq2_pos]
      nlinarith
    have hcancel : 2 * (2 : ℝ) ^ 2 * 1 * Real.sqrt 2 * (1 / Real.sqrt 2) = 8 := by
      field_simp [hsq2_pos.ne']
      ring
    have hrhs_eq :
        (2 : ℝ) / 2 * (100 / Real.sqrt 2) +
          2 ^ 2 * (1 + Real.log 2) / (2 * 2 * Real.sqrt 2) + 0 +
          2 * 2 ^ 2 * 1 * Real.sqrt 2 * (1 / Real.sqrt 2) =
        (101 + Real.log 2) / Real.sqrt 2 + 8 := by
      rw [hcancel]
      field_simp [hsq2_pos.ne']
      ring
    linarith
  · simp only [integral_dirac, hnorm0, hcenter0, norm_zero, hLsum, hrate, Real.log_one,
      add_zero, mul_zero, hagent_eq, show (1 : ℝ) + 1 = 2 by norm_num]
    have hdiv2 : (105 + Real.log 2) / Real.sqrt 2 ≤ 106 := by
      rw [div_le_iff₀ hsq2_pos]
      nlinarith
    have hrhs_eq :
        (2 : ℝ) / 2 * (100 / Real.sqrt 2) +
          2 ^ 2 * (1 + Real.log 2) / (2 * 2 * Real.sqrt 2) + 0 +
          2 ^ 2 * 1 * (2 * Real.sqrt 2 + 1) * (1 / Real.sqrt 2) =
        (105 + Real.log 2) / Real.sqrt 2 + 8 := by
      field_simp [hsq2_pos.ne']
      ring
    linarith

/-- Case-1 counterexample for `cor:constantsRate` Load-Balancing bound
(`convergence_rate.tex:149,154`): on the 3-node complete graph with `δ = 1 / (2 * (n - 1)^2)`,
the rate constant `rateConst lam` strictly exceeds `(n - 1)^3 * diam(G)^2 = 8`. -/
theorem counterexample_constantsRate_loadBalancing :
    let G : SimpleGraph (Fin 3) := ⊤
    let δ : ℝ := 1 / (2 * ((3 : ℝ) - 1) ^ 2)
    let lam : ℝ := contractionFactor 3 G.diam δ
    G.Connected ∧ G.diam = 1 ∧ 0 ≤ lam ∧ lam < 1 ∧
      ((3 : ℝ) - 1) ^ 3 * (G.diam : ℝ) ^ 2 < rateConst lam := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hdiam : (⊤ : SimpleGraph (Fin 3)).diam = 1 := top_diam_eq_one (by decide)
  have hlam : contractionFactor 3 (⊤ : SimpleGraph (Fin 3)).diam
      (1 / (2 * ((3 : ℝ) - 1) ^ 2)) = 7 / 8 := by
    rw [contractionFactor_def, hdiam]; norm_num
  refine ⟨hconn, hdiam, by rw [hlam]; norm_num, by rw [hlam]; norm_num, ?_⟩
  rw [hlam, hdiam, rateConst_def]
  have hsq : Real.sqrt (7 / 8 : ℝ) ^ 2 = 7 / 8 := Real.sq_sqrt (by norm_num)
  have hsq_nn : 0 ≤ Real.sqrt (7 / 8 : ℝ) := Real.sqrt_nonneg _
  have hsq_lt : Real.sqrt (7 / 8 : ℝ) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.sqrt (7 / 8 : ℝ) := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Case-1 counterexample for `cor:constantsRate` Randomized Gossip bound
(`convergence_rate.tex:149,152`): on `pathGraph3` (`n = 3`, `diam = 2`) with an asymmetric
row-stochastic neighbor matrix having `minEdgeProb = 1 / 1000`, `rateConst lam` strictly exceeds
`n^2 * (n - 1) * diam(G)^2 = 72`. -/
theorem counterexample_constantsRate_randomizedGossip :
    pathGraph3.Connected ∧ pathGraph3.diam = 2 ∧
      ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j, 0 ≤ P i j) ∧
        (∀ i, ∑ j, P i j = 1) ∧
        (∀ i j, 0 < P i j ↔ pathGraph3.Adj i j) ∧
        minEdgeProb pathGraph3 P = 1 / 1000 ∧
        let lam : ℝ := contractionFactor 3 pathGraph3.diam (minEdgeProb pathGraph3 P / 3)
        0 ≤ lam ∧ lam < 1 ∧
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) * (pathGraph3.diam : ℝ) ^ 2 < rateConst lam := by
  refine ⟨pathGraph3_connected, pathGraph3_diam, ?_⟩
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 2 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 1 / 1000
    else if i = 1 ∧ j = 2 then 999 / 1000
    else 0
  have hnn : ∀ i j, 0 ≤ P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [P] <;> norm_num
  have hrow : ∀ i, ∑ j, P i j = 1 := fun i ↦ by
    fin_cases i <;> simp [P, Fin.sum_univ_three]
    norm_num
  have hpos : ∀ i j, 0 < P i j ↔ pathGraph3.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P, pathGraph3_adj]
  have hmin : minEdgeProb pathGraph3 P = 1 / 1000 := by
    apply le_antisymm
    · have hle := minEdgeProb_le P (show pathGraph3.Adj 1 0 by simp [pathGraph3_adj])
      simpa [P] using hle
    · rw [minEdgeProb_def]
      have : Nonempty {p : Fin 3 × Fin 3 // pathGraph3.Adj p.1 p.2} :=
        ⟨⟨(0, 1), by simp [pathGraph3_adj]⟩⟩
      refine le_ciInf fun ⟨⟨i, j⟩, hadj⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [P, pathGraph3_adj] at hadj ⊢ <;> norm_num
  refine ⟨P, hnn, hrow, hpos, hmin, ?_⟩
  dsimp only
  have hlam : contractionFactor 3 pathGraph3.diam (minEdgeProb pathGraph3 P / 3) =
      11999 / 12000 := by
    rw [contractionFactor_def, pathGraph3_diam, hmin]; norm_num
  refine ⟨by rw [hlam]; norm_num, by rw [hlam]; norm_num, ?_⟩
  rw [hlam, pathGraph3_diam, rateConst_def]
  have hsq : Real.sqrt (11999 / 12000 : ℝ) ^ 2 = 11999 / 12000 := Real.sq_sqrt (by norm_num)
  have hsq_nn : 0 ≤ Real.sqrt (11999 / 12000 : ℝ) := Real.sqrt_nonneg _
  have hsq_lt : Real.sqrt (11999 / 12000 : ℝ) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.sqrt (11999 / 12000 : ℝ) := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

end Counterexamples

/-! ### 3. Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [vec2, Fin.sum_univ_two]

private noncomputable def witnessInitState : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![vec2 3 0, vec2 0 0, vec2 0 1]

private lemma lyapunovV_witnessInitState_pos : 0 < lyapunovV witnessInitState := by
  have hnn : 0 ≤ lyapunovV witnessInitState := lyapunovV_nonneg _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hall := (lyapunovV_eq_zero_iff witnessInitState).mp hzero.symm
  have h01 : witnessInitState 0 = witnessInitState 1 := (hall 0).trans (hall 1).symm
  have hcoord : (witnessInitState 0 : EuclideanSpace ℝ (Fin 2)) 0 =
      (witnessInitState 1 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h01
  simp [witnessInitState, vec2] at hcoord

private lemma norm_witness_01 : ‖witnessInitState 0 - witnessInitState 1‖ = 3 := by
  have hsub : witnessInitState 0 - witnessInitState 1 = vec2 3 0 := by
    ext j; fin_cases j <;> simp [witnessInitState, vec2]
  rw [hsub, norm_vec2, show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma norm_witness_12 : ‖witnessInitState 1 - witnessInitState 2‖ = 1 := by
  have hsub : witnessInitState 1 - witnessInitState 2 = vec2 0 (-1) := by
    ext j; fin_cases j <;> simp [witnessInitState, vec2]
  rw [hsub, norm_vec2]
  norm_num

private noncomputable def witnessObj : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i w ↦ ((i : ℕ) + 1 : ℝ) * ‖w‖

private noncomputable def witnessLip : Fin 3 → ℝ :=
  fun i ↦ ((i : ℕ) + 1 : ℝ)

private noncomputable def witnessSubgradChoice :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun i w ↦ (((i : ℕ) + 1 : ℝ)) • unitSubgrad w

private lemma convexOn_witnessObj : ∀ i : Fin 3, ConvexOn ℝ Set.univ (witnessObj i) := fun i ↦ by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hc : (0 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) := by positivity
  simp only [witnessObj, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

private lemma boundedSubgradients_witnessObj : BoundedSubgradients witnessObj witnessLip :=
  boundedSubgradients_iff.mpr fun i _ _ hg ↦
    norm_le_of_mem_hilbertSubdiff_mul_norm (show (0 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) by positivity) hg

private lemma zero_mem_optSet_witnessObj : (0 : EuclideanSpace ℝ (Fin 2)) ∈ optSet witnessObj :=
  mem_optSet_iff.mpr fun v ↦ by
    simp only [totalObj_apply, witnessObj, norm_zero, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (norm_nonneg v)

private lemma witnessSubgradChoice_mem (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    witnessSubgradChoice i w ∈ hilbertSubdiff (witnessObj i) w :=
  smul_unitSubgrad_mem_hilbertSubdiff (by positivity) w

/-- Joint non-vacuity witness for Proposition `prop:LBNecessity` (necessity and sufficiency) on
`pathGraph3` (`n = 3`, `diam = 2`) and a non-consensus state in `ℝ²`: edge `{0, 1}` satisfies the
strict dominance condition (`‖x_0 - x_1‖ = 3 > 1 = ‖x_1 - x_2‖`), edge `{1, 2}` fails the necessary
condition, and every valid `IsLoadBalancingAck` averages `{0, 1}` and does not average `{1, 2}`. -/
theorem witness_loadBalancing_necessity_and_sufficiency :
    ∃ X₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)),
      0 < lyapunovV X₀ ∧
      pathGraph3.Adj 0 1 ∧
      (∀ r : Fin 3, pathGraph3.Adj 0 r → r ≠ 1 → ‖X₀ 0 - X₀ r‖ < ‖X₀ 0 - X₀ 1‖) ∧
      (∀ r : Fin 3, pathGraph3.Adj 1 r → r ≠ 0 → ‖X₀ 1 - X₀ r‖ < ‖X₀ 0 - X₀ 1‖) ∧
      pathGraph3.Adj 1 2 ∧
      ¬ (∀ r : Fin 3, pathGraph3.Adj 1 r → r ≠ 2 → ‖X₀ 1 - X₀ r‖ ≤ ‖X₀ 1 - X₀ 2‖) ∧
      (∃ ack : Fin 3 → Option (Fin 3), IsLoadBalancingAck pathGraph3 X₀ ack) ∧
      (∀ ack : Fin 3 → Option (Fin 3), IsLoadBalancingAck pathGraph3 X₀ ack →
        avgPair ack 0 1 ∧ ¬ avgPair ack 1 2) := by
  have hadj01 : pathGraph3.Adj 0 1 := by simp [pathGraph3_adj]
  have hadj12 : pathGraph3.Adj 1 2 := by simp [pathGraph3_adj]
  have hstrict0 : ∀ r : Fin 3, pathGraph3.Adj 0 r → r ≠ 1 →
      ‖witnessInitState 0 - witnessInitState r‖ < ‖witnessInitState 0 - witnessInitState 1‖ := by
    intro r hr hne
    fin_cases r <;> simp at hr hne
  have hstrict1 : ∀ r : Fin 3, pathGraph3.Adj 1 r → r ≠ 0 →
      ‖witnessInitState 1 - witnessInitState r‖ < ‖witnessInitState 0 - witnessInitState 1‖ := by
    intro r hr hne
    fin_cases r
    · exact absurd rfl hne
    · simp at hr
    · change ‖witnessInitState 1 - witnessInitState 2‖ < ‖witnessInitState 0 - witnessInitState 1‖
      rw [norm_witness_12, norm_witness_01]; norm_num
  have hfail12 : ¬ (∀ r : Fin 3, pathGraph3.Adj 1 r → r ≠ 2 →
      ‖witnessInitState 1 - witnessInitState r‖ ≤ ‖witnessInitState 1 - witnessInitState 2‖) := by
    intro h
    have h10 := h 0 hadj01.symm (by decide)
    rw [norm_sub_rev, norm_witness_01, norm_witness_12] at h10
    linarith
  refine ⟨witnessInitState, lyapunovV_witnessInitState_pos, hadj01, hstrict0, hstrict1,
    hadj12, hfail12, ⟨lbAckOfPerm pathGraph3 witnessInitState (fun _ ↦ 1),
      isLoadBalancingAck_lbAckOfPerm pathGraph3 witnessInitState (fun _ ↦ 1)⟩, ?_⟩
  intro ack hack
  refine ⟨loadBalancing_sufficiency hack hadj01 hstrict0 hstrict1, fun havg12 ↦ ?_⟩
  exact hfail12 (loadBalancing_necessity hack havg12).2.1

/-- Joint non-vacuity witness for `ae_tendsto_optSet_globalMaxGossip` (`cor:ConvergenceExamples`
and `thm:main1`) on `pathGraph3` (`n = 3`, `diam = 2`) in `ℝ²` with distinct non-constant convex
objectives `f_i(w) = (i + 1) * ‖w‖`, step size `α(t) = 1 / (t + 1)`, and non-consensus initial
state (`lyapunovV X₀ > 0`). -/
theorem witness_main_convergence_globalMaxGossip :
    ∃ (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (L : Fin 3 → ℝ) (α : ℕ → ℝ)
      (A : ℕ → Unit → Matrix (Fin 3) (Fin 3) ℝ)
      (W X Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      let μ : Measure Unit := Measure.dirac ()
      0 < lyapunovV (X 0 ()) ∧
      (∀ i j : Fin 3, i ≠ j → L i ≠ L j) ∧
      IsSubgradDynamics f α A W X Gsub ℱ ∧
      IsGlobalMaxGossip pathGraph3 pathGraph3_connected (by decide) A X ∧
      (∀ i : Fin 3, ConvexOn ℝ Set.univ (f i)) ∧
      BoundedSubgradients f L ∧
      (optSet f).Nonempty ∧
      DiminishingStepSize α ∧
      Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ ∧
      (∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f,
        ∀ i : Fin 3, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar)) := by
  let α : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
  have hrm := ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hα : DiminishingStepSize α := by
    refine diminishingStepSize_iff.mpr ⟨fun t ↦ by positivity, ?_,
      hrm.not_summable, hrm.summable_sq⟩
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let X : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
    fun t _ ↦ gmgState pathGraph3 pathGraph3_connected (by decide) α
      witnessSubgradChoice witnessInitState t
  let A : ℕ → Unit → Matrix (Fin 3) (Fin 3) ℝ := fun t ω ↦
    gossipMatrix (maxEdge pathGraph3 pathGraph3_connected (by decide) (X t ω)).1
      (maxEdge pathGraph3 pathGraph3_connected (by decide) (X t ω)).2
  let W : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := fun t ω ↦
    match t with
    | 0 => witnessInitState
    | k + 1 => gossipAction (A k ω) (X k ω)
  let Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := fun t ω ↦
    match t with
    | 0 => 0
    | k + 1 => WithLp.toLp 2 (fun i ↦ witnessSubgradChoice i (W (k + 1) ω i))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := constUnitFiltration
  let μ : Measure Unit := Measure.dirac ()
  obtain ⟨hdyn, hgmg⟩ := isSubgradDynamics_gmgState pathGraph3 pathGraph3_connected (by decide)
    witnessObj α witnessSubgradChoice witnessSubgradChoice_mem witnessInitState
  have hopt : (optSet witnessObj).Nonempty := ⟨0, zero_mem_optSet_witnessObj⟩
  have hX0_int : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by
    change Integrable (fun _ ↦ ‖witnessInitState‖ ^ 2) μ
    exact integrable_const _
  have hL_dist : ∀ i j : Fin 3, i ≠ j → witnessLip i ≠ witnessLip j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [witnessLip] at hij ⊢
  have hconv_ae := ae_tendsto_optSet_globalMaxGossip (μ := μ) pathGraph3_connected (by decide)
    hdyn hgmg convexOn_witnessObj hopt boundedSubgradients_witnessObj hα hX0_int
  exact ⟨witnessObj, witnessLip, α, A, W, X, Gsub, ℱ, lyapunovV_witnessInitState_pos, hL_dist,
    hdyn, hgmg, convexOn_witnessObj, boundedSubgradients_witnessObj, hopt, hα, hX0_int, hconv_ae⟩

/-- Joint non-vacuity witness for `convergence_rate_agent_obj_det` (`thm:convergence_rate_f`) on
`pathGraph3` (`n = 3`, `diam = 2`) in `ℝ²` with `α = sqrtStepSize`, non-consensus initial state
(`lyapunovV X₀ > 0`), Global Max-Gossip contraction factor `7 / 8`, and `t = 1`. -/
theorem witness_convergence_rate_agent_obj :
    ∃ (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (L : Fin 3 → ℝ)
      (A : ℕ → Unit → Matrix (Fin 3) (Fin 3) ℝ)
      (W X Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (X₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)))
      (lam : ℝ) (wStar : EuclideanSpace ℝ (Fin 2)),
      let μ : Measure Unit := Measure.dirac ()
      0 < lyapunovV X₀ ∧
      (∀ ω, X 0 ω = X₀) ∧
      IsSubgradDynamics f sqrtStepSize A W X Gsub ℱ ∧
      IsGlobalMaxGossip pathGraph3 pathGraph3_connected (by decide) A X ∧
      IsContractingWith A X ℱ μ lam ∧
      (∀ i : Fin 3, ConvexOn ℝ Set.univ (f i)) ∧
      BoundedSubgradients f L ∧
      wStar ∈ optSet f ∧
      (∀ i : Fin 3,
        ∫ ω, (totalObj f (timeAvgAgent sqrtStepSize (fun k ↦ W k ω) i 1) - totalObj f wStar) ∂μ ≤
          (3 : ℝ) / 2 * (‖meanState X₀ - wStar‖ ^ 2 / Real.sqrt ((1 : ℝ) + 1)) +
            totalSubgradBound L ^ 2 * (1 + Real.log ((1 : ℝ) + 1)) /
              (2 * (3 : ℝ) * Real.sqrt ((1 : ℝ) + 1)) +
            totalSubgradBound L * (2 * Real.sqrt (3 : ℝ) + 1) * rateConst lam /
              Real.sqrt ((1 : ℝ) + 1) * ‖X₀ - centerState X₀‖ +
            totalSubgradBound L ^ 2 * rateConst lam * (2 * Real.sqrt (3 : ℝ) + 1) *
              ((1 + Real.log (1 : ℝ)) / Real.sqrt ((1 : ℝ) + 1))) := by
  let X : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
    fun t _ ↦ gmgState pathGraph3 pathGraph3_connected (by decide) sqrtStepSize
      witnessSubgradChoice witnessInitState t
  let A : ℕ → Unit → Matrix (Fin 3) (Fin 3) ℝ := fun t ω ↦
    gossipMatrix (maxEdge pathGraph3 pathGraph3_connected (by decide) (X t ω)).1
      (maxEdge pathGraph3 pathGraph3_connected (by decide) (X t ω)).2
  let W : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := fun t ω ↦
    match t with
    | 0 => witnessInitState
    | k + 1 => gossipAction (A k ω) (X k ω)
  let Gsub : ℕ → Unit → PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := fun t ω ↦
    match t with
    | 0 => 0
    | k + 1 => WithLp.toLp 2 (fun i ↦ witnessSubgradChoice i (W (k + 1) ω i))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := constUnitFiltration
  let μ : Measure Unit := Measure.dirac ()
  obtain ⟨hdyn, hgmg⟩ := isSubgradDynamics_gmgState pathGraph3 pathGraph3_connected (by decide)
    witnessObj sqrtStepSize witnessSubgradChoice witnessSubgradChoice_mem witnessInitState
  have hX0_int : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by
    change Integrable (fun _ ↦ ‖witnessInitState‖ ^ 2) μ
    exact integrable_const _
  let lam : ℝ := contractionFactor 3 pathGraph3.diam (1 / 2)
  have hcon : IsContractingWith A X ℱ μ lam :=
    isContractingWith_globalMaxGossip pathGraph3_connected (by decide)
      (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn boundedSubgradients_witnessObj hX0_int) hgmg
  have hα : ∀ k : ℕ, sqrtStepSize (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1) := fun k ↦ by
    simp [sqrtStepSize_apply]
  have hrate : ∀ i : Fin 3,
      ∫ ω, (totalObj witnessObj (timeAvgAgent sqrtStepSize (fun k ↦ W k ω) i 1) -
          totalObj witnessObj 0) ∂μ ≤
        (3 : ℝ) / 2 * (‖meanState witnessInitState - 0‖ ^ 2 / Real.sqrt ((1 : ℝ) + 1)) +
          totalSubgradBound witnessLip ^ 2 * (1 + Real.log ((1 : ℝ) + 1)) /
            (2 * (3 : ℝ) * Real.sqrt ((1 : ℝ) + 1)) +
          totalSubgradBound witnessLip * (2 * Real.sqrt (3 : ℝ) + 1) * rateConst lam /
            Real.sqrt ((1 : ℝ) + 1) * ‖witnessInitState - centerState witnessInitState‖ +
          totalSubgradBound witnessLip ^ 2 * rateConst lam * (2 * Real.sqrt (3 : ℝ) + 1) *
            ((1 + Real.log (1 : ℝ)) / Real.sqrt ((1 : ℝ) + 1)) := fun i ↦ by
    have hdet := convergence_rate_agent_obj_det (A := A) (W := W) (X := X) (G := Gsub)
      (X₀ := witnessInitState) hdyn hcon convexOn_witnessObj
      boundedSubgradients_witnessObj hα (fun _ ↦ rfl) 0 i (le_refl 1)
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hdet
  exact ⟨witnessObj, witnessLip, A, W, X, Gsub, ℱ, witnessInitState, lam, 0,
    lyapunovV_witnessInitState_pos, fun _ ↦ rfl, hdyn, hgmg, hcon, convexOn_witnessObj,
    boundedSubgradients_witnessObj, zero_mem_optSet_witnessObj, hrate⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_00647
