module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00789.CircuitEnergy
public import Papers.arxiv_2209_00789.HyperplaneRounding

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Parameter Map, 0.562-Approximation Theorem (Theorem 1), and Non-Vacuity Witness

This module formalizes the complete Algorithm 1 and Theorem 1 (`thm:main`) of Eunou Lee,
*"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`,
`main.tex:385-402, 481-568`), together with a non-degenerate joint non-vacuity witness on `K₃`:

* Algorithm 1 parameter assignment: `α₀ = 0.041`,
  `f(γ) = arccos(exp(-α₀ * max(γ, 0))) / 2`, `θ_{ij} = f(γ_{ij})`, and output state
  `|φ(θ)⟩ = U(θ) |z⟩`.
* Monogamy bound on neighborhood cosine products (`ineq:main_Aij_final`, `ineq:main_Bij_final`):
  `A_{ij} ≥ exp(-α₀ * (1 - max(γ_{ij}, 0)))` and `B_{ij} ≥ exp(-α₀ * (1 - max(γ_{ij}, 0)))`.
* Elementary analytic lower bound (`main.tex:564-565`): for all `γ ∈ [0, 1]`,
  `(α_GW / 6) * (1 + 2 √(1 - e^{-2 α₀ γ}) e^{-α₀ (1 - γ)} + e^{-2 α₀ (1 - γ)}) * (2 + γ)/(1 + γ)
  ≥ 0.562`.
* **Theorem 1 (`main_approx_expected`, `main_approx_exists_state`)**: for every finite weighted
  simple graph `(G, w)` with nonnegative weights, Algorithm 1 produces an output state with
  expected Quantum Max Cut energy at least `0.562 * OPT_SDP ≥ 0.562 * OPT` (and hence attains a
  pure unit state of energy at least `0.562 * OPT`).
* **Non-vacuity (`main_nonvacuity_witness`)**: concrete non-degenerate instantiation on `K₃` with
  unit weights where `|E| = 3` and `OPT > 0`.

## Main definitions

* `Papers.arxiv_2209_00789.alpha0`: the constant `α₀ = 0.041`.
* `Papers.arxiv_2209_00789.thetaParam`: the circuit-parameter rounding function `f(γ)`.
* `Papers.arxiv_2209_00789.algTheta`: edge parameter assignment `θ_{ij} = f(γ_{ij})`.
* `Papers.arxiv_2209_00789.algOutputState`: Algorithm 1 output state `|φ(θ)⟩`.

## Main results

* `Papers.arxiv_2209_00789.edgeCosProd_algTheta_ge`: monogamy lower bound on `A_{ij}` and
  `B_{ij}`.
* `Papers.arxiv_2209_00789.approx_ratio_lower_bound`: analytic bound `≥ 0.562` on `[0, 1]`.
* `Papers.arxiv_2209_00789.expected_edge_energy_ge`: per-edge expected energy bound.
* `Papers.arxiv_2209_00789.expected_energy_ge_sdp`: expected energy `≥ 0.562 * sdpObjective`.
* `Papers.arxiv_2209_00789.main_approx_expected` and
  `Papers.arxiv_2209_00789.main_approx_exists_state`: Theorem 1 (Main).
* `Papers.arxiv_2209_00789.main_nonvacuity_witness`: non-degenerate witness on `K₃`.
-/

public section

namespace Papers.arxiv_2209_00789

open MeasureTheory Real
open scoped InnerProductSpace

/-! ### Algorithm 1 Parameter Map `f(γ)` and Basic Properties -/

/-- The constant `α₀ := 0.041` in Algorithm 1 (`main.tex:396`). -/
noncomputable def alpha0 : ℝ := 41 / 1000

/-- The circuit-parameter rounding function `f(γ) := arccos(exp(-α₀ * max(γ, 0))) / 2`
(Algorithm 1, `main.tex:396`). -/
noncomputable def thetaParam (γ : ℝ) : ℝ :=
  Real.arccos (Real.exp (-alpha0 * max γ 0)) / 2

/-- For all `γ ∈ ℝ`, `0 ≤ f(γ) ≤ π / 4` (so Lemma 6's sharp bound applies to Algorithm 1). -/
theorem thetaParam_bounds (γ : ℝ) : 0 ≤ thetaParam γ ∧ thetaParam γ ≤ Real.pi / 4 := by
  unfold thetaParam
  have hpos : 0 ≤ Real.exp (-alpha0 * max γ 0) := (Real.exp_pos _).le
  have h1 : 0 ≤ Real.arccos (Real.exp (-alpha0 * max γ 0)) := Real.arccos_nonneg _
  have h2 : Real.arccos (Real.exp (-alpha0 * max γ 0)) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hpos
  constructor <;> linarith

/-- For `γ ≤ 0`, `f(γ) = 0` (`main.tex:525`). -/
theorem thetaParam_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) : thetaParam γ = 0 := by
  unfold thetaParam
  rw [max_eq_right hγ, mul_zero, Real.exp_zero, Real.arccos_one, zero_div]

/-- `cos(2 f(γ)) = exp(-α₀ * max(γ, 0))` (`main.tex:536-537`). -/
theorem cos_two_mul_thetaParam (γ : ℝ) :
    Real.cos (2 * thetaParam γ) = Real.exp (-alpha0 * max γ 0) := by
  unfold thetaParam
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlo : -1 ≤ Real.exp (-alpha0 * max γ 0) := by linarith [Real.exp_pos (-alpha0 * max γ 0)]
  have hhi : Real.exp (-alpha0 * max γ 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ha : 0 ≤ alpha0 := by norm_num [alpha0]
    have hm : 0 ≤ max γ 0 := le_max_right γ 0
    nlinarith
  exact Real.cos_arccos hlo hhi

/-- `sin(2 f(γ)) = √(1 - exp(-2 α₀ * max(γ, 0)))` (`main.tex:562-563`). -/
theorem sin_two_mul_thetaParam (γ : ℝ) :
    Real.sin (2 * thetaParam γ) = Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) := by
  unfold thetaParam
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos, ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

/-! ### Elementary Analytic Lower Bound (`≥ 0.562` on `[0, 1]`) -/

/-- Elementary quadratic upper bound `exp(-y) ≤ 1 - y + y² / 2` for `y ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hquad_pos : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have hexp_lb : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      zero_add] at h
    linarith
  have hprod : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y := by
    calc (1 : ℝ) ≤ 1 + y ^ 4 / 4 := by linarith [show 0 ≤ y ^ 4 / 4 by positivity]
      _ = (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by ring
      _ ≤ (1 - y + y ^ 2 / 2) * Real.exp y :=
          mul_le_mul_of_nonneg_left hexp_lb hquad_pos
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-y)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- **Analytic ratio lower bound** (`main.tex:564-565`):
for every `γ ∈ [0, 1]`,
`(α_GW / 6) * (1 + 2 √(1 - e^{-2 α₀ γ}) e^{-α₀ (1 - γ)} + e^{-2 α₀ (1 - γ)}) * ((2 + γ)/(1 + γ))
≥ 0.562`. -/
theorem approx_ratio_lower_bound {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (562 / 1000 : ℝ) ≤
      (Real.goemansWilliamsonConstant / 6) *
        (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
          Real.exp (-2 * alpha0 * (1 - γ))) *
        ((2 + γ) / (1 + γ)) := by
  have hagw : (87856 / 100000 : ℝ) ≤ Real.goemansWilliamsonConstant := by
    linarith [Real.lt_goemansWilliamsonConstant]
  set e1 : ℝ := 1 - alpha0 * (1 - γ)
  have he1_pos : 0 < e1 := by
    dsimp [e1, alpha0]
    linarith
  have hexp1 : e1 ≤ Real.exp (-alpha0 * (1 - γ)) := by
    have h := Real.add_one_le_exp (-alpha0 * (1 - γ))
    dsimp [e1]
    linarith
  have hexp1_sq : e1 ^ 2 ≤ Real.exp (-2 * alpha0 * (1 - γ)) := by
    have hsq : e1 ^ 2 ≤ (Real.exp (-alpha0 * (1 - γ))) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-alpha0 * (1 - γ)) = -2 * alpha0 * (1 - γ) by
      push_cast; ring] at hsq
  set u : ℝ := 2 * alpha0 * γ
  have hu0 : 0 ≤ u := by dsimp [u, alpha0]; linarith
  have hexp2 : Real.exp (-2 * alpha0 * γ) ≤ 1 - u + u ^ 2 / 2 := by
    have h := exp_neg_le_one_sub_add_half_sq hu0
    simpa [u, neg_mul] using h
  set q : ℝ := u - u ^ 2 / 2
  have hq0 : 0 ≤ q := by
    dsimp [q, u, alpha0]
    nlinarith
  have hq_le : q ≤ 1 - Real.exp (-2 * alpha0 * γ) := by
    dsimp [q]
    linarith
  have hsqrt_le : Real.sqrt q ≤ Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) :=
    Real.sqrt_le_sqrt hq_le
  -- Polynomial reduction using `C = 38381 / 10000 > 6 * 0.562 / 0.87856`.
  set C : ℝ := 38381 / 10000
  have hC_bound : (562 / 1000 : ℝ) ≤ (87856 / 100000 / 6 : ℝ) * C := by
    dsimp [C]; norm_num
  have hmain_poly : C * (1 + γ) ≤ (2 + γ) * (1 + 2 * Real.sqrt q * e1 + e1 ^ 2) := by
    set D : ℝ := C * (1 + γ) - (2 + γ) * (1 + e1 ^ 2)
    set D0 : ℝ := -631 / 500000
    set Q : ℝ := 1761143 / 1000000 - 41 / 500 * γ - 1681 / 1000000 * γ ^ 2
    have hD_eq : D = D0 + γ * Q := by
      dsimp [D, D0, Q, C, e1, alpha0]
      ring
    have hD_le : D ≤ γ * Q := by
      rw [hD_eq]
      dsimp [D0]
      linarith
    have hQ_pos : 0 ≤ γ * Q := by
      have hQ0 : 0 ≤ Q := by
        dsimp [Q]
        nlinarith
      exact mul_nonneg h0 hQ0
    -- Factor out `γ` and express the degree-5 remainder in the Bernstein basis on `[0, 1]`.
    have hR_nonneg :
        0 ≤ (2 * (2 + γ) * e1) ^ 2 * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) - γ * Q ^ 2 := by
      have hbern :
          (2 * (2 + γ) * e1) ^ 2 * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) - γ * Q ^ 2 =
            (37706921 / 31250000 : ℝ) * (1 - γ) ^ 5 +
            (4191805741199 / 1000000000000 : ℝ) * γ * (1 - γ) ^ 4 +
            (1335792004287 / 250000000000 : ℝ) * γ ^ 2 * (1 - γ) ^ 3 +
            (4617799427 / 1562500000 : ℝ) * γ ^ 3 * (1 - γ) ^ 2 +
            (76815319467 / 125000000000 : ℝ) * γ ^ 4 * (1 - γ) +
            (4272309639 / 250000000000 : ℝ) * γ ^ 5 := by
        dsimp [e1, alpha0, Q]
        ring
      rw [hbern]
      have h1g : 0 ≤ 1 - γ := by linarith
      positivity
    have hsq_ineq : (γ * Q) ^ 2 ≤ (2 * (2 + γ) * e1 * Real.sqrt q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq0]
      have hq_fac : q = γ * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) := by
        dsimp [q, u]
        ring
      rw [hq_fac]
      have hmul := mul_nonneg h0 hR_nonneg
      linarith
    have hlhs_nn : 0 ≤ 2 * (2 + γ) * e1 * Real.sqrt q := by
      have h2g : 0 ≤ 2 + γ := by linarith
      positivity
    have hlin : γ * Q ≤ 2 * (2 + γ) * e1 * Real.sqrt q := by nlinarith
    dsimp [D] at hD_le
    linarith
  have h1g_pos : 0 < 1 + γ := by linarith
  have hfrac_le :
      C ≤ (1 + 2 * Real.sqrt q * e1 + e1 ^ 2) * ((2 + γ) / (1 + γ)) := by
    rw [mul_div_assoc', le_div_iff₀ h1g_pos]
    linarith
  have hbracket_le :
      1 + 2 * Real.sqrt q * e1 + e1 ^ 2 ≤
        1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
          Real.exp (-2 * alpha0 * (1 - γ)) := by
    have hmid :
        Real.sqrt q * e1 ≤
          Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) :=
      mul_le_mul hsqrt_le hexp1 he1_pos.le (Real.sqrt_nonneg _)
    linarith
  have hfrac_nn : 0 ≤ (2 + γ) / (1 + γ) := by positivity
  have hterm_nn : 0 ≤ (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
      Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ)) := by
    have hnn1 : 0 ≤ 1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
        Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ)) := by
      have := Real.exp_pos (-alpha0 * (1 - γ))
      have := Real.exp_pos (-2 * alpha0 * (1 - γ))
      have := Real.sqrt_nonneg (1 - Real.exp (-2 * alpha0 * γ))
      positivity
    exact mul_nonneg hnn1 hfrac_nn
  calc (562 / 1000 : ℝ)
      ≤ (87856 / 100000 / 6 : ℝ) * C := hC_bound
    _ ≤ (87856 / 100000 / 6 : ℝ) *
          ((1 + 2 * Real.sqrt q * e1 + e1 ^ 2) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
    _ ≤ (87856 / 100000 / 6 : ℝ) *
          ((1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbracket_le hfrac_nn) (by norm_num)
    _ ≤ (Real.goemansWilliamsonConstant / 6) *
          ((1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hagw (by norm_num)) hterm_nn
    _ = (Real.goemansWilliamsonConstant / 6) *
          (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) *
          ((2 + γ) / (1 + γ)) := by ring

/-! ### Algorithm 1 Full Rounding and Theorem 1 (Main) -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}

/-- Edge parameter assignment `θ_{ij} = f(γ_{ij})` of Algorithm 1 (`main.tex:395-396`). -/
noncomputable def algTheta (sol : SdpSolution V N) (e : Sym2 V) : ℝ :=
  thetaParam (sdpGamma sol e)

/-- Output quantum state `|φ(θ)⟩ = U(θ) |z⟩` produced by Algorithm 1 given an SDP solution `sol`
and random rounding sample `(a, r)` (`main.tex:390-400`). -/
noncomputable def algOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (sol : SdpSolution V N) (a : Fin 3)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    EuclideanSpace ℂ (V → Bool) :=
  circuitState G (gwCutBit sol a r) (algTheta sol)

/-- The output state of Algorithm 1 is always a unit vector (`‖|φ(θ)⟩‖ = 1`). -/
theorem norm_algOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (sol : SdpSolution V N) (a : Fin 3)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ‖algOutputState G sol a r‖ = 1 :=
  norm_circuitState G (gwCutBit sol a r) (algTheta sol)

/-- Set of positive-`γ` neighbors `N(i)^+ := {k ∈ N(i) | γ_{ik} > 0}` (`main.tex:540`). -/
private noncomputable def posNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (sol : SdpSolution V N) (i : V) : Finset V :=
  by
    classical
    exact (G.neighborFinset i).filter fun k ↦ 0 < sdpGamma sol s(i, k)

omit [DecidableEq V] in
/-- From monogamy of entanglement (Lemma 4): `∑_{k ∈ N(i)^+} γ_{ik} ≤ 1` (`main.tex:543-547`). -/
private theorem sum_posNeighbors_gamma_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) (i : V) :
    ∑ k ∈ posNeighbors G sol i, sdpGamma sol s(i, k) ≤ 1 := by
  classical
  have hmem_adj : ∀ k ∈ posNeighbors G sol i, G.Adj i k := fun k hk ↦ by
    have h : G.Adj i k ∧ 0 < sdpGamma sol s(i, k) := by simpa [posNeighbors] using hk
    exact h.1
  have hmono := monogamy_of_entanglement_adj G hsol i (posNeighbors G sol i) hmem_adj
  have hrewrite :
      ∑ k ∈ posNeighbors G sol i, ⟪sol.v0 - sdpEdgeVec sol s(i, k), sol.v0⟫_ℝ =
        2 * ((posNeighbors G sol i).card : ℝ) +
          2 * ∑ k ∈ posNeighbors G sol i, sdpGamma sol s(i, k) := by
    have hterm : ∀ k ∈ posNeighbors G sol i,
        ⟪sol.v0 - sdpEdgeVec sol s(i, k), sol.v0⟫_ℝ = 2 * (1 + sdpGamma sol s(i, k)) :=
      fun k hk ↦ inner_v0_sub_sdpEdgeVec_eq hsol (G.ne_of_adj (hmem_adj k hk))
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    ring
  rw [hrewrite] at hmono
  linarith

/-- Monogamy lower bound on the neighborhood cosine product `A_{ij}`
(`ineq:main_Aij_final`, `ineq:main_Bij_final`, `main.tex:532-558`):
`exp(-α₀ * (1 - max(γ_{ij}, 0))) ≤ A_{ij}`. -/
theorem edgeCosProd_algTheta_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) {i j : V} (hadj : G.Adj i j) :
    Real.exp (-alpha0 * (1 - max (sdpGamma sol s(i, j)) 0)) ≤
      edgeCosProd G (algTheta sol) i j := by
  classical
  rw [edgeCosProd_eq_prod_of_cos G (algTheta sol) i j
        (fun k ↦ Real.exp (-alpha0 * max (sdpGamma sol s(i, k)) 0))
        (fun k _ ↦ cos_two_mul_thetaParam (sdpGamma sol s(i, k)))]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  have hsum_eq :
      ∑ k ∈ (G.neighborFinset i).erase j, max (sdpGamma sol s(i, k)) 0 =
        ∑ k ∈ (posNeighbors G sol i).erase j, sdpGamma sol s(i, k) := by
    have hfilt :
        (posNeighbors G sol i).erase j =
          ((G.neighborFinset i).erase j).filter (fun k ↦ 0 < sdpGamma sol s(i, k)) := by
      ext k
      simp only [posNeighbors, Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [hfilt, ← Finset.sum_filter_add_sum_filter_not ((G.neighborFinset i).erase j)
      (fun k ↦ 0 < sdpGamma sol s(i, k))]
    have hzero :
        ∑ k ∈ ((G.neighborFinset i).erase j).filter (fun k ↦ ¬ 0 < sdpGamma sol s(i, k)),
          max (sdpGamma sol s(i, k)) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hle : sdpGamma sol s(i, k) ≤ 0 := not_lt.mp (Finset.mem_filter.mp hk).2
      exact max_eq_right hle
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact max_eq_left (Finset.mem_filter.mp hk).2.le
  rw [hsum_eq]
  have hsum_le :
      ∑ k ∈ (posNeighbors G sol i).erase j, sdpGamma sol s(i, k) ≤
        1 - max (sdpGamma sol s(i, j)) 0 := by
    have hmono := sum_posNeighbors_gamma_le_one G hsol i
    by_cases hpos : 0 < sdpGamma sol s(i, j)
    · have hj_mem : j ∈ posNeighbors G sol i := by
        simp only [posNeighbors, Finset.mem_filter]
        exact ⟨(G.mem_neighborFinset i j).mpr hadj, hpos⟩
      have hsplit := Finset.add_sum_erase (posNeighbors G sol i)
        (fun k ↦ sdpGamma sol s(i, k)) hj_mem
      rw [max_eq_left hpos.le]
      linarith
    · have hle : sdpGamma sol s(i, j) ≤ 0 := not_lt.mp hpos
      have hj_not : j ∉ posNeighbors G sol i := by
        simp only [posNeighbors, Finset.mem_filter, not_and]
        intro _; exact hpos
      rw [Finset.erase_eq_of_notMem hj_not, max_eq_right hle]
      linarith
  rw [Real.exp_le_exp]
  have ha : 0 ≤ alpha0 := by norm_num [alpha0]
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- Helper: any real function of `(a, r)` factoring through the finite bit string `gwCutBit sol a r`
is integrable under `roundingMeasure N`. -/
private theorem integrable_comp_gwCutBit [Finite V] {sol : SdpSolution V N}
    (hsol : IsSdpFeasible sol) (F : (V → Bool) → ℝ) :
    Integrable (fun p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      F (gwCutBit sol p.1 p.2)) (roundingMeasure N) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : NeZero N := hsol.neZero_dim
  have hmeas_F : Measurable (fun p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      F (gwCutBit sol p.1 p.2)) :=
    (measurable_of_finite F).comp (measurable_gwCutBit sol)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : V → Bool ↦ ‖F z‖)
  refine Integrable.of_bound hmeas_F.aestronglyMeasurable C (Filter.Eventually.of_forall fun p ↦ ?_)
  exact Finset.le_sup' (fun z : V → Bool ↦ ‖F z‖) (Finset.mem_univ (gwCutBit sol p.1 p.2))

/-- **Per-edge expected energy bound** (`main.tex:490-566`):
for any feasible SDP solution `sol` and any edge `(i, j) ∈ E`,
`𝔼[⟨φ(θ) | H_{ij} | φ(θ)⟩] ≥ 0.562 * (1 / 4) * (v₀ - v_{ij}) · v₀`. -/
theorem expected_edge_energy_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) {i j : V} (hadj : G.Adj i j) :
    (562 / 1000 : ℝ) * sdpEdgeContrib sol s(i, j) ≤
      ∫ p, stateEnergy (qmcEdgeTermSym2 s(i, j)) (algOutputState G sol p.1 p.2)
        ∂roundingMeasure N := by
  have : NeZero N := hsol.neZero_dim
  have hij : i ≠ j := G.ne_of_adj hadj
  rw [qmcEdgeTermSym2_mk hij]
  set γ : ℝ := sdpGamma sol s(i, j)
  obtain ⟨hγ_lo, hγ_hi⟩ := sdpGamma_bounds hsol hij
  have hcontrib : sdpEdgeContrib sol s(i, j) = (1 + γ) / 2 := by
    have h4 := four_mul_sdpEdgeContrib sol s(i, j)
    rw [inner_v0_sub_sdpEdgeVec_eq hsol hij] at h4
    linarith
  rw [hcontrib]
  by_cases hγ_eq : γ = -1
  · rw [hγ_eq]
    rw [show (1 + -1 : ℝ) / 2 = 0 by ring, mul_zero]
    exact integral_nonneg fun p ↦
      stateEnergy_nonneg_of_posSemidef (qmcEdgeTerm_posSemidef hij) _
  · have h1γ_pos : 0 < 1 + γ := by
      have hgt : -1 < γ := lt_of_le_of_ne hγ_lo (Ne.symm hγ_eq)
      linarith
    set A : ℝ := edgeCosProd G (algTheta sol) i j
    set B : ℝ := edgeCosProd G (algTheta sol) j i
    set θij : ℝ := algTheta sol s(i, j)
    set c_edge : ℝ := 1 + Real.sin (2 * θij) * (A + B) + A * B
    have hθ_bounds : ∀ e ∈ G.edgeFinset, 0 ≤ algTheta sol e ∧ algTheta sol e ≤ Real.pi / 4 :=
      fun e _ ↦ thetaParam_bounds (sdpGamma sol e)
    have hA_ge : Real.exp (-alpha0 * (1 - max γ 0)) ≤ A := edgeCosProd_algTheta_ge G hsol hadj
    have hB_ge : Real.exp (-alpha0 * (1 - max γ 0)) ≤ B := by
      have h := edgeCosProd_algTheta_ge G hsol hadj.symm
      rwa [show (s(j, i) : Sym2 V) = s(i, j) from Sym2.eq_swap] at h
    have hA_nn : 0 ≤ A := le_trans (Real.exp_pos _).le hA_ge
    have hB_nn : 0 ≤ B := le_trans (Real.exp_pos _).le hB_ge
    have hsin_eq : Real.sin (2 * θij) = Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) :=
      sin_two_mul_thetaParam γ
    have hsin_nn : 0 ≤ Real.sin (2 * θij) := hsin_eq ▸ Real.sqrt_nonneg _
    have hc_nn : 0 ≤ c_edge := by
      dsimp [c_edge]
      positivity
    -- Step 1: Integrate Lemma 6's pointwise bound over `roundingMeasure N`.
    let E_cut : Set (Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      {p | gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j}
    have hE_meas : MeasurableSet E_cut := measurableSet_cutEvent sol i j
    have hpt : ∀ p, E_cut.indicator (fun _ ↦ c_edge / 4) p ≤
        stateEnergy (qmcEdgeTerm i j) (algOutputState G sol p.1 p.2) := by
      intro p
      unfold algOutputState
      have hlem6 := energy_on_edge_ge G (gwCutBit sol p.1 p.2) (algTheta sol) hθ_bounds hadj
      by_cases hp : p ∈ E_cut
      · rw [Set.indicator_of_mem hp]
        have hne : gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j := hp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)] at hlem6
        change c_edge / 4 ≤ _
        dsimp [c_edge, A, B, θij]
        linarith
      · rw [Set.indicator_of_notMem hp]
        have hne : ¬ (gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j) := hp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hlem6
        linarith
    have hint_lhs : Integrable (E_cut.indicator fun _ ↦ c_edge / 4) (roundingMeasure N) :=
      (integrable_const (c_edge / 4)).indicator hE_meas
    have hint_rhs :
        Integrable (fun p ↦ stateEnergy (qmcEdgeTerm i j) (algOutputState G sol p.1 p.2))
          (roundingMeasure N) :=
      integrable_comp_gwCutBit hsol fun z ↦
        stateEnergy (qmcEdgeTerm i j) (circuitState G z (algTheta sol))
    have hint_ge :
        (roundingMeasure N).real E_cut * (c_edge / 4) ≤
          ∫ p, stateEnergy (qmcEdgeTerm i j) (algOutputState G sol p.1 p.2)
            ∂roundingMeasure N := by
      have hle := integral_mono hint_lhs hint_rhs hpt
      rw [integral_indicator_const _ hE_meas, smul_eq_mul] at hle
      exact hle
    -- Step 2: Apply Lemma 5 (`cut_prob_ge`) to lower bound `Pr[z_i ≠ z_j]`.
    have hcut := cut_prob_ge hsol hij
    have hprob_step :
        Real.goemansWilliamsonConstant / 3 * (2 + γ) * (c_edge / 4) ≤
          ∫ p, stateEnergy (qmcEdgeTerm i j) (algOutputState G sol p.1 p.2)
            ∂roundingMeasure N :=
      le_trans (mul_le_mul_of_nonneg_right hcut (by linarith)) hint_ge
    -- Step 3: Split into Case 1 (`γ ≤ 0`) and Case 2 (`0 ≤ γ ≤ 1`).
    have hc_ge :
        1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) *
            Real.exp (-alpha0 * (1 - max γ 0)) +
          Real.exp (-2 * alpha0 * (1 - max γ 0)) ≤ c_edge := by
      have hAB_sum : 2 * Real.exp (-alpha0 * (1 - max γ 0)) ≤ A + B := by linarith
      have hAB_prod : Real.exp (-2 * alpha0 * (1 - max γ 0)) ≤ A * B := by
        have hsq : Real.exp (-alpha0 * (1 - max γ 0)) * Real.exp (-alpha0 * (1 - max γ 0)) ≤
            A * B := mul_le_mul hA_ge hB_ge (Real.exp_pos _).le hA_nn
        rwa [← Real.exp_add, show -alpha0 * (1 - max γ 0) + -alpha0 * (1 - max γ 0) =
          -2 * alpha0 * (1 - max γ 0) by ring] at hsq
      have hmid :
          2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) *
              Real.exp (-alpha0 * (1 - max γ 0)) ≤
            Real.sin (2 * θij) * (A + B) := by
        rw [hsin_eq]
        have h := mul_le_mul_of_nonneg_left hAB_sum
          (Real.sqrt_nonneg (1 - Real.exp (-2 * alpha0 * max γ 0)))
        linarith
      dsimp [c_edge]
      linarith
    have hratio :
        (562 / 1000 : ℝ) ≤
          (Real.goemansWilliamsonConstant / 6) * c_edge * ((2 + γ) / (1 + γ)) := by
      have h2γ_nn : 0 ≤ (2 + γ) / (1 + γ) := div_nonneg (by linarith) h1γ_pos.le
      have hagw_nn : 0 ≤ Real.goemansWilliamsonConstant / 6 :=
        div_nonneg Real.goemansWilliamsonConstant_nonneg (by norm_num)
      rcases le_or_gt γ 0 with hγ_le0 | hγ_pos
      · -- Case 1: `-1 < γ ≤ 0`, reduce to `γ = 0`.
        have hmax0 : max γ 0 = 0 := max_eq_right hγ_le0
        rw [hmax0] at hc_ge
        have hfrac_ge : (2 : ℝ) ≤ (2 + γ) / (1 + γ) := by
          rw [le_div_iff₀ h1γ_pos]
          linarith
        have h0bound := approx_ratio_lower_bound (γ := 0) le_rfl (by norm_num)
        have hc0_nn :
            0 ≤ 1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * 0)) *
                Real.exp (-alpha0 * (1 - 0)) +
              Real.exp (-2 * alpha0 * (1 - 0)) := by
          have := Real.exp_pos (-alpha0 * (1 - 0))
          have := Real.exp_pos (-2 * alpha0 * (1 - 0))
          have := Real.sqrt_nonneg (1 - Real.exp (-2 * alpha0 * 0))
          positivity
        calc (562 / 1000 : ℝ)
            ≤ (Real.goemansWilliamsonConstant / 6) *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * 0)) *
                  Real.exp (-alpha0 * (1 - 0)) + Real.exp (-2 * alpha0 * (1 - 0))) *
                ((2 + 0) / (1 + 0)) := h0bound
          _ = (Real.goemansWilliamsonConstant / 6) *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * 0)) *
                  Real.exp (-alpha0 * (1 - 0)) + Real.exp (-2 * alpha0 * (1 - 0))) * 2 := by
              norm_num
          _ ≤ (Real.goemansWilliamsonConstant / 6) * c_edge * 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge hagw_nn) (by norm_num)
          _ ≤ (Real.goemansWilliamsonConstant / 6) * c_edge * ((2 + γ) / (1 + γ)) :=
              mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg hagw_nn hc_nn)
      · -- Case 2: `0 < γ ≤ 1`, apply `approx_ratio_lower_bound`.
        have hmaxγ : max γ 0 = γ := max_eq_left hγ_pos.le
        rw [hmaxγ] at hc_ge
        calc (562 / 1000 : ℝ)
            ≤ (Real.goemansWilliamsonConstant / 6) *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
                  Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ))) *
                ((2 + γ) / (1 + γ)) := approx_ratio_lower_bound hγ_pos.le hγ_hi
          _ ≤ (Real.goemansWilliamsonConstant / 6) * c_edge * ((2 + γ) / (1 + γ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge hagw_nn) h2γ_nn
    have hscale :
        (562 / 1000 : ℝ) * ((1 + γ) / 2) ≤
          Real.goemansWilliamsonConstant / 3 * (2 + γ) * (c_edge / 4) := by
      have hmul := mul_le_mul_of_nonneg_right hratio (show 0 ≤ (1 + γ) / 2 by linarith)
      have hEq :
          (Real.goemansWilliamsonConstant / 6) * c_edge * ((2 + γ) / (1 + γ)) * ((1 + γ) / 2) =
            Real.goemansWilliamsonConstant / 3 * (2 + γ) * (c_edge / 4) := by
        have hne : 1 + γ ≠ 0 := h1γ_pos.ne'
        field_simp
        ring
      rwa [hEq] at hmul
    exact hscale.trans hprob_step

/-- Expected Quantum Max Cut energy of Algorithm 1's output state for any feasible SDP solution
`sol` is at least `0.562` times the SDP objective value of `sol` (`main.tex:486-488`). -/
theorem expected_energy_ge_sdp (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) :
    (562 / 1000 : ℝ) * sdpObjective G w sol ≤
      ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
        ∂roundingMeasure N := by
  have : NeZero N := hsol.neZero_dim
  simp_rw [stateEnergy_qmcHamiltonian]
  have hint : ∀ e ∈ G.edgeFinset,
      Integrable (fun p ↦ w e * stateEnergy (qmcEdgeTermSym2 e) (algOutputState G sol p.1 p.2))
        (roundingMeasure N) := fun e _ ↦
    integrable_comp_gwCutBit hsol fun z ↦
      w e * stateEnergy (qmcEdgeTermSym2 e) (circuitState G z (algTheta sol))
  rw [integral_finsetSum G.edgeFinset hint]
  refine mul_sdpObjective_le_sum G w sol (562 / 1000 : ℝ) _ fun e he ↦ ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm (562 / 1000 : ℝ) (w e), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw e he)
  induction e using Sym2.ind with
  | _ i j =>
    exact expected_edge_energy_ge G hsol (G.mem_edgeFinset.mp he)

/-- **Theorem 1 (Main, expected-energy form)** (`thm:main`, `main.tex:481-488`):
For every finite weighted simple graph `(G, w)` with nonnegative edge weights `w_e ≥ 0`,
there exists an optimal feasible solution `sol` to SDP `(S)` (`sdpObjective G w sol = OPT_SDP`),
and for any optimal feasible solution `sol`, the expected energy of Algorithm 1's output state
`|φ(θ)⟩` satisfies `𝔼[⟨φ(θ) | H | φ(θ)⟩] ≥ 0.562 * OPT_SDP ≥ 0.562 * OPT`. -/
theorem main_approx_expected (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ sol : SdpSolution V (sdpDim V),
      IsSdpFeasible sol ∧
      sdpObjective G w sol = sdpOpt G w ∧
      (562 / 1000 : ℝ) * qmcOpt G w ≤
        ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
          ∂roundingMeasure (sdpDim V) := by
  obtain ⟨sol, hsol, hobj, -⟩ := exists_optimal_sdpSolution G w
  refine ⟨sol, hsol, hobj, ?_⟩
  calc (562 / 1000 : ℝ) * qmcOpt G w
      ≤ (562 / 1000 : ℝ) * sdpOpt G w :=
        mul_le_mul_of_nonneg_left (qmcOpt_le_sdpOpt G w) (by norm_num)
    _ = (562 / 1000 : ℝ) * sdpObjective G w sol := by rw [hobj]
    _ ≤ ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
          ∂roundingMeasure (sdpDim V) := expected_energy_ge_sdp G w hw hsol

/-- **Theorem 1 (Main, pure-state form)** (`thm:main`, `main.tex:481-483`):
For every finite weighted simple graph `(G, w)` with nonnegative edge weights and every optimal
feasible solution `sol` of SDP `(S)`, Algorithm 1 produces a unit quantum state
`|φ(θ)⟩ = algOutputState G sol a r` achieving `⟨φ(θ) | H | φ(θ)⟩ ≥ 0.562 * OPT`. -/
theorem main_approx_exists_state (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) (hopt : sdpObjective G w sol = sdpOpt G w) :
    ∃ (a : Fin 3) (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1),
      ‖algOutputState G sol a r‖ = 1 ∧
      (562 / 1000 : ℝ) * qmcOpt G w ≤
        stateEnergy (qmcHamiltonian G w) (algOutputState G sol a r) := by
  classical
  have : NeZero N := hsol.neZero_dim
  have hexp :
      (562 / 1000 : ℝ) * qmcOpt G w ≤
        ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
          ∂roundingMeasure N := by
    calc (562 / 1000 : ℝ) * qmcOpt G w
        ≤ (562 / 1000 : ℝ) * sdpOpt G w :=
          mul_le_mul_of_nonneg_left (qmcOpt_le_sdpOpt G w) (by norm_num)
      _ = (562 / 1000 : ℝ) * sdpObjective G w sol := by rw [hopt]
      _ ≤ ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
            ∂roundingMeasure N := expected_energy_ge_sdp G w hw hsol
  by_contra hnot
  push Not at hnot
  have hlt : ∀ p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2) <
        (562 / 1000 : ℝ) * qmcOpt G w :=
    fun ⟨a, r⟩ ↦ hnot a r (norm_algOutputState G sol a r)
  -- Since the output energy takes only finitely many values (indexed by `V → Bool`), its maximum
  -- over all `(a, r)` is strictly below `0.562 * OPT`.
  let S_im : Finset (V → Bool) := Finset.univ.filter fun z : V → Bool ↦
    ∃ p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, gwCutBit sol p.1 p.2 = z
  have hS_ne : S_im.Nonempty := by
    let r0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨sol.v0, by simp [hsol.norm_v0]⟩
    exact ⟨gwCutBit sol 0 r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(0, r0), rfl⟩⟩⟩
  let M : ℝ :=
    S_im.sup' hS_ne (fun z ↦ stateEnergy (qmcHamiltonian G w) (circuitState G z (algTheta sol)))
  have hM_lt : M < (562 / 1000 : ℝ) * qmcOpt G w := by
    dsimp [M]
    rw [Finset.sup'_lt_iff]
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨p, rfl⟩
    exact hlt p
  have hle_M : ∀ p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2) ≤ M := fun p ↦ by
    unfold algOutputState
    exact Finset.le_sup'
      (f := fun z ↦ stateEnergy (qmcHamiltonian G w) (circuitState G z (algTheta sol)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩)
  have hint_E :
      Integrable (fun p ↦ stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2))
        (roundingMeasure N) :=
    integrable_comp_gwCutBit hsol fun z ↦
      stateEnergy (qmcHamiltonian G w) (circuitState G z (algTheta sol))
  have hint_le :
      ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
        ∂roundingMeasure N ≤ M := by
    calc ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
          ∂roundingMeasure N
        ≤ ∫ _p, M ∂roundingMeasure N := integral_mono hint_E (integrable_const M) hle_M
      _ = M := by simp
  linarith

end MainTheorem

/-! ### Joint Non-Degenerate Non-Vacuity Witness on `K₃` -/

/-- **Non-degenerate joint non-vacuity witness**: on the complete graph `K₃` (`Fin 3`, 3 edges)
with unit weights `w = 1`, all hypotheses of Theorem 1 hold simultaneously with `OPT > 0`,
a feasible optimal SDP solution exists in dimension `sdpDim (Fin 3)`, and Algorithm 1 achieves
expected energy strictly positive and at least `0.562 * OPT`. -/
theorem main_nonvacuity_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    G.edgeFinset.card = 3 ∧
    (∀ e ∈ G.edgeFinset, 0 ≤ w e) ∧
    0 < qmcOpt G w ∧
    ∃ sol : SdpSolution (Fin 3) (sdpDim (Fin 3)),
      IsSdpFeasible sol ∧
      sdpObjective G w sol = sdpOpt G w ∧
      (562 / 1000 : ℝ) * qmcOpt G w ≤
        ∫ p, stateEnergy (qmcHamiltonian G w) (algOutputState G sol p.1 p.2)
          ∂roundingMeasure (sdpDim (Fin 3)) := by
  intro G w
  have hcard : G.edgeFinset.card = 3 := by decide
  have hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e := fun _ _ ↦ zero_le_one
  have hopt_pos : 0 < qmcOpt G w := by
    let z0 : Fin 3 → Bool := fun v ↦ decide (v = 0)
    have hnorm : ‖Cslib.Quantum.ket z0‖ = 1 := Cslib.Quantum.norm_ket z0
    have hle := stateEnergy_le_qmcOpt G w (Cslib.Quantum.ket z0) hnorm
    have henergy_ge : 1 ≤ stateEnergy (qmcHamiltonian G w) (Cslib.Quantum.ket z0) := by
      rw [← circuitState_zero G z0, stateEnergy_qmcHamiltonian]
      have hedges : G.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
      rw [hedges, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
      simp only [w, one_mul, qmcEdgeTermSym2_mk (by decide : (0 : Fin 3) ≠ 1),
        qmcEdgeTermSym2_mk (by decide : (0 : Fin 3) ≠ 2),
        qmcEdgeTermSym2_mk (by decide : (1 : Fin 3) ≠ 2)]
      have h01 := energy_on_edge_exact G z0 (fun _ ↦ 0) (by decide : G.Adj 0 1) (by decide)
      have h02 := energy_on_edge_exact G z0 (fun _ ↦ 0) (by decide : G.Adj 0 2) (by decide)
      have h12 : 0 ≤ stateEnergy (qmcEdgeTerm 1 2) (circuitState G z0 (fun _ ↦ 0)) :=
        stateEnergy_nonneg_of_posSemidef (qmcEdgeTerm_posSemidef (by decide)) _
      have h01_val : 4 * stateEnergy (qmcEdgeTerm 0 1) (circuitState G z0 (fun _ ↦ 0)) = 2 := by
        rw [h01]
        have hΔ01 : G.neighborFinset 0 ∩ G.neighborFinset 1 = {2} := by decide
        have hpow : (({2} : Finset (Fin 3)).powerset.filter fun T ↦ Even T.card) = {∅} := by
          decide
        rw [hΔ01, hpow]
        simp
        norm_num
      have h02_val : 4 * stateEnergy (qmcEdgeTerm 0 2) (circuitState G z0 (fun _ ↦ 0)) = 2 := by
        rw [h02]
        have hΔ02 : G.neighborFinset 0 ∩ G.neighborFinset 2 = {1} := by decide
        have hpow : (({1} : Finset (Fin 3)).powerset.filter fun T ↦ Even T.card) = {∅} := by
          decide
        rw [hΔ02, hpow]
        simp
        norm_num
      linarith
    linarith
  exact ⟨hcard, hw, hopt_pos, main_approx_expected G w hw⟩

end Papers.arxiv_2209_00789
