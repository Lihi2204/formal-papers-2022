module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v1, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Decomposition–Coordination Iteration and Scalar Reduction for the $p(x)$-Laplacian

This module formalizes the continuous decomposition–coordination iteration (Sections 1–2) and
the pointwise scalar nonlinear algebraic reduction and bisection solver (Section 2 and Section 3)
from Adriana Aragón, Julián Fernández Bonder, and Diana Rubio, *Effective numerical computation of
$p(x)$-Laplace equations in 2D* (`arXiv:2204.08054v1`), under standard Lean axioms.

## Main declarations

* Scalar reduction: `scalarMap`, `existsUnique_scalarRoot`, `scalarRoot`, `scalarRoot_spec`,
  `scalarRoot_nonneg`, `scalarRoot_le`, `scalarRoot_zero`, `scalarRoot_pos_of_pos`,
  `scalarRoot_strictMonoOn`.
* Pointwise algebraic solver: `solveAlgVecEq`, `norm_solveAlgVecEq`, `pLaplaceVec_add_self_eq_iff`,
  `existsUnique_pLaplaceVec_add_self_eq`, `tauCeti_pLaplaceVec_add_self_eq_iff`.
* Bisection solver: `scalarResidual`, `bisectionStep`, `bisectionInterval`, `bisectionMidpoint`,
  `bisectionInterval_bracket`, `bisectionInterval_width`, `tendsto_bisectionInterval_fst`,
  `tendsto_bisectionInterval_snd`, `tendsto_bisectionMidpoint`.
* Decomposition–coordination iteration: `IsWeakPoissonStep`, `IsDecompCoordIter`,
  `IsDecompCoordIter.nu_ae_eq_solveAlgVecEq`, `exists_decompCoordIter_witness_unitDisk`.

## Source correspondence

* Sections 1–2 (`\eqref{eq.u}`, `\eqref{eq.nu}`, `\eqref{eq.eta}`):
  `Papers.arxiv_2204_08054.IsWeakPoissonStep`, `Papers.arxiv_2204_08054.IsDecompCoordIter`.
* Sections 2–3 (scalar reduction, bisection, step 4): `Papers.arxiv_2204_08054.scalarRoot`,
  `Papers.arxiv_2204_08054.solveAlgVecEq`,
  `Papers.arxiv_2204_08054.pLaplaceVec_add_self_eq_iff`,
  `Papers.arxiv_2204_08054.bisectionInterval`,
  `Papers.arxiv_2204_08054.tendsto_bisectionMidpoint`.

## Formalization Notes

* Section 2 (line 167 of `aragon-bonder-rubio.tex`, `arXiv:2204.08054v1`): the vector update is
  written as `\nu_n = (\eta_n + \nabla u_n) / (t_n^{p-1} + 1)`, whereas dividing
  `|\nu_n|^{p-2} \nu_n + \nu_n = \eta_n + \nabla u_n` by `t_n^{p-2} + 1` requires the exponent
  `p - 2`, matching Section 3 (line 244), `\bar{\nu}(i,:) = (\eta(i,:) + \mathrm{gradu}(i,:)) /
  (x^{s-2} + 1)`. For `p = 3` and `w = (6, 0)` (giving `t = 2`), the Section 2 expression yields
  `(6 / 5, 0)` instead of `(2, 0)`, as verified in `erratum_line167_counterexample`. The
  definition `solveAlgVecEq` implements the corrected Section 3 formula `t^(p - 2) + 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2204_08054

/-! ### Scalar reduction `t ^ (p - 1) + t = r` -/

section ScalarReduction

/-- The strictly increasing scalar map `t ↦ t ^ (p - 1) + t` associated with the algebraic
equation `|ν| ^ (p - 2) ν + ν = w` for `1 < p` and `t ≥ 0`. -/
def scalarMap (p t : ℝ) : ℝ := t ^ (p - 1) + t

/-- Definitional unfolding of `scalarMap p t`. -/
theorem scalarMap_def (p t : ℝ) : scalarMap p t = t ^ (p - 1) + t := by rfl

/-- When `p ≠ 1`, `scalarMap p 0 = 0`. -/
@[simp] theorem scalarMap_zero {p : ℝ} (hp : p ≠ 1) : scalarMap p 0 = 0 := by
  simp [scalarMap, Real.zero_rpow (sub_ne_zero.mpr hp)]

/-- Continuity of `scalarMap p` on `ℝ` when `1 ≤ p`. -/
theorem continuous_scalarMap {p : ℝ} (hp : 1 ≤ p) : Continuous (scalarMap p) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)).add continuous_id

/-- Strict monotonicity of `scalarMap p` on `[0, ∞)` for `1 < p`. -/
theorem strictMonoOn_scalarMap {p : ℝ} (hp : 1 < p) : StrictMonoOn (scalarMap p) (Set.Ici 0) :=
  fun _ ha _ _ hab ↦ add_lt_add (Real.rpow_lt_rpow ha hab (sub_pos.mpr hp)) hab

/-- Algebraic identity `t * (t ^ (p - 2) + 1) = t ^ (p - 1) + t` for `1 < p` and `t ≥ 0`. -/
theorem mul_rpow_sub_two_add_one {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    t * (t ^ (p - 2) + 1) = scalarMap p t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [scalarMap, Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · rw [mul_add, mul_one, mul_comm t (t ^ (p - 2)), ← Real.rpow_add_one ht_pos.ne' (p - 2),
      scalarMap]
    congr 2; ring

/-- For `1 < p` and `0 ≤ r`, the scalar equation `t ^ (p - 1) + t = r` has a unique solution
`t ∈ [0, r]`. -/
theorem existsUnique_scalarRoot {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    ∃! t : ℝ, t ∈ Set.Icc 0 r ∧ t ^ (p - 1) + t = r := by
  have hmem : r ∈ Set.Icc (scalarMap p 0) (scalarMap p r) := by
    rw [scalarMap_zero hp.ne', scalarMap]
    exact ⟨hr, le_add_of_nonneg_left (Real.rpow_nonneg hr _)⟩
  obtain ⟨t, ht_icc, ht_eq⟩ :=
    intermediate_value_Icc hr (continuous_scalarMap hp.le).continuousOn hmem
  exact ⟨t, ⟨ht_icc, ht_eq⟩, fun _ hs ↦
    (strictMonoOn_scalarMap hp).injOn hs.1.1 ht_icc.1 (hs.2.trans ht_eq.symm)⟩

/-- For `1 < p` and `0 ≤ r`, the scalar equation `t ^ (p - 1) + t = r` has a unique nonnegative
solution `t ≥ 0`. -/
theorem existsUnique_scalarRoot_nonneg {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    ∃! t : ℝ, 0 ≤ t ∧ t ^ (p - 1) + t = r := by
  obtain ⟨t, ⟨ht_icc, ht_eq⟩, ht_uniq⟩ := existsUnique_scalarRoot hp hr
  exact ⟨t, ⟨ht_icc.1, ht_eq⟩, fun s ⟨hs0, hs_eq⟩ ↦
    ht_uniq s ⟨⟨hs0, hs_eq ▸ le_add_of_nonneg_left (Real.rpow_nonneg hs0 _)⟩, hs_eq⟩⟩

/-- The unique nonnegative solution `t ∈ [0, r]` of `t ^ (p - 1) + t = r` when `1 < p` and
`0 ≤ r`, returning `0` outside that domain. -/
def scalarRoot (p r : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 ≤ r then (existsUnique_scalarRoot h.1 h.2).choose else 0

/-- For `1 < p` and `0 ≤ r`, `scalarRoot p r` lies in `[0, r]`. -/
theorem scalarRoot_mem_Icc {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    scalarRoot p r ∈ Set.Icc 0 r := by
  dsimp only [scalarRoot]; split_ifs with h
  · exact (existsUnique_scalarRoot h.1 h.2).choose_spec.1.1
  · exact absurd ⟨hp, hr⟩ h

/-- For `1 < p` and `0 ≤ r`, `scalarRoot p r` satisfies `(scalarRoot p r) ^ (p - 1) + scalarRoot p r
= r`. -/
theorem scalarRoot_spec {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    (scalarRoot p r) ^ (p - 1) + scalarRoot p r = r := by
  dsimp only [scalarRoot]; split_ifs with h
  · exact (existsUnique_scalarRoot h.1 h.2).choose_spec.1.2
  · exact absurd ⟨hp, hr⟩ h

/-- Nonnegativity of `scalarRoot p r` for all `p, r : ℝ`. -/
theorem scalarRoot_nonneg (p r : ℝ) : 0 ≤ scalarRoot p r := by
  by_cases h : 1 < p ∧ 0 ≤ r
  · exact (scalarRoot_mem_Icc h.1 h.2).1
  · simp [scalarRoot, h]

/-- Upper bound `scalarRoot p r ≤ r` for `1 < p` and `0 ≤ r`. -/
theorem scalarRoot_le {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) : scalarRoot p r ≤ r :=
  (scalarRoot_mem_Icc hp hr).2

/-- Any nonnegative solution of `t ^ (p - 1) + t = r` for `1 < p` equals `scalarRoot p r`. -/
theorem eq_scalarRoot_of_nonneg {p r t : ℝ} (hp : 1 < p) (ht : 0 ≤ t)
    (h : t ^ (p - 1) + t = r) : t = scalarRoot p r := by
  have hr : 0 ≤ r := h ▸ add_nonneg (Real.rpow_nonneg ht _) ht
  exact (strictMonoOn_scalarMap hp).injOn ht (scalarRoot_nonneg p r)
    (h.trans (scalarRoot_spec hp hr).symm)

/-- At `r = 0`, `scalarRoot p 0 = 0`. -/
@[simp, grind =] theorem scalarRoot_zero (p : ℝ) : scalarRoot p 0 = 0 := by
  by_cases hp : 1 < p
  · exact (eq_scalarRoot_of_nonneg hp le_rfl
      (by simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')])).symm
  · simp [scalarRoot, hp]

/-- Positivity of `scalarRoot p r` when `1 < p` and `0 < r`. -/
theorem scalarRoot_pos_of_pos {p r : ℝ} (hp : 1 < p) (hr : 0 < r) : 0 < scalarRoot p r := by
  refine lt_of_le_of_ne (scalarRoot_nonneg p r) fun h0 ↦ ?_
  have hspec := scalarRoot_spec hp hr.le
  rw [← h0, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), zero_add] at hspec
  exact hr.ne hspec

/-- Characterization `scalarRoot p r = 0 ↔ r = 0` for `1 < p` and `0 ≤ r`. -/
theorem scalarRoot_eq_zero_iff {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    scalarRoot p r = 0 ↔ r = 0 :=
  ⟨fun h0 ↦ by
    have hspec := scalarRoot_spec hp hr
    rw [h0, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), zero_add] at hspec
    exact hspec.symm, fun hr0 ↦ by simp [hr0]⟩

/-- Product form `scalarRoot p r * ((scalarRoot p r) ^ (p - 2) + 1) = r` for `1 < p` and `0 ≤ r`.
-/
theorem scalarRoot_mul_rpow_add_one {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    scalarRoot p r * ((scalarRoot p r) ^ (p - 2) + 1) = r := by
  rw [mul_rpow_sub_two_add_one hp (scalarRoot_nonneg p r), scalarMap, scalarRoot_spec hp hr]

/-- Strict monotonicity in `r`: if `1 < p` and `0 ≤ r₁ < r₂`, then
`scalarRoot p r₁ < scalarRoot p r₂`. -/
theorem scalarRoot_lt_scalarRoot {p r₁ r₂ : ℝ} (hp : 1 < p) (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    scalarRoot p r₁ < scalarRoot p r₂ := by
  by_contra hle
  have hmap := (strictMonoOn_scalarMap hp).monotoneOn (scalarRoot_nonneg p r₂)
    (scalarRoot_nonneg p r₁) (le_of_not_gt hle)
  rw [scalarMap, scalarRoot_spec hp (hr₁.trans h.le), scalarMap, scalarRoot_spec hp hr₁] at hmap
  linarith

/-- Strict monotonicity of `scalarRoot p` on `[0, ∞)` for `1 < p`. -/
theorem scalarRoot_strictMonoOn {p : ℝ} (hp : 1 < p) : StrictMonoOn (scalarRoot p) (Set.Ici 0) :=
  fun _ hr₁ _ _ h ↦ scalarRoot_lt_scalarRoot hp hr₁ h

/-- Monotonicity of `scalarRoot p` on `[0, ∞)` for `1 < p`. -/
theorem scalarRoot_monoOn {p : ℝ} (hp : 1 < p) : MonotoneOn (scalarRoot p) (Set.Ici 0) :=
  (scalarRoot_strictMonoOn hp).monotoneOn

/-- Closed-form value `scalarRoot 2 r = r / 2` for `0 ≤ r`. -/
@[simp] theorem scalarRoot_two {r : ℝ} (hr : 0 ≤ r) : scalarRoot 2 r = r / 2 := by
  symm; refine eq_scalarRoot_of_nonneg (by norm_num) (by linarith) ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring

end ScalarReduction

/-! ### Pointwise nonlinear algebraic equation `‖ν‖ ^ (p - 2) • ν + ν = w` -/

section VectorAlgebraicEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit solution operator for the pointwise nonlinear algebraic equation
`‖ν‖ ^ (p - 2) • ν + ν = w`: returns `0` when `w = 0`, and
`((scalarRoot p ‖w‖) ^ (p - 2) + 1)⁻¹ • w` otherwise. -/
def solveAlgVecEq (p : ℝ) (w : E) : E :=
  if ‖w‖ = 0 then 0 else ((scalarRoot p ‖w‖) ^ (p - 2) + 1)⁻¹ • w

/-- Definitional unfolding of `solveAlgVecEq p w`. -/
theorem solveAlgVecEq_def (p : ℝ) (w : E) :
    solveAlgVecEq p w = if ‖w‖ = 0 then 0 else ((scalarRoot p ‖w‖) ^ (p - 2) + 1)⁻¹ • w := by
  rfl

/-- At `w = 0`, `solveAlgVecEq p 0 = 0`. -/
@[simp, grind =] theorem solveAlgVecEq_zero (p : ℝ) : solveAlgVecEq p (0 : E) = 0 := by
  simp [solveAlgVecEq]

/-- At `p = 2`, `solveAlgVecEq 2 w = (2 : ℝ)⁻¹ • w`. -/
@[simp] theorem solveAlgVecEq_two (w : E) : solveAlgVecEq 2 w = (2 : ℝ)⁻¹ • w := by
  by_cases hw : ‖w‖ = 0
  · have hw0 : w = 0 := norm_eq_zero.mp hw; subst hw0; simp
  · simp [solveAlgVecEq, hw]; norm_num

/-- Norm identity `‖solveAlgVecEq p w‖ = scalarRoot p ‖w‖` for `1 < p`. -/
theorem norm_solveAlgVecEq {p : ℝ} (hp : 1 < p) (w : E) :
    ‖solveAlgVecEq p w‖ = scalarRoot p ‖w‖ := by
  by_cases hw : ‖w‖ = 0
  · simp [solveAlgVecEq, hw]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hcoeff_pos : 0 < (scalarRoot p ‖w‖) ^ (p - 2) + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (scalarRoot_nonneg p ‖w‖) _) zero_lt_one
    rw [solveAlgVecEq]; split_ifs
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcoeff_pos.le)]
    conv_lhs => rhs; rw [← scalarRoot_mul_rpow_add_one hp hw_pos.le]
    rw [mul_comm (scalarRoot p ‖w‖), inv_mul_cancel_left₀ hcoeff_pos.ne']

/-- Norm contraction bound `‖solveAlgVecEq p w‖ ≤ ‖w‖` for `1 < p`. -/
theorem norm_solveAlgVecEq_le {p : ℝ} (hp : 1 < p) (w : E) : ‖solveAlgVecEq p w‖ ≤ ‖w‖ :=
  (norm_solveAlgVecEq hp w).symm ▸ scalarRoot_le hp (norm_nonneg w)

/-- Exact characterization of the pointwise nonlinear algebraic equation: for `1 < p` and
`ν, w : E`, `‖ν‖ ^ (p - 2) • ν + ν = w ↔ ν = solveAlgVecEq p w`. -/
theorem pLaplaceVec_add_self_eq_iff {p : ℝ} (hp : 1 < p) {ν w : E} :
    ‖ν‖ ^ (p - 2) • ν + ν = w ↔ ν = solveAlgVecEq p w := by
  constructor
  · intro h
    have hsmul : (‖ν‖ ^ (p - 2) + 1) • ν = w := by simpa [add_smul, one_smul] using h
    have hcoeff_pos : 0 < ‖ν‖ ^ (p - 2) + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg ν) _) zero_lt_one
    by_cases hν : ν = 0
    · subst hν; have hw : w = 0 := by simpa using h.symm
      subst hw; simp
    · have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
      have hnorm_w : ‖w‖ = (‖ν‖ ^ (p - 2) + 1) * ‖ν‖ := by
        rw [← hsmul, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
      have hw_ne : ‖w‖ ≠ 0 := by rw [hnorm_w]; positivity
      have hroot : ‖ν‖ = scalarRoot p ‖w‖ := eq_scalarRoot_of_nonneg hp (norm_nonneg ν)
        (by rw [hnorm_w, mul_comm, mul_rpow_sub_two_add_one hp hν_pos.le, scalarMap])
      rw [solveAlgVecEq]; split_ifs
      · contradiction
      · rw [← hroot, ← hsmul, smul_smul, inv_mul_cancel₀ hcoeff_pos.ne', one_smul]
  · intro h; subst h
    by_cases hw : ‖w‖ = 0
    · have hw0 : w = 0 := norm_eq_zero.mp hw; subst hw0; simp
    · have hcoeff_pos : 0 < (scalarRoot p ‖w‖) ^ (p - 2) + 1 :=
        add_pos_of_nonneg_of_pos (Real.rpow_nonneg (scalarRoot_nonneg p ‖w‖) _) zero_lt_one
      have hsmul : ((scalarRoot p ‖w‖) ^ (p - 2) + 1) • solveAlgVecEq p w = w := by
        rw [solveAlgVecEq]; split_ifs
        rw [smul_smul, mul_inv_cancel₀ hcoeff_pos.ne', one_smul]
      calc ‖solveAlgVecEq p w‖ ^ (p - 2) • solveAlgVecEq p w + solveAlgVecEq p w
          = (‖solveAlgVecEq p w‖ ^ (p - 2) + 1) • solveAlgVecEq p w := by
              rw [add_smul, one_smul]
        _ = w := by rw [norm_solveAlgVecEq hp w, hsmul]

/-- Existence and uniqueness for the pointwise nonlinear algebraic equation when `1 < p`. -/
theorem existsUnique_pLaplaceVec_add_self_eq {p : ℝ} (hp : 1 < p) (w : E) :
    ∃! ν : E, ‖ν‖ ^ (p - 2) • ν + ν = w :=
  ⟨solveAlgVecEq p w, (pLaplaceVec_add_self_eq_iff hp).mpr rfl,
    fun _ hν ↦ (pLaplaceVec_add_self_eq_iff hp).mp hν⟩

/-- Equivalence between `TauCeti.PDE.pLaplaceVec p ν + ν = w` and `ν = solveAlgVecEq p w` on a
real inner product space for `1 < p`. -/
theorem tauCeti_pLaplaceVec_add_self_eq_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {p : ℝ} (hp : 1 < p) {ν w : F} :
    TauCeti.PDE.pLaplaceVec p ν + ν = w ↔ ν = solveAlgVecEq p w := by
  rw [TauCeti.PDE.pLaplaceVec_def]; exact pLaplaceVec_add_self_eq_iff hp

end VectorAlgebraicEquation

/-! ### Bisection solver on `[0, r]` -/

section BisectionSolver

/-- Residual function `f(x) = x ^ (p - 1) + x - r` whose unique nonnegative root is
`scalarRoot p r`. -/
def scalarResidual (p r x : ℝ) : ℝ := x ^ (p - 1) + x - r

/-- Definitional unfolding of `scalarResidual p r x`. -/
theorem scalarResidual_def (p r x : ℝ) : scalarResidual p r x = x ^ (p - 1) + x - r := by rfl

/-- Characterization `scalarResidual p r x = 0 ↔ x ^ (p - 1) + x = r`. -/
theorem scalarResidual_eq_zero_iff (p r x : ℝ) :
    scalarResidual p r x = 0 ↔ x ^ (p - 1) + x = r := sub_eq_zero

/-- One step of the bisection method on an interval `(a, b)` for `scalarResidual p r`. -/
def bisectionStep (p r : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if scalarResidual p r m ≤ 0 then (m, ab.2) else (ab.1, m)

/-- The sequence of bisection intervals `(a_k, b_k)` starting from `(0, r)` for
`x ^ (p - 1) + x - r = 0`. -/
def bisectionInterval (p r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, r)
  | k + 1 => bisectionStep p r (bisectionInterval p r k)

/-- The midpoint `(a_k + b_k) / 2` of the `k`-th bisection interval. -/
def bisectionMidpoint (p r : ℝ) (k : ℕ) : ℝ :=
  ((bisectionInterval p r k).1 + (bisectionInterval p r k).2) / 2

/-- Initial bisection interval `(0, r)`. -/
@[simp] theorem bisectionInterval_zero (p r : ℝ) : bisectionInterval p r 0 = (0, r) := by rfl

/-- Recurrence step for `bisectionInterval`. -/
theorem bisectionInterval_succ (p r : ℝ) (k : ℕ) :
    bisectionInterval p r (k + 1) = bisectionStep p r (bisectionInterval p r k) := by rfl

/-- Exact width-halving identity `b_k - a_k = r / 2 ^ k` for every `k : ℕ`. -/
theorem bisectionInterval_width (p r : ℝ) (k : ℕ) :
    (bisectionInterval p r k).2 - (bisectionInterval p r k).1 = r / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bisectionInterval_succ, bisectionStep]
    split_ifs
    · rw [show (bisectionInterval p r k).2 -
          ((bisectionInterval p r k).1 + (bisectionInterval p r k).2) / 2 =
          ((bisectionInterval p r k).2 - (bisectionInterval p r k).1) / 2 by ring,
        ih, pow_succ, div_div]
    · rw [show ((bisectionInterval p r k).1 + (bisectionInterval p r k).2) / 2 -
          (bisectionInterval p r k).1 =
          ((bisectionInterval p r k).2 - (bisectionInterval p r k).1) / 2 by ring,
        ih, pow_succ, div_div]

private lemma bisectionInterval_invariant {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ (bisectionInterval p r k).1 ∧
      (bisectionInterval p r k).1 ≤ (bisectionInterval p r k).2 ∧
      (bisectionInterval p r k).2 ≤ r ∧
      scalarResidual p r (bisectionInterval p r k).1 ≤ 0 ∧
      0 ≤ scalarResidual p r (bisectionInterval p r k).2 := by
  induction k with
  | zero =>
    refine ⟨le_rfl, hr, le_rfl, ?_, ?_⟩
    · simp [scalarResidual, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), hr]
    · simpa [scalarResidual] using Real.rpow_nonneg hr (p - 1)
  | succ k ih =>
    rcases ih with ⟨ha0, hab, hbr, hres_a, hres_b⟩
    rw [bisectionInterval_succ, bisectionStep]
    set m := ((bisectionInterval p r k).1 + (bisectionInterval p r k).2) / 2
    have hm_ge : (bisectionInterval p r k).1 ≤ m := by dsimp [m]; linarith
    have hm_le : m ≤ (bisectionInterval p r k).2 := by dsimp [m]; linarith
    split_ifs with hres_m
    · exact ⟨ha0.trans hm_ge, hm_le, hbr, hres_m, hres_b⟩
    · exact ⟨ha0, hm_ge, hm_le.trans hbr, hres_a, le_of_not_ge hres_m⟩

/-- Bracket invariance for the bisection solver: `0 ≤ a_k ≤ scalarRoot p r ≤ b_k ≤ r` for all
`k : ℕ` when `1 < p` and `0 ≤ r`. -/
theorem bisectionInterval_bracket {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ (bisectionInterval p r k).1 ∧
      (bisectionInterval p r k).1 ≤ scalarRoot p r ∧
      scalarRoot p r ≤ (bisectionInterval p r k).2 ∧
      (bisectionInterval p r k).2 ≤ r := by
  obtain ⟨ha0, hab, hbr, hres_a, hres_b⟩ := bisectionInterval_invariant hp hr k
  have hroot_res : scalarResidual p r (scalarRoot p r) = 0 := by
    rw [scalarResidual, scalarRoot_spec hp hr, sub_self]
  refine ⟨ha0, ?_, ?_, hbr⟩
  · by_contra hlt
    have hmap := strictMonoOn_scalarMap hp (scalarRoot_nonneg p r) ha0 (lt_of_not_ge hlt)
    have hlt' : scalarResidual p r (scalarRoot p r) <
        scalarResidual p r (bisectionInterval p r k).1 := by
      simpa [scalarResidual, scalarMap] using sub_lt_sub_right hmap r
    linarith
  · by_contra hlt
    have hmap := strictMonoOn_scalarMap hp (ha0.trans hab) (scalarRoot_nonneg p r)
      (lt_of_not_ge hlt)
    have hlt' : scalarResidual p r (bisectionInterval p r k).2 <
        scalarResidual p r (scalarRoot p r) := by
      simpa [scalarResidual, scalarMap] using sub_lt_sub_right hmap r
    linarith

/-- Monotonicity of the left bisection endpoints `(bisectionInterval p r k).1`. -/
theorem bisectionInterval_fst_mono {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Monotone (fun k ↦ (bisectionInterval p r k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hab := (bisectionInterval_invariant hp hr k).2.1
  rw [bisectionInterval_succ, bisectionStep]; split_ifs <;> linarith

/-- Antitonicity of the right bisection endpoints `(bisectionInterval p r k).2`. -/
theorem bisectionInterval_snd_antitone {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Antitone (fun k ↦ (bisectionInterval p r k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hab := (bisectionInterval_invariant hp hr k).2.1
  rw [bisectionInterval_succ, bisectionStep]; split_ifs <;> linarith

/-- Quantitative error bound `|a_k - scalarRoot p r| ≤ r / 2 ^ k` for the left bisection
endpoint. -/
theorem abs_bisectionInterval_fst_sub_scalarRoot_le {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r)
    (k : ℕ) : |(bisectionInterval p r k).1 - scalarRoot p r| ≤ r / 2 ^ k := by
  obtain ⟨_, ha_le, hle_b, _⟩ := bisectionInterval_bracket hp hr k
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha_le), ← bisectionInterval_width p r k]; linarith

/-- Quantitative error bound `|b_k - scalarRoot p r| ≤ r / 2 ^ k` for the right bisection
endpoint. -/
theorem abs_bisectionInterval_snd_sub_scalarRoot_le {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r)
    (k : ℕ) : |(bisectionInterval p r k).2 - scalarRoot p r| ≤ r / 2 ^ k := by
  obtain ⟨_, ha_le, hle_b, _⟩ := bisectionInterval_bracket hp hr k
  rw [abs_of_nonneg (sub_nonneg.mpr hle_b), ← bisectionInterval_width p r k]; linarith

/-- Quantitative error bound `|bisectionMidpoint p r k - scalarRoot p r| ≤ r / 2 ^ (k + 1)` for
the midpoint approximation. -/
theorem abs_bisectionMidpoint_sub_scalarRoot_le {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (k : ℕ) :
    |bisectionMidpoint p r k - scalarRoot p r| ≤ r / 2 ^ (k + 1) := by
  obtain ⟨_, ha_le, hle_b, _⟩ := bisectionInterval_bracket hp hr k
  have hhalf : ((bisectionInterval p r k).2 - (bisectionInterval p r k).1) / 2 =
      r / 2 ^ (k + 1) := by
    rw [bisectionInterval_width p r k, pow_succ, div_div]
  rw [bisectionMidpoint]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_div_two_pow_zero (r : ℝ) :
    Tendsto (fun k : ℕ ↦ r / 2 ^ k) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, one_div, inv_pow] using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))

/-- Convergence of the left bisection endpoints `(bisectionInterval p r k).1` to
`scalarRoot p r`. -/
theorem tendsto_bisectionInterval_fst {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Tendsto (fun k ↦ (bisectionInterval p r k).1) atTop (𝓝 (scalarRoot p r)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
    simpa only [Real.norm_eq_abs] using abs_bisectionInterval_fst_sub_scalarRoot_le hp hr k)
    (tendsto_div_two_pow_zero r)

/-- Convergence of the right bisection endpoints `(bisectionInterval p r k).2` to
`scalarRoot p r`. -/
theorem tendsto_bisectionInterval_snd {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Tendsto (fun k ↦ (bisectionInterval p r k).2) atTop (𝓝 (scalarRoot p r)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
    simpa only [Real.norm_eq_abs] using abs_bisectionInterval_snd_sub_scalarRoot_le hp hr k)
    (tendsto_div_two_pow_zero r)

/-- Convergence of the bisection midpoints `bisectionMidpoint p r k` to `scalarRoot p r`. -/
theorem tendsto_bisectionMidpoint {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Tendsto (bisectionMidpoint p r) atTop (𝓝 (scalarRoot p r)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      abs_bisectionMidpoint_sub_scalarRoot_le hp hr k)
    ((tendsto_div_two_pow_zero r).comp (tendsto_add_atTop_nat 1))

end BisectionSolver

/-! ### Continuous decomposition–coordination iteration -/

section DecompCoordIteration

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E}

/-- Weak formulation of the linear Poisson step `-Δ u = ∇ · (η - ν_prev) + f` with homogeneous
Dirichlet condition `u ∈ W^{1,2}_0(Ω, m)`:
`∫_Ω ⟪∇ u, ∇ w⟫ = ∫_Ω f * w - ∫_Ω ⟪η - ν_prev, ∇ w⟫` for every `w ∈ W^{1,2}_0(Ω, m)`. -/
def IsWeakPoissonStep (f : Lp ℝ 2 (m.restrict Ω)) (η ν_prev : Lp E 2 (m.restrict Ω))
    (u : W1p0 m Ω 2) : Prop :=
  ∀ w : W1p0 m Ω 2,
    ∫ x in Ω, ⟪W1p.gradient (u : W1p m Ω 2) x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m =
      ∫ x in Ω, f x * W1p.value (w : W1p m Ω 2) x ∂m -
        ∫ x in Ω, ⟪η x - ν_prev x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m

/-- Definitional unfolding of `IsWeakPoissonStep f η ν_prev u`. -/
theorem isWeakPoissonStep_def (f : Lp ℝ 2 (m.restrict Ω)) (η ν_prev : Lp E 2 (m.restrict Ω))
    (u : W1p0 m Ω 2) :
    IsWeakPoissonStep f η ν_prev u ↔
      ∀ w : W1p0 m Ω 2,
        ∫ x in Ω, ⟪W1p.gradient (u : W1p m Ω 2) x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m =
          ∫ x in Ω, f x * W1p.value (w : W1p m Ω 2) x ∂m -
            ∫ x in Ω, ⟪η x - ν_prev x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m := by rfl

/-- Equivalence characterizing `IsWeakPoissonStep f η ν_prev u` in terms of `L^2(Ω)` inner
products. -/
theorem isWeakPoissonStep_iff_inner {f : Lp ℝ 2 (m.restrict Ω)}
    {η ν_prev : Lp E 2 (m.restrict Ω)} {u : W1p0 m Ω 2} :
    IsWeakPoissonStep f η ν_prev u ↔
      ∀ w : W1p0 m Ω 2,
        ⟪W1p.gradient (u : W1p m Ω 2), W1p.gradient (w : W1p m Ω 2)⟫_ℝ =
          ⟪f, W1p.value (w : W1p m Ω 2)⟫_ℝ - ⟪η - ν_prev, W1p.gradient (w : W1p m Ω 2)⟫_ℝ := by
  rw [isWeakPoissonStep_def]; refine forall_congr' fun w ↦ ?_
  have h1 : ⟪W1p.gradient (u : W1p m Ω 2), W1p.gradient (w : W1p m Ω 2)⟫_ℝ =
      ∫ x in Ω, ⟪W1p.gradient (u : W1p m Ω 2) x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m :=
    L2.inner_def _ _
  have h2 : ⟪f, W1p.value (w : W1p m Ω 2)⟫_ℝ =
      ∫ x in Ω, f x * W1p.value (w : W1p m Ω 2) x ∂m := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  have h3 : ⟪η - ν_prev, W1p.gradient (w : W1p m Ω 2)⟫_ℝ =
      ∫ x in Ω, ⟪η x - ν_prev x, W1p.gradient (w : W1p m Ω 2) x⟫_ℝ ∂m := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub η ν_prev] with x hx; rw [hx, Pi.sub_apply, real_inner_comm]
  rw [h1, h2, h3]

/-- Uniqueness of the weak gradient for solutions of `IsWeakPoissonStep f η ν_prev`. -/
theorem IsWeakPoissonStep.gradient_eq {f : Lp ℝ 2 (m.restrict Ω)}
    {η ν_prev : Lp E 2 (m.restrict Ω)} {u₁ u₂ : W1p0 m Ω 2}
    (h₁ : IsWeakPoissonStep f η ν_prev u₁) (h₂ : IsWeakPoissonStep f η ν_prev u₂) :
    W1p.gradient (u₁ : W1p m Ω 2) = W1p.gradient (u₂ : W1p m Ω 2) := by
  rw [isWeakPoissonStep_iff_inner] at h₁ h₂
  set w : W1p0 m Ω 2 := u₁ - u₂
  have hdiff := congrArg₂ (· - ·) (h₁ w) (h₂ w)
  have hgrad_w : W1p.gradient (w : W1p m Ω 2) =
      W1p.gradient (u₁ : W1p m Ω 2) - W1p.gradient (u₂ : W1p m Ω 2) :=
    W1p.gradient_sub _ _
  rw [hgrad_w] at hdiff
  have hzero : ‖W1p.gradient (w : W1p m Ω 2)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hgrad_w, inner_sub_left]; linarith
  exact sub_eq_zero.mp (hgrad_w ▸ norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- The continuous decomposition–coordination iteration on `W^{1,2}_0(Ω, m)` and `L^2(Ω, m; E)`.
-/
def IsDecompCoordIter (p : E → ℝ) (f : Lp ℝ 2 (m.restrict Ω))
    (u : ℕ → W1p0 m Ω 2) (ν η : ℕ → Lp E 2 (m.restrict Ω)) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsWeakPoissonStep f (η n) (ν (n - 1)) (u n) ∧
    (∀ᵐ x ∂m.restrict Ω,
      ‖ν n x‖ ^ (p x - 2) • ν n x + ν n x = η n x + W1p.gradient (u n : W1p m Ω 2) x) ∧
    η (n + 1) = η n + W1p.gradient (u n : W1p m Ω 2) - ν n

/-- Definitional unfolding of `IsDecompCoordIter`. -/
theorem isDecompCoordIter_def (p : E → ℝ) (f : Lp ℝ 2 (m.restrict Ω))
    (u : ℕ → W1p0 m Ω 2) (ν η : ℕ → Lp E 2 (m.restrict Ω)) :
    IsDecompCoordIter p f u ν η ↔
      ∀ n : ℕ, 1 ≤ n →
        IsWeakPoissonStep f (η n) (ν (n - 1)) (u n) ∧
        (∀ᵐ x ∂m.restrict Ω,
          ‖ν n x‖ ^ (p x - 2) • ν n x + ν n x = η n x + W1p.gradient (u n : W1p m Ω 2) x) ∧
        η (n + 1) = η n + W1p.gradient (u n : W1p m Ω 2) - ν n := by rfl

/-- Projection to the linear Poisson PDE step at iteration `n ≥ 1`. -/
theorem IsDecompCoordIter.poissonStep {p : E → ℝ} {f : Lp ℝ 2 (m.restrict Ω)}
    {u : ℕ → W1p0 m Ω 2} {ν η : ℕ → Lp E 2 (m.restrict Ω)}
    (h : IsDecompCoordIter p f u ν η) {n : ℕ} (hn : 1 ≤ n) :
    IsWeakPoissonStep f (η n) (ν (n - 1)) (u n) := (h n hn).1

/-- Projection to the pointwise almost-everywhere algebraic equation at iteration `n ≥ 1`. -/
theorem IsDecompCoordIter.nu_ae {p : E → ℝ} {f : Lp ℝ 2 (m.restrict Ω)}
    {u : ℕ → W1p0 m Ω 2} {ν η : ℕ → Lp E 2 (m.restrict Ω)}
    (h : IsDecompCoordIter p f u ν η) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂m.restrict Ω,
      ‖ν n x‖ ^ (p x - 2) • ν n x + ν n x = η n x + W1p.gradient (u n : W1p m Ω 2) x :=
  (h n hn).2.1

/-- Projection to the multiplier update in `L^2(Ω)` at iteration `n ≥ 1`. -/
theorem IsDecompCoordIter.eta_eq {p : E → ℝ} {f : Lp ℝ 2 (m.restrict Ω)}
    {u : ℕ → W1p0 m Ω 2} {ν η : ℕ → Lp E 2 (m.restrict Ω)}
    (h : IsDecompCoordIter p f u ν η) {n : ℕ} (hn : 1 ≤ n) :
    η (n + 1) = η n + W1p.gradient (u n : W1p m Ω 2) - ν n := (h n hn).2.2

/-- Almost-everywhere pointwise multiplier update `η (n + 1) x = η n x + ∇ u n x - ν n x`. -/
theorem IsDecompCoordIter.eta_ae {p : E → ℝ} {f : Lp ℝ 2 (m.restrict Ω)}
    {u : ℕ → W1p0 m Ω 2} {ν η : ℕ → Lp E 2 (m.restrict Ω)}
    (h : IsDecompCoordIter p f u ν η) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂m.restrict Ω,
      η (n + 1) x = η n x + W1p.gradient (u n : W1p m Ω 2) x - ν n x := by
  filter_upwards [Lp.coeFn_add (η n) (W1p.gradient (u n : W1p m Ω 2)),
    Lp.coeFn_sub (η n + W1p.gradient (u n : W1p m Ω 2)) (ν n)] with x hadd hsub
  rw [h.eta_eq hn, hsub, Pi.sub_apply, hadd, Pi.add_apply]

/-- When `1 < p x` almost everywhere on `Ω`, `ν n` coincides almost everywhere with
`solveAlgVecEq (p x) (η n x + ∇ u n x)`. -/
theorem IsDecompCoordIter.nu_ae_eq_solveAlgVecEq {p : E → ℝ} (hp : ∀ᵐ x ∂m.restrict Ω, 1 < p x)
    {f : Lp ℝ 2 (m.restrict Ω)} {u : ℕ → W1p0 m Ω 2} {ν η : ℕ → Lp E 2 (m.restrict Ω)}
    (h : IsDecompCoordIter p f u ν η) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂m.restrict Ω,
      ν n x = solveAlgVecEq (p x) (η n x + W1p.gradient (u n : W1p m Ω 2) x) :=
  (hp.and (h.nu_ae hn)).mono fun _ ⟨hpx, hnu⟩ ↦ (pLaplaceVec_add_self_eq_iff hpx).mp hnu

end DecompCoordIteration

/-! ### Explicit non-vacuity benchmarks and planar PDE witness -/

section NonVacuity

private lemma norm_vec2_six_zero : ‖(!₂[(6 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 6 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_zero]
  rw [show (6 : ℝ) ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Explicit scalar benchmark: `scalarRoot 3 6 = 2` (since `2 ^ 2 + 2 = 6`). -/
theorem scalarRoot_three_six : scalarRoot 3 6 = 2 :=
  (eq_scalarRoot_of_nonneg (by norm_num) (by norm_num) (by norm_num)).symm

/-- Explicit 2D vector benchmark: `solveAlgVecEq 3 (6, 0) = (2, 0)`. -/
theorem solveAlgVecEq_three_six :
    solveAlgVecEq 3 (!₂[(6 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = !₂[(2 : ℝ), 0] := by
  rw [solveAlgVecEq, norm_vec2_six_zero, scalarRoot_three_six]
  split_ifs with h0
  · norm_num at h0
  · ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change ((2 : ℝ) ^ ((3 : ℝ) - 2) + 1)⁻¹ * (6 : ℝ) = 2; norm_num
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change ((2 : ℝ) ^ ((3 : ℝ) - 2) + 1)⁻¹ * (0 : ℝ) = 0; norm_num

/-- Direct check that `(2, 0) : ℝ²` solves `‖ν‖ ^ (3 - 2) • ν + ν = (6, 0)`. -/
theorem vecEq_three_six_check :
    ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ ((3 : ℝ) - 2) •
        (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
      !₂[(2 : ℝ), 0] = !₂[(6 : ℝ), 0] := by
  rw [← solveAlgVecEq_three_six]
  exact (pLaplaceVec_add_self_eq_iff (by norm_num : (1 : ℝ) < 3)).mpr rfl

/-- Explicit counterexample to the mis-exponentiated formula `w / (t ^ (p - 1) + 1)` at
`p = 3` and `w = (6, 0)`: using exponent `p - 1` instead of `p - 2` yields `(6 / 5, 0)` instead
of the unique solution `(2, 0)` of `‖ν‖ ^ (p - 2) • ν + ν = w`. -/
theorem erratum_line167_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := !₂[6, 0]
    let ν_bad := ((scalarRoot 3 ‖w‖) ^ ((3 : ℝ) - 1) + 1)⁻¹ • w
    ‖ν_bad‖ ^ ((3 : ℝ) - 2) • ν_bad + ν_bad ≠ w := by
  intro w ν_bad h
  have hsol : ν_bad = solveAlgVecEq 3 w :=
    (pLaplaceVec_add_self_eq_iff (by norm_num : (1 : ℝ) < 3)).mp h
  have hbad0 : ν_bad 0 = (6 : ℝ) / 5 := by
    dsimp [ν_bad, w]; rw [norm_vec2_six_zero, scalarRoot_three_six]
    change ((2 : ℝ) ^ ((3 : ℝ) - 1) + 1)⁻¹ * (6 : ℝ) = 6 / 5; norm_num
  have hgood0 : solveAlgVecEq 3 w 0 = 2 := by dsimp [w]; rw [solveAlgVecEq_three_six]; rfl
  have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsol; linarith

/-- The open unit disk `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitDisk : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

private def diskBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def diskTest : 𝓓(unitDisk, ℝ) :=
  ⟨diskBump, diskBump.contDiff, diskBump.hasCompactSupport, by
    rw [diskBump.tsupport_eq]; exact closedBall_subset_ball (by dsimp [diskBump]; norm_num)⟩

private def diskBumpW1p0 : W1p0 volume unitDisk 2 :=
  ⟨W1p.ofTestFunctionₗ volume unitDisk 2 diskTest,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule diskTest⟩

private lemma diskBump_grad_contDiff :
    ContDiff ℝ 1 (_root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
    (diskTest.contDiff.fderiv_right (by simp))

private lemma diskBump_support_grad_subset :
    Function.support (_root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
      tsupport (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro x hx; by_contra hnot
  have hzero : ∀ᶠ y in 𝓝 x, (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 :=
    Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hf0 : fderiv ℝ (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
    (Filter.EventuallyEq.fderiv_eq hzero).trans (fderiv_const_apply 0)
  exact hx (by simp [_root_.gradient, hf0])

private lemma norm_vec2_one_zero : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, abs_one, abs_zero]
  norm_num

private lemma diskBump_val_zero : (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) 0 = 1 :=
  diskBump.one_of_mem_closedBall (mem_closedBall_self (by dsimp [diskBump]; norm_num))

private lemma diskBump_val_far : (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) (!₂[1, 0]) = 0 :=
  image_eq_zero_of_notMem_tsupport fun ht ↦ by
    have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 :=
      diskTest.tsupport_subset ht
    rw [mem_ball_zero_iff, norm_vec2_one_zero] at hmem; exact (lt_irrefl (1 : ℝ) hmem).elim

private lemma diskBump_grad_ne_zero : W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2) ≠ 0 := by
  intro h0
  have hae : ∀ᵐ x ∂volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
    have h1 : W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2) =ᵐ[volume.restrict unitDisk]
        _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      change W1p.gradient (W1p.ofTestFunctionₗ volume unitDisk 2 diskTest) =ᵐ[_] _
      rw [W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 diskTest
    exact h1.symm.trans (h0 ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _)
  have hconst_grad : ∀ x ∈ (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x hx ↦ by
    by_contra hne
    have hopen : IsOpen {y ∈ (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) |
        _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) y ≠ 0} :=
      unitDisk.isOpen.inter (isOpen_ne.preimage diskBump_grad_contDiff.continuous)
    have hpos_m : volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))
        {y ∈ (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) |
          _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) y ≠ 0} ≠ 0 := by
      rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr (Set.sep_subset _ _)]
      exact (hopen.measure_pos volume ⟨x, hx, hne⟩).ne'
    exact hpos_m (measure_mono_null (fun _ ⟨_, hy⟩ ↦ hy) (ae_iff.mp hae))
  have hfd0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x ↦ by
    by_cases hx : x ∈ (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))
    · have hg0 := hconst_grad x hx; rw [_root_.gradient] at hg0
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.injective
        (by simpa using hg0)
    · have hzero_nhds : ∀ᶠ y in 𝓝 x, (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 :=
        Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds
          fun ht ↦ hx (diskTest.tsupport_subset ht)) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact (Filter.EventuallyEq.fderiv_eq hzero_nhds).trans (fderiv_const_apply 0)
  have hcontra := is_const_of_fderiv_eq_zero (diskTest.contDiff.differentiable (by simp)) hfd0
    0 (!₂[1, 0])
  rw [diskBump_val_zero, diskBump_val_far] at hcontra; exact one_ne_zero hcontra

private abbrev e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ i
private abbrev DiskLp (α : Type*) [NormedAddCommGroup α] :=
  Lp α 2 (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))))

private def witnessGrad := _root_.gradient (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ)
private def witnessF (x : EuclideanSpace ℝ (Fin 2)) := ‖witnessGrad x‖ ^ 2 • witnessGrad x

private lemma witnessF_contDiff : ContDiff ℝ 1 witnessF := by
  have hsq := diskBump_grad_contDiff.inner ℝ diskBump_grad_contDiff
  have hfun : witnessF = fun x ↦ ⟪witnessGrad x, witnessGrad x⟫_ℝ • witnessGrad x :=
    funext fun x ↦ by simp [witnessF]
  rw [hfun]; exact hsq.smul diskBump_grad_contDiff

private lemma witnessF_supp_sub :
    Function.support witnessF ⊆ tsupport (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  fun _ hx ↦ diskBump_support_grad_subset fun hg0 ↦ hx (by simp [witnessF, witnessGrad, hg0])

private def witnessDivF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  - ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)

private lemma witnessComp_contDiff (i : Fin 2) :
    ContDiff ℝ 1 (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
  have hfun : (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) = fun y ↦ innerSL ℝ (e2 i) (witnessF y) :=
    funext fun y ↦ by simp [innerSL_apply_apply, real_inner_comm]
  rw [hfun]; exact (innerSL ℝ (e2 i)).contDiff.comp witnessF_contDiff

private lemma witnessComp_supp_sub (i : Fin 2) :
    Function.support (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) ⊆
      tsupport (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ) := fun _ hx ↦
  witnessF_supp_sub fun hFx ↦ hx (by simp [hFx])

private lemma witnessComp_hasCompactSupport (i : Fin 2) :
    HasCompactSupport (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact diskTest.hasCompactSupport (witnessComp_supp_sub i)

private lemma witnessDivF_continuous : Continuous witnessDivF := by
  refine continuous_neg.comp ?_
  have hfun : (fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) =
      fun x ↦ fderiv ℝ (fun y ↦ ⟪witnessF y, e2 0⟫_ℝ) x (e2 0) +
        fderiv ℝ (fun y ↦ ⟪witnessF y, e2 1⟫_ℝ) x (e2 1) := funext fun _ ↦ Fin.sum_univ_two _
  change Continuous (fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i))
  rw [hfun]
  exact (((witnessComp_contDiff 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (((witnessComp_contDiff 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma witnessDivF_hasCompactSupport : HasCompactSupport witnessDivF :=
  HasCompactSupport.of_support_subset_isCompact diskTest.hasCompactSupport fun x hx ↦ by
    by_contra hnot
    have h0 : ∀ i : Fin 2, ∀ᶠ y in 𝓝 x, ⟪witnessF y, e2 i⟫_ℝ = 0 := fun i ↦
      Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
        fun y hy ↦ by
          simp [show witnessF y = 0 from by_contra fun hne ↦ hy (witnessF_supp_sub hne)]
    have hsum0 : ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(Filter.EventuallyEq.fderiv_eq (h0 i)).trans (fderiv_const_apply 0)]; rfl
    exact hx (by rw [witnessDivF, hsum0, neg_zero])

private lemma witnessComp_lipschitz (i : Fin 2) :
    ∃ L : NNReal, LipschitzWith L (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
  let g := fun y ↦ ⟪witnessF y, e2 i⟫_ℝ
  obtain ⟨C, hC⟩ := diskTest.hasCompactSupport.exists_bound_of_continuousOn
    ((witnessComp_contDiff i).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max C 0, le_max_right C 0⟩,
    lipschitzWith_of_nnNorm_fderiv_le ((witnessComp_contDiff i).differentiable one_ne_zero) ?_⟩
  intro x; change ‖fderiv ℝ g x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport (diskTest : EuclideanSpace ℝ (Fin 2) → ℝ)
  · exact (hC x hx).trans (le_max_left C 0)
  · have h0 : ∀ᶠ y in 𝓝 x, g y = 0 :=
      Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hx)
        fun y hy ↦ by
          have hy0 : witnessF y = 0 := by by_contra hne; exact hy (witnessF_supp_sub hne)
          simp [g, hy0]
    rw [(Filter.EventuallyEq.fderiv_eq h0).trans (fderiv_const_apply 0), norm_zero]
    exact le_max_right C 0

private lemma witness_ibp_comp (i : Fin 2) (w : W1p0 volume unitDisk 2) :
    ∫ x in unitDisk, ⟪witnessF x, e2 i⟫_ℝ * ⟪W1p.gradient (w : W1p volume unitDisk 2) x, e2 i⟫_ℝ
        ∂volume =
      ∫ x in unitDisk, -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) *
        W1p.value (w : W1p volume unitDisk 2) x ∂volume := by
  obtain ⟨L, hlip⟩ := witnessComp_lipschitz i
  have hts : tsupport (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) ⊆ unitDisk :=
    (closure_minimal (witnessComp_supp_sub i) (isClosed_tsupport _)).trans diskTest.tsupport_subset
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (ENNReal.ofNat_ne_top)
    (w : W1p volume unitDisk 2) hlip (witnessComp_hasCompactSupport i) hts (e2 i)
  have hld : ∀ x, lineDeriv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) =
      fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) := fun x ↦
    ((witnessComp_contDiff i).differentiable one_ne_zero x).lineDeriv_eq_fderiv
  simp_rw [hld] at hibp
  have hibp2 := congrArg Neg.neg hibp; rw [neg_neg] at hibp2; rw [← hibp2, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)

private lemma witness_ibp_pair (w : W1p0 volume unitDisk 2) :
    ∫ x in unitDisk, ⟪witnessF x, W1p.gradient (w : W1p volume unitDisk 2) x⟫_ℝ ∂volume =
      ∫ x in unitDisk, witnessDivF x * W1p.value (w : W1p volume unitDisk 2) x ∂volume := by
  set gw := W1p.gradient (w : W1p volume unitDisk 2)
  set vw := W1p.value (w : W1p volume unitDisk 2)
  have hsum_F : (fun x ↦ ⟪witnessF x, gw x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 2, ⟪witnessF x, e2 i⟫_ℝ * ⟪gw x, e2 i⟫_ℝ := by
    ext x; rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (witnessF x) (gw x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e2, real_inner_comm]
  have hsum_f : (fun x ↦ witnessDivF x * vw x) =
      fun x ↦ ∑ i : Fin 2, -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) * vw x := by
    ext x; dsimp [witnessDivF]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 : ∀ i : Fin 2, Integrable
      (fun x ↦ ⟪witnessF x, e2 i⟫_ℝ * ⟪gw x, e2 i⟫_ℝ) (volume.restrict unitDisk) := fun i ↦
    W1p.integrable_mul_inner_gradient (w : W1p volume unitDisk 2)
      (witnessComp_contDiff i).continuous (witnessComp_hasCompactSupport i) (e2 i)
  have hint2 : ∀ i : Fin 2, Integrable
      (fun x ↦ -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) * vw x)
      (volume.restrict unitDisk) := fun i ↦ by
    obtain ⟨L, hlip⟩ := witnessComp_lipschitz i
    have hld : (fun x ↦ -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) * vw x) =
        fun x ↦ -(lineDeriv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) * vw x) := by
      ext x
      rw [((witnessComp_contDiff i).differentiable one_ne_zero x).lineDeriv_eq_fderiv, neg_mul]
    rw [hld]; exact (W1p.integrable_lineDeriv_mul_value (w : W1p volume unitDisk 2)
      hlip (witnessComp_hasCompactSupport i) (e2 i)).neg
  rw [hsum_F, hsum_f, integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i]
  exact Finset.sum_congr rfl fun i _ ↦ witness_ibp_comp i w

private lemma witness_grad_ae :
    W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2) =ᵐ[volume.restrict unitDisk]
      witnessGrad := by
  change W1p.gradient (W1p.ofTestFunctionₗ volume unitDisk 2 diskTest) =ᵐ[_] witnessGrad
  rw [W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 diskTest

private lemma witness_grad_eq_zero_contra
    (hg0 : ∀ᵐ x ∂volume.restrict unitDisk, witnessGrad x = 0) : False := by
  apply diskBump_grad_ne_zero; apply Lp.ext
  filter_upwards [witness_grad_ae, hg0, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
    (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))))] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

private lemma witness_div_pair_ne_zero :
    ∫ x in unitDisk, witnessDivF x * W1p.value (diskBumpW1p0 : W1p volume unitDisk 2) x ∂volume ≠
      0 := by
  intro hzero
  have hint_eq : ∫ x in unitDisk, ‖witnessGrad x‖ ^ 4 ∂volume =
      ∫ x in unitDisk,
        ⟪witnessF x, W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2) x⟫_ℝ ∂volume := by
    refine integral_congr_ae (witness_grad_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, witnessF, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hg_comp : HasCompactSupport (fun x ↦ ‖witnessGrad x‖ ^ 4) :=
    HasCompactSupport.of_support_subset_isCompact diskTest.hasCompactSupport fun _ hx ↦
      diskBump_support_grad_subset fun hg0 ↦ hx (by simp [witnessGrad, hg0])
  have hint_g : Integrable (fun x ↦ ‖witnessGrad x‖ ^ 4) (volume.restrict unitDisk) :=
    ((diskBump_grad_contDiff.continuous.norm.pow 4).integrable_of_hasCompactSupport
      hg_comp).restrict
  have hpow_ae : (fun x ↦ ‖witnessGrad x‖ ^ 4) =ᵐ[volume.restrict unitDisk] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hint_g).mp
      (by rw [hint_eq, witness_ibp_pair, hzero])
  exact witness_grad_eq_zero_contra
    (hpow_ae.mono fun _ hx ↦ norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx))

private lemma witnessDivF_memLp : MemLp witnessDivF 2 (volume.restrict unitDisk) :=
  (witnessDivF_continuous.memLp_of_hasCompactSupport witnessDivF_hasCompactSupport).restrict _

private lemma witnessF_memLp : MemLp witnessF 2 (volume.restrict unitDisk) :=
  (witnessF_contDiff.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact diskTest.hasCompactSupport
      witnessF_supp_sub)).restrict _

private def witnessF_Lp : DiskLp (EuclideanSpace ℝ (Fin 2)) := witnessF_memLp.toLp witnessF
private def witnessDivF_Lp : DiskLp ℝ := witnessDivF_memLp.toLp witnessDivF

private lemma witnessF_Lp_ae :
    (witnessF_Lp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict unitDisk]
      witnessF := witnessF_memLp.coeFn_toLp

private lemma witnessDivF_Lp_ae :
    (witnessDivF_Lp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitDisk] witnessDivF :=
  witnessDivF_memLp.coeFn_toLp

private lemma witness_inner_F (w : W1p0 volume unitDisk 2) :
    ⟪witnessF_Lp, W1p.gradient (w : W1p volume unitDisk 2)⟫_ℝ =
      ∫ x in unitDisk, ⟪witnessF x, W1p.gradient (w : W1p volume unitDisk 2) x⟫_ℝ ∂volume := by
  rw [L2.inner_def]; refine integral_congr_ae (witnessF_Lp_ae.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, real_inner_comm]

private lemma witness_inner_div (w : W1p0 volume unitDisk 2) :
    ⟪witnessDivF_Lp, W1p.value (w : W1p volume unitDisk 2)⟫_ℝ =
      ∫ x in unitDisk, witnessDivF x * W1p.value (w : W1p volume unitDisk 2) x ∂volume := by
  rw [L2.inner_def]; refine integral_congr_ae (witnessDivF_Lp_ae.mono fun x hx ↦ ?_)
  dsimp only; simp [hx]; ring

private lemma witness_stationary_poisson :
    IsWeakPoissonStep witnessDivF_Lp witnessF_Lp
      (W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2)) diskBumpW1p0 := by
  rw [isWeakPoissonStep_iff_inner]; intro w
  have hfe : ⟪witnessF_Lp, W1p.gradient (w : W1p volume unitDisk 2)⟫_ℝ =
      ⟪witnessDivF_Lp, W1p.value (w : W1p volume unitDisk 2)⟫_ℝ :=
    (witness_inner_F w).trans ((witness_ibp_pair w).trans (witness_inner_div w).symm)
  rw [inner_sub_left, hfe]; ring

private lemma witness_stationary :
    IsDecompCoordIter (m := volume) (Ω := unitDisk) (fun _ ↦ (4 : ℝ)) witnessDivF_Lp
      (fun _ ↦ diskBumpW1p0) (fun _ ↦ W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2))
      (fun _ ↦ witnessF_Lp) := by
  intro _ _; refine ⟨witness_stationary_poisson, ?_, ?_⟩
  · filter_upwards [witness_grad_ae, witnessF_Lp_ae] with x h1 h2
    rw [h1, h2, witnessF, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]
  · abel

private lemma witness_zero_not_iter :
    ¬ IsDecompCoordIter (m := volume) (Ω := unitDisk) (fun _ ↦ (4 : ℝ)) witnessDivF_Lp
        (fun _ ↦ (0 : W1p0 volume unitDisk 2))
        (fun _ ↦ (0 : DiskLp (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ (0 : DiskLp (EuclideanSpace ℝ (Fin 2)))) := by
  intro hzero; have hp := hzero.poissonStep le_rfl; rw [isWeakPoissonStep_iff_inner] at hp
  specialize hp diskBumpW1p0
  have h0g : W1p.gradient ((0 : W1p0 volume unitDisk 2) : W1p volume unitDisk 2) = 0 := by
    rw [Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
  rw [h0g, inner_zero_left, sub_zero, inner_zero_left, sub_zero,
    witness_inner_div diskBumpW1p0] at hp
  exact witness_div_pair_ne_zero hp.symm

/-- Non-vacuity and separation witness for `IsDecompCoordIter` on the open unit disk in `ℝ²`
with exponent `p = 4`: there exist nonzero `f, u, ν, η` giving a stationary solution of
`IsDecompCoordIter`, while `(0, 0, 0)` fails to satisfy `IsDecompCoordIter` for the same `f`.
-/
theorem exists_decompCoordIter_witness_unitDisk :
    ∃ (f : Lp ℝ 2 (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))))
      (u : W1p0 volume unitDisk 2)
      (ν η : Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))))),
      f ≠ 0 ∧ u ≠ 0 ∧ ν ≠ 0 ∧ η ≠ 0 ∧
      IsDecompCoordIter (m := volume) (Ω := unitDisk) (fun _ ↦ (4 : ℝ)) f
        (fun _ ↦ u) (fun _ ↦ ν) (fun _ ↦ η) ∧
      ¬ IsDecompCoordIter (m := volume) (Ω := unitDisk) (fun _ ↦ (4 : ℝ)) f
          (fun _ ↦ (0 : W1p0 volume unitDisk 2))
          (fun _ ↦ (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
            (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))))))
          (fun _ ↦ (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
            (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))))) := by
  have hu_ne : diskBumpW1p0 ≠ 0 := fun hu0 ↦ diskBump_grad_ne_zero <| by
    rw [hu0, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
  have hη_ne : witnessF_Lp ≠ 0 := fun hη0 ↦ by
    have hF0 : ∀ᵐ x ∂volume.restrict unitDisk, witnessF x = 0 := by
      filter_upwards [witnessF_Lp_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2))))] with x h1 h2
      rw [← h1, hη0, h2]; rfl
    refine witness_grad_eq_zero_contra (hF0.mono fun x hx ↦ ?_)
    have hnorm0 : ‖witnessGrad x‖ ^ 3 = 0 := by
      have := congrArg norm hx
      rw [witnessF, norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_zero] at this; linarith
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm0)
  have hf_ne : witnessDivF_Lp ≠ 0 := fun hf0 ↦ witness_div_pair_ne_zero <| by
    have hR := (witness_inner_div diskBumpW1p0).symm
    rw [hf0, inner_zero_left] at hR; exact hR
  exact ⟨witnessDivF_Lp, diskBumpW1p0, W1p.gradient (diskBumpW1p0 : W1p volume unitDisk 2),
    witnessF_Lp, hf_ne, hu_ne, diskBump_grad_ne_zero, hη_ne,
    witness_stationary, witness_zero_not_iter⟩

end NonVacuity

end Papers.arxiv_2204_08054
