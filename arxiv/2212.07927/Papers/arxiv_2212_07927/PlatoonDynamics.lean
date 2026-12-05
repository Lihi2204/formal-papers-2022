/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Papers.arxiv_2212_07927.ContractionISS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Platoon Dynamics, Singular Perturbation Reformulation, and Slow-Layer Contractivity

Formalizes Section 3 and the slow-subsystem analysis of Section 4 in Wu, Zhang, and Dimarogonas
(`arXiv:2212.07927v1`): the `(n + 1)`-vehicle longitudinal platoon model, distributed nonlinear
control protocol with communication range `r`, contraction conditions on the formation maps `d_i`,
time-scale decomposition into the `(x, y)` singularly perturbed coordinates, and the `ℓ^∞` matrix
measure bound `μ_∞(J(x)) ≤ -η₁` for the reduced slow subsystem.

## Main declarations

* `nextCoord`, `dEval`, `dPartial₁`, `dPartial₂`: spacing-neighbor lookup and partial derivatives
  of the formation mappings `d_i`.
* `IsContractiveFormation`: conditions `\eqref{eq:cntj}`--`\eqref{eq:cntj1}`, equilibrium
  vanishing `d_i(e_i, e_{i+1}) = 0`, and `C^1` regularity.
* `spacing`, `controlAccel`, `zCoord`, `hMap`, `yCoord`, `fVec`, `matG`, `matA`: platoon state
  variables, distributed control law `\eqref{eq:placon}`, and singular-perturbation coordinates.
* `jacobianF`, `jacobianH`, `hasFDerivAt_fVec`, `hasFDerivAt_hMap`: exact Frechet derivatives of
  `f` and `h`.
* `platoon_closedLoop_reformulation`: exact differential equivalence between the closed-loop
  `(p, v)` dynamics `\eqref{eq:platoon}`--`\eqref{eq:placon}` and the `(x, y)` singular
  perturbation system `\eqref{eq:xsys}`--`\eqref{eq:ysys}`.
* `lpLogNorm_top_jacobianF_le`, `logNorm_fderiv_fVec_le`: Lemma 1, proving
  `μ_∞(J(x)) ≤ -η₁` for all `x ∈ ℝⁿ`.

## Source correspondence

* `platoon.tex`, Sections 3--4:
  - , , , ,
    : `spacing`, `dPartial₁_def`, `dPartial₂_def`,
    `IsContractiveFormation`, `controlAccel`.
  - , , , ,
    : `zCoord`, `hMap`, `yCoord`, `fVec`, `matG`, `matA`,
    `platoon_closedLoop_reformulation`.
  - : `lpLogNorm_top_jacobianF_le`, `logNorm_fderiv_fVec_le`.
-/

public section

open Filter Finset Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2212_07927

section FormationMaps

/-- Neighbor spacing lookup `x_{i+1}` for `i : Fin n`, defaulting to `0` at `i = n - 1`. -/
@[expose] def nextCoord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0

/-- Definitional unfolding of `nextCoord`. -/
theorem nextCoord_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    nextCoord x i = if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0 := rfl

@[simp, grind =]
theorem nextCoord_of_lt {n : ℕ} (x : Fin n → ℝ) {i : Fin n} (h : i.1 + 1 < n) :
    nextCoord x i = x ⟨i.1 + 1, h⟩ := by
  simp [nextCoord_def, h]

@[simp, grind =]
theorem nextCoord_of_ge {n : ℕ} (x : Fin n → ℝ) {i : Fin n} (h : ¬i.1 + 1 < n) :
    nextCoord x i = 0 := by
  simp [nextCoord_def, h]

/-- Evaluation `d_i(x_i, x_{i+1})` of formation mappings `d : Fin n → ℝ → ℝ → ℝ` at `x`. -/
@[expose] def dEval {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  d i (x i) (nextCoord x i)

/-- Definitional unfolding of `dEval`. -/
theorem dEval_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    dEval d x i = d i (x i) (nextCoord x i) := rfl

/-- First partial derivative `∂d_i / ∂x_i` of `d i`. -/
@[expose] noncomputable def dPartial₁ {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (i : Fin n) (a b : ℝ) : ℝ :=
  deriv (fun u ↦ d i u b) a

theorem dPartial₁_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (i : Fin n) (a b : ℝ) :
    dPartial₁ d i a b = deriv (fun u ↦ d i u b) a := rfl

/-- Second partial derivative `∂d_i / ∂x_{i+1}` of `d i`. -/
@[expose] noncomputable def dPartial₂ {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (i : Fin n) (a b : ℝ) : ℝ :=
  deriv (fun w ↦ d i a w) b

theorem dPartial₂_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (i : Fin n) (a b : ℝ) :
    dPartial₂ d i a b = deriv (fun w ↦ d i a w) b := rfl

/-- Contractive formation conditions `\eqref{eq:cntj}`--`\eqref{eq:cntj1}`, equilibrium vanishing
`d_i(e_i, e_{i+1}) = 0`, and `C^1` regularity on `ℝⁿ`. -/
structure IsContractiveFormation {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (e : Fin n → ℝ)
    (η₁ c : ℝ) : Prop where
  eta_pos : 0 < η₁
  c_pos : 0 < c
  eq_zero : ∀ i : Fin n, d i (e i) (nextCoord e i) = 0
  diff : ∀ i : Fin n, Differentiable ℝ (Function.uncurry (d i))
  cont_partial₁ : ∀ i : Fin n, Continuous (fun p : ℝ × ℝ ↦ dPartial₁ d i p.1 p.2)
  cont_partial₂ : ∀ i : Fin n, Continuous (fun p : ℝ × ℝ ↦ dPartial₂ d i p.1 p.2)
  last_indep : ∀ (i : Fin n), i.1 + 1 = n → ∀ a b : ℝ, d i a b = d i a 0
  partial₁_pos : ∀ (i : Fin n) (a b : ℝ), 0 < dPartial₁ d i a b
  partial₂_neg : ∀ (i : Fin n), i.1 + 1 < n → ∀ a b : ℝ, dPartial₂ d i a b < 0
  sum_ge : ∀ (i : Fin n) (a b : ℝ), η₁ ≤ dPartial₁ d i a b + dPartial₂ d i a b
  partial₁_abs_le : ∀ (i : Fin n) (a b : ℝ), |dPartial₁ d i a b| ≤ c
  partial₂_abs_le : ∀ (i : Fin n) (a b : ℝ), |dPartial₂ d i a b| ≤ c

theorem IsContractiveFormation.dPartial₂_last_eq_zero {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ}
    {e : Fin n → ℝ} {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c)
    {i : Fin n} (hi : i.1 + 1 = n) (a b : ℝ) :
    dPartial₂ d i a b = 0 := by
  have hfun : (fun w ↦ d i a w) = fun _ ↦ d i a 0 := funext fun w ↦ hd.last_indep i hi a w
  rw [dPartial₂, hfun, deriv_const]

theorem IsContractiveFormation.hasDerivAt_partial₁ {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ}
    {e : Fin n → ℝ} {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c)
    (i : Fin n) (a b : ℝ) :
    HasDerivAt (fun u ↦ d i u b) (dPartial₁ d i a b) a := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry (d i) ∘ fun u : ℝ ↦ (u, b)) a :=
    DifferentiableAt.comp a (hd.diff i (a, b))
      (differentiableAt_id.prodMk (differentiableAt_const b))
  exact hdiff.hasDerivAt

theorem IsContractiveFormation.hasDerivAt_partial₂ {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ}
    {e : Fin n → ℝ} {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c)
    (i : Fin n) (a b : ℝ) :
    HasDerivAt (fun w ↦ d i a w) (dPartial₂ d i a b) b := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry (d i) ∘ fun w : ℝ ↦ (a, w)) b :=
    DifferentiableAt.comp b (hd.diff i (a, b))
      ((differentiableAt_const a).prodMk differentiableAt_id)
  exact hdiff.hasDerivAt

theorem IsContractiveFormation.hasFDerivAt_uncurry {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ}
    {e : Fin n → ℝ} {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c)
    (i : Fin n) (a b : ℝ) :
    HasFDerivAt (Function.uncurry (d i))
      ((dPartial₁ d i a b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (dPartial₂ d i a b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  obtain ⟨L, hL⟩ := hd.diff i (a, b)
  have hL1 : L (1, 0) = dPartial₁ d i a b := by
    have hcurve : HasDerivAt (fun u : ℝ ↦ (u, b)) ((1 : ℝ), (0 : ℝ)) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have hcomp := HasFDerivAt.comp_hasDerivAt a hL hcurve
    exact ((hd.hasDerivAt_partial₁ i a b).unique hcomp).symm
  have hL2 : L (0, 1) = dPartial₂ d i a b := by
    have hcurve : HasDerivAt (fun w : ℝ ↦ (a, w)) ((0 : ℝ), (1 : ℝ)) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    have hcomp := HasFDerivAt.comp_hasDerivAt b hL hcurve
    exact ((hd.hasDerivAt_partial₂ i a b).unique hcomp).symm
  have hLeq : L = (dPartial₁ d i a b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (dPartial₂ d i a b) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    obtain ⟨u, w⟩ := p
    have huw : (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [huw]
    rw [map_add, map_smul, map_smul, hL1, hL2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change u * dPartial₁ d i a b + w * dPartial₂ d i a b =
      dPartial₁ d i a b * u + dPartial₂ d i a b * w
    ring
  rwa [hLeq] at hL

end FormationMaps

section PlatoonModel

/-- Inter-vehicular distance `x_i(t) = p_{i-1}(t) - p_i(t)` for `i : Fin n`. -/
@[expose] def spacing {n : ℕ} (p₀ : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (if h : i.1 = 0 then p₀ t else p ⟨i.1 - 1, by omega⟩ t) - p i t

theorem spacing_def {n : ℕ} (p₀ : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    spacing p₀ p i t = (if i.1 = 0 then p₀ t else p ⟨i.1 - 1, by omega⟩ t) - p i t := rfl

/-- Extended vehicle velocity `v_idx` for `idx : ℤ`, equal to `v₀` for `idx ≤ 0` or `idx > n`. -/
@[expose] def extVel {n : ℕ} (v₀ : ℝ) (v : Fin n → ℝ) (idx : ℤ) : ℝ :=
  if h : 0 < idx ∧ idx.toNat ≤ n then v ⟨idx.toNat - 1, by omega⟩ else v₀

theorem extVel_def {n : ℕ} (v₀ : ℝ) (v : Fin n → ℝ) (idx : ℤ) :
    extVel v₀ v idx = if h : 0 < idx ∧ idx.toNat ≤ n then v ⟨idx.toNat - 1, by omega⟩ else v₀ :=
  rfl

private lemma extVel_of_pos {n : ℕ} (v₀ : ℝ) (v : Fin n → ℝ) {idx : ℤ}
    (h1 : 0 < idx) (h2 : idx.toNat ≤ n) :
    extVel v₀ v idx = v ⟨idx.toNat - 1, by omega⟩ := by
  unfold extVel
  exact dite_eq_left ⟨h1, h2⟩

private lemma extVel_of_nonpos {n : ℕ} (v₀ : ℝ) (v : Fin n → ℝ) {idx : ℤ} (h1 : idx ≤ 0) :
    extVel v₀ v idx = v₀ := by
  unfold extVel
  exact dite_eq_right (by omega)

/-- Extended formation term `d_idx(x)` for `idx : ℤ`, equal to `0` for `idx ≤ 0` or `idx > n`. -/
@[expose] def extDEval {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (idx : ℤ) : ℝ :=
  if h : 0 < idx ∧ idx.toNat ≤ n then dEval d x ⟨idx.toNat - 1, by omega⟩ else 0

private lemma extDEval_of_pos {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) {idx : ℤ}
    (h1 : 0 < idx) (h2 : idx.toNat ≤ n) :
    extDEval d x idx = dEval d x ⟨idx.toNat - 1, by omega⟩ := by
  unfold extDEval
  exact dite_eq_left ⟨h1, h2⟩

private lemma extDEval_of_nonpos {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) {idx : ℤ}
    (h1 : idx ≤ 0) : extDEval d x idx = 0 := by
  unfold extDEval
  exact dite_eq_right (by omega)

/-- Desired velocity `v_{di} = d_i(x_i, x_{i+1}) + v_0` (`\eqref{eq:defvdi}`). -/
@[expose] def desiredVel {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (v₀ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  dEval d x i + v₀

theorem desiredVel_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (v₀ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    desiredVel d v₀ x i = dEval d x i + v₀ := rfl

/-- Distributed control acceleration `u_i / m_i` (`\eqref{eq:placon}`) with range `r`. -/
@[expose] noncomputable def controlAccel {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (k : Fin n → ℝ) (r : ℕ)
    (v₀ : ℝ) (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  -k i * (v i - ∑ j ∈ Finset.range r, extDEval d x ((i.1 + 1 : ℤ) - j) -
      extVel v₀ v ((i.1 + 1 : ℤ) - r)) +
    dPartial₁ d i (x i) (nextCoord x i) * (extVel v₀ v (i.1 : ℤ) - v i) +
    dPartial₂ d i (x i) (nextCoord x i) * (v i - extVel v₀ v (i.1 + 2 : ℤ))

/-- Minimum control gain `k_{min} = min_i k_i`. -/
@[expose] def kMin {n : ℕ} [NeZero n] (k : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty k

/-- Relative control gain `k̄_i = k_i / k_{min}`. -/
@[expose] noncomputable def kBar {n : ℕ} [NeZero n] (k : Fin n → ℝ) (i : Fin n) : ℝ :=
  k i / kMin k

theorem kBar_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (i : Fin n) :
    kBar k i = k i / kMin k := rfl

/-- Singular perturbation parameter `ε = 1 / k_{min}`. -/
@[expose] noncomputable def epsOf {n : ℕ} [NeZero n] (k : Fin n → ℝ) : ℝ :=
  1 / kMin k

theorem epsOf_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) :
    epsOf k = 1 / kMin k := rfl

theorem kMin_pos {n : ℕ} [NeZero n] {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) : 0 < kMin k := by
  rw [kMin, Finset.lt_inf'_iff]
  exact fun i _ ↦ hk i

theorem one_le_kBar {n : ℕ} [NeZero n] {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (i : Fin n) :
    1 ≤ kBar k i := by
  rw [kBar, one_le_div (kMin_pos hk)]
  exact Finset.inf'_le k (Finset.mem_univ i)

theorem epsOf_pos {n : ℕ} [NeZero n] {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) : 0 < epsOf k :=
  one_div_pos.mpr (kMin_pos hk)

/-- Velocity tracking error `z_i = v_i - v_{di} = v_i - d_i(x_i, x_{i+1}) - v_0`. -/
@[expose] def zCoord {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (v₀ : ℝ) (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - desiredVel d v₀ x i

theorem zCoord_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (v₀ : ℝ) (x v : Fin n → ℝ) (i : Fin n) :
    zCoord d v₀ x v i = v i - desiredVel d v₀ x i := rfl

/-- Quasi-steady-state manifold `h_i(x) = ∑_{j < i} d_j(x_j, x_{j+1})` (`\eqref{eq:defhi}`). -/
@[expose] def hMap {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), dEval d x j

theorem hMap_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    hMap d x i = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), dEval d x j := rfl

/-- Boundary-layer error coordinate `y = z - h(x)`. -/
@[expose] def yCoord {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (v₀ : ℝ) (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  zCoord d v₀ x v i - hMap d x i

/-- Reduced slow vector field `f(x) = [-d_1, ..., -d_n]ᵀ`. -/
@[expose] def fVec {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  -dEval d x i

theorem fVec_def {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    fVec d x i = -dEval d x i := rfl

/-- Coupling matrix `G` (`\eqref{eq:xsys}`): `G_{ii} = -1`, `G_{i+1, i} = 1`, `0` otherwise. -/
@[expose] def matG (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else if i.1 = j.1 + 1 then 1 else 0

theorem matG_apply (n : ℕ) (i j : Fin n) :
    matG n i j = if i = j then -1 else if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- Boundary-layer state matrix `A` (`\eqref{eq:defA}`): `A_{ii} = -k̄_i`, `A_{i+r, i} = k̄_i`,
`0` otherwise. -/
@[expose] def matA {n : ℕ} (kBar : Fin n → ℝ) (r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -kBar i else if i.1 = j.1 + r then kBar i else 0

theorem matA_apply {n : ℕ} (kBar : Fin n → ℝ) (r : ℕ) (i j : Fin n) :
    matA kBar r i j = if i = j then -kBar i else if i.1 = j.1 + r then kBar i else 0 := rfl

/-- Jacobian matrix `J(x) = ∂f/∂x(x)` of `fVec d`. -/
@[expose] noncomputable def jacobianF {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -dPartial₁ d i (x i) (nextCoord x i)
    else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
    else 0

theorem jacobianF_apply {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    jacobianF d x i j =
      if i = j then -dPartial₁ d i (x i) (nextCoord x i)
      else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
      else 0 := rfl

/-- Jacobian matrix `∂h/∂x(x)` of `hMap d`. -/
@[expose] noncomputable def jacobianH {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1),
      (if l = j then dPartial₁ d l (x l) (nextCoord x l)
       else if j.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
       else 0)

theorem jacobianH_apply {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    jacobianH d x i j =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1),
        (if l = j then dPartial₁ d l (x l) (nextCoord x l)
         else if j.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
         else 0) := rfl

end PlatoonModel

section DerivativesAndReformulation

private lemma hasFDerivAt_nextCoord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ nextCoord w i)
      (if h : i.1 + 1 < n then
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩)
       else 0) x := by
  by_cases h : i.1 + 1 < n
  · have hfun : (fun w : Fin n → ℝ ↦ nextCoord w i) = fun w ↦ w ⟨i.1 + 1, h⟩ :=
      funext fun w ↦ nextCoord_of_lt w h
    simp only [hfun, h, ↓reduceDIte]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩).hasFDerivAt
  · have hfun : (fun w : Fin n → ℝ ↦ nextCoord w i) = fun _ ↦ (0 : ℝ) :=
      funext fun w ↦ nextCoord_of_ge w h
    simp only [hfun, h, ↓reduceDIte]
    exact hasFDerivAt_const (0 : ℝ) x

private lemma hasFDerivAt_dEval {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ dEval d w i)
      ((dPartial₁ d i (x i) (nextCoord x i)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
        (dPartial₂ d i (x i) (nextCoord x i)) •
          (if h : i.1 + 1 < n then
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩)
           else 0)) x := by
  have h1 : HasFDerivAt (fun w : Fin n → ℝ ↦ w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have h2 := hasFDerivAt_nextCoord x i
  have hcomp := (hd.hasFDerivAt_uncurry i (x i) (nextCoord x i)).comp x (h1.prodMk h2)
  refine hcomp.congr_fderiv ?_
  ext w
  simp [smul_eq_mul]

/-- Frechet derivative of `fVec d` on `Fin n → ℝ` equals `Matrix.toLin' (jacobianF d x)`. -/
theorem hasFDerivAt_fVec {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) :
    HasFDerivAt (fVec d) (Matrix.toLin' (jacobianF d x)).toContinuousLinearMap x := by
  have hpi := hasFDerivAt_pi.mpr fun i : Fin n ↦ (hasFDerivAt_dEval hd x i).neg
  refine hpi.congr_fderiv ?_
  ext w i
  simp only [ContinuousLinearMap.pi_apply, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, jacobianF, Matrix.of_apply, smul_eq_mul]
  rw [neg_add, ← neg_mul]
  by_cases h : i.1 + 1 < n
  · simp only [h, ↓reduceDIte, ContinuousLinearMap.proj_apply, ← neg_mul]
    have hsum : (∑ j : Fin n,
        (if i = j then -dPartial₁ d i (x i) (nextCoord x i)
         else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
         else 0) * w j) =
        -dPartial₁ d i (x i) (nextCoord x i) * w i +
          -dPartial₂ d i (x i) (nextCoord x i) * w ⟨i.1 + 1, h⟩ := by
      have hne : i ≠ ⟨i.1 + 1, h⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      simp only [↓reduceIte, hne]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase ⟨i.1 + 1, h⟩,
          (if i = j then -dPartial₁ d i (x i) (nextCoord x i)
           else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
           else 0) * w j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ ⟨i.1 + 1, h⟩ := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjval : j.1 ≠ i.1 + 1 := fun hv ↦ hj1 (Fin.ext hv)
        simp [hj2.symm, hjval]
      rw [hrest, add_zero, add_comm]
    exact hsum.symm
  · simp only [h, ↓reduceDIte, zero_apply, mul_zero, neg_zero, add_zero]
    have hsum : (∑ j : Fin n,
        (if i = j then -dPartial₁ d i (x i) (nextCoord x i)
         else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
         else 0) * w j) =
        -dPartial₁ d i (x i) (nextCoord x i) * w i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          (if i = j then -dPartial₁ d i (x i) (nextCoord x i)
           else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
           else 0) * w j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjval : j.1 ≠ i.1 + 1 := by omega
        simp [hj2.symm, hjval]
      rw [hrest, add_zero]
    exact hsum.symm

/-- Frechet derivative of `hMap d` on `Fin n → ℝ` equals `Matrix.toLin' (jacobianH d x)`. -/
theorem hasFDerivAt_hMap {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) :
    HasFDerivAt (hMap d) (Matrix.toLin' (jacobianH d x)).toContinuousLinearMap x := by
  have hsum_fderiv : ∀ i : Fin n, HasFDerivAt
      (fun w : Fin n → ℝ ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1), dEval d w l)
      (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1),
        ((dPartial₁ d l (x l) (nextCoord x l)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l) +
          (dPartial₂ d l (x l) (nextCoord x l)) •
            (if h : l.1 + 1 < n then
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨l.1 + 1, h⟩)
             else 0))) x :=
    fun _ ↦ HasFDerivAt.fun_sum fun l _ ↦ hasFDerivAt_dEval hd x l
  have hpi := hasFDerivAt_pi.mpr hsum_fderiv
  refine hpi.congr_fderiv ?_
  ext w i
  simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, jacobianH, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : l.1 + 1 < n
  · simp only [h, ↓reduceDIte, ContinuousLinearMap.proj_apply]
    have hne : l ≠ ⟨l.1 + 1, h⟩ := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    simp only [↓reduceIte, hne]
    have hrest : ∑ j ∈ (Finset.univ.erase l).erase ⟨l.1 + 1, h⟩,
        (if l = j then dPartial₁ d l (x l) (nextCoord x l)
         else if j.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
         else 0) * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ ⟨l.1 + 1, h⟩ := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjval : j.1 ≠ l.1 + 1 := fun hv ↦ hj1 (Fin.ext hv)
      simp [hj2.symm, hjval]
    rw [hrest, add_zero, add_comm]
  · simp only [h, ↓reduceDIte, zero_apply, mul_zero, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase l,
        (if l = j then dPartial₁ d l (x l) (nextCoord x l)
         else if j.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
         else 0) * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : j ≠ l := (Finset.mem_erase.mp hj).1
      have hjval : j.1 ≠ l.1 + 1 := by omega
      simp [hj2.symm, hjval]
    rw [hrest, add_zero]

private lemma g_mulVec_hMap {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matG n *ᵥ hMap d x) i = -(if h : 0 < i.1 then dEval d x ⟨i.1 - 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, matG, Matrix.of_apply]
  by_cases hi0 : i.1 = 0
  · have hnot : ¬0 < i.1 := by omega
    simp only [hnot, ↓reduceDIte, neg_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) * hMap d x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hval : i.1 ≠ j.1 + 1 := by omega
      simp [hne.symm, hval]
    rw [hrest, add_zero]
    have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = ∅ := by
      ext j; simp [hi0]
    simp only [hMap, hempty, Finset.sum_empty, mul_zero]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hipos, ↓reduceDIte]
    let ipred : Fin n := ⟨i.1 - 1, by omega⟩
    have hne : i ≠ ipred := fun h ↦ by have := congrArg Fin.val h; dsimp [ipred] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ipred⟩)]
    have h1 : (if i = i then (-1 : ℝ) else if i.1 = i.1 + 1 then 1 else 0) = -1 := by simp
    have h2 : (if i = ipred then (-1 : ℝ) else if i.1 = ipred.1 + 1 then 1 else 0) = 1 := by
      have hval : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
      simp [hne, hval]
    rw [h1, h2]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase ipred,
        (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) * hMap d x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ ipred := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hval : i.1 ≠ j.1 + 1 := fun hv ↦ hj1 (Fin.ext (by dsimp [ipred]; omega))
      simp [hj2.symm, hval]
    rw [hrest, add_zero]
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) =
        insert ipred (Finset.univ.filter (fun j : Fin n ↦ j.1 < ipred.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ipred]
      omega
    have hnotmem : ipred ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < ipred.1) := by simp
    simp only [hMap, hsplit, Finset.sum_insert hnotmem]
    ring

private lemma sum_extDEval_eq_hMap_sub {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (r : ℕ) (i : Fin n) :
    (∑ j ∈ Finset.range r, extDEval d x ((i.1 + 1 : ℤ) - (j + 1 : ℕ))) =
      hMap d x i - (if h : r ≤ i.1 then hMap d x ⟨i.1 - r, by omega⟩ else 0) := by
  by_cases hr : r ≤ i.1
  · simp only [hr, ↓reduceDIte]
    have hsum : (∑ j ∈ Finset.range r, extDEval d x ((i.1 + 1 : ℤ) - (j + 1 : ℕ))) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ i.1 - r ≤ l.1 ∧ l.1 < i.1), dEval d x l := by
      symm
      refine Finset.sum_nbij' (fun l : Fin n ↦ i.1 - 1 - l.1)
        (fun j : ℕ ↦ (⟨i.1 - 1 - j, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        ext; dsimp; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        dsimp
        omega
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hidx : (i.1 + 1 : ℤ) - ((i.1 - 1 - l.1) + 1 : ℕ) = (l.1 + 1 : ℤ) := by omega
        have h1 : 0 < (l.1 + 1 : ℤ) := by omega
        have hcast : ((l.1 + 1 : ℤ)).toNat = l.1 + 1 := by
          rw [← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
        have h2 : ((l.1 + 1 : ℤ)).toNat ≤ n := by omega
        rw [hidx, extDEval_of_pos d x h1 h2]
        congr 1
    rw [hsum]
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1))
      (fun l : Fin n ↦ l.1 < i.1 - r) (dEval d x)
    have hf1 : (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).filter
        (fun l : Fin n ↦ l.1 < i.1 - r) =
        Finset.univ.filter (fun l : Fin n ↦ l.1 < (⟨i.1 - r, by omega⟩ : Fin n).1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hf2 : (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).filter
        (fun l : Fin n ↦ ¬l.1 < i.1 - r) =
        Finset.univ.filter (fun l : Fin n ↦ i.1 - r ≤ l.1 ∧ l.1 < i.1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hf1, hf2] at hpart
    dsimp only [hMap]
    linarith
  · simp only [hr, ↓reduceDIte, sub_zero]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j ↦ extDEval d x ((i.1 + 1 : ℤ) - (j + 1 : ℕ))) (Nat.le_of_not_ge hr)
    have htail : ∑ j ∈ Finset.Ico i.1 r, extDEval d x ((i.1 + 1 : ℤ) - (j + 1 : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      exact extDEval_of_nonpos d x (by omega)
    rw [← hsplit, htail, add_zero, hMap]
    symm
    refine Finset.sum_nbij' (fun l : Fin n ↦ i.1 - 1 - l.1)
      (fun j : ℕ ↦ (⟨i.1 - 1 - j, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      ext; dsimp; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      dsimp
      omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hidx : (i.1 + 1 : ℤ) - ((i.1 - 1 - l.1) + 1 : ℕ) = (l.1 + 1 : ℤ) := by omega
      have h1 : 0 < (l.1 + 1 : ℤ) := by omega
      have hcast : ((l.1 + 1 : ℤ)).toNat = l.1 + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
      have h2 : ((l.1 + 1 : ℤ)).toNat ≤ n := by omega
      rw [hidx, extDEval_of_pos d x h1 h2]
      congr 1

/-- **Singular-perturbation closed-loop reformulation (`\eqref{eq:xsys}`--`\eqref{eq:ysys}`)**:
for a platoon `(p, v)` governed by `\eqref{eq:platoon}` and distributed control law
`\eqref{eq:placon}` with `1 ≤ r ≤ n` and `k_i > 0`, the spacing error `x_i = p_{i-1} - p_i` and
boundary-layer coordinate `y = z - h(x)` satisfy
`x'(t) = f(x(t)) + G *ᵥ y(t)` and
`ε * y'(t) = A *ᵥ y(t) - ε * (∂h/∂x(x(t)) *ᵥ (f(x(t)) + G *ᵥ y(t))) + ε * w(t)`. -/
theorem platoon_closedLoop_reformulation {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {r : ℕ} (hr : 1 ≤ r)
    {p₀ v₀ a₀ : ℝ → ℝ} {p v θ m : Fin n → ℝ → ℝ}
    {t : ℝ}
    (hp₀ : HasDerivAt p₀ (v₀ t) t)
    (hv₀ : HasDerivAt v₀ (a₀ t) t)
    (hp : ∀ i : Fin n, HasDerivAt (p i) (v i t) t)
    (hv : ∀ i : Fin n, HasDerivAt (v i)
      (controlAccel d k r (v₀ t) (fun j ↦ spacing p₀ p j t) (fun j ↦ v j t) i +
        θ i t / m i t) t) :
    let x : ℝ → Fin n → ℝ := fun s i ↦ spacing p₀ p i s
    let y : ℝ → Fin n → ℝ := fun s i ↦ yCoord d (v₀ s) (x s) (fun j ↦ v j s) i
    let w : Fin n → ℝ := fun i ↦ θ i t / m i t - a₀ t
    HasDerivAt x (fVec d (x t) + matG n *ᵥ y t) t ∧
      HasDerivAt (fun s ↦ epsOf k • y s)
        (matA (kBar k) r *ᵥ y t -
          epsOf k • (jacobianH d (x t) *ᵥ (fVec d (x t) + matG n *ᵥ y t)) +
          epsOf k • w) t := by
  intro x y w
  have hx_coord : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i)
      (extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) t := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hfun : (fun s ↦ x s i) = fun s ↦ p₀ s - p i s := by
        ext s; simp only [x, spacing, hi0, ↓reduceDIte]
      rw [hfun, extVel_of_nonpos _ _ (by omega)]
      exact hp₀.sub (hp i)
    · have hfun : (fun s ↦ x s i) = fun s ↦ p ⟨i.1 - 1, by omega⟩ s - p i s := by
        ext s; simp only [x, spacing, hi0, ↓reduceDIte]
      rw [hfun]
      have h1 : 0 < (i.1 : ℤ) := by omega
      have h2 : ((i.1 : ℤ)).toNat ≤ n := by have := i.isLt; simp
      rw [extVel_of_pos _ _ h1 h2]
      have hidx : (⟨((i.1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ := by
        ext; simp
      rw [hidx]
      exact (hp ⟨i.1 - 1, by omega⟩).sub (hp i)
  have hx_deriv : HasDerivAt x (fun i ↦ extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) t := by
    simpa using (hasFDerivAt_pi.mpr fun i ↦ (hx_coord i).hasFDerivAt).hasDerivAt
  have hx_rhs : (fun i ↦ extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) =
      fVec d (x t) + matG n *ᵥ y t := by
    ext i
    simp only [Pi.add_apply, fVec, y, yCoord, zCoord, desiredVel, matG, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    have hGy : (∑ j : Fin n, (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
        (v j t - (dEval d (x t) j + v₀ t) - hMap d (x t) j)) =
        (∑ j : Fin n, (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
          (v j t - (dEval d (x t) j + v₀ t))) - (matG n *ᵥ hMap d (x t)) i := by
      simp only [Matrix.mulVec, dotProduct, matG, Matrix.of_apply, ← Finset.sum_sub_distrib,
        mul_sub]
    rw [hGy, g_mulVec_hMap]
    by_cases hi0 : i.1 = 0
    · have hnot : ¬0 < i.1 := by omega
      simp only [hnot, ↓reduceDIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
            (v j t - (dEval d (x t) j + v₀ t)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hval : i.1 ≠ j.1 + 1 := by omega
        simp [hne.symm, hval]
      rw [hrest, add_zero, extVel_of_nonpos _ _ (by omega)]
      ring
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      simp only [hipos, ↓reduceDIte]
      let ipred : Fin n := ⟨i.1 - 1, by omega⟩
      have hne : i ≠ ipred := fun h ↦ by have := congrArg Fin.val h; dsimp [ipred] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ipred⟩)]
      have h1 : (if i = i then (-1 : ℝ) else if i.1 = i.1 + 1 then 1 else 0) = -1 := by simp
      have h2 : (if i = ipred then (-1 : ℝ) else if i.1 = ipred.1 + 1 then 1 else 0) = 1 := by
        have hval : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
        simp [hne, hval]
      rw [h1, h2]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase ipred,
          (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
            (v j t - (dEval d (x t) j + v₀ t)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ ipred := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hval : i.1 ≠ j.1 + 1 := fun hv ↦ hj1 (Fin.ext (by dsimp [ipred]; omega))
        simp [hj2.symm, hval]
      have h1' : 0 < (i.1 : ℤ) := by omega
      have h2' : ((i.1 : ℤ)).toNat ≤ n := by have := i.isLt; simp
      rw [hrest, add_zero, extVel_of_pos _ _ h1' h2']
      have hipred_eq : (⟨((i.1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ipred := by ext; simp [ipred]
      rw [hipred_eq]
      ring
  rw [hx_rhs] at hx_deriv
  refine ⟨hx_deriv, ?_⟩
  have hdEval_deriv : ∀ i : Fin n, HasDerivAt (fun s ↦ dEval d (x s) i)
      (dPartial₁ d i (x t i) (nextCoord (x t) i) *
          (extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) +
        dPartial₂ d i (x t i) (nextCoord (x t) i) *
          (v i t - extVel (v₀ t) (fun j ↦ v j t) (i.1 + 2 : ℤ))) t := by
    intro i
    have hcomp := (hasFDerivAt_dEval hd (x t) i).comp_hasDerivAt t hx_deriv
    refine hcomp.congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, ← hx_rhs]
    congr 1
    by_cases h : i.1 + 1 < n
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.proj_apply]
      have h1L : 0 < (((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)) := by dsimp; omega
      have h2L : (((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)).toNat ≤ n := by dsimp; simp
      have h1R : 0 < (i.1 + 2 : ℤ) := by omega
      have hcastR : ((i.1 + 2 : ℤ)).toNat = i.1 + 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Nat.cast_add, Int.toNat_natCast]
      have h2R : ((i.1 + 2 : ℤ)).toNat ≤ n := by omega
      rw [extVel_of_pos _ _ h1L h2L, extVel_of_pos _ _ h1R h2R]
      have hidxL : (⟨(((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = i := by
        ext; simp
      have hidxR : (⟨((i.1 + 2 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ⟨i.1 + 1, h⟩ := by
        ext; dsimp; omega
      rw [hidxL, hidxR]
    · have hlast : i.1 + 1 = n := by omega
      simp only [h, ↓reduceDIte, zero_apply, mul_zero, hd.dPartial₂_last_eq_zero hlast, zero_mul]
  have hz_deriv : ∀ i : Fin n, HasDerivAt (fun s ↦ zCoord d (v₀ s) (x s) (fun j ↦ v j s) i)
      (-k i * (y t i - (if hr_le : r ≤ i.1 then y t ⟨i.1 - r, by omega⟩ else 0)) + w i) t := by
    intro i
    have hfun : (fun s ↦ zCoord d (v₀ s) (x s) (fun j ↦ v j s) i) =
        fun s ↦ v i s - dEval d (x s) i - v₀ s := by
      ext s; simp only [zCoord, desiredVel]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun s ↦ v i s - dEval d (x s) i - v₀ s)
        ((controlAccel d k r (v₀ t) (fun j ↦ spacing p₀ p j t) (fun j ↦ v j t) i +
          θ i t / m i t) -
          (dPartial₁ d i (x t i) (nextCoord (x t) i) *
            (extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) +
          dPartial₂ d i (x t i) (nextCoord (x t) i) *
            (v i t - extVel (v₀ t) (fun j ↦ v j t) (i.1 + 2 : ℤ))) - a₀ t) t :=
      ((hv i).sub (hdEval_deriv i)).sub hv₀
    refine h1.congr_deriv ?_
    dsimp only [controlAccel, w]
    have hsplit_sum : (∑ j ∈ Finset.range r, extDEval d (x t) ((i.1 + 1 : ℤ) - j)) =
        dEval d (x t) i +
          ∑ j ∈ Finset.range (r - 1), extDEval d (x t) ((i.1 + 1 : ℤ) - (j + 1 : ℕ)) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Finset.sum_range_succ']
      have h0 : (i.1 + 1 : ℤ) - (0 : ℕ) = (i.1 + 1 : ℤ) := by simp
      have h1 : 0 < (i.1 + 1 : ℤ) := by omega
      have hcast : ((i.1 + 1 : ℤ)).toNat = i.1 + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
      have h2 : ((i.1 + 1 : ℤ)).toNat ≤ n := by omega
      rw [h0, extDEval_of_pos d (x t) h1 h2]
      have hi_eq : (⟨((i.1 + 1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = i := by ext; simp
      rw [hi_eq, add_comm]
      rfl
    have hvir : extVel (v₀ t) (fun j ↦ v j t) ((i.1 + 1 : ℤ) - r) =
        (if hr_le : r ≤ i.1 then v ⟨i.1 - r, by omega⟩ t else v₀ t) := by
      by_cases hr_le : r ≤ i.1
      · have h1 : 0 < (i.1 + 1 : ℤ) - r := by omega
        have h2 : ((i.1 + 1 : ℤ) - r).toNat ≤ n := by omega
        simp only [hr_le, ↓reduceDIte]
        rw [extVel_of_pos _ _ h1 h2]
        congr 1; ext; dsimp; omega
      · simp only [hr_le, ↓reduceDIte]
        exact extVel_of_nonpos _ _ (by omega)
    rw [hsplit_sum, sum_extDEval_eq_hMap_sub d (x t) (r - 1) i, hvir]
    by_cases hr_le : r ≤ i.1
    · simp only [hr_le, ↓reduceDIte]
      have h_ir_eq : hMap d (x t) ⟨i.1 - (r - 1), by omega⟩ =
          hMap d (x t) ⟨i.1 - r, by omega⟩ + dEval d (x t) ⟨i.1 - r, by omega⟩ := by
        have hsplit_f :
            Finset.univ.filter (fun j : Fin n ↦ j.1 < (⟨i.1 - (r - 1), by omega⟩ : Fin n).1) =
              insert ⟨i.1 - r, by omega⟩
                (Finset.univ.filter (fun j : Fin n ↦ j.1 < (⟨i.1 - r, by omega⟩ : Fin n).1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnm : (⟨i.1 - r, by omega⟩ : Fin n) ∉
            Finset.univ.filter (fun j : Fin n ↦ j.1 < (⟨i.1 - r, by omega⟩ : Fin n).1) := by simp
        simp only [hMap, hsplit_f, Finset.sum_insert hnm]
        ring
      have hr1 : r - 1 ≤ i.1 := by omega
      simp only [hr1, ↓reduceDIte, h_ir_eq, y, yCoord, zCoord, desiredVel]
      ring
    · simp only [hr_le, ↓reduceDIte]
      have h_ir_zero :
          (if h : r - 1 ≤ i.1 then hMap d (x t) ⟨i.1 - (r - 1), by omega⟩ else 0) = 0 := by
        by_cases h1 : r - 1 ≤ i.1
        · simp only [h1, ↓reduceDIte]
          have hempty :
              Finset.univ.filter (fun j : Fin n ↦ j.1 < (⟨i.1 - (r - 1), by omega⟩ : Fin n).1) =
                ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_lt]; omega
          simp only [hMap, hempty, Finset.sum_empty]
        · simp only [h1, ↓reduceDIte]
      rw [h_ir_zero]
      simp only [y, yCoord, zCoord, desiredVel]
      ring
  have hh_deriv : ∀ i : Fin n, HasDerivAt (fun s ↦ hMap d (x s) i)
      ((jacobianH d (x t) *ᵥ (fVec d (x t) + matG n *ᵥ y t)) i) t := by
    intro i
    have hcomp := (hasFDerivAt_hMap hd (x t)).comp_hasDerivAt t hx_deriv
    have hi := Iff.mp hasDerivAt_pi hcomp i
    simpa [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hi
  have hy_deriv : HasDerivAt y
      ((fun i ↦ -k i * (y t i - (if hr_le : r ≤ i.1 then y t ⟨i.1 - r, by omega⟩ else 0)) + w i) -
        (jacobianH d (x t) *ᵥ (fVec d (x t) + matG n *ᵥ y t))) t :=
    Iff.mpr hasDerivAt_pi fun i ↦ (hz_deriv i).sub (hh_deriv i)
  have heps_y := hy_deriv.const_smul (epsOf k)
  refine heps_y.congr_deriv ?_
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, matA, Matrix.mulVec,
    dotProduct, Matrix.of_apply, epsOf, kBar]
  have hkmin_ne : kMin k ≠ 0 := (kMin_pos hk).ne'
  have hAy : (∑ j : Fin n, (if i = j then -(k i / kMin k)
      else if i.1 = j.1 + r then k i / kMin k else 0) * y t j) =
      -(k i / kMin k) * (y t i - (if hr_le : r ≤ i.1 then y t ⟨i.1 - r, by omega⟩ else 0)) := by
    by_cases hr_le : r ≤ i.1
    · simp only [hr_le, ↓reduceDIte]
      let ir : Fin n := ⟨i.1 - r, by omega⟩
      have hne : i ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [ir] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ir⟩)]
      have h1 : (if i = i then -(k i / kMin k) else if i.1 = i.1 + r then k i / kMin k else 0) =
          -(k i / kMin k) := by simp
      have h2 : (if i = ir then -(k i / kMin k) else if i.1 = ir.1 + r then k i / kMin k else 0) =
          k i / kMin k := by
        have hval : i.1 = ir.1 + r := by dsimp [ir]; omega
        simp [hne, hval]
      rw [h1, h2]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase ir,
          (if i = j then -(k i / kMin k) else if i.1 = j.1 + r then k i / kMin k else 0) *
            y t j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ ir := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hval : i.1 ≠ j.1 + r := fun hv ↦ hj1 (Fin.ext (by dsimp [ir]; omega))
        simp [hj2.symm, hval]
      rw [hrest, add_zero]; ring
    · simp only [hr_le, ↓reduceDIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          (if i = j then -(k i / kMin k) else if i.1 = j.1 + r then k i / kMin k else 0) *
            y t j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≠ i := (Finset.mem_erase.mp hj).1
        have hval : i.1 ≠ j.1 + r := by omega
        simp [hj2.symm, hval]
      rw [hrest, add_zero]; ring
  rw [hAy]
  field_simp [hkmin_ne]
  ring

end DerivativesAndReformulation

section SlowLayerContractivity

/-- **Lemma 1**: under `IsContractiveFormation d e η₁ c`, the `ℓ^∞` matrix
measure of `J(x) = ∂f/∂x(x)` satisfies `μ_∞(J(x)) ≤ -η₁` for all `x ∈ ℝⁿ`. -/
theorem lpLogNorm_top_jacobianF_le {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) :
    Matrix.lpLogNorm ⊤ (jacobianF d x) ≤ -η₁ := by
  classical
  rw [Matrix.lpLogNorm_top_eq_sup', Finset.sup'_le_iff]
  intro i _
  simp only [jacobianF, Matrix.of_apply, ↓reduceIte]
  by_cases h : i.1 + 1 < n
  · have hne : (⟨i.1 + 1, h⟩ : Fin n) ≠ i := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega
    have hmem : (⟨i.1 + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [hne.symm, ↓reduceIte]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase ⟨i.1 + 1, h⟩,
        |if i = j then -dPartial₁ d i (x i) (nextCoord x i)
         else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
         else 0| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ ⟨i.1 + 1, h⟩ := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjval : j.1 ≠ i.1 + 1 := fun hv ↦ hj1 (Fin.ext hv)
      simp [hj2.symm, hjval]
    rw [hrest, add_zero]
    have hp2_neg : dPartial₂ d i (x i) (nextCoord x i) < 0 :=
      hd.partial₂_neg i h (x i) (nextCoord x i)
    rw [abs_neg, abs_of_neg hp2_neg]
    linarith [hd.sum_ge i (x i) (nextCoord x i)]
  · have hrest : ∑ j ∈ Finset.univ.erase i,
        |if i = j then -dPartial₁ d i (x i) (nextCoord x i)
         else if j.1 = i.1 + 1 then -dPartial₂ d i (x i) (nextCoord x i)
         else 0| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjval : j.1 ≠ i.1 + 1 := by omega
      simp [hj2.symm, hjval]
    rw [hrest, add_zero]
    have hp2_zero : dPartial₂ d i (x i) (nextCoord x i) = 0 :=
      hd.dPartial₂_last_eq_zero (by omega) (x i) (nextCoord x i)
    linarith [hd.sum_ge i (x i) (nextCoord x i)]

/-- Operator logarithmic norm bound `(fderiv ℝ (fLp d) x).logNorm ≤ -η₁` on
`WithLp ⊤ (Fin n → ℝ)`. -/
theorem logNorm_fderiv_fVec_le {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c) (x : WithLp ⊤ (Fin n → ℝ)) :
    (fderiv ℝ (fun z : WithLp ⊤ (Fin n → ℝ) ↦
      WithLp.toLp ⊤ (fVec d (WithLp.ofLp z))) x).logNorm ≤ -η₁ := by
  let eLp : WithLp ⊤ (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  have hderiv : HasFDerivAt
      (fun z : WithLp ⊤ (Fin n → ℝ) ↦ WithLp.toLp ⊤ (fVec d (WithLp.ofLp z)))
      (Matrix.toLpCLM ⊤ (jacobianF d (WithLp.ofLp x))) x := by
    have h1 := eLp.symm.hasFDerivAt.comp x
      ((hasFDerivAt_fVec hd (WithLp.ofLp x)).comp x eLp.hasFDerivAt)
    refine h1.congr_fderiv ?_
    ext z i
    simp [eLp, Matrix.toLpCLM_apply, Matrix.toLin'_apply]
  rw [hderiv.fderiv, ← Matrix.lpLogNorm_def]
  exact lpLogNorm_top_jacobianF_le hd (WithLp.ofLp x)

end SlowLayerContractivity

end Papers.arxiv_2212_07927
