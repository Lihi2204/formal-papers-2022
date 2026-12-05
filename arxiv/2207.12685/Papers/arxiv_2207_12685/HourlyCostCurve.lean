module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12685.QuadraticCostCurve

import PaperLib.Optimization.Conic.CuttingPlane
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hourly Generation Cost Curves and Quadratic-over-Linear Dominance

This module formalizes Section III-C ("Derivation of Hourly Generation Cost Curve") and the
quadratic-over-linear dominance property of Section IV-A of Bai Cui, Ahmed Zamzam, and Andrey
Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate Flexible Resources"*
(`arXiv:2207.12685v1`, lines 743–755 and 804–848), proved under standard Lean axioms:

1. **Hourly quadratic and linear generation cost curves and scalar box integral (Section III-C,
   Equation (34))**:
   - `hourlyQuadCostCurve`: $Q (p^0_t)^2 + y p^0_t + z$.
   - `hourlyQuadObj` and `hourlyLinearObj`: the single-hour surrogate objectives
     $g(Q, y, z) = 2 Q ((\bar{p}^0_t)^2 + \bar{p}^0_t \underline{p}^0_t + (\underline{p}^0_t)^2) +
     3 y (\bar{p}^0_t + \underline{p}^0_t) + 6 z$ and
     $f(y, z) = y (\bar{p}^0_t + \underline{p}^0_t) + 2 z$, together with
     `hourlyQuadObj_zero_eq_three_mul_hourlyLinearObj` and `integral_hourlyQuadCostCurve_eq`
     ($\int_{\underline{p}^0_t}^{\bar{p}^0_t} (Q x^2 + y x + z)\,\mathrm{d}x =
     \frac{1}{6}(\bar{p}^0_t - \underline{p}^0_t)\,g(Q, y, z)$).
   - `slicePayment`, `IsHourlyQuadFeasibleOrthog`, `IsHourlyQuadFeasible`, and
     `isHourlyQuadFeasibleOrthog_iff_isHourlyQuadFeasible`: single-hour customer payment and
     robust hourly feasibility across multi-period feasible disaggregations in $\mathcal{D}^+$ and
     $\mathcal{D}$.
2. **Rank-one multi-step embedding, extreme-point reduction, and inter-temporal coupling**:
   - `rankOneHourMatrix`, `quadCostCurve_rankOneHourMatrix`,
     `quadObj_rankOneHourMatrix_eq_hourlyQuadObj`, and `isHourlyQuadFeasible_iff_forall_rankOne`:
     exact embedding of Equation (34) into the multi-time-step problem Equation (28) via
     $(Q\,\mathbf{e}_t \mathbf{e}_t^\top, y\,\mathbf{e}_t, z)$.
   - `isHourlyQuadFeasible_iff_extremePoints` and
     `isHourlyQuadFeasible_iff_extremePoints_of_isBounded`: reduction of Equation (34) to the
     finite extreme-point set $\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$.
   - `IsDecoupledSingleStepQuadFeasible` and
     `isHourlyQuadFeasible_of_isDecoupledSingleStepQuadFeasible`: proof that the inter-temporally
     coupled hourly formulation relaxes the decoupled $T = 1$ formulation.
   - `IsHourlyLinearFeasibleOrthog`, `IsHourlyLinearFeasible`,
     `isHourlyLinearFeasibleOrthog_iff_isHourlyLinearFeasible`, and
     `IsHourlyLinearFeasible.to_quad_zero`.
3. **Quadratic-over-linear dominance and Equation (34a) strict-domain witness**:
   - `quadratic_dominates_linear_obj` and `hourly_quadratic_dominates_linear_obj`: any robustly
     feasible linear cost curve embeds with zero quadratic coefficient and objective scaled by $3$,
     so $g^* \le 3 f^*$ (and $g^* / 3 \le f^*$) in both multi-step and hourly formulations.
   - `exists_counterexample_strict_neg_Q_infimum_unattained`: on a bounded 1-step, 1-DER box
     $0 \le p \le 1$ with $c_b = 1 < c_s = 2$ and exact aggregate box bounds
     `aggPowerLower D b W u 0 = 0`, `aggPowerUpper D b W u 0 = 1`, $(0, 1, 0)$ attains objective
     $3$ under $Q \le 0$, every feasible $(Q, y, z)$ with $Q < 0$ satisfies $g(Q, y, z) > 3$, and
     for every $\delta > 0$ there exist $Q < 0$ and $(y, z)$ feasible with $g(Q, y, z) < 3 +
     \delta$, proving that the printed strict domain $Q < 0$ in Equation (34a) fails to attain its
     infimum.

## Main declarations

- `Papers.arxiv_2207_12685.hourlyQuadCostCurve`, `Papers.arxiv_2207_12685.hourlyQuadObj`,
  `Papers.arxiv_2207_12685.hourlyLinearObj`,
  `Papers.arxiv_2207_12685.integral_hourlyQuadCostCurve_eq`,
  `Papers.arxiv_2207_12685.slicePayment`,
  `Papers.arxiv_2207_12685.IsHourlyQuadFeasibleOrthog`,
  `Papers.arxiv_2207_12685.IsHourlyQuadFeasible`,
  `Papers.arxiv_2207_12685.isHourlyQuadFeasibleOrthog_iff_isHourlyQuadFeasible`.
- `Papers.arxiv_2207_12685.rankOneHourMatrix`,
  `Papers.arxiv_2207_12685.quadCostCurve_rankOneHourMatrix`,
  `Papers.arxiv_2207_12685.quadObj_rankOneHourMatrix_eq_hourlyQuadObj`,
  `Papers.arxiv_2207_12685.isHourlyQuadFeasible_iff_forall_rankOne`,
  `Papers.arxiv_2207_12685.isHourlyQuadFeasible_iff_extremePoints`,
  `Papers.arxiv_2207_12685.isHourlyQuadFeasible_iff_extremePoints_of_isBounded`,
  `Papers.arxiv_2207_12685.IsDecoupledSingleStepQuadFeasible`,
  `Papers.arxiv_2207_12685.isHourlyQuadFeasible_of_isDecoupledSingleStepQuadFeasible`,
  `Papers.arxiv_2207_12685.IsHourlyLinearFeasibleOrthog`,
  `Papers.arxiv_2207_12685.IsHourlyLinearFeasible`.
- `Papers.arxiv_2207_12685.quadratic_dominates_linear_obj`,
  `Papers.arxiv_2207_12685.hourly_quadratic_dominates_linear_obj`,
  `Papers.arxiv_2207_12685.exists_counterexample_strict_neg_Q_infimum_unattained`.

## Source correspondence

- Section III-C, lines 743–755, Equation (34): `hourlyQuadCostCurve`,
  `hourlyQuadObj`, `hourlyLinearObj`, `integral_hourlyQuadCostCurve_eq`, `slicePayment`,
  `IsHourlyQuadFeasibleOrthog`, `IsHourlyQuadFeasible`,
  `isHourlyQuadFeasibleOrthog_iff_isHourlyQuadFeasible`, `rankOneHourMatrix`,
  `quadObj_rankOneHourMatrix_eq_hourlyQuadObj`, `isHourlyQuadFeasible_iff_forall_rankOne`,
  `isHourlyQuadFeasible_iff_extremePoints`,
  `isHourlyQuadFeasible_iff_extremePoints_of_isBounded`, `IsDecoupledSingleStepQuadFeasible`,
  `isHourlyQuadFeasible_of_isDecoupledSingleStepQuadFeasible`, `IsHourlyLinearFeasibleOrthog`,
  `IsHourlyLinearFeasible`, `hourly_quadratic_dominates_linear_obj`,
  `exists_counterexample_strict_neg_Q_infimum_unattained`.
- Section IV-A, lines 806–807 and 847: `quadratic_dominates_linear_obj`.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators Set

/-! ### 1. Hourly generation cost curves and scalar box integral (Section III-C) -/

/-- The scalar hourly quadratic generation cost curve $Q (p^0_t)^2 + y p^0_t + z$. -/
def hourlyQuadCostCurve (Q y z p0_t : ℝ) : ℝ :=
  Q * p0_t ^ 2 + y * p0_t + z

lemma hourlyQuadCostCurve_def (Q y z p0_t : ℝ) :
    hourlyQuadCostCurve Q y z p0_t = Q * p0_t ^ 2 + y * p0_t + z := by rfl

@[simp, grind =]
lemma hourlyQuadCostCurve_apply (Q y z p0_t : ℝ) :
    hourlyQuadCostCurve Q y z p0_t = Q * p0_t ^ 2 + y * p0_t + z := by rfl

/-- Single-hour quadratic surrogate objective $g(Q, y, z)$ in Equation (34a):
$$g(Q, y, z) := 2 Q \bigl((\bar{p}^0_t)^2 + \bar{p}^0_t \underline{p}^0_t +
  (\underline{p}^0_t)^2\bigr) + 3 y (\bar{p}^0_t + \underline{p}^0_t) + 6 z.$$ -/
def hourlyQuadObj (pLow_t pHigh_t Q y z : ℝ) : ℝ :=
  2 * Q * (pHigh_t ^ 2 + pHigh_t * pLow_t + pLow_t ^ 2) +
    3 * y * (pHigh_t + pLow_t) + 6 * z

lemma hourlyQuadObj_def (pLow_t pHigh_t Q y z : ℝ) :
    hourlyQuadObj pLow_t pHigh_t Q y z =
      2 * Q * (pHigh_t ^ 2 + pHigh_t * pLow_t + pLow_t ^ 2) +
        3 * y * (pHigh_t + pLow_t) + 6 * z := by rfl

@[simp, grind =]
lemma hourlyQuadObj_apply (pLow_t pHigh_t Q y z : ℝ) :
    hourlyQuadObj pLow_t pHigh_t Q y z =
      2 * Q * (pHigh_t ^ 2 + pHigh_t * pLow_t + pLow_t ^ 2) +
        3 * y * (pHigh_t + pLow_t) + 6 * z := by rfl

/-- Single-hour linear surrogate objective $f(y, z) := y (\bar{p}^0_t + \underline{p}^0_t) + 2 z$.
-/
def hourlyLinearObj (pLow_t pHigh_t y z : ℝ) : ℝ :=
  y * (pHigh_t + pLow_t) + 2 * z

lemma hourlyLinearObj_def (pLow_t pHigh_t y z : ℝ) :
    hourlyLinearObj pLow_t pHigh_t y z = y * (pHigh_t + pLow_t) + 2 * z := by rfl

@[simp, grind =]
lemma hourlyLinearObj_apply (pLow_t pHigh_t y z : ℝ) :
    hourlyLinearObj pLow_t pHigh_t y z = y * (pHigh_t + pLow_t) + 2 * z := by rfl

/-- At $Q = 0$, the hourly quadratic surrogate objective equals three times `hourlyLinearObj`. -/
theorem hourlyQuadObj_zero_eq_three_mul_hourlyLinearObj (pLow_t pHigh_t y z : ℝ) :
    hourlyQuadObj pLow_t pHigh_t 0 y z = 3 * hourlyLinearObj pLow_t pHigh_t y z := by
  simp only [hourlyQuadObj_apply, hourlyLinearObj_apply]
  ring

/-- Closed-form 1D interval integral of `hourlyQuadCostCurve`:
$$\int_{\underline{p}^0_t}^{\bar{p}^0_t} (Q x^2 + y x + z)\,\mathrm{d}x =
  \frac{1}{6}(\bar{p}^0_t - \underline{p}^0_t)\,g(Q, y, z).$$ -/
theorem integral_hourlyQuadCostCurve_eq (pLow_t pHigh_t Q y z : ℝ) :
    (∫ x in pLow_t..pHigh_t, hourlyQuadCostCurve Q y z x) =
      (1 / 6 : ℝ) * (pHigh_t - pLow_t) * hourlyQuadObj pLow_t pHigh_t Q y z := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Q * x ^ 2) MeasureTheory.volume pLow_t pHigh_t :=
    (by fun_prop : Continuous fun x : ℝ ↦ Q * x ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ y * x) MeasureTheory.volume pLow_t pHigh_t :=
    (by fun_prop : Continuous fun x : ℝ ↦ y * x).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ z) MeasureTheory.volume pLow_t pHigh_t :=
    intervalIntegrable_const
  simp only [hourlyQuadCostCurve_apply, hourlyQuadObj_apply]
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Single-hour customer payment
$c_b (\mathbf{p}^g_t)^\top \mathbf{1} - c_s (\mathbf{p}^\ell_t)^\top \mathbf{1}$
for time slice `t : T_idx` of a multi-period disaggregation profile indexed by `T_idx × d_idx`. -/
def slicePayment {T_idx d_idx : Type*} [Fintype d_idx] (cb cs : ℝ)
    (pG pL : T_idx × d_idx → ℝ) (t : T_idx) : ℝ :=
  customerPayment cb cs (fun i ↦ pG (t, i)) (fun i ↦ pL (t, i))

lemma slicePayment_def {T_idx d_idx : Type*} [Fintype d_idx] (cb cs : ℝ)
    (pG pL : T_idx × d_idx → ℝ) (t : T_idx) :
    slicePayment cb cs pG pL t =
      customerPayment cb cs (fun i ↦ pG (t, i)) (fun i ↦ pL (t, i)) := by rfl

@[simp, grind =]
lemma slicePayment_apply {T_idx d_idx : Type*} [Fintype d_idx] (cb cs : ℝ)
    (pG pL : T_idx × d_idx → ℝ) (t : T_idx) :
    slicePayment cb cs pG pL t =
      cb * ((fun i ↦ pG (t, i)) ⬝ᵥ onesVec d_idx) -
        cs * ((fun i ↦ pL (t, i)) ⬝ᵥ onesVec d_idx) := by
  rw [slicePayment, customerPayment_def]

/-- Robust feasibility of hourly quadratic cost curve parameters `(Q, y, z)` at time slot `t`
over the multi-period orthogonal disaggregation set $\mathcal{D}^+$: $Q \le 0$ and
$Q (p^0_t)^2 + y p^0_t + z \ge c_b (\mathbf{p}^g_t)^\top \mathbf{1} -
c_s (\mathbf{p}^\ell_t)^\top \mathbf{1}$ for all $(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell)
\in \mathcal{D}^+$. -/
def IsHourlyQuadFeasibleOrthog {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (Q y z : ℝ) : Prop :=
  Q ≤ 0 ∧
    ∀ w ∈ orthogDisaggSet D b W u,
      slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t)

lemma isHourlyQuadFeasibleOrthog_def {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasibleOrthog D b W u cb cs t Q y z =
      (Q ≤ 0 ∧
        ∀ w ∈ orthogDisaggSet D b W u,
          slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t)) := by rfl

/-- Robust feasibility of hourly quadratic cost curve parameters `(Q, y, z)` at time slot `t`
over the multi-period polyhedral disaggregation set $\mathcal{D}$ (Equation (34) of
`arXiv:2207.12685v1`, repaired from strict $Q < 0$ to concave $Q \le 0$). -/
def IsHourlyQuadFeasible {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (Q y z : ℝ) : Prop :=
  Q ≤ 0 ∧
    ∀ w ∈ polyDisaggSet D b W u,
      slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t)

lemma isHourlyQuadFeasible_def {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasible D b W u cb cs t Q y z =
      (Q ≤ 0 ∧
        ∀ w ∈ polyDisaggSet D b W u,
          slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t)) := by rfl

/-- Because $\mathcal{D}^+ \subseteq \mathcal{D}$, hourly quadratic feasibility over $\mathcal{D}$
implies hourly quadratic feasibility over $\mathcal{D}^+$. -/
theorem IsHourlyQuadFeasible.to_orthog {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    {cb cs : ℝ} {t : T_idx} {Q y z : ℝ}
    (h : IsHourlyQuadFeasible D b W u cb cs t Q y z) :
    IsHourlyQuadFeasibleOrthog D b W u cb cs t Q y z :=
  ⟨h.1, fun w hw ↦ h.2 w (orthogDisaggSet_subset_polyDisaggSet D b W u hw)⟩

/-- When $c_b \le c_s$, dropping elementwise orthogonality $\mathbf{p}^g \perp \mathbf{p}^\ell$
is exact for the hourly quadratic problem Equation (34) as well. -/
theorem isHourlyQuadFeasibleOrthog_iff_isHourlyQuadFeasible
    {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb ≤ cs) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasibleOrthog D b W u cb cs t Q y z ↔
      IsHourlyQuadFeasible D b W u cb cs t Q y z := by
  refine ⟨fun ⟨hQ, horth⟩ ↦ ⟨hQ, fun ⟨p0, pG, pL⟩ hw ↦ ?_⟩, IsHourlyQuadFeasible.to_orthog⟩
  have hw' := mem_polyDisaggSet_iff.mp hw
  have hG : (fun i ↦ orthogReduceG pG pL (t, i)) =
      orthogReduceG (fun i ↦ pG (t, i)) (fun i ↦ pL (t, i)) :=
    funext fun i ↦ by simp [orthogReduceG_apply]
  have hL : (fun i ↦ orthogReduceL pG pL (t, i)) =
      orthogReduceL (fun i ↦ pG (t, i)) (fun i ↦ pL (t, i)) :=
    funext fun i ↦ by simp [orthogReduceL_apply]
  have hslice_le :
      slicePayment cb cs pG pL t ≤
        slicePayment cb cs (orthogReduceG pG pL) (orthogReduceL pG pL) t := by
    rw [slicePayment_def, slicePayment_def, hG, hL]
    exact customerPayment_le_orthogReduce hcbcs (fun i ↦ hw'.2.2.1 (t, i))
      (fun i ↦ hw'.2.2.2 (t, i))
  exact le_trans hslice_le
    (horth (p0, orthogReduceG pG pL, orthogReduceL pG pL) (mem_orthogDisaggSet_orthogReduce hw))

/-! ### 2. Rank-one embedding, extreme-point reduction, and inter-temporal coupling -/

/-- Rank-one matrix $Q \, \mathbf{e}_t \mathbf{e}_t^\top$ supported on entry `(t, t)`. -/
def rankOneHourMatrix {T_idx : Type*} [DecidableEq T_idx] (t : T_idx) (Q : ℝ) :
    Matrix T_idx T_idx ℝ :=
  Matrix.of fun i j ↦ if i = t ∧ j = t then Q else 0

@[simp, grind =]
lemma rankOneHourMatrix_apply {T_idx : Type*} [DecidableEq T_idx] (t : T_idx) (Q : ℝ)
    (i j : T_idx) :
    rankOneHourMatrix t Q i j = if i = t ∧ j = t then Q else 0 := by rfl

/-- `-(rankOneHourMatrix t Q)` is positive semidefinite if and only if `Q ≤ 0`. -/
theorem neg_rankOneHourMatrix_posSemidef_iff {T_idx : Type*} [Finite T_idx] [DecidableEq T_idx]
    (t : T_idx) (Q : ℝ) :
    (-(rankOneHourMatrix t Q)).PosSemidef ↔ Q ≤ 0 := by
  cases nonempty_fintype T_idx
  constructor
  · intro hpsd
    have hdiag := hpsd.diag_nonneg (i := t)
    simp only [Matrix.neg_apply, rankOneHourMatrix_apply, and_self, ↓reduceIte] at hdiag
    linarith
  · intro hQ
    have heq :
        -(rankOneHourMatrix t Q) =
          (-Q) • Matrix.vecMulVec (Pi.single t 1) (Pi.single t 1) := by
      ext i j
      simp only [Matrix.neg_apply, rankOneHourMatrix_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi : i = t <;> by_cases hj : j = t <;> simp [hi, hj]
    rw [heq]
    exact (Matrix.posSemidef_vecMulVec_self (Pi.single t (1 : ℝ))).smul (neg_nonneg.mpr hQ)

/-- Evaluating `quadCostCurve` on `(rankOneHourMatrix t Q, Pi.single t y, z)` recovers
`hourlyQuadCostCurve Q y z (p0 t)`. -/
theorem quadCostCurve_rankOneHourMatrix {T_idx : Type*} [Fintype T_idx] [DecidableEq T_idx]
    (t : T_idx) (Q y z : ℝ) (p0 : T_idx → ℝ) :
    quadCostCurve (rankOneHourMatrix t Q) (Pi.single t y) z p0 =
      hourlyQuadCostCurve Q y z (p0 t) := by
  have hquad : p0 ⬝ᵥ (rankOneHourMatrix t Q *ᵥ p0) = Q * (p0 t) ^ 2 := by
    simp only [dotProduct, mulVec, rankOneHourMatrix_apply]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single t]
      · simp; ring
      · intro j _ hne; simp [hne]
      · intro ht; exact False.elim (ht (Finset.mem_univ t))
    · intro i _ hne
      simp [hne]
    · intro ht; exact False.elim (ht (Finset.mem_univ t))
  have hlin : p0 ⬝ᵥ Pi.single t y = y * p0 t := by
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  simp only [quadCostCurve_apply, hourlyQuadCostCurve_apply, hquad, hlin]

/-- Evaluating the multi-step surrogate objective `quadObj` on the rank-one embedding
`(rankOneHourMatrix t Q, Pi.single t y, z)` recovers the scalar objective `hourlyQuadObj` at slot
`t`. -/
theorem quadObj_rankOneHourMatrix_eq_hourlyQuadObj
    {T_idx : Type*} [Fintype T_idx] [LinearOrder T_idx] [DecidableEq T_idx]
    (pLow pHigh : T_idx → ℝ) (t : T_idx) (Q y z : ℝ) :
    quadObj pLow pHigh (rankOneHourMatrix t Q) (Pi.single t y) z =
      hourlyQuadObj (pLow t) (pHigh t) Q y z := by
  rw [quadObj_apply, hourlyQuadObj_apply]
  have hoff :
      (∑ i : T_idx, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        rankOneHourMatrix t Q i j * (pHigh i + pLow i) * (pHigh j + pLow j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hnot : ¬ (i = t ∧ j = t) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
    simp [rankOneHourMatrix_apply, hnot]
  have hdiag :
      (∑ i : T_idx,
        rankOneHourMatrix t Q i i * ((pHigh i) ^ 2 + pHigh i * pLow i + (pLow i) ^ 2)) =
        Q * ((pHigh t) ^ 2 + pHigh t * pLow t + (pLow t) ^ 2) := by
    rw [Finset.sum_eq_single t]
    · simp [rankOneHourMatrix_apply]
    · intro i _ hit; simp [rankOneHourMatrix_apply, hit]
    · intro ht; exact False.elim (ht (Finset.mem_univ t))
  have hlin : Pi.single t y ⬝ᵥ (pHigh + pLow) = y * (pHigh t + pLow t) := by
    simp [dotProduct, Pi.single_apply, ite_mul]
  rw [hoff, hdiag, hlin]
  ring

/-- **Rank-one multi-step embedding of the hourly quadratic problem (Equation (34)
$\leftrightarrow$ Equation (28))**: `IsHourlyQuadFeasible D b W u cb cs t Q y z` is equivalent to
semidefinite concavity `-(rankOneHourMatrix t Q).PosSemidef` together with cost-covering of
`quadCostCurve (rankOneHourMatrix t Q) (Pi.single t y) z` against `slicePayment`. -/
theorem isHourlyQuadFeasible_iff_forall_rankOne
    {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx] [DecidableEq T_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasible D b W u cb cs t Q y z ↔
      (-(rankOneHourMatrix t Q)).PosSemidef ∧
        ∀ w ∈ polyDisaggSet D b W u,
          slicePayment cb cs w.2.1 w.2.2 t ≤
            quadCostCurve (rankOneHourMatrix t Q) (Pi.single t y) z w.1 := by
  simp only [IsHourlyQuadFeasible, neg_rankOneHourMatrix_posSemidef_iff,
    quadCostCurve_rankOneHourMatrix]

/-- **Finite extreme-point characterization of the hourly quadratic cost curve (Equation (34))**:
when $c_b \le c_s$ and the multi-period net DER polyhedron has trivial recession cone
($\mathbf{W}\mathbf{r} \le \mathbf{0} \implies \mathbf{r} = \mathbf{0}$), `(Q, y, z)` is robustly
feasible for the inter-temporally coupled hourly problem if and only if $Q \le 0$ and the scalar
inequality holds at every extreme point
$(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{I} =
  \mathrm{extremePoints}(\mathcal{D})$. -/
theorem isHourlyQuadFeasible_iff_extremePoints
    {T_idx m d_idx : Type*} [Fintype T_idx] [Finite m] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    (hW_bdd : ∀ r : T_idx × d_idx → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasible D b W u cb cs t Q y z ↔
      Q ≤ 0 ∧
        ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
          slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t) := by
  classical
  let cG : T_idx × d_idx → ℝ := fun td ↦ if td.1 = t then cb else 0
  let cL : T_idx × d_idx → ℝ := fun td ↦ if td.1 = t then cs else 0
  have hpay : ∀ (pG pL : T_idx × d_idx → ℝ),
      slicePayment cb cs pG pL t = pG ⬝ᵥ cG - pL ⬝ᵥ cL := by
    intro pG pL
    simp only [slicePayment_apply, dotProduct, onesVec_apply, mul_one, cG, cL,
      Fintype.sum_prod_type]
    have hG_sum :
        (∑ x : T_idx, ∑ y_1 : d_idx, pG (x, y_1) * (if x = t then cb else 0)) =
          cb * ∑ i : d_idx, pG (t, i) := by
      rw [Finset.sum_eq_single t]
      · simp [Finset.mul_sum, mul_comm]
      · intro s _ hst; simp [hst]
      · intro ht; exact False.elim (ht (Finset.mem_univ t))
    have hL_sum :
        (∑ x : T_idx, ∑ y_1 : d_idx, pL (x, y_1) * (if x = t then cs else 0)) =
          cs * ∑ i : d_idx, pL (t, i) := by
      rw [Finset.sum_eq_single t]
      · simp [Finset.mul_sum, mul_comm]
      · intro s _ hst; simp [hst]
      · intro ht; exact False.elim (ht (Finset.mem_univ t))
    rw [hG_sum, hL_sum]
  let g : (T_idx → ℝ) × ((T_idx × d_idx) → ℝ) × ((T_idx × d_idx) → ℝ) → ℝ :=
    fun w ↦ hourlyQuadCostCurve Q y z (w.1 t) - slicePayment cb cs w.2.1 w.2.2 t
  have hg_eq : ∀ w,
      g w =
        innerQuadSlack 0 0 (rankOneHourMatrix t Q) (Pi.single t y) z w -
          (w.2.1 ⬝ᵥ cG - w.2.2 ⬝ᵥ cL) := by
    intro w
    change hourlyQuadCostCurve Q y z (w.1 t) - slicePayment cb cs w.2.1 w.2.2 t = _
    rw [hpay, innerQuadSlack_apply, ← quadCostCurve_apply, quadCostCurve_rankOneHourMatrix]
    ring
  rw [IsHourlyQuadFeasible]
  refine and_congr_right fun hQ ↦ ?_
  have hQpsd : (-(rankOneHourMatrix t Q)).PosSemidef :=
    (neg_rankOneHourMatrix_posSemidef_iff t Q).mpr hQ
  by_cases hne : (polyDisaggSet D b W u).Nonempty
  · rw [polyDisaggSet_eq_tauCeti_polyhedron]
    have hconc : ConcaveOn ℝ (TauCeti.polyhedron (disaggDual D W) (disaggRHS b u)) g := by
      have hbase :=
        concaveOn_innerQuadSlack (n := T_idx × d_idx) 0 0 hQpsd (Pi.single t y) z
          (TauCeti.convex_polyhedron (f := disaggDual D W) (c := disaggRHS b u))
      refine ⟨TauCeti.convex_polyhedron, fun w₁ hw₁ w₂ hw₂ a b_wt ha hb_wt hab ↦ ?_⟩
      have hb_ineq := hbase.2 hw₁ hw₂ ha hb_wt hab
      rw [hg_eq w₁, hg_eq w₂, hg_eq (a • w₁ + b_wt • w₂)]
      simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, add_dotProduct,
        smul_dotProduct, smul_eq_mul] at hb_ineq ⊢
      linarith
    have hrec : ∀ w ∈ TauCeti.polyhedron (disaggDual D W) (disaggRHS b u),
        ∀ r ∈ Set.recessionCone ℝ (TauCeti.polyhedron (disaggDual D W) (disaggRHS b u)),
        g w ≤ g (w + r) := by
      intro w _ r hr
      rw [← polyDisaggSet_eq_tauCeti_polyhedron] at hr
      obtain ⟨hr1, hrGL, hrG⟩ :=
        (mem_recessionCone_polyDisaggSet_iff_of_bounded hne hW_bdd).mp hr
      have hr_eq : r = (0, r.2.1, r.2.1) := by ext <;> simp [hr1, hrGL]
      rw [hr_eq, hg_eq w, hg_eq (w + (0, r.2.1, r.2.1)), innerQuadSlack_add_zero_ray]
      simp only [sub_zero, zero_mul, add_zero, Prod.snd_add, Prod.fst_add, add_dotProduct]
      have hdiff : r.2.1 ⬝ᵥ cG - r.2.1 ⬝ᵥ cL = (cb - cs) * ∑ i : d_idx, r.2.1 (t, i) := by
        simp only [dotProduct, cG, cL, Fintype.sum_prod_type]
        have h1 :
            (∑ x : T_idx, ∑ i : d_idx, r.2.1 (x, i) * (if x = t then cb else 0)) =
              cb * ∑ i : d_idx, r.2.1 (t, i) := by
          rw [Finset.sum_eq_single t]
          · simp [Finset.mul_sum, mul_comm]
          · intro s _ hst; simp [hst]
          · intro ht; exact False.elim (ht (Finset.mem_univ t))
        have h2 :
            (∑ x : T_idx, ∑ i : d_idx, r.2.1 (x, i) * (if x = t then cs else 0)) =
              cs * ∑ i : d_idx, r.2.1 (t, i) := by
          rw [Finset.sum_eq_single t]
          · simp [Finset.mul_sum, mul_comm]
          · intro s _ hst; simp [hst]
          · intro ht; exact False.elim (ht (Finset.mem_univ t))
        rw [h1, h2]; ring
      have hsum_nn : 0 ≤ ∑ i : d_idx, r.2.1 (t, i) :=
        Finset.sum_nonneg fun i _ ↦ hrG (t, i)
      have hnonpos : (cb - cs) * ∑ i : d_idx, r.2.1 (t, i) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcbcs) hsum_nn
      linarith
    have hiff := hconc.forall_mem_polyhedron_iff_extremePoints (disaggDual_line_free D W) hrec 0
    simp only [g, sub_nonneg] at hiff
    exact hiff
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Metric-boundedness form of `isHourlyQuadFeasible_iff_extremePoints`. -/
theorem isHourlyQuadFeasible_iff_extremePoints_of_isBounded
    {T_idx m d_idx : Type*} [Fintype T_idx] [Finite m] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {cb cs : ℝ} (hcbcs : cb ≤ cs) (t : T_idx) (Q y z : ℝ) :
    IsHourlyQuadFeasible D b W u cb cs t Q y z ↔
      Q ≤ 0 ∧
        ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
          slicePayment cb cs w.2.1 w.2.2 t ≤ hourlyQuadCostCurve Q y z (w.1 t) := by
  by_cases hne : (Matrix.matrixPolyhedron W u).Nonempty
  · exact isHourlyQuadFeasible_iff_extremePoints
      (fun _ hr ↦ eq_zero_of_mulVec_le_zero_of_isBounded hne hbdd hr) hcbcs t Q y z
  · have hemp : polyDisaggSet D b W u = ∅ := by
      refine Set.not_nonempty_iff_eq_empty.mp fun hD ↦ hne ?_
      obtain ⟨p, hp⟩ := (polyDisaggSet_nonempty_iff_exists_mulVec_le D b W u).mp hD
      exact ⟨p, hp⟩
    simp [IsHourlyQuadFeasible, hemp]

/-- Feasibility of hourly quadratic parameters `(Q, y, z)` on a decoupled single-period ($T = 1$)
slice model `(D_t, b_t, W_t, u_t)` ignoring inter-temporal coupling (Section III-C,
lines 745–753). -/
def IsDecoupledSingleStepQuadFeasible {m_t d_idx : Type*} [Fintype d_idx]
    (D_t : Matrix (Fin 1) d_idx ℝ) (b_t : Fin 1 → ℝ) (W_t : Matrix m_t d_idx ℝ) (u_t : m_t → ℝ)
    (cb cs : ℝ) (Q y z : ℝ) : Prop :=
  IsRobustQuadFeasible D_t b_t W_t u_t cb cs (Matrix.of fun _ _ ↦ Q) (fun _ ↦ y) z

/-- **Inter-temporal coupling dominates the decoupled $T = 1$ hourly cost curve** (Section III-C,
lines 745–753): whenever every multi-period feasible profile `(p0, pG, pL) ∈ D` projects at time
slot `t` into the decoupled single-step polyhedron `(fun _ ↦ p0 t, pG_t, pL_t) ∈ D_t`, any
decoupled $T = 1$ feasible hourly curve `(Q, y, z)` is feasible for the inter-temporally coupled
hourly problem Equation (34). -/
theorem isHourlyQuadFeasible_of_isDecoupledSingleStepQuadFeasible
    {T_idx m m_t d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    {D_t : Matrix (Fin 1) d_idx ℝ} {b_t : Fin 1 → ℝ}
    {W_t : Matrix m_t d_idx ℝ} {u_t : m_t → ℝ}
    (t : T_idx)
    (hproj : ∀ w ∈ polyDisaggSet D b W u,
      ((fun _ : Fin 1 ↦ w.1 t), (fun i ↦ w.2.1 (t, i)), (fun i ↦ w.2.2 (t, i))) ∈
        polyDisaggSet D_t b_t W_t u_t)
    {cb cs Q y z : ℝ}
    (hdec : IsDecoupledSingleStepQuadFeasible D_t b_t W_t u_t cb cs Q y z) :
    IsHourlyQuadFeasible D b W u cb cs t Q y z := by
  have hdec' := isRobustQuadFeasible_iff.mp hdec
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have hdiag := hdec'.1.diag_nonneg (i := (0 : Fin 1))
    simp only [Matrix.neg_apply, Matrix.of_apply] at hdiag
    linarith
  · have hle := hdec'.2 _ (hproj w hw)
    simp only [slicePayment_def, hourlyQuadCostCurve_apply, quadCostCurve_apply, mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply] at hle ⊢
    linarith

/-- Hourly linear generation cost curve feasibility over $\mathcal{D}^+$ (Section III-C, line 746,
corresponding to $Q = 0$). -/
def IsHourlyLinearFeasibleOrthog {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (y z : ℝ) : Prop :=
  ∀ w ∈ orthogDisaggSet D b W u, slicePayment cb cs w.2.1 w.2.2 t ≤ y * w.1 t + z

/-- Hourly linear generation cost curve feasibility over $\mathcal{D}$. -/
def IsHourlyLinearFeasible {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    (D : Matrix T_idx (T_idx × d_idx) ℝ) (b : T_idx → ℝ)
    (W : Matrix m (T_idx × d_idx) ℝ) (u : m → ℝ)
    (cb cs : ℝ) (t : T_idx) (y z : ℝ) : Prop :=
  ∀ w ∈ polyDisaggSet D b W u, slicePayment cb cs w.2.1 w.2.2 t ≤ y * w.1 t + z

/-- Exactness of dropping orthogonality for the hourly linear cost curve when $c_b \le c_s$. -/
theorem isHourlyLinearFeasibleOrthog_iff_isHourlyLinearFeasible
    {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb ≤ cs) (t : T_idx) (y z : ℝ) :
    IsHourlyLinearFeasibleOrthog D b W u cb cs t y z ↔
      IsHourlyLinearFeasible D b W u cb cs t y z := by
  have hiff := isHourlyQuadFeasibleOrthog_iff_isHourlyQuadFeasible
    (D := D) (b := b) (W := W) (u := u) hcbcs t 0 y z
  simp only [IsHourlyQuadFeasibleOrthog, IsHourlyQuadFeasible, le_rfl, true_and,
    hourlyQuadCostCurve_apply, zero_mul, zero_add] at hiff
  exact hiff

/-- Any robustly feasible hourly linear curve `(y, z)` embeds into `IsHourlyQuadFeasible` with
$Q = 0$. -/
theorem IsHourlyLinearFeasible.to_quad_zero {T_idx m d_idx : Type*} [Fintype T_idx] [Fintype d_idx]
    {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    {cb cs : ℝ} {t : T_idx} {y z : ℝ}
    (h : IsHourlyLinearFeasible D b W u cb cs t y z) :
    IsHourlyQuadFeasible D b W u cb cs t 0 y z :=
  ⟨le_rfl, fun w hw ↦ by simpa [hourlyQuadCostCurve] using h w hw⟩

/-! ### 3. Quadratic-over-linear dominance and Equation (34a) strict-domain witness -/

/-- **Quadratic-over-linear dominance** (Section IV-A, lines 806–807 and 847): for any robustly
feasible linear cost curve $(\mathbf{y}^*, z^*)$, the triple $(0, \mathbf{y}^*, z^*)$ is robustly
feasible for the quadratic problem with $g(0, \mathbf{y}^*, z^*) = 3 f(\mathbf{y}^*, z^*)$, so any
quadratic optimal objective $g^*$ satisfies $g^* \le 3 f^*$ (equivalently $g^* / 3 \le f^*$). -/
theorem quadratic_dominates_linear_obj {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx]
    [Fintype n] {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (pLow pHigh : T_idx → ℝ) {cb cs : ℝ}
    {y_lin : T_idx → ℝ} {z_lin : ℝ} (hlin : IsRobustLinearFeasible D b W u cb cs y_lin z_lin)
    {Q_quad : Matrix T_idx T_idx ℝ} {y_quad : T_idx → ℝ} {z_quad : ℝ}
    (hquad_opt : ∀ Q y z, IsRobustQuadFeasible D b W u cb cs Q y z →
      quadObj pLow pHigh Q_quad y_quad z_quad ≤ quadObj pLow pHigh Q y z) :
    IsRobustQuadFeasible D b W u cb cs (0 : Matrix T_idx T_idx ℝ) y_lin z_lin ∧
      quadObj pLow pHigh Q_quad y_quad z_quad ≤ 3 * linearObj pLow pHigh y_lin z_lin ∧
      quadObj pLow pHigh Q_quad y_quad z_quad / 3 ≤ linearObj pLow pHigh y_lin z_lin := by
  have hzero_feas : IsRobustQuadFeasible D b W u cb cs (0 : Matrix T_idx T_idx ℝ) y_lin z_lin :=
    hlin.to_quad_zero
  have hle : quadObj pLow pHigh Q_quad y_quad z_quad ≤ 3 * linearObj pLow pHigh y_lin z_lin := by
    rw [← quadObj_zero_eq_three_mul_linearObj pLow pHigh y_lin z_lin]
    exact hquad_opt 0 y_lin z_lin hzero_feas
  exact ⟨hzero_feas, hle, by linarith⟩

/-- **Hourly quadratic-over-linear dominance** (Sections III-C and IV-C): for any robustly feasible
hourly linear cost curve $(y^*, z^*)$, the triple $(0, y^*, z^*)$ is feasible for the hourly
quadratic problem `IsHourlyQuadFeasible` with `hourlyQuadObj pLow_t pHigh_t 0 y* z* =
3 * hourlyLinearObj pLow_t pHigh_t y* z*`, so any hourly quadratic optimal objective $g^*$
satisfies $g^* \le 3 f^*$ (equivalently $g^* / 3 \le f^*$). -/
theorem hourly_quadratic_dominates_linear_obj {T_idx m d_idx : Type*} [Fintype T_idx]
    [Fintype d_idx] {D : Matrix T_idx (T_idx × d_idx) ℝ} {b : T_idx → ℝ}
    {W : Matrix m (T_idx × d_idx) ℝ} {u : m → ℝ}
    (pLow_t pHigh_t : ℝ) {cb cs : ℝ} {t : T_idx}
    {y_lin z_lin : ℝ} (hlin : IsHourlyLinearFeasible D b W u cb cs t y_lin z_lin)
    {Q_quad y_quad z_quad : ℝ}
    (hquad_opt : ∀ Q y z, IsHourlyQuadFeasible D b W u cb cs t Q y z →
      hourlyQuadObj pLow_t pHigh_t Q_quad y_quad z_quad ≤ hourlyQuadObj pLow_t pHigh_t Q y z) :
    IsHourlyQuadFeasible D b W u cb cs t 0 y_lin z_lin ∧
      hourlyQuadObj pLow_t pHigh_t Q_quad y_quad z_quad ≤
        3 * hourlyLinearObj pLow_t pHigh_t y_lin z_lin ∧
      hourlyQuadObj pLow_t pHigh_t Q_quad y_quad z_quad / 3 ≤
        hourlyLinearObj pLow_t pHigh_t y_lin z_lin := by
  have hzero_feas : IsHourlyQuadFeasible D b W u cb cs t 0 y_lin z_lin := hlin.to_quad_zero
  have hle : hourlyQuadObj pLow_t pHigh_t Q_quad y_quad z_quad ≤
      3 * hourlyLinearObj pLow_t pHigh_t y_lin z_lin := by
    rw [← hourlyQuadObj_zero_eq_three_mul_hourlyLinearObj pLow_t pHigh_t y_lin z_lin]
    exact hquad_opt 0 y_lin z_lin hzero_feas
  exact ⟨hzero_feas, hle, by linarith⟩

/-- **Source erratum witness for Equation (34a) ($Q < 0$ vs $Q \le 0$)**: on the bounded 1-step,
1-DER box $0 \le p \le 1$ with $p^0 = p^g - p^\ell$ and $0 < c_b = 1 < c_s = 2$:
- the exact aggregate power box bounds are `aggPowerLower D b W u 0 = 0` and
  `aggPowerUpper D b W u 0 = 1`;
- $(Q, y, z) = (0, 1, 0)$ satisfies `IsHourlyQuadFeasible` with `hourlyQuadObj 0 1 0 1 0 = 3`;
- every hourly feasible $(Q, y, z)$ with strict $Q < 0$ has `3 < hourlyQuadObj 0 1 Q y z`;
- for every $\delta > 0$, there exist $Q < 0$ and $(y, z)$ feasible with
  `hourlyQuadObj 0 1 Q y z < 3 + δ`, so the infimum over strict $Q < 0$ is $3$ and is unattained.
-/
theorem exists_counterexample_strict_neg_Q_infimum_unattained :
    let D : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := 0
    let W : Matrix ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (Fin 1 × Fin 1) ℝ :=
      compileBoxMatrix (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)
    let u : (Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) → ℝ := compileBoxRHS 0 1 0
    Bornology.IsBounded (Matrix.matrixPolyhedron W u) ∧
      aggPowerLower D b W u 0 = 0 ∧
      aggPowerUpper D b W u 0 = 1 ∧
      IsHourlyQuadFeasible D b W u 1 2 0 0 1 0 ∧
      hourlyQuadObj 0 1 0 1 0 = 3 ∧
      (∀ Q y z : ℝ, Q < 0 → IsHourlyQuadFeasible D b W u 1 2 0 Q y z →
        3 < hourlyQuadObj 0 1 Q y z) ∧
      (∀ δ : ℝ, 0 < δ → ∃ Q y z : ℝ,
        Q < 0 ∧ IsHourlyQuadFeasible D b W u 1 2 0 Q y z ∧
        hourlyQuadObj 0 1 Q y z < 3 + δ) := by
  intro D b W u
  have hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u) :=
    isBounded_matrixPolyhedron_of_forall_mulVec_le_zero u recession_eq_zero_compileBox_one
  have hmem0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 × Fin 1 → ℝ), 0) ∈ polyDisaggSet D b W u := by
    rw [mem_polyDisaggSet_iff]
    refine ⟨by ext t; simp [b], ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    rw [← isCompactDERFeasible_iff, isCompactDERFeasible_compileBox_iff]
    constructor <;> rintro ⟨t, i⟩ <;> fin_cases t <;> fin_cases i <;> simp
  have hmem1 :
      ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 × Fin 1 ↦ (1 : ℝ)), 0) ∈
        polyDisaggSet D b W u := by
    rw [mem_polyDisaggSet_iff]
    refine ⟨by ext t; fin_cases t; simp [D, b, mulVec, dotProduct], ?_,
      fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
    rw [← isCompactDERFeasible_iff, isCompactDERFeasible_compileBox_iff]
    constructor <;> rintro ⟨t, i⟩ <;> fin_cases t <;> fin_cases i <;> simp [Matrix.one_mulVec]
  have hbounds : ∀ w ∈ polyDisaggSet D b W u, 0 ≤ w.1 0 ∧ w.1 0 ≤ 1 := by
    rintro ⟨p0, pG, pL⟩ hw
    obtain ⟨hp0, hW, _, _⟩ := mem_polyDisaggSet_iff.mp hw
    have hbox : (0 : Fin 1 × Fin 1 → ℝ) ≤
        (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *ᵥ (pG - pL) + 0 ∧
        (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *ᵥ (pG - pL) + 0 ≤ 1 := by
      rwa [← isCompactDERFeasible_compileBox_iff, isCompactDERFeasible_iff]
    have hp0_eq : p0 0 = pG (0, 0) - pL (0, 0) := by
      have h0 := congrFun hp0 0
      simpa [D, b, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] using h0
    exact ⟨by simpa [hp0_eq, Matrix.one_mulVec] using hbox.1 (0, 0),
      by simpa [hp0_eq, Matrix.one_mulVec] using hbox.2 (0, 0)⟩
  have hlow_eq : aggPowerLower D b W u 0 = 0 := by
    refine le_antisymm ?_ ?_
    · exact (aggPowerLower_le_and_le_aggPowerUpper hbdd hmem0 0).1
    · rw [(aggPowerLower_eq_sInf_polyDisaggSet D b W u 0).1]
      exact le_csInf ⟨0, _, hmem0, rfl⟩ fun _ ⟨w, hw, hx⟩ ↦ hx ▸ (hbounds w hw).1
  have hhigh_eq : aggPowerUpper D b W u 0 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [(aggPowerUpper_eq_sSup_polyDisaggSet D b W u 0).1]
      exact csSup_le ⟨1, _, hmem1, rfl⟩ fun _ ⟨w, hw, hx⟩ ↦ hx ▸ (hbounds w hw).2
    · exact (aggPowerLower_le_and_le_aggPowerUpper hbdd hmem1 0).2
  refine ⟨hbdd, hlow_eq, hhigh_eq, ⟨le_rfl, ?_⟩, by norm_num [hourlyQuadObj_apply], ?_, ?_⟩
  · rintro ⟨p0, pG, pL⟩ hw
    obtain ⟨hp0, _, _, hpL⟩ := mem_polyDisaggSet_iff.mp hw
    have hp0_eq : p0 0 = pG (0, 0) - pL (0, 0) := by
      have h0 := congrFun hp0 0
      simpa [D, b, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] using h0
    have hpL0 : 0 ≤ pL (0, 0) := hpL (0, 0)
    simp only [slicePayment_apply, hourlyQuadCostCurve_apply, dotProduct_onesVec,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, zero_add, one_mul,
      hp0_eq]
    linarith
  · intro Q y z hQ hfeas
    have h0 := hfeas.2 _ hmem0
    have h1 := hfeas.2 _ hmem1
    simp only [slicePayment_apply, hourlyQuadCostCurve_apply, dotProduct_onesVec,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
      mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow, mul_one] at h0 h1
    simp only [hourlyQuadObj_apply]
    linarith
  · intro δ hδ
    refine ⟨-(δ / 4), 1 + δ / 4, 0, by linarith, ⟨by linarith, ?_⟩, ?_⟩
    · rintro ⟨p0, pG, pL⟩ hw
      obtain ⟨hp0, _, _, hpL⟩ := mem_polyDisaggSet_iff.mp hw
      obtain ⟨hp0_lo, hp0_hi⟩ := hbounds (p0, pG, pL) hw
      have hp0_eq : p0 0 = pG (0, 0) - pL (0, 0) := by
        have h0 := congrFun hp0 0
        simpa [D, b, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] using h0
      have hpL0 : 0 ≤ pL (0, 0) := hpL (0, 0)
      have hquad_nn : 0 ≤ (δ / 4) * p0 0 * (1 - p0 0) :=
        mul_nonneg (mul_nonneg (by linarith) hp0_lo) (sub_nonneg.mpr hp0_hi)
      simp only [slicePayment_apply, hourlyQuadCostCurve_apply, dotProduct_onesVec,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_zero]
      nlinarith
    · simp only [hourlyQuadObj_apply]
      linarith

end Papers.arxiv_2207_12685
