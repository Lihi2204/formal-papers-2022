module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.HelmertMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Orthogonal Change of Variables, Helmert Fiber Bounds, and Laplace Asymptotic

This module formalizes the orthogonal change of variables, piecewise-linear fiber bounds,
non-asymptotic MGF bound, and Laplace asymptotic from Section 8 (lines 1421–1508) of Yihan Zhang
and Shashank Vatedka, *Multiple Packing: Lower Bounds via Infinite Constellations*
(`arXiv:2211.04407`, `multipack-ppp-journal-mod2.tex`).

## Mathematical overview

1. **Orthogonal change of variables and piecewise-linear fiber $[g_1, g_2]$**:
   - Orthogonal transformation of the MGF integral over $[-K, K]^L$ onto $U^\top [-1, 1]^L$ and
     Fubini reduction to the $(L - 1)$-dimensional projected cube `projectedHelmertCube L` with
     continuous fiber bounds `helmertFiberLower` ($g_1$) and `helmertFiberUpper` ($g_2$)
     satisfying $g_2(0) - g_1(0) = 2\sqrt{L}$ and $g_2(y') - g_1(y') \le 2\sqrt{L}$ everywhere
     (`\eqref{eqn:rewritten}`–`\eqref{eqn:gl-def}`).
2. **Non-asymptotic MGF upper bound and Laplace asymptotic (`\eqref{eqn:lapace-result}`)**:
   - Exact universal MGF upper bound
     $(2K)^{-L} \int_{[-K, K]^L} \mathrm{e}^{-\lambda g(x)}\,\mathrm{d}x \le
       \left(\frac{\pi}{(2K)^2 \lambda}\right)^{(L - 1) / 2} \sqrt{L}$ for all $K, \lambda > 0$.
   - Exact Laplace asymptotic equivalence (`\eqref{eqn:lapace-result}`) as $K \to \infty$.

## Main declarations

- `Papers.arxiv_2211_04407.helmertInitDot`,
  `Papers.arxiv_2211_04407.helmertFiberLower`,
  `Papers.arxiv_2211_04407.helmertFiberUpper`,
  `Papers.arxiv_2211_04407.projectedHelmertCube`,
  `Papers.arxiv_2211_04407.helmertFiberDiff_zero`,
  `Papers.arxiv_2211_04407.helmertFiberDiff_le`,
  `Papers.arxiv_2211_04407.projectedHelmertCube_props`,
  `Papers.arxiv_2211_04407.scaledCube_mgf_eq_projectedHelmertCube`,
  `Papers.arxiv_2211_04407.scaledCube_mgf_le`,
  `Papers.arxiv_2211_04407.isEquivalent_projectedHelmertCube_laplace`

## Source correspondence

- `\eqref{eqn:rewritten}`–`\eqref{eqn:gl-def}`:
  `helmertInitDot`, `helmertFiberLower`, `helmertFiberUpper`, `projectedHelmertCube`,
  `helmertFiberDiff_zero`, `helmertFiberDiff_le`, `projectedHelmertCube_props`,
  `scaledCube_mgf_eq_projectedHelmertCube`
- Section 8.1 upper bound & `\eqref{eqn:lapace-result}`:
  `scaledCube_mgf_le`, `isEquivalent_projectedHelmertCube_laplace`

## Formalization Notes

None for the orthogonal change of variables and Laplace asymptotic in this module; see
`Papers/arxiv_2211_04407/QuadFormLDP.lean` and `README.md#formalization-notes` for Lemma
.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators Matrix Pointwise

/-! ### 3. Orthogonal Change of Variables, Fiber Bounds, and Laplace Asymptotic -/

section FiberAndLaplace

/-- The row sum $h_r(y') = \sum_{i < L - 1} U_{r, i}\, y'_i$ (`\eqref{eqn:to-be-cont-lap}`). -/
def helmertInitDot (L : ℕ) (r : Fin L) (y' : EuclideanSpace ℝ (Fin (L - 1))) : ℝ :=
  ∑ i : Fin (L - 1), helmertMatrix L r ⟨i.1, by
    have : i.1 < L - 1 := i.2
    omega⟩ * y' i

/-- Definitional unfolding of `helmertInitDot`. -/
theorem helmertInitDot_def (L : ℕ) (r : Fin L) (y' : EuclideanSpace ℝ (Fin (L - 1))) :
    helmertInitDot L r y' =
      ∑ i : Fin (L - 1), helmertMatrix L r ⟨i.1, by have : i.1 < L - 1 := i.2; omega⟩ * y' i :=
  by rfl

/-- Splitting `(U y)_r` into `helmertInitDot` and the last coordinate `y_{L-1} / √L`. -/
private lemma helmertMatrix_mulVec_snoc {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (r : Fin (d + 1)) :
    (helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t) r =
      helmertInitDot (d + 1) r y' + (Real.sqrt (d + 1))⁻¹ * t := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, helmertInitDot_def]
  have hlast : helmertMatrix (d + 1) r (Fin.last d) * t = (Real.sqrt (d + 1))⁻¹ * t := by
    rw [helmertMatrix_def, Matrix.of_apply]
    simp
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc]
  rfl

/-- Continuity of `helmertInitDot L r`. -/
private lemma continuous_helmertInitDot (L : ℕ) (r : Fin L) :
    Continuous (helmertInitDot L r) := by
  change Continuous fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
    ∑ i : Fin (L - 1), helmertMatrix L r ⟨i.1, by have := i.2; omega⟩ * y' i
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (L - 1) ↦ ℝ) i)

/-- Lower fiber bound $g_1(y') = \max_{r \in [L]} \sqrt{L}\,(-1 - h_r(y'))$
(`\eqref{eqn:to-be-cont-lap}`). -/
def helmertFiberLower (L : ℕ) (y' : EuclideanSpace ℝ (Fin (L - 1))) : ℝ :=
  if hL : 1 ≤ L then
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    Finset.univ.sup' Finset.univ_nonempty fun r : Fin L ↦
      Real.sqrt L * (-1 - helmertInitDot L r y')
  else 0

/-- Definitional unfolding of `helmertFiberLower` for $L \ge 1$. -/
theorem helmertFiberLower_def {L : ℕ} (hL : 1 ≤ L)
    (y' : EuclideanSpace ℝ (Fin (L - 1))) :
    helmertFiberLower L y' =
      have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
      Finset.univ.sup' Finset.univ_nonempty fun r : Fin L ↦
        Real.sqrt L * (-1 - helmertInitDot L r y') := by
  simp [helmertFiberLower, hL]

/-- Upper fiber bound $g_2(y') = \min_{r \in [L]} \sqrt{L}\,(1 - h_r(y'))$
(`\eqref{eqn:to-be-cont-lap}`). -/
def helmertFiberUpper (L : ℕ) (y' : EuclideanSpace ℝ (Fin (L - 1))) : ℝ :=
  if hL : 1 ≤ L then
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    Finset.univ.inf' Finset.univ_nonempty fun r : Fin L ↦
      Real.sqrt L * (1 - helmertInitDot L r y')
  else 0

/-- Definitional unfolding of `helmertFiberUpper` for $L \ge 1$. -/
theorem helmertFiberUpper_def {L : ℕ} (hL : 1 ≤ L)
    (y' : EuclideanSpace ℝ (Fin (L - 1))) :
    helmertFiberUpper L y' =
      have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
      Finset.univ.inf' Finset.univ_nonempty fun r : Fin L ↦
        Real.sqrt L * (1 - helmertInitDot L r y') := by
  simp [helmertFiberUpper, hL]

/-- The projected polytope $(U^\top [-1, 1]^L)|_{[t_1, \dots, t_{L-1}]} \subseteq \mathbb{R}^{L-1}$
where the vertical fiber $[g_1(y'), g_2(y')]$ is nonempty (`\eqref{eqn:to-be-cont-lap}`). -/
def projectedHelmertCube (L : ℕ) : Set (EuclideanSpace ℝ (Fin (L - 1))) :=
  {y' | helmertFiberLower L y' ≤ helmertFiberUpper L y'}

/-- Definitional unfolding of `projectedHelmertCube`. -/
theorem mem_projectedHelmertCube_iff {L : ℕ} {y' : EuclideanSpace ℝ (Fin (L - 1))} :
    y' ∈ projectedHelmertCube L ↔ helmertFiberLower L y' ≤ helmertFiberUpper L y' := by rfl

/-- Continuity of `helmertFiberLower L`. -/
theorem continuous_helmertFiberLower (L : ℕ) : Continuous (helmertFiberLower L) := by
  by_cases hL : 1 ≤ L
  · have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    have heq : helmertFiberLower L = fun y' ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : Fin L ↦
          Real.sqrt L * (-1 - helmertInitDot L r y') := by
      ext y'; exact helmertFiberLower_def hL y'
    rw [heq]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun r _ ↦
      continuous_const.mul (continuous_const.sub (continuous_helmertInitDot L r))
  · have heq : helmertFiberLower L = fun _ ↦ 0 := by
      ext y'; simp [helmertFiberLower, hL]
    rw [heq]
    exact continuous_const

/-- Continuity of `helmertFiberUpper L`. -/
theorem continuous_helmertFiberUpper (L : ℕ) : Continuous (helmertFiberUpper L) := by
  by_cases hL : 1 ≤ L
  · have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    have heq : helmertFiberUpper L = fun y' ↦
        Finset.univ.inf' Finset.univ_nonempty fun r : Fin L ↦
          Real.sqrt L * (1 - helmertInitDot L r y') := by
      ext y'; exact helmertFiberUpper_def hL y'
    rw [heq]
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun r _ ↦
      continuous_const.mul (continuous_const.sub (continuous_helmertInitDot L r))
  · have heq : helmertFiberUpper L = fun _ ↦ 0 := by
      ext y'; simp [helmertFiberUpper, hL]
    rw [heq]
    exact continuous_const

/-- Continuity of the fiber width $g_2(y') - g_1(y')$. -/
theorem continuous_helmertFiberDiff (L : ℕ) :
    Continuous (fun y' ↦ helmertFiberUpper L y' - helmertFiberLower L y') :=
  (continuous_helmertFiberUpper L).sub (continuous_helmertFiberLower L)

/-- Value of $g_1(0) = -\sqrt{L}$ ($L \ge 1$). -/
@[simp]
theorem helmertFiberLower_zero {L : ℕ} (hL : 1 ≤ L) :
    helmertFiberLower L 0 = -Real.sqrt L := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [helmertFiberLower_def hL]
  have h0 : ∀ r : Fin L, helmertInitDot L r 0 = 0 := fun r ↦ by
    simp [helmertInitDot_def]
  simp_rw [h0]
  have hconst : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin L ↦
      Real.sqrt L * (-1 - 0)) = Real.sqrt L * (-1 - 0) :=
    Finset.sup'_const _ _
  rw [hconst]
  ring

/-- Value of $g_2(0) = \sqrt{L}$ ($L \ge 1$). -/
@[simp]
theorem helmertFiberUpper_zero {L : ℕ} (hL : 1 ≤ L) :
    helmertFiberUpper L 0 = Real.sqrt L := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [helmertFiberUpper_def hL]
  have h0 : ∀ r : Fin L, helmertInitDot L r 0 = 0 := fun r ↦ by
    simp [helmertInitDot_def]
  simp_rw [h0]
  have hconst : (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin L ↦
      Real.sqrt L * (1 - 0)) = Real.sqrt L * (1 - 0) :=
    Finset.inf'_const _ _
  rw [hconst]
  ring

/-- Value of the fiber width at the origin: $g_2(0) - g_1(0) = 2\sqrt{L}$ (`\eqref{eqn:gl-def}`). -/
theorem helmertFiberDiff_zero {L : ℕ} (hL : 1 ≤ L) :
    helmertFiberUpper L 0 - helmertFiberLower L 0 = 2 * Real.sqrt L := by
  rw [helmertFiberUpper_zero hL, helmertFiberLower_zero hL]
  ring

/-- Uniform fiber-width bound: for **every** $L \ge 1$ and **every** $y' \in \mathbb{R}^{L-1}$,
$g_2(y') - g_1(y') \le 2\sqrt{L}$! -/
theorem helmertFiberDiff_le {L : ℕ} (hL : 1 ≤ L)
    (y' : EuclideanSpace ℝ (Fin (L - 1))) :
    helmertFiberUpper L y' - helmertFiberLower L y' ≤ 2 * Real.sqrt L := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let r₀ : Fin L := ⟨0, hL⟩
  have hup : helmertFiberUpper L y' ≤ Real.sqrt L * (1 - helmertInitDot L r₀ y') := by
    rw [helmertFiberUpper_def hL]
    exact Finset.inf'_le _ (Finset.mem_univ r₀)
  have hlo : Real.sqrt L * (-1 - helmertInitDot L r₀ y') ≤ helmertFiberLower L y' := by
    rw [helmertFiberLower_def hL]
    exact Finset.le_sup' (fun r : Fin L ↦ Real.sqrt L * (-1 - helmertInitDot L r y'))
      (Finset.mem_univ r₀)
  linarith

/-- Nonnegativity of `helmertFiberUpper - helmertFiberLower` on `projectedHelmertCube L`. -/
theorem helmertFiberDiff_nonneg_of_mem {L : ℕ} {y' : EuclideanSpace ℝ (Fin (L - 1))}
    (hy' : y' ∈ projectedHelmertCube L) :
    0 ≤ helmertFiberUpper L y' - helmertFiberLower L y' :=
  sub_nonneg.mpr hy'

/-- Fiber characterization of the unit cube after Helmert rotation:
for $L = d + 1$, $U(\mathrm{snoc}(y', t)) \in [-1, 1]^{d+1}$ iff $t \in [g_1(y'), g_2(y')]$. -/
private lemma helmert_snoc_mem_cubeGauge_iff {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) ↦ ℝ)).symm
        ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t)) ∈ cubeGauge (d + 1) ↔
      t ∈ Icc (helmertFiberLower (d + 1) y') (helmertFiberUpper (d + 1) y') := by
  have hL : 1 ≤ d + 1 := Nat.succ_pos d
  have hL_pos : (0 : ℝ) < d + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (d + 1) := Real.sqrt_pos.mpr hL_pos
  have hs_cast : Real.sqrt ((d + 1 : ℕ) : ℝ) = Real.sqrt ((d : ℝ) + 1) := by
    push_cast
    rfl
  have : Nonempty (Fin (d + 1)) := Fin.pos_iff_nonempty.mp hL
  rw [mem_cubeGauge, mem_Icc, helmertFiberLower_def hL, helmertFiberUpper_def hL,
    Finset.sup'_le_iff, Finset.le_inf'_iff]
  simp only [PiLp.continuousLinearEquiv_symm_apply, mem_Icc, Finset.mem_univ, forall_true_left]
  have hforall : (∀ i : Fin (d + 1),
      -1 ≤ (helmertMatrix (d + 1) *ᵥ Fin.snoc y'.ofLp t) i ∧
        (helmertMatrix (d + 1) *ᵥ Fin.snoc y'.ofLp t) i ≤ 1) ↔
      (∀ r : Fin (d + 1), -1 ≤ (helmertMatrix (d + 1) *ᵥ Fin.snoc y'.ofLp t) r) ∧
        (∀ r : Fin (d + 1), (helmertMatrix (d + 1) *ᵥ Fin.snoc y'.ofLp t) r ≤ 1) :=
    forall_and
  rw [hforall]
  refine and_congr ?_ ?_
  · refine forall_congr' fun r ↦ ?_
    rw [helmertMatrix_mulVec_snoc, hs_cast]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h hsqrt_pos.le
      rw [mul_neg_one, mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h'
      linarith
    · intro h
      have h' : -Real.sqrt (d + 1) ≤ Real.sqrt (d + 1) * helmertInitDot (d + 1) r y' + t := by
        linarith
      have h'' := mul_le_mul_of_nonneg_left h' (inv_pos.mpr hsqrt_pos).le
      rw [mul_neg, inv_mul_cancel₀ hsqrt_pos.ne', mul_add, ← mul_assoc,
        inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at h''
      exact h''
  · refine forall_congr' fun r ↦ ?_
    rw [helmertMatrix_mulVec_snoc, hs_cast]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h hsqrt_pos.le
      rw [mul_one, mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h'
      linarith
    · intro h
      have h' : Real.sqrt (d + 1) * helmertInitDot (d + 1) r y' + t ≤ Real.sqrt (d + 1) := by
        linarith
      have h'' := mul_le_mul_of_nonneg_left h' (inv_pos.mpr hsqrt_pos).le
      rw [inv_mul_cancel₀ hsqrt_pos.ne', mul_add, ← mul_assoc,
        inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at h''
      exact h''

/-- Helper lemma on `d + 1` showing `y' ∈ projectedHelmertCube (d + 1)` implies
`‖y'‖ ≤ √(d + 1)`. -/
private lemma norm_le_sqrt_of_mem_projectedHelmertCube_succ (d : ℕ)
    (y' : EuclideanSpace ℝ (Fin d)) (hy' : y' ∈ projectedHelmertCube (d + 1)) :
    ‖y'‖ ≤ Real.sqrt (d + 1) := by
  let t : ℝ := helmertFiberLower (d + 1) y'
  have ht_le : t ≤ helmertFiberUpper (d + 1) y' := mem_projectedHelmertCube_iff.mp hy'
  have ht_mem : t ∈ Icc (helmertFiberLower (d + 1) y') (helmertFiberUpper (d + 1) y') :=
    ⟨le_rfl, ht_le⟩
  have hcube := (helmert_snoc_mem_cubeGauge_iff y' t).mpr ht_mem
  let x : EuclideanSpace ℝ (Fin (d + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) ↦ ℝ)).symm
      ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t))
  have hx_norm_sq : ‖x‖ ^ 2 ≤ (d + 1 : ℝ) := by
    have hsq : ‖x‖ ^ 2 = ∑ r : Fin (d + 1), (x r) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    rw [hsq]
    calc ∑ r : Fin (d + 1), (x r) ^ 2
      _ ≤ ∑ _ : Fin (d + 1), (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          have hr := (mem_cubeGauge.mp hcube) r
          have habs : |x r| ≤ 1 := abs_le.mpr ⟨hr.1, hr.2⟩
          rw [← sq_abs]
          nlinarith [abs_nonneg (x r)]
      _ = (d + 1 : ℝ) := by simp
  have hortho_norm : ‖x‖ ^ 2 = ‖y'‖ ^ 2 + t ^ 2 := by
    have hdot : dotProduct ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t))
          ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t)) =
        dotProduct (Fin.snoc y'.ofLp t) (Fin.snoc y'.ofLp t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        helmertMatrix_transpose_mul_self, Matrix.one_mulVec]
    have hx_dot : ‖x‖ ^ 2 =
        dotProduct ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t))
          ((helmertMatrix (d + 1)).mulVec (Fin.snoc y'.ofLp t)) := by
      have hsq : ‖x‖ ^ 2 = ∑ r : Fin (d + 1), (x r) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
      rw [hsq, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [x, sq]
    have hy_dot : dotProduct (Fin.snoc y'.ofLp t) (Fin.snoc y'.ofLp t) = ‖y'‖ ^ 2 + t ^ 2 := by
      rw [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
      have hy_sq : ‖y'‖ ^ 2 = ∑ i : Fin d, (y' i) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y'
      rw [hy_sq]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc, sq]
      · ring
    rw [hx_dot, hdot, hy_dot]
  have hysq : ‖y'‖ ^ 2 ≤ (d + 1 : ℝ) := by linarith [sq_nonneg t]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast hysq)

/-- Compactness, closedness, measurability, and interior containment of $0$ for
`projectedHelmertCube L` ($L \ge 1$). -/
theorem projectedHelmertCube_props {L : ℕ} (hL : 1 ≤ L) :
    IsCompact (projectedHelmertCube L) ∧ IsClosed (projectedHelmertCube L) ∧
      MeasurableSet (projectedHelmertCube L) ∧ (0 : EuclideanSpace ℝ (Fin (L - 1))) ∈
        interior (projectedHelmertCube L) := by
  have hclosed : IsClosed (projectedHelmertCube L) :=
    isClosed_le (continuous_helmertFiberLower L) (continuous_helmertFiberUpper L)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, L = d + 1 := ⟨L - 1, by omega⟩
  have hcomp : IsCompact (projectedHelmertCube (d + 1)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1 - 1)))
      (Real.sqrt (d + 1))).of_isClosed_subset hclosed fun y' hy' ↦ by
        rw [mem_closedBall_zero_iff]
        exact norm_le_sqrt_of_mem_projectedHelmertCube_succ d y' hy'
  have hint : (0 : EuclideanSpace ℝ (Fin (d + 1 - 1))) ∈
      interior (projectedHelmertCube (d + 1)) := by
    let U : Set (EuclideanSpace ℝ (Fin (d + 1 - 1))) :=
      {y' | helmertFiberLower (d + 1) y' < helmertFiberUpper (d + 1) y'}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_helmertFiberLower (d + 1)) (continuous_helmertFiberUpper (d + 1))
    have hU_sub : U ⊆ projectedHelmertCube (d + 1) := fun y' hy' ↦
      mem_projectedHelmertCube_iff.mpr (le_of_lt hy')
    have h0U : (0 : EuclideanSpace ℝ (Fin (d + 1 - 1))) ∈ U := by
      change helmertFiberLower (d + 1) 0 < helmertFiberUpper (d + 1) 0
      rw [helmertFiberLower_zero hL, helmertFiberUpper_zero hL]
      have hpos : (0 : ℝ) < Real.sqrt ((d + 1 : ℕ) : ℝ) := by positivity
      linarith
    exact interior_maximal hU_sub hU_open h0U
  exact ⟨hcomp, hclosed, hclosed.measurableSet, hint⟩

/-- Orthogonal linear isometry on `EuclideanSpace ℝ (Fin L)` induced by `helmertMatrix L`. -/
private def helmertLinearIsometryEquiv (L : ℕ) :
    EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L) :=
  { toLinearEquiv :=
      { toFun := fun y ↦ (WithLp.toLp 2 ((helmertMatrix L).mulVec y.ofLp))
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
        invFun := fun z ↦ (WithLp.toLp 2 ((helmertMatrix L)ᵀ.mulVec z.ofLp))
        left_inv := fun y ↦ by
          ext i
          simp [Matrix.mulVec_mulVec, helmertMatrix_transpose_mul_self]
        right_inv := fun z ↦ by
          ext i
          simp [Matrix.mulVec_mulVec, helmertMatrix_mul_transpose_self] }
    norm_map' := fun y ↦ by
      have hsq : ‖WithLp.toLp 2 ((helmertMatrix L).mulVec y.ofLp)‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hdot : (∑ i : Fin L, ((helmertMatrix L).mulVec y.ofLp i) ^ 2) =
            dotProduct ((helmertMatrix L).mulVec y.ofLp) ((helmertMatrix L).mulVec y.ofLp) := by
          simp [dotProduct, sq]
        rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          helmertMatrix_transpose_mul_self, Matrix.one_mulVec]
        simp [dotProduct, sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Homeomorphism splitting `EuclideanSpace ℝ (Fin (d + 1))` into `EuclideanSpace ℝ (Fin d) × ℝ`
via `Fin.snoc`. -/
private def snocHomeomorph (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) where
  toEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
      invFun := fun y ↦ (WithLp.toLp 2 (Fin.init y.ofLp), y.ofLp (Fin.last d))
      left_inv := fun ⟨y', t⟩ ↦ by
        ext
        · simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
      right_inv := fun y ↦ by
        ext i
        simp [Fin.snoc_init_self] }
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp ?_
    refine continuous_pi (f := fun (p : EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin (d + 1)) ↦
      Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 i) fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j =>
      have hcast : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 j.castSucc) =
          fun p ↦ p.1 j := by
        funext p
        simp [Fin.snoc_castSucc]
      rw [hcast]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst
    | last =>
      have hlast : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 (Fin.last d)) =
          Prod.snd := by
        funext p
        simp [Fin.snoc_last]
      rw [hlast]
      exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      have hinit : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ Fin.init y.ofLp j) =
          fun y ↦ y j.castSucc := by
        ext y
        simp [Fin.init_def]
      rw [hinit]
      exact PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j.castSucc
    · exact PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)

/-- Volume-preserving measurable equivalence splitting `EuclideanSpace ℝ (Fin (d + 1))`
into `EuclideanSpace ℝ (Fin d) × ℝ` via `Fin.snoc`. -/
private def snocMeasurableEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (snocHomeomorph d).toMeasurableEquiv

private lemma measurePreserving_snocMeasurableEquiv (d : ℕ) :
    MeasurePreserving (snocMeasurableEquiv d) volume volume := by
  let e₁ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (Fin d → ℝ) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e₂ : (Fin d → ℝ) × ℝ ≃ᵐ ℝ × (Fin d → ℝ) := MeasurableEquiv.prodComm
  let e₃ : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  let e₄ : (Fin (d + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
  have h1 : MeasurePreserving e₁ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).prod
      (MeasurePreserving.id volume)
  have h2 : MeasurePreserving e₂ volume volume := Measure.measurePreserving_swap
  have h3 : MeasurePreserving e₃ volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ)
      (Fin.last d)).symm
  have h4 : MeasurePreserving e₄ volume volume := PiLp.volume_preserving_toLp (Fin (d + 1))
  have hcomp : (((e₁.trans e₂).trans e₃).trans e₄ :
      (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin (d + 1))) =
      snocMeasurableEquiv d := by
    funext ⟨y', t⟩
    ext i
    change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last d) t y'.ofLp i =
      Fin.snoc (α := fun _ ↦ ℝ) y'.ofLp t i
    cases i using Fin.lastCases with
    | cast j =>
      rw [← Fin.succAbove_last_apply j, Fin.insertNth_apply_succAbove, Fin.succAbove_last_apply,
        Fin.snoc_castSucc]
    | last =>
      rw [Fin.insertNth_apply_same, Fin.snoc_last]
  have hmp : MeasurePreserving (((e₁.trans e₂).trans e₃).trans e₄) volume volume :=
    h4.comp (h3.comp (h2.comp h1))
  rwa [hcomp] at hmp

/-- Orthogonal change of variables + Fubini (`\eqref{eqn:rewritten}`–`\eqref{eqn:to-be-cont-lap}`):
for $L \ge 2$, $K > 0$, and $\lambda \in \mathbb{R}$,
$$\frac{1}{(2K)^L} \int_{[-K, K]^L} \mathrm{e}^{-\lambda\, g(x)}\,\mathrm{d}x =
  \frac{1}{2^L} \int_{\mathrm{projectedHelmertCube}(L)}
    \mathrm{e}^{-K^2 \lambda \|y'\|^2} (g_2(y') - g_1(y'))\,\mathrm{d}y'.$$ -/
theorem scaledCube_mgf_eq_projectedHelmertCube {L : ℕ} (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K)
    (lam : ℝ) :
    ((2 * K) ^ L)⁻¹ * ∫ x in scaledCube L K, Real.exp (-lam * centeringQuadForm x.ofLp) =
      ((2 : ℝ) ^ L)⁻¹ *
        ∫ y' in projectedHelmertCube L,
          Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
            (helmertFiberUpper L y' - helmertFiberLower L y') := by
  have hL_ge1 : 1 ≤ L := by omega
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, L = d + 1 := ⟨L - 1, by omega⟩
  have hscale_eq : ∫ x in scaledCube (d + 1) K, Real.exp (-lam * centeringQuadForm x.ofLp) =
      K ^ (d + 1) * ∫ t in cubeGauge (d + 1),
        Real.exp (-K ^ 2 * lam * centeringQuadForm t.ofLp) := by
    have hs : K • cubeGauge (d + 1) = scaledCube (d + 1) K := smul_cubeGauge hK
    have hch := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-lam * centeringQuadForm x.ofLp))
      (cubeGauge (d + 1)) hK
    rw [hs, finrank_euclideanSpace_fin, smul_eq_mul] at hch
    have hhom : ∀ t : EuclideanSpace ℝ (Fin (d + 1)),
        centeringQuadForm ((K • t).ofLp) = K ^ 2 * centeringQuadForm t.ofLp := fun t ↦ by
      simp only [centeringQuadForm_def, PiLp.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum]
      ring
    have heq_f : (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
          Real.exp (-lam * centeringQuadForm (K • t).ofLp)) =
        fun t ↦ Real.exp (-K ^ 2 * lam * centeringQuadForm t.ofLp) := by
      ext t; rw [hhom t]; congr 1; ring
    rw [heq_f] at hch
    have hmul := congrArg (K ^ (d + 1) * ·) hch
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hK _).ne', one_mul] at hmul
    exact hmul.symm
  let U_lie := helmertLinearIsometryEquiv (d + 1)
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := U_lie ⁻¹' cubeGauge (d + 1)
  have hortho_eq : ∫ t in cubeGauge (d + 1), Real.exp (-K ^ 2 * lam * centeringQuadForm t.ofLp) =
      ∫ y in S, Real.exp (-K ^ 2 * lam * ∑ i : Fin d, y.ofLp i.castSucc ^ 2) := by
    have hmp : MeasurePreserving U_lie volume volume := U_lie.measurePreserving
    have hemb : MeasurableEmbedding U_lie :=
      U_lie.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hset : ∫ y in S, Real.exp (-K ^ 2 * lam * centeringQuadForm (U_lie y).ofLp) =
        ∫ t in cubeGauge (d + 1), Real.exp (-K ^ 2 * lam * centeringQuadForm t.ofLp) := by
      have himg : U_lie '' S = cubeGauge (d + 1) := U_lie.image_preimage _
      rw [← himg, hmp.setIntegral_image_emb hemb
        (fun t ↦ Real.exp (-K ^ 2 * lam * centeringQuadForm t.ofLp)) S]
    rw [← hset]
    refine setIntegral_congr_fun
      ((isAdmissibleGauge_cubeGauge (d + 1)).isCompact.measurableSet.preimage
        U_lie.continuous.measurable) fun y _ ↦ ?_
    have hquad := centeringQuadForm_helmertMatrix_mulVec hL_ge1 y.ofLp
    change Real.exp (-K ^ 2 * lam * centeringQuadForm ((helmertMatrix (d + 1)).mulVec y.ofLp)) = _
    rw [hquad]
    congr 2
  let Φ := snocMeasurableEquiv d
  have hΦ_mp := measurePreserving_snocMeasurableEquiv d
  have hfubini : ∫ y in S, Real.exp (-K ^ 2 * lam * ∑ i : Fin d, y.ofLp i.castSucc ^ 2) =
      ∫ y' in projectedHelmertCube (d + 1),
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
          (helmertFiberUpper (d + 1) y' - helmertFiberLower (d + 1) y') := by
    let S_pair : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Φ ⁻¹' S
    have hS_pair_mem : ∀ (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        (y', t) ∈ S_pair ↔
          t ∈ Icc (helmertFiberLower (d + 1) y') (helmertFiberUpper (d + 1) y') := fun y' t ↦ by
      change (U_lie (Φ (y', t))) ∈ cubeGauge (d + 1) ↔ _
      exact helmert_snoc_mem_cubeGauge_iff y' t
    have hpre : ∫ p in S_pair, Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2) =
        ∫ y in S, Real.exp (-K ^ 2 * lam * ∑ i : Fin d, y.ofLp i.castSucc ^ 2) := by
      have himg : Φ '' S_pair = S := Φ.image_preimage S
      rw [← himg, hΦ_mp.setIntegral_image_emb Φ.measurableEmbedding _ S_pair]
      refine setIntegral_congr_fun
        (((isAdmissibleGauge_cubeGauge (d + 1)).isCompact.measurableSet.preimage
          U_lie.continuous.measurable).preimage Φ.measurable) fun ⟨y', t⟩ _ ↦ ?_
      have hnorm : ‖y'‖ ^ 2 = ∑ i : Fin d, (Φ (y', t)).ofLp i.castSucc ^ 2 := by
        have hsq : ‖y'‖ ^ 2 = ∑ i : Fin d, (y' i) ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y'
        rw [hsq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (Φ (y', t)).ofLp i.castSucc = y'.ofLp i := by
          change Fin.snoc (α := fun _ ↦ ℝ) y'.ofLp t i.castSucc = y'.ofLp i
          simp
        rw [hi]
      rw [hnorm]
    rw [← hpre]
    have hS_pair_comp : IsCompact S_pair := by
      have hS_comp : IsCompact S :=
        U_lie.toHomeomorph.isClosedEmbedding.isCompact_preimage
          (isAdmissibleGauge_cubeGauge (d + 1)).isCompact
      exact (snocHomeomorph d).isCompact_preimage.mpr hS_comp
    have hint_pair : Integrable (S_pair.indicator fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2)) (volume.prod volume) := by
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2)) := by fun_prop
      exact (hcont.continuousOn.integrableOn_compact hS_pair_comp).integrable_indicator
        hS_pair_comp.measurableSet
    rw [← integral_indicator hS_pair_comp.measurableSet, Measure.volume_eq_prod,
      integral_prod _ hint_pair]
    have hinner : ∀ y' : EuclideanSpace ℝ (Fin d),
        (∫ t : ℝ, S_pair.indicator (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2)) (y', t)) =
        (projectedHelmertCube (d + 1)).indicator
          (fun y' : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
            (helmertFiberUpper (d + 1) y' - helmertFiberLower (d + 1) y')) y' := by
      intro y'
      by_cases hy' : y' ∈ projectedHelmertCube (d + 1)
      · rw [Set.indicator_of_mem hy']
        have hind_eq : (fun t : ℝ ↦ S_pair.indicator (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2)) (y', t)) =
            (Icc (helmertFiberLower (d + 1) y') (helmertFiberUpper (d + 1) y')).indicator
              (fun _ ↦ Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2)) := by
          ext t
          by_cases ht : (y', t) ∈ S_pair
          · have ht_icc := (hS_pair_mem y' t).mp ht
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_icc]
          · have ht_icc :
                t ∉ Icc (helmertFiberLower (d + 1) y') (helmertFiberUpper (d + 1) y') :=
              fun h ↦ ht ((hS_pair_mem y' t).mpr h)
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht_icc]
        rw [hind_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hy'), mul_comm]
      · rw [Set.indicator_of_notMem hy']
        have hzero : ∀ t : ℝ, S_pair.indicator (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Real.exp (-K ^ 2 * lam * ‖p.1‖ ^ 2)) (y', t) = 0 := fun t ↦ by
          apply Set.indicator_of_notMem
          intro ht
          exact hy' (mem_projectedHelmertCube_iff.mpr
            (((hS_pair_mem y' t).mp ht).1.trans ((hS_pair_mem y' t).mp ht).2))
        simp_rw [hzero, integral_zero]
    simp_rw [hinner]
    have hP_meas : MeasurableSet (projectedHelmertCube (d + 1)) :=
      (projectedHelmertCube_props hL_ge1).2.2.1
    exact integral_indicator hP_meas
  rw [hscale_eq, hortho_eq, hfubini, mul_pow, mul_inv, mul_assoc, ← mul_assoc ((K ^ (d + 1))⁻¹),
    inv_mul_cancel₀ (pow_pos hK _).ne', one_mul]

/-- Exact $n$-dimensional Gaussian integral
$\int_{\mathbb{R}^d} \mathrm{e}^{-b \|y\|^2}\,\mathrm{d}y = (\pi / b)^{d/2}$ for $b > 0$. -/
private lemma integral_exp_neg_mul_norm_sq {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖y‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin d → ℝ))]
  have heq : (fun y : Fin d → ℝ ↦ Real.exp (-b * ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) y‖ ^ 2)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (y i) ^ 2) := by
    ext y
    have hnorm : ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        EuclideanSpace.norm_sq_eq (MeasurableEquiv.toLp 2 (Fin d → ℝ) y)
    rw [hnorm, Finset.mul_sum, ← Real.exp_sum]
  rw [heq, integral_fintype_prod_volume_eq_pow fun s : ℝ ↦ Real.exp (-b * s ^ 2),
    integral_gaussian b, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos Real.pi_pos hb).le, Fintype.card_fin]
  congr 1
  ring

/-- **Exact universal non-asymptotic MGF upper bound** (Section 8.1):
for EVERY $L \ge 1$, $K > 0$, and $\lambda > 0$,
$$\frac{1}{(2K)^L} \int_{[-K, K]^L} \mathrm{e}^{-\lambda\, g(x)}\,\mathrm{d}x \le
  \left(\frac{\pi}{(2K)^2 \lambda}\right)^{(L - 1)/2} \sqrt{L}.$$ -/
theorem scaledCube_mgf_le {L : ℕ} (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam) :
    ((2 * K) ^ L)⁻¹ * ∫ x in scaledCube L K, Real.exp (-lam * centeringQuadForm x.ofLp) ≤
      (Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * Real.sqrt L := by
  have hL_ge1 : 1 ≤ L := by omega
  rw [scaledCube_mgf_eq_projectedHelmertCube hL hK lam]
  have hP_props := projectedHelmertCube_props hL_ge1
  have hP_comp : IsCompact (projectedHelmertCube L) := hP_props.1
  have hP_meas : MeasurableSet (projectedHelmertCube L) := hP_props.2.2.1
  have hint_lhs : IntegrableOn (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
      Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (helmertFiberUpper L y' - helmertFiberLower L y'))
      (projectedHelmertCube L) volume := by
    refine ContinuousOn.integrableOn_compact hP_comp ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
      (continuous_helmertFiberDiff L)).continuousOn
  have hint_rhs : IntegrableOn (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
      Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (2 * Real.sqrt L))
      (projectedHelmertCube L) volume := by
    refine ContinuousOn.integrableOn_compact hP_comp ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
      continuous_const).continuousOn
  have hmono1 : (∫ y' in projectedHelmertCube L,
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
          (helmertFiberUpper L y' - helmertFiberLower L y')) ≤
      ∫ y' in projectedHelmertCube L,
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (2 * Real.sqrt L) :=
    setIntegral_mono_on hint_lhs hint_rhs hP_meas fun y' _ ↦
      mul_le_mul_of_nonneg_left (helmertFiberDiff_le hL_ge1 y') (Real.exp_pos _).le
  have hgauss_int : Integrable (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
      Real.exp (-(K ^ 2 * lam) * ‖y'‖ ^ 2) * (2 * Real.sqrt L)) := by
    have hmp := PiLp.volume_preserving_toLp (Fin (L - 1))
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin (L - 1) → ℝ)).measurableEmbedding]
    have hprod_int : Integrable (fun y : Fin (L - 1) → ℝ ↦
        ∏ i : Fin (L - 1), Real.exp (-(K ^ 2 * lam) * (y i) ^ 2)) :=
      Integrable.fintype_prod
        (fun _ ↦ integrable_exp_neg_mul_sq (mul_pos (sq_pos_of_pos hK) hlam))
    have heq : (fun y : Fin (L - 1) → ℝ ↦
        Real.exp (-(K ^ 2 * lam) * ‖WithLp.toLp 2 y‖ ^ 2) * (2 * Real.sqrt L)) =
        fun y : Fin (L - 1) → ℝ ↦
          (∏ i : Fin (L - 1), Real.exp (-(K ^ 2 * lam) * (y i) ^ 2)) * (2 * Real.sqrt L) := by
      ext y
      congr 1
      have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin (L - 1), (y i) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y)
      rw [hnorm, Finset.mul_sum, ← Real.exp_sum]
    change Integrable (fun y : Fin (L - 1) → ℝ ↦
      Real.exp (-(K ^ 2 * lam) * ‖WithLp.toLp 2 y‖ ^ 2) * (2 * Real.sqrt L))
    rw [heq]
    exact hprod_int.mul_const _
  have hmono2 : (∫ y' in projectedHelmertCube L,
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (2 * Real.sqrt L)) ≤
      ∫ y' : EuclideanSpace ℝ (Fin (L - 1)),
        Real.exp (-(K ^ 2 * lam) * ‖y'‖ ^ 2) * (2 * Real.sqrt L) := by
    have heq : (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦
          Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (2 * Real.sqrt L)) =
        fun y' ↦ Real.exp (-(K ^ 2 * lam) * ‖y'‖ ^ 2) * (2 * Real.sqrt L) := by
      ext y'; ring_nf
    rw [heq]
    exact setIntegral_le_integral hgauss_int (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.exp_pos _).le (by positivity))
  have hval : ((2 : ℝ) ^ L)⁻¹ * ∫ y' : EuclideanSpace ℝ (Fin (L - 1)),
        Real.exp (-(K ^ 2 * lam) * ‖y'‖ ^ 2) * (2 * Real.sqrt L) =
      (Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * Real.sqrt L := by
    rw [integral_mul_const, integral_exp_neg_mul_norm_sq (mul_pos (sq_pos_of_pos hK) hlam)]
    have hpow2 : (2 : ℝ) ^ L = 2 ^ ((L - 1 : ℕ) : ℝ) * 2 := by
      have hL_eq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL_eq, pow_succ, ← Real.rpow_natCast]
    have h4 : (2 * K) ^ 2 * lam = 4 * (K ^ 2 * lam) := by ring
    have hrpow2 : (4 : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [hpow2, h4, show Real.pi / (4 * (K ^ 2 * lam)) = (Real.pi / (K ^ 2 * lam)) / 4 by ring,
      Real.div_rpow (div_nonneg Real.pi_pos.le (mul_pos (sq_pos_of_pos hK) hlam).le) zero_le_four,
      hrpow2]
    ring
  calc ((2 : ℝ) ^ L)⁻¹ * ∫ y' in projectedHelmertCube L,
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) * (helmertFiberUpper L y' - helmertFiberLower L y')
    _ ≤ ((2 : ℝ) ^ L)⁻¹ * ∫ y' : EuclideanSpace ℝ (Fin (L - 1)),
          Real.exp (-(K ^ 2 * lam) * ‖y'‖ ^ 2) * (2 * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left (hmono1.trans hmono2) (by positivity)
    _ = (Real.pi / ((2 * K) ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * Real.sqrt L := hval

/-- **Exact Laplace asymptotic (`\eqref{eqn:lapace-result}`)**:
for $L \ge 2$ and fixed $\lambda > 0$, as $K \to \infty$,
$$\int_{\mathrm{projectedHelmertCube}(L)}
  \mathrm{e}^{-K^2 \lambda \|y'\|^2} (g_2(y') - g_1(y'))\,\mathrm{d}y' \sim
  \left(\frac{\pi}{K^2 \lambda}\right)^{(L - 1)/2} \cdot 2\sqrt{L}.$$ -/
theorem isEquivalent_projectedHelmertCube_laplace {L : ℕ} (hL : 2 ≤ L) {lam : ℝ}
    (hlam : 0 < lam) :
    (fun K : ℝ ↦ ∫ y' in projectedHelmertCube L,
        Real.exp (-K ^ 2 * lam * ‖y'‖ ^ 2) *
          (helmertFiberUpper L y' - helmertFiberLower L y')) ~[atTop]
      fun K : ℝ ↦ (Real.pi / (K ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) * (2 * Real.sqrt L) := by
  have hL_ge1 : 1 ≤ L := by omega
  have hd : 0 < L - 1 := by omega
  have hprops := projectedHelmertCube_props hL_ge1
  let A := projectedHelmertCube L
  let f : EuclideanSpace ℝ (Fin (L - 1)) → ℝ := fun y' ↦ lam * ‖y'‖ ^ 2
  let g : EuclideanSpace ℝ (Fin (L - 1)) → ℝ :=
    fun y' ↦ helmertFiberUpper L y' - helmertFiberLower L y'
  have hf_cont : ContinuousOn f A := (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hf_min : ∀ y' ∈ A, y' ≠ 0 → f 0 < f y' := fun y' _ hy' ↦ by
    simpa [f] using mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hy'))
  have hf_c2 : ContDiffAt ℝ 2 f 0 := by
    have hsm : ContDiff ℝ 2 (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦ lam * ‖y'‖ ^ 2) :=
      contDiff_const.mul (contDiff_id.norm_sq ℝ)
    exact hsm.contDiffAt
  have hH_eq : TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin (L - 1)) ℝ) f 0 =
      (2 * lam) • (1 : Matrix (Fin (L - 1)) (Fin (L - 1)) ℝ) := by
    have hfderiv_f : (fun y' : EuclideanSpace ℝ (Fin (L - 1)) ↦ fderiv ℝ f y') =
        fun y' ↦ (2 * lam) • innerSL ℝ y' := by
      ext y' v
      have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (L - 1)) ↦ ‖x‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ y') y' := by
        simpa [two_smul] using
          TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin (L - 1))) y'
      have h2 : HasFDerivAt f (lam • ((2 : ℝ) • innerSL ℝ y')) y' := h1.const_smul lam
      rw [h2.fderiv, smul_smul, mul_comm lam 2]
    have h2nd : HasFDerivAt (fderiv ℝ f)
        ((2 * lam) • (innerSL ℝ : EuclideanSpace ℝ (Fin (L - 1)) →L[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin (L - 1))))) 0 := by
      change HasFDerivAt (fun y' ↦ fderiv ℝ f y') _ 0
      rw [hfderiv_f]
      exact (ContinuousLinearMap.hasFDerivAt (innerSL ℝ : EuclideanSpace ℝ (Fin (L - 1)) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin (L - 1))))).const_smul (2 * lam)
    have hhess_op : TauCeti.hessianOperator f 0 =
        (2 * lam) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (L - 1))) := by
      refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun w ↦ ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
      conv_lhs => rw [real_inner_comm]
      have hto := congrArg (fun T : EuclideanSpace ℝ (Fin (L - 1)) →L[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin (L - 1))) ↦ T v w)
        (TauCeti.toDual_hessianOperator f 0)
      change inner ℝ ((TauCeti.hessianOperator f 0) v) w = ((fderiv ℝ (fderiv ℝ f) 0) v) w at hto
      rw [hto, h2nd.fderiv]
      simp only [smul_apply, smul_eq_mul, mul_assoc]
      change 2 * (lam * inner ℝ v w) = 2 * (lam * inner ℝ w v)
      rw [real_inner_comm]
    rw [TauCeti.hessianMatrix_def, hhess_op]
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.one_apply]
  have hH_pos : (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin (L - 1)) ℝ) f 0).PosDef := by
    rw [hH_eq, show (2 * lam) • (1 : Matrix (Fin (L - 1)) (Fin (L - 1)) ℝ) =
        Matrix.diagonal (fun _ ↦ 2 * lam) by
          ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]]
    exact Matrix.PosDef.diagonal fun _ ↦ mul_pos zero_lt_two hlam
  have hg_int : IntegrableOn g A volume :=
    (continuous_helmertFiberDiff L).continuousOn.integrableOn_compact hprops.1
  have hg_cont : ContinuousAt g 0 := (continuous_helmertFiberDiff L).continuousAt
  have hgt0 : 0 < g 0 := by
    change 0 < helmertFiberUpper L 0 - helmertFiberLower L 0
    rw [helmertFiberDiff_zero hL_ge1]
    positivity
  have hlap := isEquivalent_laplace_interior_min hd hprops.1 hprops.2.2.2 hf_cont hf_min hf_c2
    hH_pos hg_int hg_cont hgt0
  have hlap_comp := hlap.comp_tendsto (Filter.tendsto_pow_atTop (two_ne_zero))
  refine (hlap_comp.congr_left (Eventually.of_forall fun K ↦ ?_)).congr_right
    ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ ?_)
  · dsimp only [Function.comp_apply, f, g]
    refine setIntegral_congr_fun hprops.2.2.1 fun y' _ ↦ ?_
    ring_nf
  · dsimp only [Function.comp_apply, f, g]
    rw [helmertFiberDiff_zero hL_ge1, hH_eq]
    have hdet : ((2 * lam) • (1 : Matrix (Fin (L - 1)) (Fin (L - 1)) ℝ)).det =
        (2 * lam) ^ (L - 1) := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hsqrt_det : Real.sqrt ((2 * lam) ^ (L - 1)) =
        (2 * lam) ^ (((L - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h2pi_split : (2 * Real.pi / K ^ 2) ^ (((L - 1 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) * (Real.pi / K ^ 2) ^ (((L - 1 : ℕ) : ℝ) / 2) := by
      rw [show 2 * Real.pi / K ^ 2 = 2 * (Real.pi / K ^ 2) by ring,
        Real.mul_rpow zero_le_two (div_nonneg Real.pi_pos.le (sq_nonneg K))]
    have h2lam_split : (2 * lam) ^ (((L - 1 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) * lam ^ (((L - 1 : ℕ) : ℝ) / 2) :=
      Real.mul_rpow zero_le_two hlam.le
    have hpi_div : (Real.pi / (K ^ 2 * lam)) ^ (((L - 1 : ℕ) : ℝ) / 2) =
        (Real.pi / K ^ 2) ^ (((L - 1 : ℕ) : ℝ) / 2) / lam ^ (((L - 1 : ℕ) : ℝ) / 2) := by
      rw [show Real.pi / (K ^ 2 * lam) = (Real.pi / K ^ 2) / lam by ring,
        Real.div_rpow (div_nonneg Real.pi_pos.le (sq_nonneg K)) hlam.le]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, one_mul, hdet, hsqrt_det, h2pi_split, h2lam_split, hpi_div]
    have h2pow : (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hlampow : lam ^ (((L - 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp [h2pow, hlampow]

end FiberAndLaplace

end Papers.arxiv_2211_04407
