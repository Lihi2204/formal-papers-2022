module

/- Source paper attribution (adapted work):
   Adapted from: Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis,
   "On a Boundary Updating Method for the Scalar Stefan Problem", arXiv:2202.06418,
   https://arxiv.org/abs/2202.06418. Copyright (c) 2022 Evangelos F. Magirou, Paraskevas
   Vassalos, and Nikolaos Barakitis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_06418.BoundaryImmobilization
public import Papers.arxiv_2202_06418.VariationalImprovement

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Compiling Counterexamples for Statement Discrepancies (`arXiv:2202.06418v1`)

Machine-checked counterexamples on genuine moving-boundary PDE, operator, tridiagonal-matrix, and
variational carriers demonstrating each statement discrepancy recorded in
`README.md#formalization-notes` for Magirou, Vassalos, and Barakitis (`arXiv:2202.06418v1`).

## Main declarations

* `Papers.arxiv_2202_06418.literal_neumann_negative_temp_counterexample`: counterexample to
  positivity and the positive-flux transform under the literal Neumann sign $U_x(0, t) = h(t) > 0$.
* `Papers.arxiv_2202_06418.reversal_neg_rhs_counterexample`: counterexample to the minus sign in
  $\mathcal{R}(s_1) \ge -\mathcal{R}(s_2)$ at the end of Section 3's reversal lemma.
* `Papers.arxiv_2202_06418.upper_sandwich_sign_counterexample`: counterexample to the flipped
  inequality and sign $s^* - \mathcal{P}^{1/2}(s)$ in Section 3's upper-domination chain.
* `Papers.arxiv_2202_06418.min_norm_degeneracy_counterexample`: counterexample showing $\min_t
  |s_1(t) - s_2(t)|$ vanishes for distinct interfaces $s_1 \ne s_2$.
* `Papers.arxiv_2202_06418.immobilized_stefan_missing_s_counterexample`: counterexample showing
  $\beta s'(t) \ne -F_\xi(1, t)$ when the factor $s(t)$ is omitted in Section 4.1.
* `Papers.arxiv_2202_06418.bim_rhs_matrix_singular_counterexample`: counterexample showing $R^n$
  can be singular while $L^n$ is invertible in Section 4.1.1's pseudocode.
* `Papers.arxiv_2202_06418.euler_lagrange_transversality_sign_counterexample`: counterexample
  showing $y'(T) = -U_x(y(T), T) \ne U_x(y(T), T)$ on the exact benchmark solution.

## Source correspondence

Corresponds to the discrepancies documented in `README.md#formalization-notes` for
`StefanVer3a.tex` (`arXiv:2202.06418v1`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_06418

open scoped Topology
open MovingBoundaryHeat

/-- Counterexample for the literal Neumann sign $U_x(0, t) = h(t) > 0$: on $s(t) = t$ and $T = 1$
with $h(t) = \exp t > 0$, the literal Fixed Boundary Neumann solution
$U(x, t) = 1 - \exp(t - x) = -\mathrm{exactStefanU}(x, t)$ satisfies $U(0, 1) = 1 - e < 0$,
refuting nonnegativity of $U$ when $U_x(0, t) = h(t) > 0$ is imposed instead of
$-U_x(0, t) = h(t) > 0$. -/
theorem literal_neumann_negative_temp_counterexample :
    IsFixedBoundaryLiteralNeumannSol 1 exactStefanS Real.exp (fun x t ↦ -exactStefanU x t) ∧
      (fun x t ↦ -exactStefanU x t) 0 1 < 0 := by
  have hN := (isStefanNeumannSol_exactStefan zero_lt_one).fixedSol
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact hN.heatSol.continuousOn.neg
  · simp
  · intro t _
    simp
  · intro x t hp
    refine ⟨(hN.heatSol.differentiableAt_time hp).fun_neg,
      (hN.heatSol.contDiffAt_space hp).neg, ?_⟩
    simp only [deriv.fun_neg, hN.heatSol.heat_eq hp]
  · intro t ht
    refine ⟨(hN.heatSol.differentiableOn_space ht).fun_neg, ?_⟩
    have hcongr : Set.EqOn
        (fun x ↦ derivWithin (fun y ↦ -exactStefanU y t) (Set.Icc 0 (exactStefanS t)) x)
        (fun x ↦ -derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) x)
        (Set.Icc 0 (exactStefanS t)) := by
      intro x _
      exact derivWithin.fun_neg
    exact (hN.heatSol.continuousOn_derivWithin_space ht).neg.congr hcongr
  · intro t ht
    have hneg : derivWithin (fun y ↦ -exactStefanU y t) (Set.Icc 0 (exactStefanS t)) 0 =
        -derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) 0 :=
      derivWithin.fun_neg
    rw [hneg]
    exact hN.flux_at_left ht
  · simp only [exactStefanU_apply, sub_zero, neg_sub]
    linarith [Real.add_one_lt_exp one_ne_zero]

/-- Counterexample for the typographical minus sign $\mathcal{R}(s_1) \ge -\mathcal{R}(s_2)$ in
Section 3's reversal lemma: on $(s_1, s_2) = (\mathrm{neumannPerturbedS}_1, \mathrm{exactStefanS})$
with $T = 1$ and $h(t) = \exp t$, at $t = 1$ one has $\mathcal{R}(s_1)(1) \ge 1$ and
$-\mathcal{R}(s_2)(1) = -1 < 0$, confirming $\mathcal{R}(s_1) \ge \mathcal{R}(s_2)$. -/
theorem reversal_neg_rhs_counterexample :
    neumannUpdateOp 1 Real.exp exactStefanS 1 = 1 ∧
      -(neumannUpdateOp 1 Real.exp exactStefanS 1) <
        neumannUpdateOp 1 Real.exp neumannPerturbedS₁ 1 := by
  have h1 := neumannUpdateOp_exactStefan zero_lt_one ⟨zero_le_one, le_rfl⟩
  rw [exactStefanS_apply] at h1
  have h2 := (neumann_reversal_and_sandwich_witness.2 1 ⟨zero_le_one, le_rfl⟩).1
  rw [exactStefanS_apply] at h2
  exact ⟨h1, by linarith⟩

/-- Counterexample for the sign and inequality direction in Section 3's upper-domination chain:
when $s^*(1) = 1$, $s(1) = 2$, and $\mathcal{R}(s)(1) = 0$, the half-averaged iterate satisfies
$\mathcal{P}^{1/2}(s)(1) = 1 = s^*(1)$, so $(s(1) - s^*(1))/2 = 1/2 > 0 = s^*(1) -
\mathcal{P}^{1/2}(s)(1)$, whereas the monotone chain
$\mathcal{R}(s)(1) - s^*(1) \le (\mathcal{R}(s)(1) - s^*(1))/2 \le \mathcal{P}^{1/2}(s)(1) - s^*(1)
\le (s(1) - s^*(1))/2 \le s(1) - s^*(1)$ holds. -/
theorem upper_sandwich_sign_counterexample :
    let R : (ℝ → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let sStar : ℝ → ℝ := fun t ↦ t
    let s : ℝ → ℝ := fun t ↦ 2 * t
    sStar 1 - modifiedOp (1 / 2) R s 1 < (s 1 - sStar 1) / 2 ∧
      R s 1 - sStar 1 ≤ (R s 1 - sStar 1) / 2 ∧
      (R s 1 - sStar 1) / 2 ≤ modifiedOp (1 / 2) R s 1 - sStar 1 ∧
      modifiedOp (1 / 2) R s 1 - sStar 1 ≤ (s 1 - sStar 1) / 2 ∧
      (s 1 - sStar 1) / 2 ≤ s 1 - sStar 1 := by
  dsimp only
  rw [modifiedOp_apply]
  norm_num

/-- Counterexample for the minimum expression $\min_{t \in [0, T]} |s_1(t) - s_2(t)|$ in Section 3:
two distinct admissible Stefan boundaries $s_1(t) = t$ and $s_2(t) = 2t$ on $[0, 1]$ agree at
$t = 0$, so $\inf_{t \in [0, 1]} |s_1(t) - s_2(t)| = 0$ even though $s_1 \ne s_2$, whereas
`intervalSupNorm 1 (fun t ↦ s₁ t - s₂ t) = 1 > 0`. -/
theorem min_norm_degeneracy_counterexample :
    IsStefanBoundary 1 (fun t : ℝ ↦ t) ∧
      IsStefanBoundary 1 (fun t : ℝ ↦ 2 * t) ∧
      sInf ((fun t : ℝ ↦ |t - 2 * t|) '' Set.Icc 0 1) = 0 ∧
      intervalSupNorm 1 (fun t : ℝ ↦ t - 2 * t) = 1 := by
  refine ⟨isStefanBoundary_exactStefanS zero_lt_one, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, by ring, (continuous_const.mul continuous_id).continuousOn,
      fun _ ht ↦ mul_pos zero_lt_two ht.1,
      (contDiffOn_const.mul contDiffOn_id)⟩
  · refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
      rintro _ ⟨t, _, rfl⟩
      exact abs_nonneg _
    · refine le_csInf ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      exact abs_nonneg _
  · refine le_antisymm (intervalSupNorm_le_of_forall zero_le_one fun t ht ↦ ?_) ?_
    · rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · have h1 := abs_apply_le_intervalSupNorm
        (f := fun t : ℝ ↦ t - 2 * t) (by fun_prop) ⟨zero_le_one, le_rfl⟩
      norm_num at h1
      exact h1

/-- Counterexample for the omitted factor $s(t)$ in Section 4.1's transformed Stefan condition: on
the exact benchmark solution $(s^*, U^*)$ with $\beta \equiv 1$, at $t = 1 / 2$ the immobilized
profile $F(\xi, t) = \exp(t(1 - \xi)) - 1$ has $-F_\xi(1, 1/2) = 1/2 = s^*(1/2)$, whereas
$\beta(s^*(1/2)) (s^*)'(1/2) = 1 \ne 1/2$. -/
theorem immobilized_stefan_missing_s_counterexample :
    -derivWithin (fun η ↦ immobilizeTemp exactStefanS exactStefanU η (1 / 2))
        (Set.Icc 0 1) 1 = 1 / 2 ∧
      (1 : ℝ) * derivWithin exactStefanS (Set.Ioc 0 1) (1 / 2) = 1 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := hasDerivWithinAt_immobilizeTemp_stefan_right
    (isStefanNeumannSol_exactStefan zero_lt_one) ht (by simp)
  have hd1 : derivWithin (fun η ↦ immobilizeTemp exactStefanS exactStefanU η (1 / 2))
      (Set.Icc 0 1) 1 =
      -(exactStefanS (1 / 2) * (1 * derivWithin exactStefanS (Set.Ioc 0 1) (1 / 2))) := by
    simpa [mul_assoc] using
      h1.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hds : derivWithin exactStefanS (Set.Ioc 0 1) (1 / 2) = 1 :=
    (hasDerivAt_id (1 / 2 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 (1 / 2) ht)
  rw [hds, exactStefanS_apply] at hd1
  refine ⟨by linarith, by linarith⟩

/-- Counterexample for the matrix inversion order in Section 4.1.1's pseudocode: for $N = 1$,
$\rho = 2$, and $\sigma \equiv 0$, $L^n = \mathrm{bimLeftMatrix}\ 1\ 2\ 0$ is invertible
($\det L^n = 16 \ne 0$), whereas $R^n = \mathrm{bimRightMatrix}\ 1\ 2\ 0$ is singular
($\det R^n = 0$) and has no inverse. -/
theorem bim_rhs_matrix_singular_counterexample :
    IsUnit (bimLeftMatrix 1 2 (fun _ ↦ 0)) ∧
      (bimRightMatrix 1 2 (fun _ ↦ 0)).det = 0 ∧
      ¬IsUnit (bimRightMatrix 1 2 (fun _ ↦ 0)) := by
  refine ⟨bimLeftMatrix_isUnit zero_lt_two fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [bimRightMatrix_apply]
  · intro hu
    have hdet : IsUnit (bimRightMatrix 1 2 (fun _ ↦ 0)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [Matrix.det_fin_two] at hdet
    simp [bimRightMatrix_apply] at hdet

/-- Counterexample for the free-endpoint transversality sign in Section 5's Euler–Lagrange
conditions: on the exact benchmark solution $(s^*, U^*)$ at $T = 1$, $(s^*)'(1) = 1 =
-U^*_x(s^*(1), 1) \ne U^*_x(s^*(1), 1) = -1$. -/
theorem euler_lagrange_transversality_sign_counterexample :
    derivWithin exactStefanS (Set.Ioc 0 1) 1 =
        -derivWithin (fun x ↦ exactStefanU x 1) (Set.Icc 0 (exactStefanS 1)) (exactStefanS 1) ∧
      derivWithin exactStefanS (Set.Ioc 0 1) 1 ≠
        derivWithin (fun x ↦ exactStefanU x 1) (Set.Icc 0 (exactStefanS 1)) (exactStefanS 1) := by
  have hst := (isStefanNeumannSol_exactStefan zero_lt_one).stefan_cond ⟨zero_lt_one, le_rfl⟩
  rw [one_mul] at hst
  have hds : derivWithin exactStefanS (Set.Ioc 0 1) 1 = 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)
  refine ⟨hst, ?_⟩
  rw [hst] at hds
  linarith

end Papers.arxiv_2202_06418
