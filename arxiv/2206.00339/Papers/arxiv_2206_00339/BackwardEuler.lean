module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v3), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.PeanoDissipative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2206_00339.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Euler Stability, Convergence, and Newton–Krylov Residuals

Formalization under standard Lean axioms of the single-rate backward Euler analysis for gradient
systems of center-based models, covering the one-sided Lipschitz condition
(`ODE.IsOneSidedLipschitzOn`), symmetric-part spectral bounds (`Matrix.symmPart`), nonlinear
potential dissipation, asymptotic potential and trajectory behavior, equilibrium persistence and
uniqueness, and the Algorithm IV Newton–Krylov residual, update, stopping
criterion, and GMRES accuracy bounds.

## Main declarations

- `isOneSidedLipschitzOn_of_fderiv_inner_le`,
  `inner_toEuclideanLin_le_maxEigenvalue_symmPart`,
  `isOneSidedLipschitzOn_of_symmPart_eigenvalue_le`: convex Fréchet-derivative and symmetric-part
  eigenvalue criteria for `ODE.IsOneSidedLipschitzOn`.
- `potential_sub_le_of_isOneSidedLipschitzOn`, `theorem3_backwardEuler_dissipation`,
  `theorem3_backwardEuler_dissipation_of_nonneg`: exact $c / 2$ potential dissipation inequality
  for backward Euler and its $c \ge 0$ specialization.
- `counterexample_eq_Vstab_quadratic`, `counterexample_eq_Vstab_cubicCBM`: disproofs of the
  literal $c - 1 / \Delta t$ dissipation inequality when $c < 0$ (quadratic potential on `ℝ` and
  1D cubic CBM on `EuclideanSpace ℝ (Fin 1 × Fin 1)` via `systemPotential`/`systemForce`).
- `corollary1_potential_tendsto_and_step_tendsto_zero`,
  `corollary1_potential_tendsto_of_dt_lt_inv`, `corollary1_tendsto_of_neg_oneSidedLip`,
  `corollary1_cluster_points_and_infDist`, `corollary1_tendsto_of_isolated_cluster_point`,
  `corollary1_cluster_points_finiteDimensional`, `counterexample_corollary1_unbounded`: asymptotic
  potential convergence, square-summable steps, contraction when $c < 0$, cluster-point/isolated
  convergence under compactness, and an unbounded counterexample.
- `backwardEuler_equilibrium_unique_global`, `backwardEuler_jacobian_posDef`,
  `backwardEuler_equilibrium_unique_local`: global and local equilibrium uniqueness.
- `backwardEulerResidual`, `backwardEulerResidual_eq_zero_iff`,
  `hasFDerivAt_backwardEulerResidual`, `newtonStep_eq_self_of_residual_zero`, `srbeNewtonNext`,
  `srbeNewtonStopCrit`, `gmres_inexact_newton_step_bound`, `srbe_jacobian_lower_eigenvalue`,
  `srbe_newton_inexact_step_bound`, `srbe_newton_stop_of_small_residual`,
  `srbe_newton_stop_at_root`: nonlinear backward Euler residual, Algorithm IV
  Newton update and stopping criterion, spectral coercivity bound, GMRES step error bounds, and
  sufficient residual / exact-root stopping results.

## Source correspondence

- Per Lötstedt and Sonja Mathias, arXiv:2206.00339v3, Section 3.3:
  ,  (`isOneSidedLipschitzOn_of_symmPart_eigenvalue_le`),
  Theorem 3, Corollary 1, , the GMRES stopping
  criterion (`gmres_inexact_newton_step_bound`), and Algorithm IV (,
  `srbeNewtonNext`, `srbeNewtonStopCrit`, `srbe_jacobian_lower_eigenvalue`,
  `srbe_newton_inexact_step_bound`, `srbe_newton_stop_of_small_residual`,
  `srbe_newton_stop_at_root`).

## Formalization Notes

- In arXiv:2206.00339v3, Theorem 3 writes `c` rather
  than `c / 2`; `c` holds when `c ≥ 0` (`theorem3_backwardEuler_dissipation_of_nonneg`) and fails
  when `c < 0` (`counterexample_eq_Vstab_quadratic`, `counterexample_eq_Vstab_cubicCBM`).
- In arXiv:2206.00339v3, Corollary 1 concludes `x^n → x^∞` without trajectory boundedness;
  `counterexample_corollary1_unbounded` disproves bare convergence, and
  `corollary1_tendsto_of_neg_oneSidedLip`, `corollary1_cluster_points_and_infDist`, and
  `corollary1_tendsto_of_isolated_cluster_point` establish repaired convergence.
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2206_00339

/-! ### One-sided Lipschitz condition and spectral bounds -/

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_convex_segment {B : Set E} (hB : Convex ℝ B) {a b : E}
    (ha : a ∈ B) (hb : b ∈ B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : a + t • (b - a) ∈ B := by
  have hcomb : (1 - t) • a + t • b ∈ B := hB ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rwa [show a + t • (b - a) = (1 - t) • a + t • b by rw [sub_smul, one_smul, smul_sub]; abel]

private lemma hasDerivAt_segment_map (a d : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • d) d t :=
  by simpa using ((hasDerivAt_id t).smul_const d).const_add a

/-- Fréchet-derivative criterion for `ODE.IsOneSidedLipschitzOn` on a convex set `B`:
if `F` has Fréchet derivative `DF w` at every `w ∈ B`, the directional derivative along each
segment in `B` is continuous on `[0, 1]`, and `⟪h, DF w h⟫_ℝ ≤ c * ‖h‖ ^ 2` for all `w ∈ B` and
`h : E`, then `ODE.IsOneSidedLipschitzOn F c B`. -/
theorem isOneSidedLipschitzOn_of_fderiv_inner_le {F : E → E} {DF : E → E →L[ℝ] E} {B : Set E}
    {c : ℝ} (hB : Convex ℝ B) (hDF : ∀ w ∈ B, HasFDerivAt F (DF w) w)
    (hcont : ∀ u ∈ B, ∀ v ∈ B,
      ContinuousOn (fun t : ℝ ↦ DF (v + t • (u - v)) (u - v)) (Set.Icc 0 1))
    (hbound : ∀ w ∈ B, ∀ h : E, ⟪h, DF w h⟫_ℝ ≤ c * ‖h‖ ^ 2) :
    ODE.IsOneSidedLipschitzOn F c B := by
  intro u hu v hv
  let γ : ℝ → E := fun t ↦ v + t • (u - v)
  let φ : ℝ → ℝ := fun t ↦ ⟪u - v, F (γ t)⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪u - v, DF (γ t) (u - v)⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hFγ : HasDerivAt (fun s ↦ F (γ s)) (DF (γ t) (u - v)) t :=
      (hDF (γ t) (mem_convex_segment hB hv hu ht)).comp_hasDerivAt t
        (hasDerivAt_segment_map v (u - v) t)
    exact ((innerSL ℝ (u - v)).hasFDerivAt.comp_hasDerivAt t hFγ).congr_deriv
      (innerSL_apply_apply ℝ (u - v) _)
  have hint : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
    (continuous_const.continuousOn.inner (hcont u hu v hv)).intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = ⟪u - v, F u - F v⟫_ℝ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [φ, γ, inner_sub_right]
  have hle : ∫ t in (0 : ℝ)..1, φ' t ≤ ∫ _ in (0 : ℝ)..1, c * ‖u - v‖ ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t ht ↦
      hbound (γ t) (mem_convex_segment hB hv hu ht) (u - v)
  have hconst : ∫ _ in (0 : ℝ)..1, c * ‖u - v‖ ^ 2 = c * ‖u - v‖ ^ 2 := by simp
  rw [real_inner_comm]
  linarith
end OneSidedLipschitz

section MatrixSymmetricPart

section FintypeMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma euclideanLin_eigenvectorBasis_sum {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (h : EuclideanSpace ℝ ι) :
    S.toEuclideanLin h =
      ∑ i : ι, (hS.eigenvalues i * ⟪hS.eigenvectorBasis i, h⟫_ℝ) • hS.eigenvectorBasis i := by
  set b := hS.eigenvectorBasis
  conv_lhs => rw [(b.sum_repr' h).symm]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, mul_comm, mul_smul]; congr 1
  apply PiLp.ext fun j ↦ ?_
  simpa [Matrix.toLpLin_apply, b] using congr_fun (hS.mulVec_eigenvectorBasis i) j

/-- For a real square matrix `A` and vector `h`, the quadratic form `⟪h, A h⟫_ℝ` equals the
quadratic form of its symmetric part `⟪h, Matrix.symmPart A h⟫_ℝ`. -/
theorem inner_toEuclideanLin_eq_symmPart (A : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    ⟪h, A.toEuclideanLin h⟫_ℝ = ⟪h, (Matrix.symmPart A).toEuclideanLin h⟫_ℝ := by
  have hT : ⟪h, Aᵀ.toEuclideanLin h⟫_ℝ = ⟪h, A.toEuclideanLin h⟫_ℝ := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.symmPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hT]
  ring

/-- The quadratic form of a real matrix `A` is bounded above by the maximum eigenvalue of
`Matrix.symmPart A` times `‖h‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_maxEigenvalue_symmPart [Nonempty ι] (A : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) :
    ⟪h, A.toEuclideanLin h⟫_ℝ ≤
      (Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart A)).eigenvalues) * ‖h‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_symmPart]
  set hS := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart A)
  set b := hS.eigenvectorBasis
  have hinner : ⟪h, (Matrix.symmPart A).toEuclideanLin h⟫_ℝ =
      ∑ i : ι, hS.eigenvalues i * ⟪b i, h⟫_ℝ ^ 2 := by
    rw [euclideanLin_eigenvectorBasis_sum hS h, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, real_inner_comm h (b i)]; ring
  have hnorm : ‖h‖ ^ 2 = ∑ i : ι, ⟪b i, h⟫_ℝ ^ 2 := by
    simpa [real_inner_comm] using (b.sum_sq_inner_right h).symm
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' hS.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-- Matrix symmetric-part spectral criterion for `ODE.IsOneSidedLipschitzOn` on a convex domain
`B`: if `F` has continuous Jacobian matrix `A w` on `B` and the maximum eigenvalue of
`Matrix.symmPart (A w)` is bounded by `c` on `B`, then `ODE.IsOneSidedLipschitzOn F c B`. -/
theorem isOneSidedLipschitzOn_of_symmPart_eigenvalue_le [Nonempty ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {B : Set (EuclideanSpace ℝ ι)} {c : ℝ} (hB : Convex ℝ B)
    (hF : ∀ w ∈ B, HasFDerivAt F (A w).toEuclideanLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A B)
    (hspec : ∀ w ∈ B,
      (Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart (A w))).eigenvalues) ≤ c) :
    ODE.IsOneSidedLipschitzOn F c B := by
  refine isOneSidedLipschitzOn_of_fderiv_inner_le hB hF ?_ fun w hw h ↦ ?_
  · intro u hu v hv
    have hseg : ContinuousOn (fun t : ℝ ↦ v + t • (u - v)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hA_seg : ContinuousOn (fun t : ℝ ↦ A (v + t • (u - v))) (Set.Icc 0 1) :=
      hA_cont.comp hseg fun t ht ↦ mem_convex_segment hB hv hu ht
    have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin (u - v)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous.comp
        (continuous_id.matrix_mulVec continuous_const)
    exact hlin.comp_continuousOn hA_seg
  · exact (inner_toEuclideanLin_le_maxEigenvalue_symmPart (A w) h).trans <|
      mul_le_mul_of_nonneg_right (hspec w hw) (sq_nonneg _)
end FintypeMatrix
end MatrixSymmetricPart

/-! ### Theorem 3: Backward Euler potential dissipation and sharp `c / 2` bound -/

section PotentialDissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact one-sided Lipschitz potential difference bound on a convex set `B`: if `V` has gradient
`-F` on `B`, `F` is continuous on `B`, and `F` is one-sided Lipschitz on `B` with constant `c`,
then `V u - V v ≤ ⟪F u, v - u⟫_ℝ + (c / 2) * ‖v - u‖ ^ 2` for all `u, v ∈ B`. -/
theorem potential_sub_le_of_isOneSidedLipschitzOn {V : E → ℝ} {F : E → E} {B : Set E} {c : ℝ}
    (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w) (hcont : ContinuousOn F B)
    (hlip : ODE.IsOneSidedLipschitzOn F c B) {u v : E} (hu : u ∈ B) (hv : v ∈ B) :
    V u - V v ≤ ⟪F u, v - u⟫_ℝ + (c / 2) * ‖v - u‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ u + t • (v - u)
  let ψ : ℝ → ℝ := fun t ↦ V (γ t)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪-F (γ t), v - u⟫_ℝ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦ mem_convex_segment hB hu hv ht
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((hgrad (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_segment_map u (v - u) t)).congr_deriv (by simp [ψ'])
  have hFγ_cont : ContinuousOn (fun t ↦ F (γ t)) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hγ_cont fun t ht ↦ hγ_mem t ht
  have hint_ψ' : IntervalIntegrable ψ' MeasureTheory.volume 0 1 :=
    (hFγ_cont.neg.inner continuous_const.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, ψ' t = V v - V u := by
    simpa [ψ, γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ψ'
  have hVsub : V u - V v = ∫ t in (0 : ℝ)..1, ⟪F (γ t), v - u⟫_ℝ := by
    have hneg : ∫ t in (0 : ℝ)..1, ⟪F (γ t), v - u⟫_ℝ = -(∫ t in (0 : ℝ)..1, ψ' t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp [ψ', inner_neg_left]
    linarith
  have hint_diff : IntervalIntegrable (fun t : ℝ ↦ ⟪F (γ t) - F u, v - u⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    ((hFγ_cont.sub continuous_const.continuousOn).inner continuous_const.continuousOn)
      |>.intervalIntegrable_of_Icc zero_le_one
  have hsplit : ∫ t in (0 : ℝ)..1, ⟪F (γ t), v - u⟫_ℝ =
      ⟪F u, v - u⟫_ℝ + ∫ t in (0 : ℝ)..1, ⟪F (γ t) - F u, v - u⟫_ℝ := by
    rw [show ⟪F u, v - u⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪F u, v - u⟫_ℝ by simp,
      ← intervalIntegral.integral_add intervalIntegrable_const hint_diff]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_sub_left]; ring
  have hbound_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪F (γ t) - F u, v - u⟫_ℝ ≤ (c * ‖v - u‖ ^ 2) * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [γ]
    · have hlip_t := hlip (γ t) (hγ_mem t ht) u hu
      rw [show γ t - u = t • (v - u) by simp [γ], inner_smul_right,
        norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hlip_t
      exact le_of_mul_le_mul_left (by linarith : t * ⟪F (γ t) - F u, v - u⟫_ℝ ≤
        t * ((c * ‖v - u‖ ^ 2) * t)) ht_pos
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (c * ‖v - u‖ ^ 2) * t)
      MeasureTheory.volume 0 1 := (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_diff hint_rhs hbound_pt
  have hint_val : ∫ t in (0 : ℝ)..1, (c * ‖v - u‖ ^ 2) * t = (c / 2) * ‖v - u‖ ^ 2 := by
    have hderiv_quad : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (c * ‖v - u‖ ^ 2 / 2) * s ^ 2) ((c * ‖v - u‖ ^ 2) * t) t :=
      fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul (c * ‖v - u‖ ^ 2 / 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_quad hint_rhs]; ring
  linarith

/-- Repaired backward Euler potential dissipation inequality with exact factor `c / 2`:
if `x_next = x_curr + Δt • F x_next` with `Δt > 0` and both points in `B`, then
`V x_next - V x_curr ≤ (c / 2 - 1 / Δt) * ‖x_next - x_curr‖ ^ 2`. -/
theorem theorem3_backwardEuler_dissipation {V : E → ℝ} {F : E → E} {B : Set E} {c Δt : ℝ}
    (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w) (hcont : ContinuousOn F B)
    (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt) {x_curr x_next : E}
    (hcurr : x_curr ∈ B) (hnext : x_next ∈ B) (hstep : x_next = x_curr + Δt • F x_next) :
    V x_next - V x_curr ≤ (c / 2 - 1 / Δt) * ‖x_next - x_curr‖ ^ 2 := by
  have hpot := potential_sub_le_of_isOneSidedLipschitzOn hB hgrad hcont hlip hnext hcurr
  have hF : F x_next = (1 / Δt) • (x_next - x_curr) := by
    rw [← eq_sub_of_add_eq' hstep.symm, smul_smul, one_div, inv_mul_cancel₀ hΔt.ne', one_smul]
  have hinner : ⟪F x_next, x_curr - x_next⟫_ℝ = -(1 / Δt) * ‖x_next - x_curr‖ ^ 2 := by
    rw [hF, real_inner_smul_left, show x_curr - x_next = -(x_next - x_curr) by abel,
      inner_neg_right, real_inner_self_eq_norm_sq]; ring
  rw [hinner, norm_sub_rev x_curr x_next] at hpot; linarith

/-- When `0 ≤ c`, the exact `c / 2 - 1 / Δt` dissipation inequality implies the looser
`c - 1 / Δt` bound. -/
theorem theorem3_backwardEuler_dissipation_of_nonneg {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hc : 0 ≤ c) (hΔt : 0 < Δt)
    {x_curr x_next : E} (hcurr : x_curr ∈ B) (hnext : x_next ∈ B)
    (hstep : x_next = x_curr + Δt • F x_next) :
    V x_next - V x_curr ≤ (c - 1 / Δt) * ‖x_next - x_curr‖ ^ 2 :=
  (theorem3_backwardEuler_dissipation hB hgrad hcont hlip hΔt hcurr hnext hstep).trans <|
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end PotentialDissipation

/-! ### Counterexamples to the literal `c - 1 / Δt` bound when `c < 0` -/

section CounterexamplesVstab

/-- Counterexample showing that the literal inequality
`V x_next - V x_curr ≤ (c - 1 / Δt) * ‖x_next - x_curr‖ ^ 2` fails when `c < 0`:
for the quadratic potential `V(x) = (1 / 2) * x ^ 2` on `ℝ`, `F(x) = -x`, `c = -1`, `Δt = 1`,
`x_curr = 2`, `x_next = 1`, all hypotheses hold while LHS = `-3 / 2 > -2` = RHS. -/
theorem counterexample_eq_Vstab_quadratic :
    ∃ (V F : ℝ → ℝ) (c Δt x_curr x_next : ℝ),
      0 < Δt ∧ c < 0 ∧ (∀ w, HasGradientAt V (-F w) w) ∧ Continuous F ∧
      ODE.IsOneSidedLipschitzOn F c Set.univ ∧ x_next = x_curr + Δt • F x_next ∧
      ¬ (V x_next - V x_curr ≤ (c - 1 / Δt) * ‖x_next - x_curr‖ ^ 2) := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) * x ^ 2, fun x ↦ -x, -1, 1, 2, 1,
    by norm_num, by norm_num, ?_, continuous_neg, ?_, by norm_num, by norm_num⟩
  · exact fun w ↦ ((by simpa [mul_assoc] using (hasDerivAt_pow 2 w).const_mul (1 / 2 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (- -w) w)).hasGradientAt'
  · rw [ODE.isOneSidedLipschitzOn_iff]; intro u _ v _
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith

/-- Counterexample on the 1D cubic center-based model (`N = 1` free cell and `N₀ = 1` fixed cell
at `0`, with `μ = 5.7`, `s = 1`, `r_A = 1.5`) showing that the literal `c - 1 / Δt` dissipation
bound fails on a convex neighborhood of the rest equilibrium `x = 1` where `c < 0`. -/
theorem counterexample_eq_Vstab_cubicCBM :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let x₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let V := systemPotential g 1 x₀
    let F := systemForce g x₀
    let B : Set (EuclideanSpace ℝ (Fin 1 × Fin 1)) :=
      {w : EuclideanSpace ℝ (Fin 1 × Fin 1) |
        w.ofLp (0, 0) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)}
    let c : ℝ := -(57 / 10 * (24 / 100))
    let Δt : ℝ := 1
    let x_next : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 + 1 / 10000)
    let x_curr : EuclideanSpace ℝ (Fin 1 × Fin 1) := x_next - Δt • F x_next
    IsCBMForce g 1 (3 / 2) ∧ Convex ℝ B ∧ 0 < Δt ∧ c < 0 ∧ x_curr ∈ B ∧ x_next ∈ B ∧
      (∀ w ∈ B, HasGradientAt V (-F w) w) ∧ ContinuousOn F B ∧
      ODE.IsOneSidedLipschitzOn F c B ∧ x_next = x_curr + Δt • F x_next ∧
      ¬ (V x_next - V x_curr ≤ (c - 1 / Δt) * ‖x_next - x_curr‖ ^ 2) := by
  intro g x₀ V F B c Δt x_next x_curr
  have hg : IsCBMForce g 1 (3 / 2) :=
    cubicForce_isCBMForce (by norm_num) (by norm_num) (by norm_num)
  have hB : Convex ℝ B := fun u hu v hv a b ha hb hab ↦ by
    change a * u.ofLp (0, 0) + b * v.ofLp (0, 0) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
    exact convex_Icc (999 / 1000 : ℝ) (1001 / 1000) hu hv ha hb hab
  have hdist_w : ∀ w ∈ B, relDist (cellCoord w 0) (x₀ 0) = w.ofLp (0, 0) := fun w hw ↦ by
    have hsq : relDist (cellCoord w 0) (x₀ 0) ^ 2 = (w.ofLp (0, 0)) ^ 2 := by
      dsimp only [x₀]
      rw [relDist_def, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, cellCoord_apply]
    have hw_pos : 0 ≤ w.ofLp (0, 0) := by linarith [hw.1]
    nlinarith [relDist_nonneg (cellCoord w 0) (x₀ 0)]
  have hF_coord : ∀ w ∈ B,
      (F w).ofLp (0, 0) = -((57 / 10 : ℝ) * (w.ofLp (0, 0) - 3 / 2) ^ 2 * (w.ofLp (0, 0) - 1)) :=
    fun w hw ↦ by
      have hw0 : 0 ≤ w.ofLp (0, 0) := by linarith [hw.1]
      have hwA : w.ofLp (0, 0) ≤ 3 / 2 := by linarith [hw.2]
      have hw_ne : w.ofLp (0, 0) ≠ 0 := by linarith [hw.1]
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (cellCoord_systemForce g x₀ w 0)
      simp only [cellCoord_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
        Finset.sum_empty, zero_add, Finset.sum_singleton, pairForce_def, relDir_def,
        hdist_w w hw, PiLp.smul_apply, smul_eq_mul, relPos_def, PiLp.sub_apply] at hc
      have hdiff : (x₀ 0).ofLp 0 - w.ofLp (0, 0) = -w.ofLp (0, 0) := by simp [x₀]
      rw [hdiff, show (w.ofLp (0, 0))⁻¹ * -w.ofLp (0, 0) = -1 by field_simp [hw_ne],
        mul_neg_one] at hc
      change (F w).ofLp (0, 0) = -g (w.ofLp (0, 0)) at hc
      rw [hc]; dsimp only [g]; rw [cubicForce_of_mem_Icc hw0 hwA]
  have hF_eq : ∀ w ∈ B, F w = WithLp.toLp 2 (fun _ : Fin 1 × Fin 1 ↦
      -((57 / 10 : ℝ) * (w.ofLp (0, 0) - 3 / 2) ^ 2 * (w.ofLp (0, 0) - 1))) := fun w hw ↦ by
    ext ⟨i, k⟩; fin_cases i; fin_cases k; exact hF_coord w hw
  have hxnext_mem : x_next ∈ B := by
    change x_next.ofLp (0, 0) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
    simp only [x_next, Set.mem_Icc]; constructor <;> norm_num
  have hxcurr_val : x_curr.ofLp (0, 0) =
      1 + 1 / 10000 + (57 / 10 : ℝ) * (1 / 10000 - 1 / 2) ^ 2 * (1 / 10000) := by
    have hFn := hF_coord x_next hxnext_mem
    have hxn : x_next.ofLp (0, 0) = 1 + 1 / 10000 := rfl
    change x_next.ofLp (0, 0) - Δt * (F x_next).ofLp (0, 0) = _
    rw [hFn, hxn]; dsimp only [Δt]; ring
  have hxcurr_mem : x_curr ∈ B := by
    change x_curr.ofLp (0, 0) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
    rw [Set.mem_Icc, hxcurr_val]; constructor <;> norm_num
  have hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w := fun w hw ↦ by
    have hfree : ∀ i j : Fin 1, i ≠ j → cellCoord w i ≠ cellCoord w j := fun i j hij ↦
      (hij (Subsingleton.elim i j)).elim
    have hfixed : ∀ (i : Fin 1) (m : Fin 1), cellCoord w i ≠ x₀ m := fun i m h ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp only [hi, cellCoord_apply, x₀, PiLp.zero_apply] at h0
      linarith [hw.1]
    exact hasGradientAt_systemPotential hg.1 (by norm_num : (0 : ℝ) ≤ 1) x₀ hfree hfixed
  have hcont : ContinuousOn F B := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 × Fin 1 ↦ ℝ)
    let F₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) → EuclideanSpace ℝ (Fin 1 × Fin 1) :=
      fun w ↦ e.symm (fun _ ↦
        -((57 / 10 : ℝ) * (e w (0, 0) - 3 / 2) ^ 2 * (e w (0, 0) - 1)))
    have hcoord_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ e w (0, 0)) :=
      (continuous_apply (0, 0)).comp e.continuous
    have hF₀_cont : Continuous F₀ := e.symm.continuous.comp <| continuous_pi fun _ ↦
      ((continuous_const.mul ((hcoord_cont.sub continuous_const).pow 2)).mul
        (hcoord_cont.sub continuous_const)).neg
    exact hF₀_cont.continuousOn.congr fun w hw ↦ hF_eq w hw
  have hlip : ODE.IsOneSidedLipschitzOn F c B := by
    rw [ODE.isOneSidedLipschitzOn_iff]; intro u hu v hv
    let a : ℝ := u.ofLp (0, 0) - 1
    let b : ℝ := v.ofLp (0, 0) - 1
    have ha : a ∈ Set.Icc (-(1 / 1000) : ℝ) (1 / 1000) := by
      constructor <;> linarith [hu.1, hu.2]
    have hb : b ∈ Set.Icc (-(1 / 1000) : ℝ) (1 / 1000) := by
      constructor <;> linarith [hv.1, hv.2]
    have hdiff_F : (F u).ofLp (0, 0) - (F v).ofLp (0, 0) =
        -(57 / 10 : ℝ) * ((a - b) * (a ^ 2 + a * b + b ^ 2 - (a + b) + 1 / 4)) := by
      rw [hF_coord u hu, hF_coord v hv]; dsimp only [a, b]; ring
    have hinner : ⟪F u - F v, u - v⟫_ℝ =
        -(57 / 10 : ℝ) * (a ^ 2 + a * b + b ^ 2 - (a + b) + 1 / 4) * (a - b) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply]
      rw [hdiff_F, show u.ofLp (0, 0) - v.ofLp (0, 0) = a - b by dsimp only [a, b]; ring]
      ring
    have hnorm : ‖u - v‖ ^ 2 = (a - b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp only [a, b]; ring
    have hquad : (24 / 100 : ℝ) ≤ a ^ 2 + a * b + b ^ 2 - (a + b) + 1 / 4 := by
      linarith [ha.2, hb.2, sq_nonneg (2 * a + b), sq_nonneg b]
    have hcoeff : -(57 / 10 : ℝ) * (a ^ 2 + a * b + b ^ 2 - (a + b) + 1 / 4) ≤ c := by
      dsimp only [c]; linarith
    rw [hinner, hnorm]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hV_eq : ∀ w ∈ B, V w = (57 / 10 : ℝ) * ((w.ofLp (0, 0) - 1) ^ 4 / 4 -
      (w.ofLp (0, 0) - 1) ^ 3 / 3 + (w.ofLp (0, 0) - 1) ^ 2 / 8) := fun w hw ↦ by
    let P : ℝ → ℝ := fun x ↦
      (57 / 10 : ℝ) * ((x - 1) ^ 4 / 4 - (x - 1) ^ 3 / 3 + (x - 1) ^ 2 / 8)
    have hV_int : V w = ∫ ρ in (1 : ℝ)..(w.ofLp (0, 0)), g ρ := by
      simp only [V, systemPotential_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.erase_singleton, Finset.sum_empty, mul_zero, zero_add, Finset.sum_singleton,
        hdist_w w hw, pairPotential_def]
    have h1_mem : (1 : ℝ) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000) := by constructor <;> norm_num
    have hcongr : ∫ ρ in (1 : ℝ)..(w.ofLp (0, 0)), g ρ =
        ∫ ρ in (1 : ℝ)..(w.ofLp (0, 0)), (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1) := by
      refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
      have hρ_mem := Set.uIcc_subset_Icc h1_mem hw hρ
      dsimp only [g]
      exact cubicForce_of_mem_Icc (by linarith [hρ_mem.1]) (by linarith [hρ_mem.2])
    have hP_deriv : ∀ ρ : ℝ,
        HasDerivAt P ((57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1)) ρ := fun ρ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - 1) 1 ρ := (hasDerivAt_id ρ).sub_const 1
      have hp4 := ((h1.pow 4).div_const 4).congr_deriv
        (by ring : 4 * (ρ - 1) ^ (4 - 1) * 1 / 4 = (ρ - 1) ^ 3)
      have hp3 := ((h1.pow 3).div_const 3).congr_deriv
        (by ring : 3 * (ρ - 1) ^ (3 - 1) * 1 / 3 = (ρ - 1) ^ 2)
      have hp2 := ((h1.pow 2).div_const 8).congr_deriv
        (by ring : 2 * (ρ - 1) ^ (2 - 1) * 1 / 8 = (ρ - 1) / 4)
      exact (((hp4.sub hp3).add hp2).const_mul (57 / 10 : ℝ)).congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun ρ : ℝ ↦ (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1))
        MeasureTheory.volume 1 (w.ofLp (0, 0)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
        (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hP_deriv ρ) hint
    have hP1 : P 1 = 0 := by dsimp only [P]; norm_num
    rw [hV_int, hcongr, hftc, hP1, sub_zero]
  have hfail : ¬ (V x_next - V x_curr ≤ (c - 1 / Δt) * ‖x_next - x_curr‖ ^ 2) := by
    push Not
    rw [hV_eq x_next hxnext_mem, hV_eq x_curr hxcurr_mem]
    have hnorm : ‖x_next - x_curr‖ ^ 2 = (x_next.ofLp (0, 0) - x_curr.ofLp (0, 0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hxn : x_next.ofLp (0, 0) = 1 + 1 / 10000 := rfl
    rw [hnorm, hxn, hxcurr_val]
    dsimp only [c, Δt]
    norm_num
  exact ⟨hg, hB, by norm_num, by norm_num, hxcurr_mem, hxnext_mem, hgrad, hcont, hlip,
    (sub_add_cancel x_next (Δt • F x_next)).symm, hfail⟩
end CounterexamplesVstab

/-! ### Corollary 1: Potential convergence, step decay, and trajectory limits -/

section Corollary1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Potential convergence and square-summability of backward Euler steps when `c / 2 - 1 / Δt < 0`
and `V` is bounded below along the trajectory. -/
theorem corollary1_potential_tendsto_and_step_tendsto_zero {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt V_min : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt)
    (hcΔt : c / 2 - 1 / Δt < 0) {x : ℕ → E} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1))) (hmin : ∀ n, V_min ≤ V (x n)) :
    Antitone (V ∘ x) ∧ (∃ V_inf, V_min ≤ V_inf ∧ Tendsto (V ∘ x) atTop (𝓝 V_inf)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ F (x (n + 1))) atTop (𝓝 0) := by
  have hdiss : ∀ n, V (x (n + 1)) - V (x n) ≤ (c / 2 - 1 / Δt) * ‖x (n + 1) - x n‖ ^ 2 :=
    fun n ↦ theorem3_backwardEuler_dissipation hB hgrad hcont hlip hΔt
      (hxB n) (hxB (n + 1)) (hstep n)
  have hanti : Antitone (V ∘ x) := antitone_nat_of_succ_le fun n ↦ by
    have h1 := hdiss n
    have h2 := mul_nonpos_of_nonpos_of_nonneg hcΔt.le (sq_nonneg ‖x (n + 1) - x n‖)
    dsimp [Function.comp]; linarith
  have hbdd : BddBelow (Set.range (V ∘ x)) := ⟨V_min, by rintro _ ⟨n, rfl⟩; exact hmin n⟩
  let α : ℝ := 1 / Δt - c / 2
  have hα : 0 < α := sub_pos.mpr (sub_neg.mp hcΔt)
  have hsum : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
    refine summable_of_sum_range_le (c := (V (x 0) - V_min) / α) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have htele : ∑ k ∈ Finset.range N, (V (x k) - V (x (k + 1))) = V (x 0) - V (x N) := by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hle_sum : α * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤ V (x 0) - V (x N) := by
      rw [Finset.mul_sum, ← htele]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hdiss k
      change (1 / Δt - c / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ V (x k) - V (x (k + 1)); linarith
    rw [le_div_iff₀ hα, mul_comm]; linarith [hmin N]
  have hstep_zero : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  have hF_zero : Tendsto (fun n ↦ F (x (n + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnormF : ∀ n, ‖F (x (n + 1))‖ = (1 / Δt) * ‖x (n + 1) - x n‖ := fun n ↦ by
      have h2 := congr_arg (‖·‖) (eq_sub_of_add_eq' (hstep n).symm)
      rw [norm_smul, Real.norm_of_nonneg hΔt.le] at h2; field_simp [hΔt.ne']; linarith
    have hscaled := hstep_zero.const_mul (1 / Δt)
    simp only [mul_zero] at hscaled
    exact hscaled.congr fun n ↦ (hnormF n).symm
  exact ⟨hanti, ⟨⨅ n, (V ∘ x) n, le_ciInf hmin, tendsto_atTop_ciInf hanti hbdd⟩,
    hsum, hstep_zero, hF_zero⟩

/-- Potential convergence and step decay under the paper's time-step condition `0 < c → Δt < 1 / c`
(which implies `c / 2 - 1 / Δt < 0` for all `c : ℝ`). -/
theorem corollary1_potential_tendsto_of_dt_lt_inv {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt V_min : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt)
    (hdt_bound : 0 < c → Δt < 1 / c) {x : ℕ → E} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1))) (hmin : ∀ n, V_min ≤ V (x n)) :
    Antitone (V ∘ x) ∧ (∃ V_inf, V_min ≤ V_inf ∧ Tendsto (V ∘ x) atTop (𝓝 V_inf)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ F (x (n + 1))) atTop (𝓝 0) := by
  have hcΔt : c / 2 - 1 / Δt < 0 := by
    by_cases hc : 0 < c
    · linarith [(lt_div_iff₀ hΔt).mpr ((lt_div_iff₀' hc).mp (hdt_bound hc))]
    · push Not at hc; linarith [one_div_pos.mpr hΔt]
  exact corollary1_potential_tendsto_and_step_tendsto_zero hB hgrad hcont hlip hΔt hcΔt
    hxB hstep hmin

end Corollary1

section Corollary1NegLip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exponential trajectory convergence when `c < 0` and an equilibrium `x_inf ∈ B` exists:
every backward Euler step contracts `‖x n - x_inf‖` by `(1 - c * Δt)⁻¹ < 1`. -/
theorem corollary1_tendsto_of_neg_oneSidedLip {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt : ℝ} (hlip : ODE.IsOneSidedLipschitzOn F c B) (hc : c < 0) (hΔt : 0 < Δt)
    {x : ℕ → E} (hxB : ∀ n, x n ∈ B) (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1)))
    {x_inf : E} (hxinfB : x_inf ∈ B) (hFeq : F x_inf = 0) (hVcont : ContinuousAt V x_inf) :
    (∀ n, ‖x n - x_inf‖ ≤ (1 - c * Δt)⁻¹ ^ n * ‖x 0 - x_inf‖) ∧
      Tendsto x atTop (𝓝 x_inf) ∧ Tendsto (V ∘ x) atTop (𝓝 (V x_inf)) := by
  have hden : 1 < 1 - c * Δt := by nlinarith
  have hden_pos : 0 < 1 - c * Δt := by linarith
  have hone_step : ∀ n, ‖x (n + 1) - x_inf‖ ≤ (1 - c * Δt)⁻¹ * ‖x n - x_inf‖ := fun n ↦ by
    have hlip_n := hlip (x (n + 1)) (hxB (n + 1)) x_inf hxinfB
    rw [hFeq, sub_zero, real_inner_comm] at hlip_n
    have hdiff : x (n + 1) - x_inf - (x n - x_inf) = Δt • F (x (n + 1)) := by
      rw [eq_sub_of_add_eq' (hstep n).symm]; abel
    have hinner_eq : ⟪x (n + 1) - x_inf, x (n + 1) - x_inf⟫_ℝ -
        ⟪x (n + 1) - x_inf, x n - x_inf⟫_ℝ = Δt * ⟪x (n + 1) - x_inf, F (x (n + 1))⟫_ℝ := by
      rw [← inner_sub_right, hdiff, inner_smul_right]
    have hmul : (1 - c * Δt) * ‖x (n + 1) - x_inf‖ ^ 2 ≤
        ‖x (n + 1) - x_inf‖ * ‖x n - x_inf‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hlip_n hΔt.le,
        real_inner_le_norm (x (n + 1) - x_inf) (x n - x_inf),
        real_inner_self_eq_norm_sq (x (n + 1) - x_inf)]
    by_cases h0 : ‖x (n + 1) - x_inf‖ = 0
    · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (norm_nonneg _)
    · have hpos : 0 < ‖x (n + 1) - x_inf‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2 : (1 - c * Δt) * ‖x (n + 1) - x_inf‖ ≤ ‖x n - x_inf‖ :=
        le_of_mul_le_mul_left (by linarith :
          ‖x (n + 1) - x_inf‖ * ((1 - c * Δt) * ‖x (n + 1) - x_inf‖) ≤
            ‖x (n + 1) - x_inf‖ * ‖x n - x_inf‖) hpos
      rw [show ‖x (n + 1) - x_inf‖ = (1 - c * Δt)⁻¹ * ((1 - c * Δt) * ‖x (n + 1) - x_inf‖) by
        field_simp [hden_pos.ne']]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hden_pos.le)
  have hbound : ∀ n, ‖x n - x_inf‖ ≤ (1 - c * Δt)⁻¹ ^ n * ‖x 0 - x_inf‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hone_step k).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hden_pos.le))
  have hpow : Tendsto (fun n ↦ (1 - c * Δt)⁻¹ ^ n * ‖x 0 - x_inf‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hden_pos.le) (inv_lt_one_of_one_lt₀ hden)).mul_const ‖x 0 - x_inf‖
  have hx_tendsto : Tendsto x atTop (𝓝 x_inf) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hbound hpow
  exact ⟨hbound, hx_tendsto, hVcont.tendsto.comp hx_tendsto⟩
end Corollary1NegLip

section Corollary1Cluster

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under compactness of `closure (Set.range x) ⊆ B`, every cluster point `x_star` of the backward
Euler sequence satisfies `F x_star = 0` and `V x_star = V_inf`, and the distance from `x n` to
`{y | F y = 0 ∧ V y = V_inf}` tends to `0`. -/
theorem corollary1_cluster_points_and_infDist {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt V_min : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt)
    (hcΔt : c / 2 - 1 / Δt < 0) {x : ℕ → E} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1))) (hmin : ∀ n, V_min ≤ V (x n))
    (hcomp : IsCompact (closure (Set.range x))) (hsub : closure (Set.range x) ⊆ B) :
    ∃ V_inf, V_min ≤ V_inf ∧ Tendsto (V ∘ x) atTop (𝓝 V_inf) ∧
      (∀ x_star, MapClusterPt x_star atTop x → F x_star = 0 ∧ V x_star = V_inf) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) {y | F y = 0 ∧ V y = V_inf}) atTop (𝓝 0) := by
  obtain ⟨_, ⟨V_inf, hV_inf_ge, hV_tend⟩, _, _, hF_succ_zero⟩ :=
    corollary1_potential_tendsto_and_step_tendsto_zero hB hgrad hcont hlip hΔt hcΔt hxB hstep hmin
  have hF_zero : Tendsto (fun n ↦ F (x n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hF_succ_zero
  have hcluster : ∀ x_star, MapClusterPt x_star atTop x → F x_star = 0 ∧ V x_star = V_inf := by
    intro x_star hcl
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcl.tendsto_subseq
    have hxstar_B : x_star ∈ B :=
      hsub (mem_closure_of_tendsto hφ_tend (Eventually.of_forall fun k ↦ ⟨φ k, rfl⟩))
    have hV_cont : ContinuousAt V x_star := (hgrad x_star hxstar_B).differentiableAt.continuousAt
    have hVeq : V x_star = V_inf :=
      tendsto_nhds_unique (hV_cont.tendsto.comp hφ_tend) (hV_tend.comp hφ_mono.tendsto_atTop)
    have hF_sub : Tendsto (fun k ↦ F (x (φ k))) atTop (𝓝 (F x_star)) :=
      (hcont x_star hxstar_B).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
          (Eventually.of_forall fun k ↦ hxB (φ k)))
    exact ⟨tendsto_nhds_unique hF_sub (hF_zero.comp hφ_mono.tendsto_atTop), hVeq⟩
  have hinfDist : Tendsto (fun n ↦ Metric.infDist (x n) {y | F y = 0 ∧ V y = V_inf})
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
    let S : Set E := {y | F y = 0 ∧ V y = V_inf}
    let K : Set E := closure (Set.range x) ∩ {z | ε ≤ Metric.infDist z S}
    have hK_comp : IsCompact K :=
      hcomp.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
    have hfreqK : ∃ᶠ n in atTop, x n ∈ K := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨n, hnN, hne⟩ := hnot N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hne
      exact ⟨n, hnN, subset_closure ⟨n, rfl⟩, hne⟩
    obtain ⟨x_star, hxstar_K, hxstar_cl⟩ := hK_comp.exists_mapClusterPt_of_frequently hfreqK
    have h0 : Metric.infDist x_star S = 0 := Metric.infDist_zero_of_mem (hcluster x_star hxstar_cl)
    have hge : ε ≤ Metric.infDist x_star S := hxstar_K.2
    linarith
  exact ⟨V_inf, hV_inf_ge, hV_tend, hcluster, hinfDist⟩

/-- If `x` has compact closure in `B`, `‖x (n + 1) - x n‖ → 0`, and `x_star` is a cluster point
isolated among `{y | F y = 0}`, then the entire sequence converges to `x_star` with
`V x_star = V_inf`. -/
theorem corollary1_tendsto_of_isolated_cluster_point {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt V_min : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt)
    (hcΔt : c / 2 - 1 / Δt < 0) {x : ℕ → E} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1))) (hmin : ∀ n, V_min ≤ V (x n))
    (hcomp : IsCompact (closure (Set.range x))) (hsub : closure (Set.range x) ⊆ B)
    {x_star : E} (hcl : MapClusterPt x_star atTop x)
    (hiso : ∃ r > 0, ∀ y ∈ Metric.closedBall x_star r, F y = 0 → y = x_star) :
    Tendsto x atTop (𝓝 x_star) ∧ Tendsto (V ∘ x) atTop (𝓝 (V x_star)) := by
  obtain ⟨V_inf, _, hV_tend, hcluster, _⟩ :=
    corollary1_cluster_points_and_infDist hB hgrad hcont hlip hΔt hcΔt hxB hstep hmin hcomp hsub
  obtain ⟨_, _, _, hstep_zero, _⟩ :=
    corollary1_potential_tendsto_and_step_tendsto_zero hB hgrad hcont hlip hΔt hcΔt hxB hstep hmin
  obtain ⟨r, hr_pos, hr_iso⟩ := hiso
  have hcl_eq : V x_star = V_inf := (hcluster x_star hcl).2
  have hx_tend : Tendsto x atTop (𝓝 x_star) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min ε r
    have hhalf_pos : 0 < δ / 2 := half_pos (lt_min hε hr_pos)
    obtain ⟨N₀, hN₀_raw⟩ := (Metric.tendsto_atTop.mp hstep_zero) (δ / 2) hhalf_pos
    have hN₀ : ∀ n ≥ N₀, ‖x (n + 1) - x n‖ < δ / 2 := fun n hn ↦ by
      have h := hN₀_raw n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    by_contra hnot; push Not at hnot
    have hfreq_in : ∃ᶠ n in atTop, x n ∈ Metric.ball x_star (δ / 2) :=
      mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds x_star hhalf_pos)
    let K : Set E :=
      closure (Set.range x) ∩ (Metric.closedBall x_star δ \ Metric.ball x_star (δ / 2))
    have hfreq_ann : ∃ᶠ n in atTop, x n ∈ K := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨a, ha_ge, ha_in⟩ := (Filter.frequently_atTop.mp hfreq_in) (max N N₀)
      obtain ⟨b, hb_ge, hb_out⟩ := hnot a
      have hex : ∃ m, a ≤ m ∧ δ / 2 ≤ dist (x m) x_star :=
        ⟨b, hb_ge, (by linarith [min_le_left ε r] : δ / 2 ≤ ε).trans hb_out⟩
      classical
      let m := Nat.find hex
      have hm : a ≤ m ∧ δ / 2 ≤ dist (x m) x_star := Nat.find_spec hex
      have hma_lt : a < m := lt_of_le_of_ne hm.1 fun heq ↦
        (Metric.mem_ball.mp ha_in).not_ge (heq ▸ hm.2)
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le a) hma_lt
      have hprev_a : a ≤ m - 1 := Nat.le_sub_one_of_lt hma_lt
      have hprev_in : dist (x (m - 1)) x_star < δ / 2 := by
        by_contra hge; push Not at hge
        exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos) ⟨hprev_a, hge⟩
      have hstep_m : dist (x m) (x (m - 1)) < δ / 2 := by
        rw [dist_eq_norm, ← Nat.sub_add_cancel hm_pos]
        exact hN₀ (m - 1) ((le_max_right N N₀).trans (ha_ge.trans hprev_a))
      have htri : dist (x m) x_star ≤ δ := by linarith [dist_triangle (x m) (x (m - 1)) x_star]
      exact ⟨m, (le_max_left N N₀).trans (ha_ge.trans hm.1), subset_closure ⟨m, rfl⟩,
        Metric.mem_closedBall.mpr htri, fun hlt ↦ (Metric.mem_ball.mp hlt).not_ge hm.2⟩
    obtain ⟨y, hy_mem, hy_cl⟩ :=
      (hcomp.inter_right (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball))
        |>.exists_mapClusterPt_of_frequently hfreq_ann
    have hy_eq : y = x_star := hr_iso y
      (Metric.closedBall_subset_closedBall (min_le_right ε r) hy_mem.2.1) (hcluster y hy_cl).1
    exact hy_mem.2.2 (hy_eq ▸ Metric.mem_ball_self hhalf_pos)
  exact ⟨hx_tend, hcl_eq ▸ hV_tend⟩
end Corollary1Cluster

section Corollary1FiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional specialization of `corollary1_cluster_points_and_infDist`: if `x` is a
bounded backward Euler trajectory in a finite-dimensional real inner product space with
`closure (Set.range x) ⊆ B`, then a cluster point exists, every cluster point lies in
`{y | F y = 0 ∧ V y = V_inf}`, and `Metric.infDist (x n) {y | F y = 0 ∧ V y = V_inf} → 0`. -/
theorem corollary1_cluster_points_finiteDimensional {V : E → ℝ} {F : E → E} {B : Set E}
    {c Δt V_min : ℝ} (hB : Convex ℝ B) (hgrad : ∀ w ∈ B, HasGradientAt V (-F w) w)
    (hcont : ContinuousOn F B) (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt)
    (hcΔt : c / 2 - 1 / Δt < 0) {x : ℕ → E} (hxB : ∀ n, x n ∈ B)
    (hstep : ∀ n, x (n + 1) = x n + Δt • F (x (n + 1))) (hmin : ∀ n, V_min ≤ V (x n))
    (hbdd : Bornology.IsBounded (Set.range x)) (hsub : closure (Set.range x) ⊆ B) :
    ∃ V_inf, V_min ≤ V_inf ∧ Tendsto (V ∘ x) atTop (𝓝 V_inf) ∧
      (∃ x_star, MapClusterPt x_star atTop x) ∧
      (∀ x_star, MapClusterPt x_star atTop x → F x_star = 0 ∧ V x_star = V_inf) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) {y | F y = 0 ∧ V y = V_inf}) atTop (𝓝 0) := by
  have hcomp : IsCompact (closure (Set.range x)) := hbdd.isCompact_closure
  obtain ⟨V_inf, hV_min, hV_tend, hcluster, hinfDist⟩ :=
    corollary1_cluster_points_and_infDist hB hgrad hcont hlip hΔt hcΔt hxB hstep hmin hcomp hsub
  obtain ⟨x_star, _, hx_cl⟩ := hcomp.exists_mapClusterPt_of_frequently (l := atTop)
    (Frequently.of_forall fun n ↦ subset_closure ⟨n, rfl⟩)
  exact ⟨V_inf, hV_min, hV_tend, ⟨x_star, hx_cl⟩, hcluster, hinfDist⟩

end Corollary1FiniteDim

/-! ### Counterexample to bare Corollary 1 without trajectory boundedness -/

section CounterexampleCorollary1

/-- Potential `V(x) = (1 + x ^ 2)⁻¹` for the unbounded backward Euler counterexample. -/
noncomputable def invOneAddSq (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

/-- Definitional unfolding of `invOneAddSq`. -/
lemma invOneAddSq_def (x : ℝ) : invOneAddSq x = (1 + x ^ 2)⁻¹ := rfl

/-- Negative gradient force `F(x) = 2 * x / (1 + x ^ 2) ^ 2` of `invOneAddSq`. -/
noncomputable def invOneAddSqForce (x : ℝ) : ℝ := 2 * x / (1 + x ^ 2) ^ 2

/-- Definitional unfolding of `invOneAddSqForce`. -/
lemma invOneAddSqForce_def (x : ℝ) : invOneAddSqForce x = 2 * x / (1 + x ^ 2) ^ 2 := rfl

private lemma hasDerivAt_invOneAddSq (x : ℝ) :
    HasDerivAt invOneAddSq (-invOneAddSqForce x) x := by
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hinner : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).congr_deriv (by ring)
  exact (hinner.inv hden).congr_deriv (by rw [invOneAddSqForce_def]; ring)

private lemma hasDerivAt_invOneAddSqForce (x : ℝ) :
    HasDerivAt invOneAddSqForce (2 * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3) x := by
  have hden : (1 + x ^ 2 : ℝ) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) ^ 2) (4 * x * (1 + x ^ 2)) x :=
    (h1.pow 2).congr_deriv (by ring)
  refine (hnum.div hsq hden).congr_deriv ?_
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma continuous_invOneAddSqForce : Continuous invOneAddSqForce := by
  change Continuous (fun r : ℝ ↦ 2 * r / (1 + r ^ 2) ^ 2)
  exact (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun r ↦ by positivity)

private lemma exists_backwardEuler_step_invOneAddSq (a : ℝ) (ha : 1 ≤ a) :
    ∃ y ∈ Set.Icc a (a + 1), y = a + (1 / 4 : ℝ) * invOneAddSqForce y := by
  let g : ℝ → ℝ := fun y ↦ y - (1 / 4 : ℝ) * invOneAddSqForce y
  have hcont : ContinuousOn g (Set.Icc a (a + 1)) :=
    (continuous_id.sub (continuous_const.mul continuous_invOneAddSqForce)).continuousOn
  have hga : g a ≤ a := by
    simp only [g, invOneAddSqForce_def]; linarith [show 0 ≤ 2 * a / (1 + a ^ 2) ^ 2 by positivity]
  have hga1 : a ≤ g (a + 1) := by
    simp only [g, invOneAddSqForce_def]
    have hden_ne : (1 + (a + 1) ^ 2 : ℝ) ^ 2 ≠ 0 := by positivity
    have heq_f : (1 / 4 : ℝ) * (2 * (a + 1) / (1 + (a + 1) ^ 2) ^ 2) =
        (a + 1) / (2 * (1 + (a + 1) ^ 2) ^ 2) := by field_simp [hden_ne]; ring
    have hfrac : (1 / 4 : ℝ) * (2 * (a + 1) / (1 + (a + 1) ^ 2) ^ 2) ≤ 1 := by
      rw [heq_f, div_le_one (by positivity)]; nlinarith
    linarith
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by linarith : a ≤ a + 1) hcont ⟨hga, hga1⟩
  exact ⟨y, hy_mem, by simp only [g] at hy_eq; linarith⟩

/-- Counterexample showing that bare trajectory convergence (`∃ x_inf, x n → x_inf`) fails
without compactness or `c < 0`: for `V(x) = (1 + x ^ 2)⁻¹` on `ℝ`, `F(x) = 2x / (1 + x ^ 2)^2`,
`c = 2`, `Δt = 1 / 4 < 1 / c`, we have `V ≥ 0`, `F 0 = 0`, `ODE.IsOneSidedLipschitzOn F 2 univ`,
a backward Euler trajectory `x` starting at `x 0 = 1`, yet `x` does not converge. -/
theorem counterexample_corollary1_unbounded :
    ∃ (x : ℕ → ℝ),
      x 0 = 1 ∧ (∀ w, HasGradientAt invOneAddSq (-invOneAddSqForce w) w) ∧
      Continuous invOneAddSqForce ∧ ODE.IsOneSidedLipschitzOn invOneAddSqForce 2 Set.univ ∧
      (∀ w, (0 : ℝ) ≤ invOneAddSq w) ∧ invOneAddSqForce 0 = 0 ∧
      (0 : ℝ) < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / (2 : ℝ) ∧
      (∀ n, x (n + 1) = x n + (1 / 4 : ℝ) • invOneAddSqForce (x (n + 1))) ∧
      ¬ ∃ x_inf : ℝ, Tendsto x atTop (𝓝 x_inf) := by
  classical
  let step : {a : ℝ // 1 ≤ a} → {a : ℝ // 1 ≤ a} := fun a ↦
    let hex := exists_backwardEuler_step_invOneAddSq a.1 a.2
    ⟨Classical.choose hex, a.2.trans (Classical.choose_spec hex).1.1⟩
  let seq : ℕ → {a : ℝ // 1 ≤ a} := fun n ↦ step^[n] ⟨1, le_rfl⟩
  let x : ℕ → ℝ := fun n ↦ (seq n).1
  have hx_step : ∀ n, x (n + 1) = x n + (1 / 4 : ℝ) • invOneAddSqForce (x (n + 1)) := fun n ↦ by
    have hseq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨1, le_rfl⟩
    have hval : x (n + 1) = Classical.choose
        (exists_backwardEuler_step_invOneAddSq (seq n).1 (seq n).2) := by simp only [x, hseq, step]
    simpa [x, hval, smul_eq_mul] using
      (Classical.choose_spec (exists_backwardEuler_step_invOneAddSq (seq n).1 (seq n).2)).2
  have hlip : ODE.IsOneSidedLipschitzOn invOneAddSqForce 2 Set.univ := by
    let DF : ℝ → ℝ →L[ℝ] ℝ := fun w ↦
      ContinuousLinearMap.toSpanSingleton ℝ (2 * (1 - 3 * w ^ 2) / (1 + w ^ 2) ^ 3)
    refine isOneSidedLipschitzOn_of_fderiv_inner_le convex_univ (DF := DF)
      (fun w _ ↦ (hasDerivAt_invOneAddSqForce w).hasFDerivAt) ?_ ?_
    · intro u _ v _
      exact (by
        simp only [DF, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        exact continuous_const.mul <|
          Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity) :
        Continuous (fun t : ℝ ↦ DF (v + t • (u - v)) (u - v))).continuousOn
    · intro w _ h
      simp only [DF, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      have hbound : 2 * (1 - 3 * w ^ 2) / (1 + w ^ 2) ^ 3 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg w, sq_nonneg (w ^ 2)]
      nlinarith [sq_nonneg h]
  have hnot_conv : ¬ ∃ x_inf : ℝ, Tendsto x atTop (𝓝 x_inf) := by
    rintro ⟨x_inf, hx_tend⟩
    have hx_inf_ge : 1 ≤ x_inf := ge_of_tendsto' hx_tend fun n ↦ (seq n).2
    have hsucc_tend : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 x_inf) :=
      (tendsto_add_atTop_iff_nat 1).mpr hx_tend
    have hrhs_tend : Tendsto (fun n ↦ x n + (1 / 4 : ℝ) * invOneAddSqForce (x (n + 1))) atTop
        (𝓝 (x_inf + (1 / 4 : ℝ) * invOneAddSqForce x_inf)) :=
      hx_tend.add ((continuous_invOneAddSqForce.continuousAt.tendsto.comp hsucc_tend).const_mul _)
    have hstep_eq : (fun n ↦ x (n + 1)) =
        (fun n ↦ x n + (1 / 4 : ℝ) * invOneAddSqForce (x (n + 1))) :=
      funext fun n ↦ by simpa [smul_eq_mul] using hx_step n
    have heq : x_inf = x_inf + (1 / 4 : ℝ) * invOneAddSqForce x_inf :=
      tendsto_nhds_unique hsucc_tend (hstep_eq ▸ hrhs_tend)
    have hFpos : 0 < invOneAddSqForce x_inf := by rw [invOneAddSqForce_def]; positivity
    linarith
  exact ⟨x, rfl, fun w ↦ (hasDerivAt_invOneAddSq w).hasGradientAt',
    continuous_invOneAddSqForce, hlip, fun w ↦ by rw [invOneAddSq_def]; positivity,
    by simp [invOneAddSqForce_def], by norm_num, by norm_num, hx_step, hnot_conv⟩
end CounterexampleCorollary1

/-! ### Equilibrium persistence and uniqueness (`eq:Dtbound2`) -/

section EquilibriumUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global uniqueness of a backward Euler step from an equilibrium `x_n` when `c * Δt < 1`:
any solution `x_next ∈ B` to `x_next = x_n + Δt • F x_next` equals `x_n`. -/
theorem backwardEuler_equilibrium_unique_global {F : E → E} {B : Set E} {c Δt : ℝ}
    (hlip : ODE.IsOneSidedLipschitzOn F c B) (hΔt : 0 < Δt) (hcΔt : c * Δt < 1)
    {x_n x_next : E} (hxn : x_n ∈ B) (hxnext : x_next ∈ B) (hFeq : F x_n = 0)
    (hstep : x_next = x_n + Δt • F x_next) : x_next = x_n := by
  have hlip_pt := hlip x_next hxnext x_n hxn
  rw [hFeq, sub_zero, real_inner_comm] at hlip_pt
  have hinner : ‖x_next - x_n‖ ^ 2 = Δt * ⟪x_next - x_n, F x_next⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← eq_sub_of_add_eq' hstep.symm, inner_smul_right]
  have hle : ‖x_next - x_n‖ ^ 2 ≤ (c * Δt) * ‖x_next - x_n‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hlip_pt hΔt.le]
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖x_next - x_n‖]
end EquilibriumUniqueness

section LocalEquilibriumUniqueness
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a symmetric real matrix `A`, if `Δt * λ_k < 1` for every eigenvalue `λ_k` of `A`, then
`1 - Δt • A` is positive definite and invertible (`IsUnit`). -/
theorem backwardEuler_jacobian_posDef {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {Δt : ℝ}
    (heig : ∀ k, Δt * hA.eigenvalues k < 1) : (1 - Δt • A).PosDef ∧ IsUnit (1 - Δt • A) := by
  let M : Matrix ι ι ℝ := 1 - Δt • A
  have hM_herm : M.IsHermitian := by
    simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hA.eq]
  have hM_posDef : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hM_herm, fun v hv ↦ ?_⟩
    set b := hA.eigenvectorBasis; let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun hx0 ↦ hv (by simpa [x] using congr_arg WithLp.ofLp hx0)
    have hinner_eq : star v ⬝ᵥ (M.mulVec v) = ⟪x, M.toEuclideanLin x⟫_ℝ := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm, x]
    have hM_action : ⟪x, M.toEuclideanLin x⟫_ℝ =
        ∑ i : ι, (1 - Δt * hA.eigenvalues i) * ⟪b i, x⟫_ℝ ^ 2 := by
      have hM_map : M.toEuclideanLin x =
          ∑ i : ι, ((1 - Δt * hA.eigenvalues i) * ⟪b i, x⟫_ℝ) • b i := by
        have h1 : M.toEuclideanLin x = x - Δt • A.toEuclideanLin x := by
          apply PiLp.ext fun j ↦ ?_; simp [M, Matrix.toLpLin_apply]
        rw [h1, euclideanLin_eigenvectorBasis_sum hA x, Finset.smul_sum]
        conv_lhs => arg 1; rw [(b.sum_repr' x).symm]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← sub_smul]; congr 1; ring
      rw [hM_map, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, real_inner_comm x (b i)]; ring
    rw [hinner_eq, hM_action]
    have hnorm_pos : 0 < ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 := by
      rw [show ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 by
        simpa [real_inner_comm] using b.sum_sq_inner_right x]
      exact pow_pos (norm_pos_iff.mpr hx_ne) 2
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < ⟪b i, x⟫_ℝ ^ 2 := by
      by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun i hi ↦ hall i hi]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (heig i₀)) hi₀)
      (Finset.single_le_sum (f := fun i ↦ (1 - Δt * hA.eigenvalues i) * ⟪b i, x⟫_ℝ ^ 2)
        (fun i _ ↦ mul_nonneg (sub_pos.mpr (heig i)).le (sq_nonneg _)) (Finset.mem_univ i₀))
  exact ⟨hM_posDef, hM_posDef.isUnit⟩

/-- Local uniqueness of the backward Euler equilibrium step via the Inverse Function Theorem:
if `F` is strictly differentiable at an equilibrium `x_n` with symmetric Jacobian `A` satisfying
`∀ k, Δt * hA.eigenvalues k < 1`, then `x_n` is the unique solution to `y = x_n + Δt • F y` in
some open ball around `x_n`. -/
theorem backwardEuler_equilibrium_unique_local {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : Matrix ι ι ℝ} {x_n : EuclideanSpace ℝ ι} {Δt : ℝ}
    (hF : HasStrictFDerivAt F (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) x_n)
    (hA : A.IsHermitian) (heig : ∀ k, Δt * hA.eigenvalues k < 1) (hFeq : F x_n = 0) :
    ∃ r > 0, ∀ y ∈ Metric.ball x_n r, y = x_n + Δt • F y → y = x_n := by
  let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ y - x_n - Δt • F y
  let M : Matrix ι ι ℝ := 1 - Δt • A
  have hM_det := (Matrix.isUnit_iff_isUnit_det M).mp (backwardEuler_jacobian_posDef hA heig).2
  let eLin : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    LinearEquiv.ofLinearMap M.toEuclideanLin M⁻¹.toEuclideanLin
      (by ext v i; have h := congr_fun (congr_arg (fun B : Matrix ι ι ℝ ↦ B.mulVec v.ofLp)
            (Matrix.mul_nonsing_inv M hM_det)) i
          simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h)
      (by ext v i; have h := congr_fun (congr_arg (fun B : Matrix ι ι ℝ ↦ B.mulVec v.ofLp)
            (Matrix.nonsing_inv_mul M hM_det)) i
          simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h)
  let eCLM : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := eLin.toContinuousLinearEquiv
  have hM_coe : (eCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
        Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A := by
    ext v i; change (M.mulVec v.ofLp) i = v.ofLp i - Δt * (A.mulVec v.ofLp) i
    simp [M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hΦ_deriv : HasStrictFDerivAt Φ
      (eCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) x_n := by
    rw [hM_coe]; exact ((hasStrictFDerivAt_id x_n).sub_const x_n).sub (hF.const_smul Δt)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hΦ_deriv.eventually_left_inverse
  refine ⟨r, hr_pos, fun y hy hstep ↦ ?_⟩
  have hΦy : Φ y = 0 := sub_eq_zero.mpr (sub_eq_of_eq_add' hstep)
  rw [← hr_sub y hy, hΦy, ← (by simp [Φ, hFeq] : Φ x_n = 0), hΦ_deriv.localInverse_apply_image]
end LocalEquilibriumUniqueness

/-! ### Nonlinear Newton–Krylov residual and Jacobian (`eq:nonlinFdef`) -/

section NewtonKrylovResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonlinear residual `ℱ(x) = x - x_n - Δt • F x` for a backward Euler time step from `x_n` with
step size `Δt`. -/
def backwardEulerResidual (F : E → E) (x_n : E) (Δt : ℝ) (x : E) : E := x - x_n - Δt • F x

/-- Definitional unfolding of `backwardEulerResidual`. -/
lemma backwardEulerResidual_def (F : E → E) (x_n : E) (Δt : ℝ) (x : E) :
    backwardEulerResidual F x_n Δt x = x - x_n - Δt • F x := rfl

@[simp, grind =]
lemma backwardEulerResidual_apply (F : E → E) (x_n : E) (Δt : ℝ) (x : E) :
    backwardEulerResidual F x_n Δt x = x - x_n - Δt • F x := rfl

/-- A point `x` is a root of the nonlinear backward Euler residual if and only if it satisfies the
implicit backward Euler equation `x = x_n + Δt • F x`. -/
theorem backwardEulerResidual_eq_zero_iff (F : E → E) (x_n : E) (Δt : ℝ) (x : E) :
    backwardEulerResidual F x_n Δt x = 0 ↔ x = x_n + Δt • F x := by
  rw [backwardEulerResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ eq_add_of_sub_eq' h, fun h ↦ sub_eq_of_eq_add' h⟩

/-- If `F` has Fréchet derivative `DF` at `x`, then `backwardEulerResidual F x_n Δt` has Fréchet
derivative `id - Δt • DF` at `x`. -/
theorem hasFDerivAt_backwardEulerResidual {F : E → E} {DF : E →L[ℝ] E} {x_n x : E} {Δt : ℝ}
    (hF : HasFDerivAt F DF x) :
    HasFDerivAt (backwardEulerResidual F x_n Δt) (ContinuousLinearMap.id ℝ E - Δt • DF) x :=
  ((hasFDerivAt_id x).sub_const x_n).sub (hF.const_smul Δt)

/-- At an exact root `backwardEulerResidual F x_n Δt x = 0`, the Newton update for any invertible
Jacobian `J : E ≃L[ℝ] E` vanishes (`Δx = 0`) and leaves `x` unchanged. -/
theorem newtonStep_eq_self_of_residual_zero {F : E → E} {x_n x : E} {Δt : ℝ}
    (J : E ≃L[ℝ] E) (hres : backwardEulerResidual F x_n Δt x = 0) :
    -(J.symm (backwardEulerResidual F x_n Δt x)) = 0 ∧
      x + -(J.symm (backwardEulerResidual F x_n Δt x)) = x := by rw [hres]; simp

/-- Newton iterate update `x_next = x_curr + Δx` in Algorithm IV. -/
def srbeNewtonNext {E : Type*} [Add E] (x_curr Δx : E) : E := x_curr + Δx

/-- Definitional unfolding of `srbeNewtonNext`. -/
lemma srbeNewtonNext_def {E : Type*} [Add E] (x_curr Δx : E) :
    srbeNewtonNext x_curr Δx = x_curr + Δx := rfl

@[simp, grind =]
lemma srbeNewtonNext_apply {E : Type*} [Add E] (x_curr Δx : E) :
    srbeNewtonNext x_curr Δx = x_curr + Δx := rfl

/-- Outer Newton stopping criterion `‖Δx‖ < ε_Newton * (‖x_next‖ + 1)` in Algorithm IV. -/
def srbeNewtonStopCrit {E : Type*} [Norm E] (ε_Newton : ℝ) (Δx x_next : E) : Prop :=
  ‖Δx‖ < ε_Newton * (‖x_next‖ + 1)

/-- Definitional unfolding of `srbeNewtonStopCrit`. -/
lemma srbeNewtonStopCrit_def {E : Type*} [Norm E] (ε_Newton : ℝ) (Δx x_next : E) :
    srbeNewtonStopCrit ε_Newton Δx x_next ↔ ‖Δx‖ < ε_Newton * (‖x_next‖ + 1) := Iff.rfl

@[simp, grind =]
lemma srbeNewtonStopCrit_iff {E : Type*} [Norm E] (ε_Newton : ℝ) (Δx x_next : E) :
    srbeNewtonStopCrit ε_Newton Δx x_next ↔ ‖Δx‖ < ε_Newton * (‖x_next‖ + 1) := Iff.rfl
end NewtonKrylovResidual

section NewtonKrylovBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inexact Newton–GMRES step accuracy bound**: when `J` is symmetric with eigenvalues bounded
below by `m > 0` and `J dx_exact = -F_res`, any Krylov iterate `dx` meeting the GMRES stopping
criterion `‖F_res + J.toEuclideanLin dx‖ ≤ max (ε_G * ‖F_res‖) ε_abs` satisfies
`m * ‖dx - dx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs` and
`‖dx - dx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs / m`. -/
theorem gmres_inexact_newton_step_bound {J : Matrix ι ι ℝ} (hJ : J.IsHermitian)
    {m ε_G ε_abs : ℝ} (hm : 0 < m) (heig : ∀ k : ι, m ≤ hJ.eigenvalues k)
    {F_res dx dx_exact : EuclideanSpace ℝ ι} (hexact : J.toEuclideanLin dx_exact = -F_res)
    (hgmres : ‖F_res + J.toEuclideanLin dx‖ ≤ max (ε_G * ‖F_res‖) ε_abs) :
    m * ‖dx - dx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs ∧
      ‖dx - dx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs / m := by
  let e : EuclideanSpace ℝ ι := dx - dx_exact
  have hJe : J.toEuclideanLin e = F_res + J.toEuclideanLin dx := by
    simp only [e, map_sub, hexact]; abel
  set b := hJ.eigenvectorBasis
  have hinner : ⟪e, J.toEuclideanLin e⟫_ℝ = ∑ i : ι, hJ.eigenvalues i * ⟪b i, e⟫_ℝ ^ 2 := by
    rw [euclideanLin_eigenvectorBasis_sum hJ e, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, real_inner_comm e (b i)]; ring
  have hnorm : ‖e‖ ^ 2 = ∑ i : ι, ⟪b i, e⟫_ℝ ^ 2 := by
    simpa [real_inner_comm] using (b.sum_sq_inner_right e).symm
  have hlower : m * ‖e‖ ^ 2 ≤ ⟪e, J.toEuclideanLin e⟫_ℝ := by
    rw [hinner, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)
  have hcs : m * ‖e‖ ^ 2 ≤ ‖e‖ * ‖J.toEuclideanLin e‖ :=
    hlower.trans (real_inner_le_norm e (J.toEuclideanLin e))
  have hm_norm : m * ‖e‖ ≤ ‖J.toEuclideanLin e‖ := by
    by_cases he0 : ‖e‖ = 0
    · rw [he0, mul_zero]; exact norm_nonneg _
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
      exact le_of_mul_le_mul_left (by nlinarith : ‖e‖ * (m * ‖e‖) ≤ ‖e‖ * ‖J.toEuclideanLin e‖)
        he_pos
  have hbound : m * ‖e‖ ≤ max (ε_G * ‖F_res‖) ε_abs := hm_norm.trans (hJe ▸ hgmres)
  exact ⟨hbound, (le_div_iff₀' hm).mpr hbound⟩

/-- When `A` is symmetric (`A.IsHermitian`), `0 ≤ Δt`, and `Δt * hA.maxEigenvalue < 1`, the
Newton Jacobian `J = 1 - Δt • A` is positive definite and invertible (via
`backwardEuler_jacobian_posDef`), with positive eigenvalue lower bound
`m = 1 - Δt * hA.maxEigenvalue > 0`. -/
theorem srbe_jacobian_lower_eigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (hdt : Δt * hA.maxEigenvalue < 1) :
    let J : Matrix ι ι ℝ := 1 - Δt • A
    let m : ℝ := 1 - Δt * hA.maxEigenvalue
    J.PosDef ∧ IsUnit J ∧ 0 < m ∧ ∀ (hJ : J.IsHermitian) (k : ι), m ≤ hJ.eigenvalues k := by
  intro J m
  have heig_lt : ∀ k : ι, Δt * hA.eigenvalues k < 1 := fun k ↦
    (mul_le_mul_of_nonneg_left (hA.eigenvalues_le_maxEigenvalue k) hΔt).trans_lt hdt
  obtain ⟨hJ_pos, hJ_unit⟩ := backwardEuler_jacobian_posDef hA heig_lt
  have hm : 0 < m := sub_pos.mpr hdt
  have hle_eig : ∀ (hJ : J.IsHermitian) (k : ι), m ≤ hJ.eigenvalues k := fun hJ k ↦ by
    let v : EuclideanSpace ℝ ι := hJ.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hJ.eigenvectorBasis.norm_eq_one k
    have hv_eig : J.toEuclideanLin v = hJ.eigenvalues k • v := by
      apply PiLp.ext fun j ↦ ?_
      simpa [Matrix.toLpLin_apply, v] using congr_fun (hJ.mulVec_eigenvectorBasis k) j
    have hinner_lhs : ⟪v, J.toEuclideanLin v⟫_ℝ = hJ.eigenvalues k := by
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hJ_split : J.toEuclideanLin v = v - Δt • A.toEuclideanLin v := by
      apply PiLp.ext fun j ↦ ?_; simp [J, Matrix.toLpLin_apply]
    have hinner_rhs : ⟪v, J.toEuclideanLin v⟫_ℝ = 1 - Δt * ⟪v, A.toEuclideanLin v⟫_ℝ := by
      rw [hJ_split, inner_sub_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        inner_smul_right]
    have hA_le : ⟪v, A.toEuclideanLin v⟫_ℝ ≤ hA.maxEigenvalue := by
      simpa [hv_norm] using hA.re_inner_le_maxEigenvalue_mul_norm_sq v
    have hmul : Δt * ⟪v, A.toEuclideanLin v⟫_ℝ ≤ Δt * hA.maxEigenvalue :=
      mul_le_mul_of_nonneg_left hA_le hΔt
    dsimp only [m]; linarith
  exact ⟨hJ_pos, hJ_unit, hm, hle_eig⟩

/-- **Algorithm IV inexact Newton–GMRES step accuracy bound**:
under `0 ≤ Δt` and `Δt * hA.maxEigenvalue < 1` (`m = 1 - Δt * hA.maxEigenvalue > 0`), for
`F_res = backwardEulerResidual F x_n Δt x_curr` and `J = 1 - Δt • A`, the exact Newton step
`Δx_exact = J⁻¹ (-F_res)` satisfies `J Δx_exact = -F_res`, and any GMRES iterate `Δx` meeting
`‖F_res + J Δx‖ ≤ max (ε_G * ‖F_res‖) ε_abs` obeys both
`‖Δx‖ ≤ (‖F_res‖ + max (ε_G * ‖F_res‖) ε_abs) / m` and
`‖srbeNewtonNext x_curr Δx - srbeNewtonNext x_curr Δx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs / m`. -/
theorem srbe_newton_inexact_step_bound [Nonempty ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x_n x_curr Δx : EuclideanSpace ℝ ι}
    {Δt ε_G ε_abs : ℝ} (hΔt : 0 ≤ Δt) (hdt : Δt * hA.maxEigenvalue < 1)
    (hgmres : ‖backwardEulerResidual F x_n Δt x_curr + (1 - Δt • A).toEuclideanLin Δx‖ ≤
      max (ε_G * ‖backwardEulerResidual F x_n Δt x_curr‖) ε_abs) :
    let F_res := backwardEulerResidual F x_n Δt x_curr
    let J := 1 - Δt • A
    let m := 1 - Δt * hA.maxEigenvalue
    let Δx_exact := J⁻¹.toEuclideanLin (-F_res)
    0 < m ∧ J.toEuclideanLin Δx_exact = -F_res ∧
      ‖Δx‖ ≤ (‖F_res‖ + max (ε_G * ‖F_res‖) ε_abs) / m ∧
      ‖srbeNewtonNext x_curr Δx - srbeNewtonNext x_curr Δx_exact‖ ≤
        max (ε_G * ‖F_res‖) ε_abs / m := by
  intro F_res J m Δx_exact
  obtain ⟨hJ_pos, hJ_unit, hm, heig⟩ := srbe_jacobian_lower_eigenvalue hA hΔt hdt
  have hJ := hJ_pos.isHermitian
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_unit
  have hexact : J.toEuclideanLin Δx_exact = -F_res := by
    apply PiLp.ext fun i ↦ ?_
    have hmul := congr_fun (congr_arg (fun M : Matrix ι ι ℝ ↦ M.mulVec (-F_res).ofLp)
      (Matrix.mul_nonsing_inv J hJ_det)) i
    simpa [Δx_exact, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hmul
  have herr : ‖Δx - Δx_exact‖ ≤ max (ε_G * ‖F_res‖) ε_abs / m :=
    (gmres_inexact_newton_step_bound hJ hm (heig hJ) hexact hgmres).2
  have hexact_norm : ‖Δx_exact‖ ≤ ‖F_res‖ / m := by
    have h0 := (gmres_inexact_newton_step_bound hJ hm (heig hJ) hexact
      (ε_G := 1) (ε_abs := 0) (dx := 0) (by simp [norm_nonneg])).2
    simpa [norm_neg, one_mul, max_eq_left (norm_nonneg F_res)] using h0
  have hdx : ‖Δx‖ ≤ (‖F_res‖ + max (ε_G * ‖F_res‖) ε_abs) / m := by
    calc ‖Δx‖ = ‖Δx_exact + (Δx - Δx_exact)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Δx_exact‖ + ‖Δx - Δx_exact‖ := norm_add_le _ _
      _ ≤ ‖F_res‖ / m + max (ε_G * ‖F_res‖) ε_abs / m := add_le_add hexact_norm herr
      _ = (‖F_res‖ + max (ε_G * ‖F_res‖) ε_abs) / m := (add_div _ _ _).symm
  have hnext : ‖srbeNewtonNext x_curr Δx - srbeNewtonNext x_curr Δx_exact‖ ≤
      max (ε_G * ‖F_res‖) ε_abs / m := by
    simpa [srbeNewtonNext_def, add_sub_add_left_eq_sub] using herr
  exact ⟨hm, hexact, hdx, hnext⟩

/-- Sufficient residual condition for the Algorithm IV outer Newton stopping
criterion: when
`(‖F_res‖ + max (ε_G * ‖F_res‖) ε_abs) / (1 - Δt * hA.maxEigenvalue) < ε_Newton`,
the inexact GMRES step `Δx` satisfies `srbeNewtonStopCrit ε_Newton Δx (srbeNewtonNext x_curr Δx)`.
-/
theorem srbe_newton_stop_of_small_residual [Nonempty ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x_n x_curr Δx : EuclideanSpace ℝ ι}
    {Δt ε_G ε_abs ε_Newton : ℝ} (hΔt : 0 ≤ Δt) (hdt : Δt * hA.maxEigenvalue < 1)
    (hgmres : ‖backwardEulerResidual F x_n Δt x_curr + (1 - Δt • A).toEuclideanLin Δx‖ ≤
      max (ε_G * ‖backwardEulerResidual F x_n Δt x_curr‖) ε_abs)
    (hsmall : (‖backwardEulerResidual F x_n Δt x_curr‖ +
        max (ε_G * ‖backwardEulerResidual F x_n Δt x_curr‖) ε_abs) /
          (1 - Δt * hA.maxEigenvalue) < ε_Newton) :
    srbeNewtonStopCrit ε_Newton Δx (srbeNewtonNext x_curr Δx) := by
  obtain ⟨_, _, hdx, _⟩ := srbe_newton_inexact_step_bound F hA hΔt hdt hgmres
  have hdx_lt : ‖Δx‖ < ε_Newton := hdx.trans_lt hsmall
  have hε_N : 0 < ε_Newton := (norm_nonneg Δx).trans_lt hdx_lt
  have h1 : 1 ≤ ‖srbeNewtonNext x_curr Δx‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
  rw [srbeNewtonStopCrit_iff]
  calc ‖Δx‖ < ε_Newton := hdx_lt
    _ = ε_Newton * 1 := (mul_one ε_Newton).symm
    _ ≤ ε_Newton * (‖srbeNewtonNext x_curr Δx‖ + 1) := mul_le_mul_of_nonneg_left h1 hε_N.le

/-- Exact-root termination of Algorithm IV: at a root
`backwardEulerResidual F x_n Δt x_curr = 0`, if `ε_abs = 0` and `0 < ε_Newton`, any GMRES step
satisfying the stopping criterion obeys `Δx = 0`, `srbeNewtonNext x_curr Δx = x_curr`, and
`srbeNewtonStopCrit ε_Newton Δx (srbeNewtonNext x_curr Δx)`. -/
theorem srbe_newton_stop_at_root [Nonempty ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x_n x_curr Δx : EuclideanSpace ℝ ι}
    {Δt ε_G ε_abs ε_Newton : ℝ} (hΔt : 0 ≤ Δt) (hdt : Δt * hA.maxEigenvalue < 1)
    (hres : backwardEulerResidual F x_n Δt x_curr = 0)
    (hε_abs : ε_abs = 0) (hε_N : 0 < ε_Newton)
    (hgmres : ‖backwardEulerResidual F x_n Δt x_curr + (1 - Δt • A).toEuclideanLin Δx‖ ≤
      max (ε_G * ‖backwardEulerResidual F x_n Δt x_curr‖) ε_abs) :
    Δx = 0 ∧ srbeNewtonNext x_curr Δx = x_curr ∧
      srbeNewtonStopCrit ε_Newton Δx (srbeNewtonNext x_curr Δx) := by
  obtain ⟨_, _, hdx, _⟩ := srbe_newton_inexact_step_bound F hA hΔt hdt hgmres
  have hdx_zero : Δx = 0 := by
    rw [hres, hε_abs, norm_zero, mul_zero, max_self, zero_add, zero_div] at hdx
    exact norm_eq_zero.mp (le_antisymm hdx (norm_nonneg Δx))
  have hnext_eq : srbeNewtonNext x_curr Δx = x_curr := by simp [hdx_zero]
  have hstop : srbeNewtonStopCrit ε_Newton Δx (srbeNewtonNext x_curr Δx) := by
    refine srbe_newton_stop_of_small_residual F hA hΔt hdt hgmres ?_
    rw [hres, hε_abs]
    simp [hε_N]
  exact ⟨hdx_zero, hnext_eq, hstop⟩
end NewtonKrylovBounds
end Papers.arxiv_2206_00339
