module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2209_08486.DampedPlateMatrix
public import Papers.arxiv_2209_08486.ExactTestProblem
public import Papers.arxiv_2209_08486.FdmLaplacian
public import Papers.arxiv_2209_08486.TriggianiSteering

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2209.08486v1`

This module collects compiling Lean 4 counterexamples on genuine carriers satisfying all standing
and local hypotheses of Geredeli, Givens, and Zytoon (`arXiv:2209.08486v1`), pairing each item in
`README.md#formalization-notes` with its corresponding repaired statement.

## Main declarations

- `Papers.arxiv_2209_08486.erratum_discrete_large_T_counterexample`
- `Papers.arxiv_2209_08486.erratum_fdm_min_eig_limit_counterexample`
- `Papers.arxiv_2209_08486.erratum_kalman_inv_norm_sq_counterexample`
- `Papers.arxiv_2209_08486.erratum_fdm_dissipativity_sq_counterexample`
- `Papers.arxiv_2209_08486.erratum_fdm_negative_time_contraction_counterexample`
- `Papers.arxiv_2209_08486.erratum_fdm_ibp_counterexample`
- `Papers.arxiv_2209_08486.erratum_a9_initial_velocity_counterexample`

## Source correspondence

Counterexamples to statements/steps in `main.tex`
(`arXiv:2209.08486v1`):
- Section 1, `Theorem \ref{thm:Discrete}`, `\eqref{controlbound}` (lines 289–293):
  `erratum_discrete_large_T_counterexample`.
- Section 3, Step 1, smallest-eigenvalue limit (line 671):
  `erratum_fdm_min_eig_limit_counterexample`.
- Section 3, Step 1, inverse Kalman norm bound (lines 681–682):
  `erratum_kalman_inv_norm_sq_counterexample`.
- Section 3, Step 2a, dissipativity inner product (line 715):
  `erratum_fdm_dissipativity_sq_counterexample`.
- Section 3, Step 2b, negative-time contraction claim (lines 766–771):
  `erratum_fdm_negative_time_contraction_counterexample`.
- Section 3, Step 2, integration-by-parts identity (line 933):
  `erratum_fdm_ibp_counterexample`.
- Section 7, `\eqref{A9SOLREP}` vs `\eqref{A2ndODE}` / `\eqref{eqn:TestProblem}`
  (lines 1889–1908, 1464–1474): `erratum_a9_initial_velocity_counterexample`.

## Formalization Notes

Each theorem in this file witnesses a discrepancy in `arXiv:2209.08486v1` and references the
repaired theorem proved in `TriggianiSteering.lean`, `FdmLaplacian.lean`, `DampedPlateMatrix.lean`,
or `ExactTestProblem.lean`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2209_08486

/-- **Erratum 1 (`Theorem \ref{thm:Discrete}`, `\eqref{controlbound}`, lines 289–293)**:
Without a finite horizon cap `T ≤ T₀`, no constant `C` independent of `T` satisfies
`‖u_N^*‖_{L^2(0,T)} ≤ C ‖Y_{N,0}‖ / T^{k + 1/2}` for all `T > 0`. Repaired in
`exists_triggianiControl_l2_bound_multiscale` and `triggiani_discrete_null_control_bound`. -/
theorem erratum_discrete_large_T_counterexample :
    ∃ (A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (B : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ)
      (Y₀ : Fin 2 × Fin 1 → ℝ)
      (C_k E_k : ℝ),
      0 < C_k ∧ 0 < E_k ∧
      (kalmanBlockMatrix 1 A B).rank = 2 ∧
      ‖(kalmanBlockMatrix 1 A B)⁻¹‖ ≤ C_k ∧
      (∀ j : Fin 2, ∀ t > 0, ‖A ^ j.1 * NormedSpace.exp (t • A)‖ ≤ E_k / t ^ j.1) ∧
      ∀ C : ℝ, ∃ T > 0,
        C * ‖WithLp.toLp 2 Y₀‖ / T ^ ((1 : ℝ) + 1 / 2) <
          Real.sqrt (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (triggianiControl 1 A (kalmanBlockMatrix 1 A B)⁻¹ Y₀ T t)‖ ^ 2) := by
  obtain ⟨A, B, Y₀, C_k, E_k, hC, hE, hrank, hK, hA, _, _, hsharp⟩ :=
    triggiani_fin2_large_T_sharpness
  exact ⟨A, B, Y₀, C_k, E_k, hC, hE, hrank, hK, hA, hsharp⟩

/-- **Erratum 2 (Section 3, Step 1, line 671)**:
As `n → ∞` (`h → 0`), the smallest eigenvalue `fdmMinEig a n` of `D_N` converges to
`2 π^2 / a^2` rather than `2 π / a^2`. Repaired in `tendsto_fdmMinEig`. -/
theorem erratum_fdm_min_eig_limit_counterexample {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fdmMinEig a) Filter.atTop (nhds (2 * Real.pi ^ 2 / a ^ 2)) ∧
      2 * Real.pi ^ 2 / a ^ 2 ≠ 2 * Real.pi / a ^ 2 := by
  refine ⟨tendsto_fdmMinEig ha, ?_⟩
  intro heq
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hmul : 2 * Real.pi ^ 2 = 2 * Real.pi := by
    have h1 := congrArg (· * a ^ 2) heq
    simpa [div_mul_cancel₀ _ ha2] using h1
  nlinarith [Real.pi_gt_three]

/-- **Erratum 3 (Section 3, Step 1, lines 681–682)**:
For `ρ = 5/2 > 2` and `x₁ = x₂ = ![1] : Fin 1 → ℝ`,
`‖ρ x₁ + x₂‖² = 49/4 > 10 = max(1, ρ) (‖x₁‖² + ‖x₂‖²)`.
Repaired in `l2_opNorm_dampedPlateKalmanInv_le` with factor `ρ^2 + 1`. -/
theorem erratum_kalman_inv_norm_sq_counterexample :
    let rho : ℝ := 5 / 2
    let x₁ : Fin 1 → ℝ := fun _ ↦ 1
    let x₂ : Fin 1 → ℝ := fun _ ↦ 1
    max 1 rho * (‖WithLp.toLp 2 x₁‖ ^ 2 + ‖WithLp.toLp 2 x₂‖ ^ 2) <
      ‖WithLp.toLp 2 (rho • x₁ + x₂)‖ ^ 2 := by
  intro rho x₁ x₂
  have hx1 : ‖WithLp.toLp 2 x₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x₁]
  have hsum : ‖WithLp.toLp 2 (rho • x₁ + x₂)‖ ^ 2 = 49 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [rho, x₁, x₂]; norm_num
  rw [hx1, hsum]
  norm_num [rho]

/-- **Erratum 4 (Section 3, Step 2a, line 715)**:
On the genuine FDM Laplacian `D = fdmLaplacian Real.pi 1` with `ρ = 5/2`, `f = 0`, `g = fun _ ↦ 2`,
the dissipativity inner product equals `-ρ ‖D^{1/2} g‖² = -160 / π^2`, whereas
`-ρ ‖D^{1/2} g‖ = -20 / π`. Repaired in `inner_dampedPlateGenerator_self`. -/
theorem erratum_fdm_dissipativity_sq_counterexample :
    let D := fdmLaplacian Real.pi 1
    let rho : ℝ := 5 / 2
    let f : Fin 1 × Fin 1 → ℝ := 0
    let g : Fin 1 × Fin 1 → ℝ := fun _ ↦ 2
    ⟪WithLp.toLp 2 (Sum.elim f g),
        (dampedPlateGenerator D rho).toEuclideanLin (WithLp.toLp 2 (Sum.elim f g))⟫_ℝ =
      -160 / Real.pi ^ 2 ∧
      -rho * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖ ≠ -160 / Real.pi ^ 2 := by
  intro D rho f g
  have hD : D.PosSemidef := (posDef_fdmLaplacian Real.pi_pos 1).posSemidef
  have hinner := inner_dampedPlateGenerator_self hD rho f g
  have hsq : ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖ ^ 2 = 64 / Real.pi ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin D
      (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) (WithLp.toLp 2 g)
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, Matrix.mul_one, CFC.sqrt_mul_sqrt_self D hD.nonneg] at h1
    have h2 : (Matrix.toLpLin 2 2 (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ))
        ((Matrix.toLpLin 2 2 (CFC.sqrt D)) (WithLp.toLp 2 g)) =
        (Matrix.toLpLin 2 2 (CFC.sqrt D)) (WithLp.toLp 2 g) := by simp
    have h3 : ⟪(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g),
        (CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)⟫_ℝ =
        ⟪WithLp.toLp 2 g, D.toEuclideanLin (WithLp.toLp 2 g)⟫_ℝ := by
      simpa [Matrix.toEuclideanLin, h2] using h1
    rw [h3, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
    change g ⬝ᵥ D *ᵥ g = 64 / Real.pi ^ 2
    dsimp only [D]
    rw [fdmLaplacian_one_eq Real.pi]
    simp [g, dotProduct, Matrix.mulVec]
    field_simp [Real.pi_ne_zero]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hinner, hsq]; dsimp only [rho]; ring
  · intro heq
    have hsq2 : (-rho * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖) ^ 2 =
        (-160 / Real.pi ^ 2) ^ 2 := congrArg (· ^ 2) heq
    have hcalc : (-rho * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖) ^ 2 =
        400 / Real.pi ^ 2 := by
      calc (-rho * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖) ^ 2
          = rho ^ 2 * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖ ^ 2 := by ring
        _ = (5 / 2 : ℝ) ^ 2 * (64 / Real.pi ^ 2) := by rw [hsq]
        _ = 400 / Real.pi ^ 2 := by ring
    have hpi4 : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
    have hpoly : 400 * Real.pi ^ 2 = 25600 := by
      have hmul := congrArg (· * Real.pi ^ 4) (hcalc.symm.trans hsq2)
      field_simp [hpi4] at hmul
      linarith
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    linarith

/-- **Erratum 5 (Section 3, Step 2b, lines 766–771)**:
`{exp(t • A_{FD,N})}` is a contraction semigroup for `t ≥ 0`, not a group of contractions for
`t ∈ ℝ`: at `t = -1 < 0`, `‖exp((-1) • A_{FD,N})‖ > 1`.
Repaired in `l2_opNorm_exp_dampedPlateGenerator_le_one`. -/
theorem erratum_fdm_negative_time_contraction_counterexample :
    1 < ‖NormedSpace.exp ((-1 : ℝ) • dampedPlateGenerator (fdmLaplacian Real.pi 1) (5 / 2))‖ :=
  one_lt_l2_opNorm_exp_dampedPlateGenerator_of_neg
    (posDef_fdmLaplacian Real.pi_pos 1) (by norm_num) (by norm_num)

/-- **Erratum 6 (Section 3, Step 2, line 933)**:
Integrating `-∫₀ᵗ ⟨z_{N_t}, v_N⟩ ds` by parts produces `-⟨z_N, v_N⟩|_0^t + ∫₀ᵗ ⟨D_N z_N, z_N⟩ ds`
(not `-ρ ∫₀ᵗ ⟨D_N^{1/2} z_N, D_N^{1/2} v_N⟩ ds`). On `D = fdmLaplacian Real.pi 1`, `ρ = 5/2`,
`v₀ = 0`, `z₀ = 1`, `t = 1`, the omitted term `∫₀¹ ⟨D z, z⟩ ds` is strictly positive.
Repaired in `dampedPlate_ibp_identity`. -/
theorem erratum_fdm_ibp_counterexample :
    let D := fdmLaplacian Real.pi 1
    let rho : ℝ := 5 / 2
    let v₀ : Fin 1 × Fin 1 → ℝ := 0
    let z₀ : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
    let sol := fun s : ℝ ↦ NormedSpace.exp (s • dampedPlateGenerator D rho) *ᵥ Sum.elim v₀ z₀
    let v := fun s : ℝ ↦ sol s ∘ Sum.inl
    let z := fun s : ℝ ↦ sol s ∘ Sum.inr
    (∫ s in (0 : ℝ)..1, v s ⬝ᵥ D *ᵥ v s =
      -(z 1 ⬝ᵥ v 1 - z₀ ⬝ᵥ v₀) + (∫ s in (0 : ℝ)..1, z s ⬝ᵥ D *ᵥ z s) -
        rho * ∫ s in (0 : ℝ)..1, z s ⬝ᵥ D *ᵥ v s) ∧
      0 < ∫ s in (0 : ℝ)..1, z s ⬝ᵥ D *ᵥ z s := by
  intro D rho v₀ z₀ sol v z
  have hD : D.IsSymm := isSymm_fdmLaplacian Real.pi 1
  have hDpos : D.PosDef := posDef_fdmLaplacian Real.pi_pos 1
  refine ⟨dampedPlate_ibp_identity hD rho v₀ z₀ 1, ?_⟩
  have hsol_cont : Continuous sol := by
    let A := dampedPlateGenerator D rho
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let x₀ : EuclideanSpace ℝ ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) :=
      WithLp.toLp 2 (Sum.elim v₀ z₀)
    let e : EuclideanSpace ℝ ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) →L[ℝ]
        ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) → ℝ) :=
      (WithLp.linearEquiv 2 ℝ ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) → ℝ)).toContinuousLinearEquiv
    rw [show sol = fun s ↦ e (NormedSpace.exp (s • L) x₀) from funext fun s ↦ by
      change (NormedSpace.exp (s • A) *ᵥ Sum.elim v₀ z₀) = _
      rw [← Matrix.toEuclideanCLM_exp_smul]; rfl]
    exact e.continuous.comp ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const L s).continuousAt).clm_apply continuous_const)
  have hz_cont : Continuous z := continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp hsol_cont
  have hf_cont : Continuous (fun s : ℝ ↦ z s ⬝ᵥ D *ᵥ z s) :=
    continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hz_cont).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hz_cont))
  have hf_nonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ z s ⬝ᵥ D *ᵥ z s := fun s _ ↦ by
    simpa [star_trivial] using hDpos.posSemidef.dotProduct_mulVec_nonneg (z s)
  have hf0 : 0 < z 0 ⬝ᵥ D *ᵥ z 0 := by
    have hz0 : z 0 = z₀ := by ext i; simp [z, sol]
    rw [hz0]
    dsimp only [D]
    rw [fdmLaplacian_one_eq Real.pi]
    simp only [z₀, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_one, one_mul, gt_iff_lt]
    positivity
  exact intervalIntegral.integral_pos zero_lt_one hf_cont.continuousOn hf_nonneg
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hf0⟩

/-- **Erratum 7 (Section 7 `\eqref{A9SOLREP}`, lines 1889–1897, and Section 5
`\eqref{eqn:TestProblem}`, lines 1464–1474)**:
At `ρ = 5/2` and `x = (π/4, π/4) ∈ (0, π)²`, `\eqref{A9SOLREP}` evaluates at `t = 0` to
`3/2 ≠ 1 = sin(2 x₀) sin(2 x₁)` because the `1 / √(ρ² - 4)` factor from `\eqref{A6SOLREP}` was
omitted; specializing `\eqref{A9SOLREP}` at `ρ = 5/2` yields `\eqref{A10SOLREP}` with initial
velocity `(3/2) sin(2 x₀) sin(2 x₁)` matching `\eqref{eqn:TestProblem}`.
Repaired in `repairedA9V`, `repairedA9W`, and `repairedA9_zero`. -/
theorem erratum_a9_initial_velocity_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ Real.pi / 4)
    x ∈ piSquareDomain ∧
      paperA9W (5 / 2) 0 x = 3 / 2 ∧
      testModeSpatial x = 1 ∧
      paperA9W (5 / 2) 0 x ≠ testModeSpatial x ∧
      repairedA9W (5 / 2) 0 x = testModeSpatial x := by
  intro x
  have hx_mem : x ∈ piSquareDomain := by
    rw [mem_piSquareDomain_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [x] <;> linarith [Real.pi_pos]
  have hmode : testModeSpatial x = 1 := by
    rw [testModeSpatial_def]
    have harg : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    simp [x, harg, Real.sin_pi_div_two]
  have hp9 : paperA9W (5 / 2) 0 x = 3 / 2 := by
    rw [paperA9W_five_halves, paperA10W_zero]
    simp [x, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hr9 : repairedA9W (5 / 2) 0 x = testModeSpatial x :=
    repairedA9W_zero (by norm_num) x
  exact ⟨hx_mem, hp9, hmode, by rw [hp9, hmode]; norm_num, hr9⟩

end Papers.arxiv_2209_08486
