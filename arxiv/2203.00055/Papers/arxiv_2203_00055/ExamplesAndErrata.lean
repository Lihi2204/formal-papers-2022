module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Risk-averse controller design against data injection attacks on actuators for uncertain
   control systems", arXiv:2203.00055, https://arxiv.org/abs/2203.00055, DOI:
   https://doi.org/10.23919/ACC53348.2022.9867257. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00055.ProxyConvexity

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Section VI Numerical Example, Joint Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

Formalization of the $3 \times 3$ uncertain control system in Section VI (`6_NE.tex`) of Anand
and Teixeira (ACC 2022, `arXiv:2203.00055`), verification of joint non-vacuity of all standing
assumptions and theorem hypotheses (both on the Section VI system and for the full probabilistic
hypotheses of Theorem 5.2), and compiling counterexamples for all mathematical discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

* `numericalExampleA`, `numericalExampleΔA`, `numericalExampleB`, `numericalExampleC`,
  `numericalExampleCJ`, `numericalExampleL`, `numericalExamplePlant`, `numericalExampleOmega`:
  exact $3 \times 3$ uncertain plant from Section VI (`6_NE.tex`).
* `numericalExample_isInvertibleBC`, `numericalExample_isInvertibleCJ`,
  `numericalExample_isControllablePlant`, `numericalExample_measurable_deltaA`,
  `numericalExample_betaConfidence_m2`, `numericalExample_joint_nonvacuity`,
  `joint_nonvacuity_ramponi_campi_quadratic`, `secIVWitnessPlant`,
  `secIV_impactProxy_joint_nonvacuity`: verification of all standing assumptions, strong
  convexity, measurability, unique epigraph minimizer existence, and joint non-vacuity of
  Theorem 5.2 hypotheses (including `HasNoSimultaneousSampleTie` and atomlessness).
* `erratum_lemma4_1_missing_square`, `erratum_lemma4_1_det_factor`,
  `erratum_lemma4_1_det_factor_bound_fails`, `erratum_lemma4_1_singular_CJ`,
  `erratum_Fex_stray_B`, `erratum_Ae_vs_section2`, `erratum_Ae_impactProxy_fails_bound`,
  `erratum_proof_thm5_1_theta_nonneg`, `erratum_proof_thm5_1_quantifier_order`:
  compiling counterexamples for every discrepancy in `README.md#formalization-notes`.

## Source correspondence

* `6_NE.tex` (lines 1–12, 41): Section VI numerical system and
  parameters $N = 11, \epsilon_r = 1, N_h = 5, \eta = 0.1, d = 9, m \in \{1, 2\}$.
* `5_design_problem.tex` (lines 31, 37, 51) and
  `proof.tex` (lines 18, 34–36, 72): `README.md#formalization-notes`
  counterexamples.

## Formalization Notes

See `README.md#formalization-notes` and the counterexample theorems in Section 2 below.
-/

public section

noncomputable section

open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2203_00055

/-! ### 1. Section VI $3 \times 3$ numerical example and joint non-vacuity witness -/

section NumericalExample

/-- Nominal $3 \times 3$ state transition matrix at $(a, b) = (1, 0)$ in Section VI (`6_NE.tex`). -/
def numericalExampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 1;
     1, 1, 0;
     0, 1, 0]

/-- Centered parametric perturbation $\Delta A(\delta_1, \delta_2) =
\mathrm{diag}(0, \delta_1, \delta_2)$ with $a = 1 + \delta_1$ and $b = \delta_2$. -/
def numericalExampleΔA (δ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, δ.1, 0;
     0, 0, δ.2]

/-- Input matrix $B$ in Section VI (`6_NE.tex`). -/
def numericalExampleB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0;
     0, 3 / 10, 1;
     0, 0, 1]

/-- Measurement output matrix $C = I_3$ in Section VI (`6_NE.tex`). -/
def numericalExampleC : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Virtual performance output matrix $C_J = I_3$ in Section VI (`6_NE.tex`). -/
def numericalExampleCJ : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Observer gain $L$ in Section VI (`6_NE.tex`). -/
def numericalExampleL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![39 / 20, 0, 1;
     1, 9 / 25, 1;
     0, 1, -87 / 100]

/-- Centered uncertainty box $[-1/2, 1/2]^2$ corresponding to
$a \in [0.5, 1.5], b \in [-0.5, 0.5]$. -/
def numericalExampleOmega : Set (ℝ × ℝ) :=
  Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)

/-- The $3 \times 3$ uncertain plant from Section VI (`6_NE.tex`). -/
def numericalExamplePlant : UncertainPlant 3 (ℝ × ℝ) where
  A := numericalExampleA
  B := numericalExampleB
  C := numericalExampleC
  CJ := numericalExampleCJ
  L := numericalExampleL
  ΔA := numericalExampleΔA
  zeroΩ := (0, 0)
  ΔA_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [numericalExampleΔA]

/-- At centered uncertainty $\delta = (a - 1, b)$, `numericalExamplePlant.plantMatrix` equals the
parameterized matrix in `6_NE.tex`. -/
theorem numericalExamplePlant_plantMatrix (a b : ℝ) :
    numericalExamplePlant.plantMatrix (a - 1, b) =
      !![2, 0, 1;
         1, a, 0;
         0, 1, b] := by
  rw [plantMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numericalExamplePlant, numericalExampleA, numericalExampleΔA]

/-- Determinant of `numericalExampleB` is `3 / 10`. -/
theorem numericalExample_det_B : numericalExampleB.det = 3 / 10 := by
  simp [numericalExampleB, Matrix.det_fin_three]

/-- `numericalExamplePlant` satisfies Assumption 2.2 (`IsInvertibleBC`). -/
theorem numericalExample_isInvertibleBC : IsInvertibleBC numericalExamplePlant := by
  rw [isInvertibleBC_iff]
  refine ⟨?_, ?_⟩
  · change IsUnit numericalExampleB.det
    rw [numericalExample_det_B]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · change IsUnit numericalExampleC.det
    simp [numericalExampleC]

/-- `numericalExamplePlant` has invertible performance output matrix $C_J = I_3$. -/
theorem numericalExample_isInvertibleCJ : IsInvertibleCJ numericalExamplePlant := by
  rw [isInvertibleCJ_iff]
  change IsUnit numericalExampleCJ.det
  simp [numericalExampleCJ]

/-- Any square system with invertible input matrix `B` is controllable in one step. -/
theorem isControllable_of_isUnit_det_B {n_x : ℕ}
    (A B : Matrix (Fin n_x) (Fin n_x) ℝ) (hB : IsUnit B.det) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x x_f
  refine ⟨1, fun _ ↦ B⁻¹ *ᵥ (x_f - A *ᵥ x), ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB]

/-- `numericalExamplePlant` satisfies Assumption 2.1 (`IsControllablePlant`) for all $\delta$. -/
theorem numericalExample_isControllablePlant :
    IsControllablePlant numericalExamplePlant Set.univ := by
  rw [isControllablePlant_iff]
  intro _ _
  exact isControllable_of_isUnit_det_B _ _ (isInvertibleBC_iff.mp numericalExample_isInvertibleBC).1

/-- Every entry of `numericalExamplePlant.ΔA` is Borel-measurable on `ℝ × ℝ`. -/
theorem numericalExample_measurable_deltaA :
    ∀ i j : Fin 3, Measurable fun ω : ℝ × ℝ ↦ numericalExamplePlant.ΔA ω i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact measurable_const | exact measurable_fst | exact measurable_snd

/-- For the Section VI parameters $N = 11, m = 2, d = 9$, the Beta confidence function simplifies to
`betaConfidence 11 2 9 ε = ε ^ 11` on `[0, 1]`. -/
theorem numericalExample_betaConfidence_m2 (ε : unitInterval) :
    betaConfidence 11 2 9 ε = (ε : ℝ) ^ 11 := by
  rw [betaConfidence_eq_binomial_tail (by norm_num : 2 + 9 ≤ 11) ε]
  have hIcc : Finset.Icc (2 + 9) 11 = {11} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp

/-- **Joint intended-domain non-vacuity witness**: all standing assumptions (`IsControllablePlant`,
`IsInvertibleBC`, `IsInvertibleCJ`), strong convexity of `impactProxy` across the entire
uncertainty box `numericalExampleOmega`, deterministic OOG bound, unique epigraph minimizer
existence (`K_N^*`), and positive Beta shortfall confidence hold simultaneously on the Section VI
$3 \times 3$ system (`N_h = 5`, `ε_r = 1`, `η = 1 / 10`, `N = 11`, `m = 2`, `d = 9`). -/
theorem numericalExample_joint_nonvacuity (δ : Fin 11 → ℝ × ℝ) :
    IsControllablePlant numericalExamplePlant numericalExampleOmega ∧
    IsInvertibleBC numericalExamplePlant ∧
    IsInvertibleCJ numericalExamplePlant ∧
    (∀ ω ∈ numericalExampleOmega,
      StrongConvexOn Set.univ (2 * (1 / 10 : ℝ))
        (fun K ↦ impactProxy (1 / 10) numericalExamplePlant.A (numericalExamplePlant.ΔA ω)
          numericalExamplePlant.B numericalExamplePlant.C numericalExamplePlant.CJ
          K numericalExamplePlant.L 5)) ∧
    (∃! p : Matrix (Fin 3) (Fin 3) ℝ × ℝ,
      let qBar : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ) → ℝ :=
        fun K ω ↦ impactProxy (1 / 10) numericalExamplePlant.A (numericalExamplePlant.ΔA ω)
          numericalExamplePlant.B numericalExamplePlant.C numericalExamplePlant.CJ
          K numericalExamplePlant.L 5
      EpigraphFeasible qBar δ 2 p.1 p.2 ∧
        IsMinOn (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦ q.2)
          { q : Matrix (Fin 3) (Fin 3) ℝ × ℝ | EpigraphFeasible qBar δ 2 q.1 q.2 } p) ∧
    (0 < betaConfidence 11 2 9 (9 / 10 : ℝ)) := by
  refine ⟨isControllablePlant_iff.mpr (fun ω _ ↦
      isControllablePlant_iff.mp numericalExample_isControllablePlant ω (Set.mem_univ ω)),
    numericalExample_isInvertibleBC, numericalExample_isInvertibleCJ, ?_, ?_, ?_⟩
  · intro ω _
    exact impactProxy_strongConvexOn (1 / 10) _ _ _ _ _ _ 5
      (isInvertibleBC_iff.mp numericalExample_isInvertibleBC).1
      (isInvertibleBC_iff.mp numericalExample_isInvertibleBC).2
      (isInvertibleCJ_iff.mp numericalExample_isInvertibleCJ)
  · exact existsUnique_epigraph_minimizer_impactProxy numericalExamplePlant
      numericalExample_isInvertibleBC numericalExample_isInvertibleCJ 5 (by norm_num)
      (by norm_num) (by norm_num) δ
  · let ε : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
    change 0 < betaConfidence 11 2 9 ε
    rw [numericalExample_betaConfidence_m2 ε]
    dsimp [ε]
    positivity

end NumericalExample

/-! ### 2. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Scalar $1 \times 1$ plant with $A = 0, \Delta A = 0, B = 1, C = 1, C_J = 2, L = 0$ used to
demonstrate the missing square in Lemma 4.1 (`5_design_problem.tex` line 51). -/
def scalarWitnessPlant : UncertainPlant 1 Unit where
  A := 0
  B := 1
  C := 1
  CJ := (2 : ℝ) • 1
  L := 0
  ΔA _ := 0
  zeroΩ := ()
  ΔA_zero := rfl

private theorem scalarWitnessPlant_det_B : scalarWitnessPlant.B.det = 1 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_det_C : scalarWitnessPlant.C.det = 1 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_det_CJ : scalarWitnessPlant.CJ.det = 2 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_kappa_zero :
    kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2 = (2 : ℝ) • 1 := by
  have hFr : toeplitzFr scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      0 scalarWitnessPlant.L 2 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFr_def, scalarWitnessPlant, A_x_def, A_e_def, Matrix.mul_apply,
        Fintype.sum_prod_type]
  have hFp : toeplitzFp scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 2 = (2 : ℝ) • 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFp_def, scalarWitnessPlant, A_x_def, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1inv : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [kappaMat_def, hFp, hFr, h1inv, Matrix.mul_one]

private theorem singularValues_reindex_fin2 {M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ} :
    (Matrix.toEuclideanLin (M.reindex finProdFinEquiv finProdFinEquiv)).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
  let e : Fin 2 × Fin 1 ≃ Fin 2 := finProdFinEquiv
  let Φ : EuclideanSpace ℝ (Fin 2 × Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcomp : Matrix.toEuclideanLin (M.reindex e e) =
      (Φ : EuclideanSpace ℝ (Fin 2 × Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        Matrix.toEuclideanLin M ∘ₗ
        (Φ.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 1)) := by
    ext x k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Matrix.toLpLin_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Φ]
    exact (Fintype.sum_equiv e (fun j ↦ M (e.symm k) j * x.ofLp (e j))
      (fun j' ↦ M (e.symm k) (e.symm j') * x.ofLp j') fun j ↦ by simp).symm
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- **Counterexample 1 (`Lemma 4.1`, `5_design_problem.tex` line 51)**: On the controllable,
invertible $1 \times 1$ plant `scalarWitnessPlant` with $N_h = 2, \epsilon_r = 1, \eta = 1, K = 0$
(so $f = n_x N_h - 1 = 1$), the true primal OOG is `detOOGPrimal = 4` and the impact proxy is
`impactProxy = 1 / 2`, so the unsquared bound $\mu \bar{q}^f = 4 \cdot (1/2)^1 = 2 < 4$ fails,
whereas the repaired squared bound holds with equality `4 ≤ 4`. -/
theorem erratum_lemma4_1_missing_square :
    IsControllablePlant scalarWitnessPlant Set.univ ∧
    IsInvertibleBC scalarWitnessPlant ∧
    IsInvertibleCJ scalarWitnessPlant ∧
    detOOGPrimal scalarWitnessPlant 2 1 0 = 4 ∧
    impactProxy 1 scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2 = 1 / 2 ∧
    (1 * (|((scalarWitnessPlant.CJ * scalarWitnessPlant.C⁻¹).det) ^ 2| /
      ((1 * 2 - 1 : ℝ) ^ (1 * 2 - 1)))) *
      (impactProxy 1 scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
        scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2) ^ (1 * 2 - 1) <
      detOOGPrimal scalarWitnessPlant 2 1 0 := by
  have hBC : IsInvertibleBC scalarWitnessPlant :=
    isInvertibleBC_iff.mpr
      ⟨by rw [scalarWitnessPlant_det_B]; exact isUnit_one,
       by rw [scalarWitnessPlant_det_C]; exact isUnit_one⟩
  have hCJ : IsInvertibleCJ scalarWitnessPlant := by
    rw [isInvertibleCJ_iff]
    rw [scalarWitnessPlant_det_CJ]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hFr : IsUnit (toeplitzFr scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      0 scalarWitnessPlant.L 2).det :=
    isUnit_det_toeplitzFr _ _ _ _ _ _ 2
      (isInvertibleBC_iff.mp hBC).1 (isInvertibleBC_iff.mp hBC).2
  have hκ : kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2 = (2 : ℝ) • 1 :=
    scalarWitnessPlant_kappa_zero
  have hκ_inv : (kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2)⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [hκ]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num
  have hσ0 : (Matrix.toEuclideanLin
      (kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
        scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2)).singularValues 0 = 2 := by
    rw [← singularValues_reindex_fin2]
    exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (n := 2) _ (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1
      (by
        rw [hκ]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      ⟨0, by norm_num⟩
  have hσinv0 : (Matrix.toEuclideanLin
      (kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
        scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2)⁻¹).singularValues 0 = 1 / 2 := by
    rw [← singularValues_reindex_fin2]
    exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (n := 2) _ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1
      (by
        rw [hκ_inv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      ⟨0, by norm_num⟩
  have hOOG : detOOGPrimal scalarWitnessPlant 2 1 0 = 4 := by
    rw [detOOGPrimal_eq_stackedOOG,
      stackedOOG_eq_eps_mul_maxSingularValue_sq _ _ zero_le_one hFr]
    rw [← kappaMat_def, hσ0]
    norm_num
  have hProxy : impactProxy 1 scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.CJ 0 scalarWitnessPlant.L 2 = 1 / 2 := by
    rw [impactProxy_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, Nat.add_one_sub_one, LinearMap.kyFanSum_def, Finset.range_one,
      Finset.sum_singleton, hσinv0]
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨isControllablePlant_iff.mpr fun _ _ ↦
      isControllable_of_isUnit_det_B _ _ (isInvertibleBC_iff.mp hBC).1,
    hBC, hCJ, hOOG, hProxy, ?_⟩
  rw [hOOG, hProxy]
  simp [scalarWitnessPlant, h1inv]
  norm_num

/-- **Counterexample 2a (`proof.tex` line 34 vs line 27)**: In `proof.tex` line 34, the determinant
factor in $\mu$ is written $|\det(C_J C)^{N_h}|$ instead of $|\det(C_J C^{-1})^{N_h}|$. For
$n_x = 1, N_h = 2, C = 2 \cdot 1, C_J = 1$, the two quantities evaluate to `1 / 4` and `4`. -/
theorem erratum_lemma4_1_det_factor :
    let C : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let C_J : Matrix (Fin 1) (Fin 1) ℝ := 1
    |((C_J * C⁻¹).det) ^ 2| = 1 / 4 ∧ |((C_J * C).det) ^ 2| = 4 := by
  intro C C_J
  have hCinv : C⁻¹ = (1 / 2 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [C]
  simp [C, C_J, hCinv]
  norm_num

/-- **Counterexample 2b (`proof.tex` line 34 vs line 27)**: In `proof.tex` line 34, the determinant
factor in $\mu$ is written $|\det(C_J C)^{N_h}|$ instead of $|\det(C_J C^{-1})^{N_h}|$. For
$n_x = 1, N_h = 2, A = 0, \Delta A = 0, B = 1, C = \tfrac{1}{2} \cdot 1, C_J = 1, L = 0, K = 0,
\varepsilon_r = 1, \eta = 1$, the plant satisfies all standing assumptions, `detOOGPrimal = 4`,
`impactProxy = 1 / 2`, and `|(C_J * C)^2| = 1 / 4`, so the `proof.tex` line 34 bound evaluates to
`1 / 64 < 4` (and without the square, `1 / 8 < 4`), whereas the repaired bound with
`|(C_J * C⁻¹)^2| = 4` evaluates to `4 ≤ 4`. -/
theorem erratum_lemma4_1_det_factor_bound_fails :
    let sys : UncertainPlant 1 Unit :=
      { A := 0, B := 1, C := (1 / 2 : ℝ) • 1, CJ := 1, L := 0, ΔA := fun _ ↦ 0,
        zeroΩ := (), ΔA_zero := rfl }
    IsControllablePlant sys Set.univ ∧
    IsInvertibleBC sys ∧
    IsInvertibleCJ sys ∧
    detOOGPrimal sys 2 1 0 = 4 ∧
    impactProxy 1 sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2 = 1 / 2 ∧
    1 * (|((sys.CJ * sys.C).det) ^ 2| / ((1 * 2 - 1 : ℝ) ^ (1 * 2 - 1))) ^ 2 *
        (impactProxy 1 sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2) ^ (2 * (1 * 2 - 1)) <
      detOOGPrimal sys 2 1 0 := by
  intro sys
  have hB : IsUnit sys.B.det := by simp [sys]
  have hC : IsUnit sys.C.det := by
    change IsUnit (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det)
    simp [isUnit_iff_ne_zero]
  have hBC : IsInvertibleBC sys := isInvertibleBC_iff.mpr ⟨hB, hC⟩
  have hCJ : IsInvertibleCJ sys := by simp [isInvertibleCJ_iff, sys]
  have hFr : IsUnit (toeplitzFr sys.A 0 sys.B sys.C 0 sys.L 2).det :=
    isUnit_det_toeplitzFr _ _ _ _ _ _ 2 hB hC
  have hFr_eq : toeplitzFr sys.A 0 sys.B sys.C 0 sys.L 2 = (1 / 2 : ℝ) • 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFr_def, toeplitzFea_apply, toeplitzFex_apply, sys, A_e_def,
        Matrix.mul_apply, Fintype.sum_prod_type]
  have hFp_eq : toeplitzFp sys.A 0 sys.B sys.C sys.CJ 0 2 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFp_def, toeplitzFxa_apply, sys, A_x_def, Matrix.mul_apply,
        Fintype.sum_prod_type]
  have hFr_inv : (toeplitzFr sys.A 0 sys.B sys.C 0 sys.L 2)⁻¹ = (2 : ℝ) • 1 := by
    rw [hFr_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num
  have hκ : kappaMat sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2 = (2 : ℝ) • 1 := by
    rw [kappaMat_def, hFp_eq, hFr_inv, Matrix.one_mul]
  have hκ_inv : (kappaMat sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2)⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [hκ]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num
  have hσ0 : (Matrix.toEuclideanLin
      (kappaMat sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2)).singularValues 0 = 2 := by
    rw [← singularValues_reindex_fin2]
    exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (n := 2) _ (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1
      (by rw [hκ]; ext i j; fin_cases i <;> fin_cases j <;> simp) ⟨0, by norm_num⟩
  have hσinv0 : (Matrix.toEuclideanLin
      (kappaMat sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2)⁻¹).singularValues 0 = 1 / 2 := by
    rw [← singularValues_reindex_fin2]
    exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (n := 2) _ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1
      (by rw [hκ_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp) ⟨0, by norm_num⟩
  have hOOG : detOOGPrimal sys 2 1 0 = 4 := by
    rw [detOOGPrimal_eq_stackedOOG,
      stackedOOG_eq_eps_mul_maxSingularValue_sq _ _ zero_le_one hFr]
    rw [← kappaMat_def, hσ0]
    norm_num
  have hProxy : impactProxy 1 sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2 = 1 / 2 := by
    rw [impactProxy_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, Nat.add_one_sub_one, LinearMap.kyFanSum_def, Finset.range_one,
      Finset.sum_singleton, hσinv0]
  refine ⟨isControllablePlant_iff.mpr fun _ _ ↦ isControllable_of_isUnit_det_B _ _ hB,
    hBC, hCJ, hOOG, hProxy, ?_⟩
  rw [hOOG, hProxy]
  simp [sys]
  norm_num

/-- **Counterexample 2c (`5_design_problem.tex` lines 48–54 vs `2_Problembackground.tex`
lines 29–31)**: Lemma 4.1 and Theorem 4.2 state only invertibility of `B` and `C`, omitting
invertibility of `C_J`. On the controllable, `B, C`-invertible $2 \times 2$ plant with $A = 0,
\Delta A = 0, B = C = I_2, L = 0, K = 0, N_h = 2, \varepsilon_r = 1, \eta = 1$, and singular
$C_J = \mathrm{diag}(1, 0)$, `detOOGPrimal ≥ 1` while the RHS factor `|(C_J * C⁻¹).det ^ N_h| = 0`.
-/
theorem erratum_lemma4_1_singular_CJ :
    let sys : UncertainPlant 2 Unit :=
      { A := 0, B := 1, C := 1, CJ := !![1, 0; 0, 0], L := 0, ΔA := fun _ ↦ 0,
        zeroΩ := (), ΔA_zero := rfl }
    IsControllablePlant sys Set.univ ∧
    IsInvertibleBC sys ∧
    ¬ IsInvertibleCJ sys ∧
    1 ≤ detOOGPrimal sys 2 1 0 ∧
    1 * (|((sys.CJ * sys.C⁻¹).det) ^ 2| / ((2 * 2 - 1 : ℝ) ^ (2 * 2 - 1))) ^ 2 *
        (impactProxy 1 sys.A 0 sys.B sys.C sys.CJ 0 sys.L 2) ^ (2 * (2 * 2 - 1)) <
      detOOGPrimal sys 2 1 0 := by
  intro sys
  have hB : IsUnit sys.B.det := by simp [sys]
  have hC : IsUnit sys.C.det := by simp [sys]
  have hBC : IsInvertibleBC sys := isInvertibleBC_iff.mpr ⟨hB, hC⟩
  have hnotCJ : ¬ IsInvertibleCJ sys := by
    rw [isInvertibleCJ_iff]
    simp [sys, Matrix.det_fin_two]
  have hFr_eq : toeplitzFr sys.A 0 sys.B sys.C 0 sys.L 2 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFr_def, toeplitzFea_apply, toeplitzFex_apply, sys, A_e_def,
        Matrix.mul_apply, Fintype.sum_prod_type]
  have hFp_eq : toeplitzFp sys.A 0 sys.B sys.C sys.CJ 0 2 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ sys.CJ := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFp_def, toeplitzFxa_apply, sys, A_x_def, Matrix.mul_apply,
        Fintype.sum_prod_type]
  have h1_le : 1 ≤ detOOGPrimal sys 2 1 0 := by
    rw [detOOGPrimal_eq_stackedOOG, stackedOOG_def]
    have hbdd : BddAbove { val : ℝ | ∃ a_vec : Fin 2 × Fin 2 → ℝ,
        vecSqNorm (toeplitzFr sys.A 0 sys.B sys.C 0 sys.L 2 *ᵥ a_vec) ≤ 1 ∧
        val = vecSqNorm (toeplitzFp sys.A 0 sys.B sys.C sys.CJ 0 2 *ᵥ a_vec) } := by
      refine ⟨1, ?_⟩
      rintro val ⟨a_vec, ha, rfl⟩
      rw [hFr_eq, Matrix.one_mulVec] at ha
      rw [hFp_eq]
      have hFp_le : vecSqNorm (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ sys.CJ) *ᵥ a_vec) ≤
          vecSqNorm a_vec := by
        simp [vecSqNorm_def, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec,
          dotProduct, sys]
        nlinarith [sq_nonneg (a_vec (0, 1)), sq_nonneg (a_vec (1, 1))]
      exact hFp_le.trans ha
    let a0 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    refine le_csSup hbdd ⟨a0, ?_, ?_⟩
    · rw [hFr_eq, Matrix.one_mulVec]
      simp [vecSqNorm_def, a0]
    · rw [hFp_eq]
      simp [vecSqNorm_def, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.one_apply, sys, a0]
  have hdet_zero : (sys.CJ * sys.C⁻¹).det = 0 := by
    simp [sys, Matrix.det_fin_two]
  refine ⟨isControllablePlant_iff.mpr fun _ _ ↦ isControllable_of_isUnit_det_B _ _ hB,
    hBC, hnotCJ, h1_le, ?_⟩
  rw [hdet_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero, zero_div,
    mul_zero, zero_mul]
  linarith

/-- **Counterexample 3 (`5_design_problem.tex` line 37)**: In Section IV, the $(N_h, 2)$ block of
$F_{ex}$ contains a stray factor $B$ ($A_{e,j}^{N_h - 3} B \Delta A$ instead of
$A_{e,j}^{N_h - 3} \Delta A$). For $n_x = 1, N_h = 3$, $A = 0, \Delta A = 1, B = 2 \cdot 1, C = 1,
L = 0, K = 0$, and $a_{\text{vec}} = (0, 1, 0)$, the true error state at $t = 3$ is `2`, whereas the
matrix with stray factor `B` produces `4`. -/
theorem erratum_Fex_stray_B :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ΔA : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a_vec : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1 = 1 then 1 else 0
    let Fex_stray : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
      Matrix.of fun (t, i) (s, j) ↦
        if s.val < t.val then
          if t.val = 2 ∧ s.val = 1 then ((Ae A C 0) ^ (t.val - 1 - s.val) * B * ΔA) i j
          else ((Ae A C 0) ^ (t.val - 1 - s.val) * ΔA) i j
        else 0
    let x_p_vec : Fin 3 × Fin 1 → ℝ := toeplitzFxa A ΔA B C 0 3 *ᵥ a_vec
    rolloutErr A ΔA B C 0 0 a_vec 3 0 = 2 ∧
      (toeplitzFea A B C 0 3 *ᵥ a_vec + Fex_stray *ᵥ x_p_vec) (⟨2, by omega⟩, 0) = 4 := by
  intro A ΔA B C a_vec Fex_stray x_p_vec
  refine ⟨?_, ?_⟩
  · have hroll := (toeplitz_rollout_eq A ΔA B C 1 0 0 a_vec ⟨2, by omega⟩).2.1
    rw [congrFun hroll 0]
    simp [toeplitzFea_apply, toeplitzFex_apply, A_e_def, A, ΔA, B, C, a_vec,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [rolloutXp_succ, rolloutXp_zero]
    simp [A_x_def, Matrix.mulVec, dotProduct]
  · simp [Fex_stray, x_p_vec, toeplitzFea_apply, toeplitzFxa_apply, A_x_def, A_e_def, A, ΔA, B, C,
      a_vec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num

/-- **Counterexample 4a (`5_design_problem.tex` line 31 vs `2_Problembackground.tex` line 56)**:
Section II Eq. (7) has observer error transition matrix $A - L C$, whereas Section IV
(`5_design_problem.tex` line 31) writes $A_{e,j} = A_j - L C = A + \Delta A - L C$. For
$n_x = 1, N_h = 2$, $A = 0, \Delta A = 1, B = 1, C = 1, L = 0, K = 0$, and $a = (1, 0, \dots)$,
both Section II's `clTraj` and the repaired Section IV `rolloutErr` yield error state `1` at
$k = 2$, whereas Section IV's literal `A_j - L C` recursion yields `2`. -/
theorem erratum_Ae_vs_section2 :
    let sys : UncertainPlant 1 Bool :=
      { A := 0, B := 1, C := 1, CJ := 1, L := 0, ΔA := fun b ↦ if b then 1 else 0,
        zeroΩ := false, ΔA_zero := rfl }
    let a : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let a_vec : Fin 2 × Fin 1 → ℝ := fun p ↦ a p.1.val p.2
    let Ae_lit : Matrix (Fin 1) (Fin 1) ℝ := sys.A + sys.ΔA true - sys.L * sys.C
    let e_lit : ℕ → Fin 1 → ℝ := Nat.rec 0 fun k ek ↦
      Ae_lit *ᵥ ek + sys.ΔA true *ᵥ rolloutXp sys.A (sys.ΔA true) sys.B sys.C 0 a_vec k +
        sys.B *ᵥ fun i ↦ if hk : k < 2 then a_vec (⟨k, hk⟩, i) else 0
    Matrix.controlTrajectory (clA sys true 0) (clB sys) 0 a 2 (Sum.inr 0) = 1 ∧
      rolloutErr sys.A (sys.ΔA true) sys.B sys.C 0 sys.L a_vec 2 0 = 1 ∧
      e_lit 2 0 = 2 := by
  intro sys a a_vec Ae_lit e_lit
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, clA_def, clB_def, sys,
      plantMatrix_def, a, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
  · simp only [rolloutErr_succ, rolloutErr_zero, rolloutXp_succ, rolloutXp_zero]
    simp [A_x_def, A_e_def, sys, a_vec, a]
  · have he0 : e_lit 0 = 0 := rfl
    have he1 : e_lit 1 = Ae_lit *ᵥ e_lit 0 +
        sys.ΔA true *ᵥ rolloutXp sys.A (sys.ΔA true) sys.B sys.C 0 a_vec 0 +
        sys.B *ᵥ fun i ↦ if hk : (0 : ℕ) < 2 then a_vec (⟨0, hk⟩, i) else 0 := rfl
    have he2 : e_lit 2 = Ae_lit *ᵥ e_lit 1 +
        sys.ΔA true *ᵥ rolloutXp sys.A (sys.ΔA true) sys.B sys.C 0 a_vec 1 +
        sys.B *ᵥ fun i ↦ if hk : (1 : ℕ) < 2 then a_vec (⟨1, hk⟩, i) else 0 := rfl
    rw [he2, he1, he0]
    simp [Ae_lit, rolloutXp_succ, rolloutXp_zero, A_x_def, sys, a_vec, a]
    norm_num

/-- **Counterexample 4b (`5_design_problem.tex` lines 31, 48–54)**: Using Section IV's literal
`A_{e,j} = A + ΔA - L C` invalidates the Lemma 4.1 upper bound for nonzero `ΔA`. On the
controllable, invertible $1 \times 1$ plant with $A = 0, \Delta A = 1, B = C = C_J = L = 1, K = 0,
N_h = 2, \varepsilon_r = 1, \eta = 1$, the literal Section IV residual matrix `Fr_lit` coincides
with `Fp`, giving literal proxy `1` and bound `1 < 2 ≤ oogPrimal sys 2 1 0 true`, whereas the
repaired `Ae = A - L * C` gives `oogPrimal_le_impactProxy_bound` for all `δ`. -/
theorem erratum_Ae_impactProxy_fails_bound :
    let sys : UncertainPlant 1 Bool :=
      { A := 0, B := 1, C := 1, CJ := 1, L := 1, ΔA := fun b ↦ if b then 1 else 0,
        zeroΩ := false, ΔA_zero := rfl }
    let Ae_lit : Matrix (Fin 1) (Fin 1) ℝ := sys.A + sys.ΔA true - sys.L * sys.C
    let Fea_lit : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := Matrix.of fun (t, i) (s, j) ↦
      if s.val ≤ t.val then (Ae_lit ^ (t.val - s.val) * sys.B) i j else 0
    let Fex_lit : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := Matrix.of fun (t, i) (s, j) ↦
      if s.val < t.val then (Ae_lit ^ (t.val - 1 - s.val) * sys.ΔA true) i j else 0
    let Fr_lit : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ sys.C *
        (Fea_lit + Fex_lit * toeplitzFxa sys.A (sys.ΔA true) sys.B sys.C 0 2)
    let κ_lit : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      toeplitzFp sys.A (sys.ΔA true) sys.B sys.C sys.CJ 0 2 * Fr_lit⁻¹
    let qBar_lit : ℝ :=
      (1 : ℝ) * ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 +
        (Matrix.toEuclideanLin κ_lit⁻¹).kyFanSum (1 * 2 - 1)
    IsControllablePlant sys Set.univ ∧
    IsInvertibleBC sys ∧
    IsInvertibleCJ sys ∧
    1 * (|((sys.CJ * sys.C⁻¹).det) ^ 2| / ((1 * 2 - 1 : ℝ) ^ (1 * 2 - 1))) ^ 2 *
        qBar_lit ^ (2 * (1 * 2 - 1)) <
      oogPrimal sys 2 1 0 true := by
  intro sys Ae_lit Fea_lit Fex_lit Fr_lit κ_lit qBar_lit
  have hB : IsUnit sys.B.det := by simp [sys]
  have hC : IsUnit sys.C.det := by simp [sys]
  have hBC : IsInvertibleBC sys := isInvertibleBC_iff.mpr ⟨hB, hC⟩
  have hCJ : IsInvertibleCJ sys := by simp [isInvertibleCJ_iff, sys]
  have hFr_lit_eq_Fp : Fr_lit = toeplitzFp sys.A (sys.ΔA true) sys.B sys.C sys.CJ 0 2 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [Fr_lit, Fea_lit, Fex_lit, Ae_lit, toeplitzFp_def, toeplitzFxa_apply, A_x_def,
        sys, Matrix.mul_apply, Fintype.sum_prod_type]
  have hFp_eq : toeplitzFp sys.A (sys.ΔA true) sys.B sys.C sys.CJ 0 2 =
      (Matrix.of fun (p q : Fin 2 × Fin 1) ↦
        if q.1.val ≤ p.1.val then (1 : ℝ) else 0) := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFp_def, toeplitzFxa_apply, A_x_def, sys, Matrix.mul_apply,
        Fintype.sum_prod_type]
  have hFp_unit : IsUnit (toeplitzFp sys.A (sys.ΔA true) sys.B sys.C sys.CJ 0 2).det := by
    rw [det_toeplitzFp]
    simp [sys]
  have hκ_lit : κ_lit = 1 := by
    dsimp [κ_lit]
    rw [hFr_lit_eq_Fp, Matrix.mul_nonsing_inv _ hFp_unit]
  have hκ_lit_inv : κ_lit⁻¹ = 1 := by
    rw [hκ_lit]
    exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hσ_lit : (Matrix.toEuclideanLin κ_lit⁻¹).singularValues 0 = 1 := by
    rw [← singularValues_reindex_fin2]
    exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (n := 2) _ (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1
      (by rw [hκ_lit_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp) ⟨0, by norm_num⟩
  have hqBar_lit : qBar_lit = 1 := by
    simp [qBar_lit, LinearMap.kyFanSum_def, hσ_lit]
  have hFr_rep : toeplitzFr sys.A (sys.ΔA true) sys.B sys.C 0 sys.L 2 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFr_def, toeplitzFea_apply, toeplitzFex_apply, toeplitzFxa_apply,
        A_e_def, A_x_def, sys, Matrix.mul_apply, Fintype.sum_prod_type]
  have h2_le : 2 ≤ oogPrimal sys 2 1 0 true := by
    rw [oogPrimal_eq_stackedOOG, stackedOOG_def]
    have hbdd : BddAbove { val : ℝ | ∃ a_vec : Fin 2 × Fin 1 → ℝ,
        vecSqNorm (toeplitzFr sys.A (sys.ΔA true) sys.B sys.C 0 sys.L 2 *ᵥ a_vec) ≤ 1 ∧
        val = vecSqNorm (toeplitzFp sys.A (sys.ΔA true) sys.B sys.C sys.CJ 0 2 *ᵥ a_vec) } := by
      refine ⟨3, ?_⟩
      rintro val ⟨a_vec, ha, rfl⟩
      rw [hFr_rep, Matrix.one_mulVec] at ha
      rw [hFp_eq]
      have hle : vecSqNorm ((Matrix.of fun (p q : Fin 2 × Fin 1) ↦
          if q.1.val ≤ p.1.val then (1 : ℝ) else 0) *ᵥ a_vec) ≤ 3 * vecSqNorm a_vec := by
        simp only [vecSqNorm_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.mulVec, dotProduct, Matrix.of_apply]
        norm_num
        nlinarith [sq_nonneg (a_vec (0, 0) - a_vec (1, 0))]
      exact hle.trans (by linarith)
    let a0 : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
    refine le_csSup hbdd ⟨a0, ?_, ?_⟩
    · rw [hFr_rep, Matrix.one_mulVec]
      simp only [vecSqNorm_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, a0]
      norm_num
    · rw [hFp_eq]
      simp only [vecSqNorm_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.mulVec, dotProduct, Matrix.of_apply, a0]
      norm_num
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨isControllablePlant_iff.mpr fun _ _ ↦ isControllable_of_isUnit_det_B _ _ hB,
    hBC, hCJ, ?_⟩
  rw [hqBar_lit]
  simp [sys, h1inv]
  linarith

private lemma isProbabilityMeasure_volume_Icc01 :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma volume_Icc01_preimage_sq_eq_zero (K l : ℝ) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) { ω : ℝ | (K - ω) ^ 2 = l } = 0 := by
  have hsub : { ω : ℝ | (K - ω) ^ 2 = l } ⊆ ({K - Real.sqrt l, K + Real.sqrt l} : Set ℝ) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hl : 0 ≤ l := by rw [← hω]; exact sq_nonneg _
    have hsq : (K - ω) ^ 2 = (Real.sqrt l) ^ 2 := by rw [hω, Real.sq_sqrt hl]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
  have hfin : ({K - Real.sqrt l, K + Real.sqrt l} : Set ℝ).Finite :=
    (Set.finite_singleton _).insert _
  refine MeasureTheory.measure_mono_null hsub ?_
  exact le_antisymm
    ((MeasureTheory.Measure.restrict_le_self _).trans (le_of_eq (hfin.measure_zero _)))
    (bot_le)

private lemma nullSingletonClass_map_sq_volume_Icc01 (K : ℝ) :
    MeasureTheory.NullSingletonClass
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).map fun ω : ℝ ↦ (K - ω) ^ 2) := by
  constructor
  intro l
  have hmeas : Measurable (fun ω : ℝ ↦ (K - ω) ^ 2) := by fun_prop
  rw [MeasureTheory.Measure.map_apply hmeas (measurableSet_singleton l)]
  exact volume_Icc01_preimage_sq_eq_zero K l

private lemma strongConvexOn_sub_sq (ω : ℝ) :
    StrongConvexOn Set.univ 2 (fun K : ℝ ↦ (K - ω) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hha : a = 1 - b := by linarith
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  subst a
  nlinarith

private lemma pi_volume_Icc01_coord_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    MeasureTheory.Measure.pi (fun _ : Fin 3 ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      { ω : Fin 3 → ℝ | ω i = ω j } = 0 := by
  let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : MeasureTheory.IsProbabilityMeasure P := isProbabilityMeasure_volume_Icc01
  let mp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ P) i
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, i.succAbove k = j := Fin.exists_succAbove_eq hij.symm
  let S : Set (ℝ × (Fin 2 → ℝ)) := { p | p.1 = p.2 k }
  have hS_meas : MeasurableSet S :=
    (isClosed_eq continuous_fst (f := fun p : ℝ × (Fin 2 → ℝ) ↦ p.1)
      (g := fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 k)
      ((continuous_apply k).comp continuous_snd)).measurableSet
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i) ⁻¹' S =
      { ω : Fin 3 → ℝ | ω i = ω j } := by
    ext ω
    simp [S, hk, Fin.removeNth]
  rw [← hpre, mp.measure_preimage hS_meas.nullMeasurableSet,
    MeasureTheory.Measure.prod_apply_symm hS_meas]
  have hzero : ∀ y : Fin 2 → ℝ, P ((fun x ↦ (x, y)) ⁻¹' S) = 0 := fun y ↦ by
    have hset : (fun x ↦ (x, y)) ⁻¹' S = {y k} := by ext x; simp [S]
    rw [hset]
    exact le_antisymm
      ((MeasureTheory.Measure.restrict_le_self _).trans (le_of_eq Real.volume_singleton))
      bot_le
  simp [hzero]

/-- **Joint non-vacuity witness for Theorem 5.2 (`theorem_5_1_strongConvex_hasLaw_beta`)**:
on `E = ℝ` (`d = 1`) with `P = volume.restrict (Icc 0 1)` and `qBar K ω = (K - ω)^2`, all
probabilistic and structural hypotheses of Theorem 5.2 — probability measure, `2`-strong
convexity, measurability, atomlessness of `P.map (qBar K)` for every `K`, and
`HasNoSimultaneousSampleTie P Set.univ qBar 1` on `3`-tuples — hold simultaneously, yielding the
exact `Beta(m + 1, N - m)` law for `probOfShortfall`. -/
theorem joint_nonvacuity_ramponi_campi_quadratic {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + 1 ≤ N) :
    let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let qBar : ℝ → ℝ → ℝ := fun K ω ↦ (K - ω) ^ 2
    MeasureTheory.IsProbabilityMeasure P ∧
    (∀ ω : ℝ, StrongConvexOn Set.univ 2 (fun K ↦ qBar K ω)) ∧
    (∀ K : ℝ, Measurable (qBar K)) ∧
    (∀ K : ℝ, MeasureTheory.NullSingletonClass (P.map (qBar K))) ∧
    ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar 1 ∧
    ProbabilityTheory.HasLaw
      (fun D : Fin N → ℝ ↦
        probOfShortfall P qBar m 1 (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (ProbabilityTheory.betaMeasure ((m + 1 : ℕ) : ℝ) ((N + 1 - m - 1 : ℕ) : ℝ))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P) := by
  intro P qBar
  have hP : MeasureTheory.IsProbabilityMeasure P := isProbabilityMeasure_volume_Icc01
  have hstrong : ∀ ω : ℝ, StrongConvexOn Set.univ 2 (fun K ↦ qBar K ω) := strongConvexOn_sub_sq
  have hmeas : ∀ K : ℝ, Measurable (qBar K) := fun K ↦ by dsimp [qBar]; fun_prop
  have hnoAtoms : ∀ K : ℝ, MeasureTheory.NullSingletonClass (P.map (qBar K)) :=
    nullSingletonClass_map_sq_volume_Icc01
  have htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar 1 := by
    rw [ChanceConstrained.hasNoSimultaneousSampleTie_iff, MeasureTheory.ae_iff]
    have hsub : { ω : Fin 3 → ℝ | ¬ ¬ ∃ x ∈ Set.univ, ∃ l : ℝ, ∀ i : Fin 3, qBar x (ω i) = l } ⊆
        { ω : Fin 3 → ℝ | ω 0 = ω 1 } ∪
          ({ ω : Fin 3 → ℝ | ω 0 = ω 2 } ∪ { ω : Fin 3 → ℝ | ω 1 = ω 2 }) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_univ, true_and] at hω
      obtain ⟨K, l, hl⟩ := hω
      have h01 : (K - ω 0) ^ 2 = (K - ω 1) ^ 2 := (hl 0).trans (hl 1).symm
      have h02 : (K - ω 0) ^ 2 = (K - ω 2) ^ 2 := (hl 0).trans (hl 2).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h01 with h1 | h1
      · exact Or.inl (by change ω 0 = ω 1; linarith)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h02 with h2 | h2
        · exact Or.inr (Or.inl (by change ω 0 = ω 2; linarith))
        · exact Or.inr (Or.inr (by change ω 1 = ω 2; linarith))
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.measure_union_null (pi_volume_Icc01_coord_eq_zero (by decide)) ?_
    exact MeasureTheory.measure_union_null (pi_volume_Icc01_coord_eq_zero (by decide))
      (pi_volume_Icc01_coord_eq_zero (by decide))
  refine ⟨hP, hstrong, hmeas, hnoAtoms, htie, ?_⟩
  exact theorem_5_1_strongConvex_hasLaw_beta P (by norm_num : (0 : ℝ) < 2) hstrong hmeas
    hnoAtoms hm1 hN htie

private def secIVWitnessMat (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; x, 1]

private lemma secIVWitnessMat_det (x : ℝ) : (secIVWitnessMat x).det = 1 := by
  simp [secIVWitnessMat, Matrix.det_fin_two]

private lemma sum_sq_singularValues_eq_sum_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i : Fin m, ((Matrix.toEuclideanLin M).singularValues i.val) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2 := by
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun i : Fin m ↦ (Matrix.toEuclideanLin M).singularValues i.val
  have hV_unit : (V : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp V.2
  have hU_unit : (U : Matrix (Fin m) (Fin m) ℝ)ᴴ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have htrace_M : (M * Mᴴ).trace = ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2 := by
    have h := Matrix.re_trace_mul_conjTranspose_self M
    simpa [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] using h
  have hprod : M * Mᴴ = (U : Matrix (Fin m) (Fin m) ℝ) * (D * Dᴴ) *
      (U : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
    conv_lhs => rw [hUV]
    change (U : Matrix (Fin m) (Fin m) ℝ) * D * (V : Matrix (Fin m) (Fin m) ℝ) *
        ((U : Matrix (Fin m) (Fin m) ℝ) * D * (V : Matrix (Fin m) (Fin m) ℝ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (U : Matrix (Fin m) (Fin m) ℝ) * D * (V : Matrix (Fin m) (Fin m) ℝ) *
          ((V : Matrix (Fin m) (Fin m) ℝ)ᴴ * (Dᴴ * (U : Matrix (Fin m) (Fin m) ℝ)ᴴ))
        = (U : Matrix (Fin m) (Fin m) ℝ) * (D * ((V : Matrix (Fin m) (Fin m) ℝ) *
            (V : Matrix (Fin m) (Fin m) ℝ)ᴴ) * Dᴴ) * (U : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) ℝ) * (D * Dᴴ) * (U : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
          rw [hV_unit, Matrix.mul_one]
  have htrace_D : ((U : Matrix (Fin m) (Fin m) ℝ) * (D * Dᴴ) *
      (U : Matrix (Fin m) (Fin m) ℝ)ᴴ).trace = (D * Dᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul]
  have hD_sum : (D * Dᴴ).trace =
      ∑ i : Fin m, ((Matrix.toEuclideanLin M).singularValues i.val) ^ 2 := by
    simp [D, Matrix.trace, sq]
  rw [← htrace_M, hprod, htrace_D, hD_sum]

private lemma secIVWitnessMat_singularValue0_sq_inj {x₁ x₂ : ℝ}
    (h : (Matrix.toEuclideanLin (secIVWitnessMat x₁)).singularValues 0 =
      (Matrix.toEuclideanLin (secIVWitnessMat x₂)).singularValues 0) :
    x₁ ^ 2 = x₂ ^ 2 := by
  have hchar : ∀ x : ℝ,
      ((Matrix.toEuclideanLin (secIVWitnessMat x)).singularValues 0) ^ 2 +
        (((Matrix.toEuclideanLin (secIVWitnessMat x)).singularValues 0)⁻¹) ^ 2 = 2 + x ^ 2 := by
    intro x
    let σ := (Matrix.toEuclideanLin (secIVWitnessMat x)).singularValues
    obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (secIVWitnessMat x)
    have hUdet : |(U : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
      have hU := Matrix.det_of_mem_unitary U.2
      rw [Unitary.mem_iff, star_trivial, ← sq] at hU
      rcases sq_eq_one_iff.mp hU.1 with h1 | h1 <;> simp [h1]
    have hVdet : |(V : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
      have hV := Matrix.det_of_mem_unitary V.2
      rw [Unitary.mem_iff, star_trivial, ← sq] at hV
      rcases sq_eq_one_iff.mp hV.1 with h1 | h1 <;> simp [h1]
    have hdet_prod : σ 0 * σ 1 = 1 := by
      have h1 : |(secIVWitnessMat x).det| = 1 := by rw [secIVWitnessMat_det, abs_one]
      rw [hUV, Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, hUdet, hVdet, one_mul, mul_one,
        Matrix.det_diagonal, Fin.prod_univ_two] at h1
      simp only [Fin.val_zero, Fin.val_one] at h1
      simpa [σ, abs_mul,
        abs_of_nonneg ((Matrix.toEuclideanLin (secIVWitnessMat x)).singularValues_nonneg 0),
        abs_of_nonneg ((Matrix.toEuclideanLin (secIVWitnessMat x)).singularValues_nonneg 1)]
        using h1
    have hσ1 : σ 1 = (σ 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet_prod
    have hsum := sum_sq_singularValues_eq_sum_sq (secIVWitnessMat x)
    rw [Fin.sum_univ_two] at hsum
    have hrhs : ∑ i : Fin 2, ∑ j : Fin 2, (secIVWitnessMat x i j) ^ 2 = 2 + x ^ 2 := by
      simp [secIVWitnessMat, Fin.sum_univ_two]
      ring
    rw [hrhs] at hsum
    change (σ 0) ^ 2 + (σ 1) ^ 2 = 2 + x ^ 2 at hsum
    rwa [hσ1] at hsum
  have h1 := hchar x₁
  have h2 := hchar x₂
  rw [h] at h1
  linarith

/-- Concrete $1 \times 1$ plant witnessing joint non-vacuity of
`theorem_5_1_impactProxy_hasLaw_beta` on Section IV's literal `impactProxySec4`. -/
def secIVWitnessPlant : UncertainPlant 1 ℝ where
  A := 0
  B := 1
  C := 1
  CJ := 1
  L := 0
  ΔA ω := ω • 1
  zeroΩ := 0
  ΔA_zero := by simp

private lemma secIVWitness_impactProxySec4_eq (K : Matrix (Fin 1) (Fin 1) ℝ) (ω : ℝ) :
    impactProxySec4 1 secIVWitnessPlant.A (secIVWitnessPlant.ΔA ω) secIVWitnessPlant.B
        secIVWitnessPlant.C secIVWitnessPlant.CJ K secIVWitnessPlant.L 2 =
      1 * ‖K‖ ^ 2 + (Matrix.toEuclideanLin (secIVWitnessMat (ω - K 0 0))).singularValues 0 := by
  have hB : IsUnit secIVWitnessPlant.B.det := by simp [secIVWitnessPlant]
  have hC : IsUnit secIVWitnessPlant.C.det := by simp [secIVWitnessPlant]
  have hCJ : IsUnit secIVWitnessPlant.CJ.det := by simp [secIVWitnessPlant]
  have hκ_inv_re :
      (kappaMatSec4 secIVWitnessPlant.A (secIVWitnessPlant.ΔA ω) secIVWitnessPlant.B
        secIVWitnessPlant.C secIVWitnessPlant.CJ K secIVWitnessPlant.L 2)⁻¹.reindex
          finProdFinEquiv finProdFinEquiv =
        secIVWitnessMat (ω - K 0 0) := by
    rw [kappaMatSec4_inv_eq _ _ _ _ _ _ _ _ hB hC hCJ]
    have hs0 : (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)).symm 0 = (0, 0) := by decide
    have hs1 : (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)).symm 1 = (1, 0) := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secIVWitnessMat, secIVWitnessPlant, hs0, hs1, toeplitzFea_apply, toeplitzFxaInv_apply,
        toeplitzFex_apply, A_e_def, A_x_def, Matrix.mul_apply, Fintype.sum_prod_type]
    ring
  rw [impactProxySec4_def]
  congr 1
  simp only [Nat.one_mul, Nat.add_one_sub_one, LinearMap.kyFanSum_def, Finset.range_one,
    Finset.sum_singleton]
  rw [← singularValues_reindex_fin2, hκ_inv_re]

/-- **Joint non-vacuity witness for `theorem_5_1_impactProxy_hasLaw_beta` (Section IV literal
`impactProxySec4`)**: on the `1 × 1` plant `secIVWitnessPlant` (`A = 0, B = C = C_J = 1, L = 0,
ΔA ω = ω • 1`, `N_h = 2, η = 1`) over `(Ω = ℝ, P = volume.restrict (Icc 0 1))`, all standing,
measurability, atomlessness, and `HasNoSimultaneousSampleTie` hypotheses of
`theorem_5_1_impactProxy_hasLaw_beta` hold simultaneously, yielding the exact
`Beta(m + 1, N - m)` law. -/
theorem secIV_impactProxy_joint_nonvacuity {N m : ℕ} (hm1 : 1 ≤ m) (hN : m + 1 ^ 2 ≤ N) :
    let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let qBar : Matrix (Fin 1) (Fin 1) ℝ → ℝ → ℝ :=
      fun K ω ↦ impactProxySec4 1 secIVWitnessPlant.A (secIVWitnessPlant.ΔA ω)
        secIVWitnessPlant.B secIVWitnessPlant.C secIVWitnessPlant.CJ K secIVWitnessPlant.L 2
    MeasureTheory.IsProbabilityMeasure P ∧
    IsControllablePlant secIVWitnessPlant Set.univ ∧
    IsInvertibleBC secIVWitnessPlant ∧
    IsInvertibleCJ secIVWitnessPlant ∧
    (∀ i j : Fin 1, Measurable fun ω : ℝ ↦ secIVWitnessPlant.ΔA ω i j) ∧
    (∀ K : Matrix (Fin 1) (Fin 1) ℝ, MeasureTheory.NullSingletonClass (P.map (qBar K))) ∧
    ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar (1 ^ 2) ∧
    ProbabilityTheory.HasLaw
      (fun D : Fin N → ℝ ↦
        probOfShortfall P qBar m (1 ^ 2) (by omega) hN D
          (ChanceConstrained.empiricalCVaRSolution Set.univ qBar m D))
      (ProbabilityTheory.betaMeasure ((m + 1 ^ 2 : ℕ) : ℝ)
        ((N + 1 - m - 1 ^ 2 : ℕ) : ℝ))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ P) := by
  intro P qBar
  have hP : MeasureTheory.IsProbabilityMeasure P := isProbabilityMeasure_volume_Icc01
  have hB : IsUnit secIVWitnessPlant.B.det := by simp [secIVWitnessPlant]
  have hC : IsUnit secIVWitnessPlant.C.det := by simp [secIVWitnessPlant]
  have hBC : IsInvertibleBC secIVWitnessPlant := isInvertibleBC_iff.mpr ⟨hB, hC⟩
  have hCJ : IsInvertibleCJ secIVWitnessPlant := by simp [isInvertibleCJ_iff, secIVWitnessPlant]
  have hctrl : IsControllablePlant secIVWitnessPlant Set.univ :=
    isControllablePlant_iff.mpr fun _ _ ↦ isControllable_of_isUnit_det_B _ _ hB
  have hΔA : ∀ i j : Fin 1, Measurable fun ω : ℝ ↦ secIVWitnessPlant.ΔA ω i j := by
    intro i j
    fin_cases i; fin_cases j
    simp only [secIVWitnessPlant, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact measurable_id
  have hmeas : ∀ K : Matrix (Fin 1) (Fin 1) ℝ, Measurable (qBar K) := fun K ↦
    measurable_impactProxySec4_of_measurable_deltaA secIVWitnessPlant hBC hCJ hΔA 1 K 2
  have hsq_eq : ∀ K : Matrix (Fin 1) (Fin 1) ℝ, ∀ ω₁ ω₂ : ℝ,
      qBar K ω₁ = qBar K ω₂ → (ω₁ - K 0 0) ^ 2 = (ω₂ - K 0 0) ^ 2 := by
    intro K ω₁ ω₂ hq
    dsimp [qBar] at hq
    rw [secIVWitness_impactProxySec4_eq K ω₁, secIVWitness_impactProxySec4_eq K ω₂] at hq
    exact secIVWitnessMat_singularValue0_sq_inj (add_left_cancel hq)
  have hnoAtoms : ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      MeasureTheory.NullSingletonClass (P.map (qBar K)) := by
    intro K
    constructor
    intro l
    rw [MeasureTheory.Measure.map_apply (hmeas K) (measurableSet_singleton l)]
    change P { ω : ℝ | qBar K ω = l } = 0
    by_cases hne : ({ ω : ℝ | qBar K ω = l } : Set ℝ).Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hsub : { ω : ℝ | qBar K ω = l } ⊆ ({ω₀, 2 * K 0 0 - ω₀} : Set ℝ) := by
        intro ω hω
        have hsq := hsq_eq K ω ω₀ (hω.trans hω₀.symm)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
      refine MeasureTheory.measure_mono_null hsub ?_
      have hfin : ({ω₀, 2 * K 0 0 - ω₀} : Set ℝ).Finite := by simp
      exact hfin.measure_zero P
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
  have htie : ChanceConstrained.HasNoSimultaneousSampleTie P Set.univ qBar (1 ^ 2) := by
    rw [ChanceConstrained.hasNoSimultaneousSampleTie_iff, MeasureTheory.ae_iff]
    have hsub : { ω : Fin (1 ^ 2 + 2) → ℝ |
        ¬ ¬ ∃ x ∈ (Set.univ : Set (Matrix (Fin 1) (Fin 1) ℝ)),
          ∃ l : ℝ, ∀ i : Fin (1 ^ 2 + 2), qBar x (ω i) = l } ⊆
        { ω : Fin 3 → ℝ | ω 0 = ω 1 } ∪
          ({ ω : Fin 3 → ℝ | ω 0 = ω 2 } ∪ { ω : Fin 3 → ℝ | ω 1 = ω 2 }) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_univ, true_and] at hω
      obtain ⟨K, l, hl⟩ := hω
      have h01 := hsq_eq K (ω 0) (ω 1) ((hl 0).trans (hl 1).symm)
      have h02 := hsq_eq K (ω 0) (ω 2) ((hl 0).trans (hl 2).symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h01 with h1 | h1
      · exact Or.inl (by change ω 0 = ω 1; linarith)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h02 with h2 | h2
        · exact Or.inr (Or.inl (by change ω 0 = ω 2; linarith))
        · exact Or.inr (Or.inr (by change ω 1 = ω 2; linarith))
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.measure_union_null (pi_volume_Icc01_coord_eq_zero (by decide)) ?_
    exact MeasureTheory.measure_union_null (pi_volume_Icc01_coord_eq_zero (by decide))
      (pi_volume_Icc01_coord_eq_zero (by decide))
  refine ⟨hP, hctrl, hBC, hCJ, hΔA, hnoAtoms, htie, ?_⟩
  exact theorem_5_1_impactProxy_hasLaw_beta secIVWitnessPlant P hBC hCJ hΔA 2 zero_lt_one
    hm1 hN hnoAtoms htie

/-- **Counterexample 5a (`proof.tex` line 72, $\theta \ge 0$ vs $\theta > 0$)**: on
`P = volume.restrict (Icc 0 1)` and `qBar K ω = (K - ω)^2`, every `qBar K` is atomless
(`P { ω | qBar K ω = l } = 0`), and for `N ≥ 1` the product probability
`P^N { ω | ∀ i, qBar K (ω i) = l }` equals `0`, which trivially satisfies `≥ 0` (`θ = 0 ≥ 0`)
and yields no contradiction. -/
theorem erratum_proof_thm5_1_theta_nonneg {N : ℕ} (hN : 0 < N) (K l : ℝ) :
    let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let qBar : ℝ → ℝ → ℝ := fun K ω ↦ (K - ω) ^ 2
    P { ω | qBar K ω = l } = 0 ∧
      MeasureTheory.Measure.pi (fun _ : Fin N ↦ P) { ω | ∀ i : Fin N, qBar K (ω i) = l } = 0 ∧
      (0 : ENNReal) ≤
        MeasureTheory.Measure.pi (fun _ : Fin N ↦ P) { ω | ∀ i : Fin N, qBar K (ω i) = l } := by
  intro P qBar
  have _ : MeasureTheory.IsProbabilityMeasure P := isProbabilityMeasure_volume_Icc01
  have h0 : P { ω | qBar K ω = l } = 0 := volume_Icc01_preimage_sq_eq_zero K l
  have hpi := pi_measure_all_eq_zero_of_no_point_mass P qBar hN K l h0
  exact ⟨h0, hpi, bot_le⟩

/-- **Counterexample 5b (`proof.tex` line 72, quantifier order on condition `(b)`)**: on `X = ℝ`
(`d = 1`), `P = volume.restrict (Icc 0 1)`, and `2`-strongly convex `qBar K ω = (K - ω)^2`,
`P.map (qBar K)` has no point masses for every fixed `K`, yet for `N = 2` (`m = 1, d = 1,
N = m + d`), every sample pair `(ω₀, ω₁)` admits `K = (ω₀ + ω₁) / 2` with `qBar K ω₀ = qBar K ω₁`,
so the simultaneous-tie event `{ ω : Fin 2 → ℝ | ∃ K l, ∀ i, qBar K (ω i) = l }` has
`P^2`-probability `1 ≠ 0`. -/
theorem erratum_proof_thm5_1_quantifier_order :
    let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let qBar : ℝ → ℝ → ℝ := fun K ω ↦ (K - ω) ^ 2
    (∀ ω : ℝ, StrongConvexOn Set.univ 2 (fun K ↦ qBar K ω)) ∧
    (∀ K : ℝ, MeasureTheory.NullSingletonClass (P.map (qBar K))) ∧
    MeasureTheory.Measure.pi (fun _ : Fin 2 ↦ P)
      { ω : Fin 2 → ℝ | ∃ K l : ℝ, ∀ i : Fin 2, qBar K (ω i) = l } = 1 := by
  intro P qBar
  have _ : MeasureTheory.IsProbabilityMeasure P := isProbabilityMeasure_volume_Icc01
  refine ⟨strongConvexOn_sub_sq, nullSingletonClass_map_sq_volume_Icc01, ?_⟩
  have huniv : { ω : Fin 2 → ℝ | ∃ K l : ℝ, ∀ i : Fin 2, qBar K (ω i) = l } = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨(ω 0 + ω 1) / 2, ((ω 1 - ω 0) / 2) ^ 2, fun i ↦ ?_⟩
    fin_cases i <;> dsimp [qBar] <;> ring
  rw [huniv, MeasureTheory.measure_univ]

end ErrataCounterexamples

end Papers.arxiv_2203_00055
