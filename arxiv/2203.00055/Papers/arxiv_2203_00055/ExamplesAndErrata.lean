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
hypotheses of Theorem 5.1), and compiling counterexamples for all mathematical discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

* `numericalExampleA`, `numericalExampleΔA`, `numericalExampleB`, `numericalExampleC`,
  `numericalExampleCJ`, `numericalExampleL`, `numericalExamplePlant`, `numericalExampleOmega`:
  exact $3 \times 3$ uncertain plant from Section VI (`6_NE.tex`).
* `numericalExample_isInvertibleBC`, `numericalExample_isInvertibleCJ`,
  `numericalExample_isControllablePlant`, `numericalExample_measurable_deltaA`,
  `numericalExample_betaConfidence_m2`, `numericalExample_joint_nonvacuity`,
  `joint_nonvacuity_ramponi_campi_quadratic`: verification of all standing assumptions, strong
  convexity, measurability, unique epigraph minimizer existence, and joint non-vacuity of
  Theorem 5.1 hypotheses (including `HasNoSimultaneousSampleTie` and atomlessness).
* `erratum_lemma4_1_missing_square`, `erratum_lemma4_1_det_factor`, `erratum_Fex_stray_B`,
  `erratum_Ae_vs_section2`, `erratum_proof_thm5_1_theta_nonneg`,
  `erratum_proof_thm5_1_quantifier_order`: compiling counterexamples for every discrepancy in
  `README.md#formalization-notes`.

## Source correspondence

* `6_NE.tex` (lines 1–12, 41): Section VI numerical system and
  parameters $N = 11, \epsilon_r = 1, N_h = 5, \eta = 0.1, d = 9, m \in \{1, 2\}$.
* `5_design_problem.tex` (lines 31, 37, 51) and
  `proof.tex` (lines 18, 34–36, 72): `README.md#formalization-notes`
  counterexamples.

## Formalization Notes

See `README.md#formalization-notes` and the counterexample theorems in Section 2 below.
-/

@[expose] public section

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
  C_J := numericalExampleCJ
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
  refine ⟨?_, ?_⟩
  · change IsUnit numericalExampleB.det
    rw [numericalExample_det_B]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · change IsUnit numericalExampleC.det
    simp [numericalExampleC]

/-- `numericalExamplePlant` has invertible performance output matrix $C_J = I_3$. -/
theorem numericalExample_isInvertibleCJ : IsInvertibleCJ numericalExamplePlant := by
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
    IsControllablePlant numericalExamplePlant Set.univ := fun _ _ ↦
  isControllable_of_isUnit_det_B _ _ numericalExample_isInvertibleBC.1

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
          numericalExamplePlant.B numericalExamplePlant.C numericalExamplePlant.C_J
          K numericalExamplePlant.L 5)) ∧
    (∃! p : Matrix (Fin 3) (Fin 3) ℝ × ℝ,
      let qBar : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ) → ℝ :=
        fun K ω ↦ impactProxy (1 / 10) numericalExamplePlant.A (numericalExamplePlant.ΔA ω)
          numericalExamplePlant.B numericalExamplePlant.C numericalExamplePlant.C_J
          K numericalExamplePlant.L 5
      EpigraphFeasible qBar δ 2 p.1 p.2 ∧
        IsMinOn (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦ q.2)
          { q : Matrix (Fin 3) (Fin 3) ℝ × ℝ | EpigraphFeasible qBar δ 2 q.1 q.2 } p) ∧
    (0 < betaConfidence 11 2 9 (9 / 10 : ℝ)) := by
  refine ⟨fun ω _ ↦ numericalExample_isControllablePlant ω (Set.mem_univ ω),
    numericalExample_isInvertibleBC, numericalExample_isInvertibleCJ, ?_, ?_, ?_⟩
  · intro ω _
    exact impactProxy_strongConvexOn (1 / 10) _ _ _ _ _ _ 5
      numericalExample_isInvertibleBC.1 numericalExample_isInvertibleBC.2
      numericalExample_isInvertibleCJ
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
  C_J := (2 : ℝ) • 1
  L := 0
  ΔA _ := 0
  zeroΩ := ()
  ΔA_zero := rfl

private theorem scalarWitnessPlant_det_B : scalarWitnessPlant.B.det = 1 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_det_C : scalarWitnessPlant.C.det = 1 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_det_CJ : scalarWitnessPlant.C_J.det = 2 := by
  simp [scalarWitnessPlant]

private theorem scalarWitnessPlant_kappa_zero :
    kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2 = (2 : ℝ) • 1 := by
  have hFr : toeplitzFr scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      0 scalarWitnessPlant.L 2 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [toeplitzFr_def, scalarWitnessPlant, A_x_def, A_e_def, Matrix.mul_apply,
        Fintype.sum_prod_type]
  have hFp : toeplitzFp scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.C_J 0 2 = (2 : ℝ) • 1 := by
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
      scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2 = 1 / 2 ∧
    (1 * (|((scalarWitnessPlant.C_J * scalarWitnessPlant.C⁻¹).det) ^ 2| /
      ((1 * 2 - 1 : ℝ) ^ (1 * 2 - 1)))) *
      (impactProxy 1 scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
        scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2) ^ (1 * 2 - 1) <
      detOOGPrimal scalarWitnessPlant 2 1 0 := by
  have hBC : IsInvertibleBC scalarWitnessPlant :=
    ⟨by rw [scalarWitnessPlant_det_B]; exact isUnit_one,
     by rw [scalarWitnessPlant_det_C]; exact isUnit_one⟩
  have hCJ : IsInvertibleCJ scalarWitnessPlant := by
    change IsUnit scalarWitnessPlant.C_J.det
    rw [scalarWitnessPlant_det_CJ]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hFr : IsUnit (toeplitzFr scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      0 scalarWitnessPlant.L 2).det :=
    isUnit_det_toeplitzFr _ _ _ _ _ _ 2 hBC.1 hBC.2
  have hκ : kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2 = (2 : ℝ) • 1 :=
    scalarWitnessPlant_kappa_zero
  have hκ_inv : (kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2)⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [hκ]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨t, i⟩ ⟨s, j⟩
    fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num
  have hσ0 : (Matrix.toEuclideanLin
      (kappaMat scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
        scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2)).singularValues 0 = 2 := by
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
        scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2)⁻¹).singularValues 0 = 1 / 2 := by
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
    change 1 * ((Matrix.toEuclideanLin (kappaMat _ _ _ _ _ _ _ _)).singularValues 0) ^ 2 = 4
    rw [hσ0]
    norm_num
  have hProxy : impactProxy 1 scalarWitnessPlant.A 0 scalarWitnessPlant.B scalarWitnessPlant.C
      scalarWitnessPlant.C_J 0 scalarWitnessPlant.L 2 = 1 / 2 := by
    rw [impactProxy_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, Nat.add_one_sub_one, LinearMap.kyFanSum_def, Finset.range_one,
      Finset.sum_singleton, hσinv0]
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨fun _ _ ↦ isControllable_of_isUnit_det_B _ _ hBC.1, hBC, hCJ, hOOG, hProxy, ?_⟩
  rw [hOOG, hProxy]
  simp [scalarWitnessPlant, h1inv]
  norm_num

/-- **Counterexample 2 (`proof.tex` line 34 vs line 27)**: In `proof.tex` line 34, the determinant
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

/-- **Counterexample 3 (`5_design_problem.tex` line 37)**: In Section IV, the $(N_h, 2)$ block of
$F_{ex}$ contains a stray factor $B$ ($A_{e,j}^{N_h - 3} B \Delta A$ instead of
$A_{e,j}^{N_h - 3} \Delta A$). For $n_x = 1, N_h = 3$, $A = 0, \Delta A = 1, B = 2 \cdot 1, C = 1,
L = 0, K = 0$, and $a_{\text{vec}} = (0, 1, 0)$, the true error state at $t = 3$ is `4`, whereas the
matrix with stray factor `B` produces `6`. -/
theorem erratum_Fex_stray_B :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ΔA : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a_vec : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1 = 1 then 1 else 0
    let Fex_stray : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
      Matrix.of fun (t, i) (s, j) ↦
        if s.val < t.val then
          if t.val = 2 ∧ s.val = 1 then ((A_e A ΔA C 0) ^ (t.val - 1 - s.val) * B * ΔA) i j
          else ((A_e A ΔA C 0) ^ (t.val - 1 - s.val) * ΔA) i j
        else 0
    let x_p_vec : Fin 3 × Fin 1 → ℝ := toeplitzFxa A ΔA B C 0 3 *ᵥ a_vec
    rolloutErr A ΔA B C 0 0 a_vec 3 0 = 4 ∧
      (toeplitzFea A ΔA B C 0 3 *ᵥ a_vec + Fex_stray *ᵥ x_p_vec) (⟨2, by omega⟩, 0) = 6 := by
  intro A ΔA B C a_vec Fex_stray x_p_vec
  refine ⟨?_, ?_⟩
  · have hroll := (toeplitz_rollout_eq A ΔA B C 1 0 0 a_vec ⟨2, by omega⟩).2.1
    rw [congrFun hroll 0]
    simp [toeplitzFea_apply, toeplitzFex_apply, A_e_def, A, ΔA, B, C, a_vec,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [rolloutXp_succ, rolloutXp_zero]
    simp [A_x_def, Matrix.mulVec, dotProduct]
    norm_num
  · simp [Fex_stray, x_p_vec, toeplitzFea_apply, toeplitzFxa_apply, A_x_def, A_e_def, A, ΔA, B, C,
      a_vec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num

/-- **Counterexample 4 (`5_design_problem.tex` line 31 vs `2_Problembackground.tex` line 56)**:
Section II derives the observer error transition matrix $A - L C$, whereas Section IV writes
$A_{e,j} = A_j - L C = A + \Delta A - L C$. For $n_x = 1, N_h = 2$, $A = 0, \Delta A = 1, B = 1,
C = 1, L = 0, K = 0$, and $a = (1, 0, 0, \dots)$, Section II's `clTraj` yields error state `1` at
$k = 2$, whereas Section IV's `rolloutErr` yields `2`. -/
theorem erratum_Ae_vs_section2 :
    let sys : UncertainPlant 1 Bool :=
      { A := 0, B := 1, C := 1, C_J := 1, L := 0, ΔA := fun b ↦ if b then 1 else 0,
        zeroΩ := false, ΔA_zero := rfl }
    let a : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let a_vec : Fin 2 × Fin 1 → ℝ := fun p ↦ a p.1.val p.2
    Matrix.controlTrajectory (clA sys true 0) (clB sys) 0 a 2 (Sum.inr 0) = 1 ∧
      rolloutErr sys.A (sys.ΔA true) sys.B sys.C 0 sys.L a_vec 2 0 = 2 := by
  intro sys a a_vec
  refine ⟨?_, ?_⟩
  · simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, clA_def, clB_def, sys,
      plantMatrix_def, a, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
  · simp only [rolloutErr_succ, rolloutErr_zero, rolloutXp_succ, rolloutXp_zero]
    simp [A_x_def, A_e_def, sys, a_vec, a]
    norm_num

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

/-- **Joint non-vacuity witness for Theorem 5.1 (`theorem_5_1_strongConvex_hasLaw_beta`)**:
on `E = ℝ` (`d = 1`) with `P = volume.restrict (Icc 0 1)` and `qBar K ω = (K - ω)^2`, all
probabilistic and structural hypotheses of Theorem 5.1 — probability measure, `2`-strong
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
