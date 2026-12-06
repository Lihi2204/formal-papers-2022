module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Cai, "Vectorized Adjoint Sensitivity
   Method for Graph Convolutional Neural Ordinary Differential Equations", arXiv:2209.06886
   (v1), https://arxiv.org/abs/2209.06886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06886.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Papers.arxiv_2209_06886.VectorizedAdjoint
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Provides concrete non-degenerate intended-domain instantiations confirming joint satisfiability of
the GCDE adjoint theorems, together with compiling counterexamples to the un-repaired source
equations in Jack Cai, *Vectorized Adjoint Sensitivity Method for Graph Convolutional Neural
Ordinary Differential Equations* (`arXiv:2209.06886v1`).

## Main declarations

- `sampleA`, `sampleW`, `sampleH`, `sampleAdj`, `gcde_bilinear_pullback_witness`: non-degenerate
  `2 × 2` realization of `vectorized_gcdeState_adjoint_symm` and `vectorized_gcdeParam_adjoint`
  with nontrivial symmetric adjacency `sampleA`, nonzero pre-activations `sampleA * sampleH *
  sampleW`, and mixed-sign entries.
- `trajH`, `trajA`, `gcde_adjoint_ode_joint_witness`: concrete non-degenerate `2 × 2`
  continuous-time Neural ODE and adjoint solution satisfying all hypotheses of
  `IsNeuralODESolution`, `IsAdjointTrajectory`, `gcde_adjoint_ode_vectorized_symm`, and
  `gcde_adjoint_paramGrad_vectorized` jointly on `[0, 1]`.
- `erratumA`, `erratumW`, `erratumH`, `erratumDLdH`, `erratumDLdW`,
  `erratum_eq30_step_arg_counterexample`, `erratum_eq33_counterexample`: explicit `2 × 2`
  counterexamples refuting the un-repaired Equations (30) and (33) in `arXiv:2209.06886v1`.

## Source correspondence

- `main.tex` (`arXiv:2209.06886v1`), Sections 1.1 and 2.5–2.6,
  Equations (2)–(6), (28), (30), (31), and (33).
-/

public section

namespace Papers.arxiv_2209_06886

open scoped Matrix

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Sample nontrivial symmetric `2 × 2` graph adjacency matrix. -/
@[expose] def sampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Sample `2 × 2` convolution weight matrix with mixed signs (`1` and `-1`). -/
@[expose] def sampleW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Sample `2 × 2` hidden-state matrix with distinct columns. -/
@[expose] def sampleH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 2

/-- Sample `2 × 2` adjoint matrix with distinct positive entries. -/
@[expose] def sampleAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 5) else (if j = 0 then 7 else 11)

private lemma sampleA_symm : sampleAᵀ = sampleA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleA, Matrix.transpose_apply]

private lemma sampleAHW_ne_zero (i j : Fin 2) : (sampleA * sampleH * sampleW) i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [sampleA, sampleH, sampleW, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
      and_true, and_false] <;> norm_num

/-- Non-degenerate `2 × 2` intended-domain witness satisfying `vectorized_gcdeState_adjoint_symm`
and `vectorized_gcdeParam_adjoint` jointly with mixed-sign `A * H * W` entries (both active and
inactive ReLU gates simultaneously). -/
theorem gcde_bilinear_pullback_witness :
    (sampleA * sampleH * sampleW) 0 0 = 3 ∧
      (sampleA * sampleH * sampleW) 0 1 = -6 ∧
      vectorizedColPullback
          (-((jacobian (gcdeStateHat sampleA sampleW) (unrollCol sampleH))ᵀ *ᵥ
            unrollRow sampleAdj)) =
        -(sampleA * (sampleAdj ⊙ stepMatrix (sampleA * sampleH * sampleW)) * sampleWᵀ) ∧
      vectorizedColPullback
          (-((jacobian (gcdeParamHat sampleA sampleH) (unrollCol sampleW))ᵀ *ᵥ
            unrollRow sampleAdj)) =
        -((sampleA * sampleH)ᵀ * (sampleAdj ⊙ stepMatrix (sampleA * sampleH * sampleW))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sampleA, sampleH, sampleW, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and]
    norm_num
  · simp only [sampleA, sampleH, sampleW, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, true_and, false_and]
    norm_num
  · exact vectorized_gcdeState_adjoint_symm sampleA_symm sampleW sampleH sampleAdj
      sampleAHW_ne_zero
  · exact vectorized_gcdeParam_adjoint sampleA sampleH sampleAdj sampleW sampleAHW_ne_zero

/-- Concrete GCDE hidden-state trajectory $H(t) = e^{3t} \mathbf{1}_{2 \times 2}$ solving
$\frac{dH}{dt} = \mathrm{ReLU}(A H(t) I_2)$ for `sampleA`. -/
@[expose] noncomputable def trajH (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ Real.exp (3 * t)

/-- Concrete unrolled GCDE adjoint trajectory $a(t) = \mathrm{unroll}_{\mathrm{row}}(e^{3(1-t)}
\mathbf{1}_{2 \times 2})$ solving $\frac{da}{dt} = -J^T a(t)$ for `sampleA` and $W = I_2$. -/
@[expose] noncomputable def trajA (t : ℝ) : Fin (2 * 2) → ℝ :=
  unrollRow (Matrix.of fun _ _ ↦ Real.exp (3 * (1 - t)))

private lemma trajAHW_eq (t : ℝ) (i j : Fin 2) :
    (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j = 3 * Real.exp (3 * t) := by
  rw [Matrix.mul_one]
  fin_cases i <;> fin_cases j <;>
    simp [sampleA, trajH, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma trajAHW_pos (t : ℝ) (i j : Fin 2) :
    0 < (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
  rw [trajAHW_eq t i j]
  positivity

private lemma trajAHW_ne_zero (t : ℝ) (i j : Fin 2) :
    (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j ≠ 0 :=
  ne_of_gt (trajAHW_pos t i j)

private lemma trajH_isODESol :
    IsNeuralODESolution (fun h _ (_ : Fin (2 * 2) → ℝ) ↦
        gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) h)
      0 0 1 (fun t ↦ unrollRow (trajH t)) := by
  intro t _
  rw [hasDerivAt_pi]
  intro r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  have h1 : HasDerivAt (fun s ↦ unrollRow (trajH s) (finProdFinEquiv (i, j)))
      (3 * Real.exp (3 * t)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s)) (Real.exp (3 * t) * 3) t := by
      simpa using ((hasDerivAt_id t).const_mul 3).exp
    convert hexp using 1
    · ext s
      rw [unrollRow_finProdFinEquiv, trajH, Matrix.of_apply]
    · ring
  have h2 : gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) (unrollRow (trajH t))
      (finProdFinEquiv (i, j)) = 3 * Real.exp (3 * t) := by
    rw [gcdeStateRowHat_def, rollRow_unrollRow, gcdeDynamics_def, unrollRow_finProdFinEquiv,
      reluMatrix_apply, relu_of_pos (trajAHW_pos t i j), trajAHW_eq]
  simpa using h1.congr_deriv h2.symm

private lemma trajA_isAdjoint :
    IsAdjointTrajectory (fun h _ (_ : Fin (2 * 2) → ℝ) ↦
        gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) h)
      (fun t ↦ unrollRow (trajH t)) 0 0 1 trajA := by
  intro t _
  rw [hasDerivAt_pi]
  intro r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  have hL : HasDerivAt (fun s ↦ trajA s (finProdFinEquiv (i, j)))
      (-3 * Real.exp (3 * (1 - t))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · norm_num
    have harg : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) t := by
      convert hsub.const_mul 3 using 1
      ring
    have hexp := harg.exp
    convert hexp using 1
    · ext s
      rw [trajA, unrollRow_finProdFinEquiv, Matrix.of_apply]
    · ring
  have hjac := vectorized_gcdeStateRow_adjoint sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (trajH t) (rollRow (trajA t)) (trajAHW_ne_zero t)
  rw [unrollRow_rollRow] at hjac
  have hmat : -((jacobian (gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unrollRow (trajH t)))ᵀ *ᵥ trajA t) (finProdFinEquiv (i, j)) =
      (-(sampleAᵀ * (rollRow (trajA t) ⊙
        stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) i j := by
    have hcoord := congrFun (congrFun hjac i) j
    simpa [rollRow_apply] using hcoord
  have hval : (-(sampleAᵀ * (rollRow (trajA t) ⊙
        stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) i j = -3 * Real.exp (3 * (1 - t)) := by
    have hstep : ∀ k l : Fin 2,
        stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) k l = 1 := by
      intro k l
      rw [stepMatrix_apply, step_of_pos (trajAHW_pos t k l)]
    have hhad : (rollRow (trajA t) ⊙
        stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ))) = rollRow (trajA t) := by
      ext k l
      rw [Matrix.hadamard_apply, hstep k l, mul_one]
    rw [hhad, sampleA_symm, Matrix.transpose_one, Matrix.mul_one]
    fin_cases i <;> fin_cases j <;>
      simp [sampleA, trajA, Matrix.mul_apply] <;> ring
  simpa using hL.congr_deriv (hmat.trans hval).symm

/-- Joint intended-domain witness verifying that a concrete `2 × 2` GCDE Neural ODE trajectory
`trajH` and adjoint trajectory `trajA` on `[0, 1]` jointly satisfy `IsNeuralODESolution`,
`IsAdjointTrajectory`, `gcde_adjoint_ode_vectorized_symm`, and
`gcde_adjoint_paramGrad_vectorized`. -/
theorem gcde_adjoint_ode_joint_witness :
    IsNeuralODESolution (fun h _ (_ : Fin (2 * 2) → ℝ) ↦
        gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) h)
      0 0 1 (fun t ↦ unrollRow (trajH t)) ∧
    IsAdjointTrajectory (fun h _ (_ : Fin (2 * 2) → ℝ) ↦
        gcdeStateRowHat sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) h)
      (fun t ↦ unrollRow (trajH t)) 0 0 1 trajA ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ rollRow (trajA s) i j)
        ((-(sampleA * (rollRow (trajA t) ⊙
          stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) i j) t) ∧
    (∀ i j : Fin 2,
      rollRow (m := 2) (n := 2)
          (adjointParamGrad (fun h _ w ↦ gcdeStateRowHat sampleA (rollRow w) h)
            (fun t ↦ unrollRow (trajH t)) trajA
            (unrollRow (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1) i j =
        ∫ t in (0 : ℝ)..1,
          ((sampleA * trajH t)ᵀ * (rollRow (trajA t) ⊙
            stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)))) i j) := by
  have hint_param : IntervalIntegrable
      (fun t ↦ (jacobian (fun φ ↦ gcdeParamRowHat sampleA (trajH t) φ)
        (unrollRow (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ *ᵥ trajA t)
      MeasureTheory.volume 1 0 := by
    have hcont : Continuous
        (fun t ↦ (jacobian (fun φ ↦ gcdeParamRowHat sampleA (trajH t) φ)
          (unrollRow (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ *ᵥ trajA t) := by
      have h_eq : (fun t ↦ (jacobian (fun φ ↦ gcdeParamRowHat sampleA (trajH t) φ)
            (unrollRow (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ *ᵥ trajA t) =
          fun t ↦ unrollRow ((sampleA * trajH t)ᵀ *
            (rollRow (trajA t) ⊙
              stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)))) := by
        ext t r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
        have hstep := vectorized_gcdeParamRow_adjoint sampleA (trajH t) (rollRow (trajA t))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (trajAHW_ne_zero t)
        rw [unrollRow_rollRow] at hstep
        have hpos := congrArg Neg.neg hstep
        have hcoord := congrFun (congrFun hpos i) j
        simp only [Matrix.neg_apply, rollRow_apply, Pi.neg_apply, neg_neg] at hcoord
        rw [unrollRow_finProdFinEquiv]
        exact hcoord
      rw [h_eq, continuous_pi_iff]
      intro r
      rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
      have hstep1 : ∀ t, stepMatrix (sampleA * trajH t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          Matrix.of fun _ _ ↦ 1 := by
        intro t
        ext k l
        rw [stepMatrix_apply, Matrix.of_apply, step_of_pos (trajAHW_pos t k l)]
      simp_rw [unrollRow_finProdFinEquiv, hstep1]
      fin_cases i <;> fin_cases j <;>
        simp only [sampleA, trajH, trajA, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.hadamard_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte,
          zero_ne_one, one_ne_zero, unrollRow_finProdFinEquiv, rollRow_apply, mul_one] <;>
        fun_prop
    exact hcont.intervalIntegrable 1 0
  refine ⟨trajH_isODESol, trajA_isAdjoint, ?_, ?_⟩
  · intro t ht i j
    exact gcde_adjoint_ode_vectorized_symm sampleA_symm (1 : Matrix (Fin 2) (Fin 2) ℝ) trajH
      0 1 trajA trajA_isAdjoint ht (trajAHW_ne_zero t) i j
  · intro i j
    exact gcde_adjoint_paramGrad_vectorized sampleA (1 : Matrix (Fin 2) (Fin 2) ℝ) trajH trajA
      0 1 (fun t _ _ _ ↦ trajAHW_ne_zero t _ _) hint_param i j

/-! ### Source Discrepancy Counterexamples (`README.md#formalization-notes`) -/

/-- Symmetric adjacency matrix $I_2$ used in the counterexamples to Equations (30) and (33). -/
@[expose] def erratumA : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Filter matrix $-I_2$ reversing the sign of $A H W$ relative to $H$. -/
@[expose] def erratumW : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Strictly positive hidden-state matrix $\mathbf{1}_{2 \times 2}$. -/
@[expose] def erratumH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Hidden-state adjoint matrix $\frac{\partial L}{\partial H} = I_2$. -/
@[expose] def erratumDLdH : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Nonzero matrix representing a putative $\frac{\partial L}{\partial W}$ in Equation (33). -/
@[expose] def erratumDLdW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2

private lemma erratumA_symm : erratumAᵀ = erratumA := by
  simp [erratumA]

private lemma erratumAHW_ne_zero (i j : Fin 2) : (erratumA * erratumH * erratumW) i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp [erratumA, erratumH, erratumW, Matrix.mul_apply]

/-- Counterexample to `arXiv:2209.06886v1` Equation (30) (`main.tex:641–644`):
evaluating `stepMatrix` at `H` instead of `A * H * W` makes the right-hand side of Equation (30)
strictly unequal to the true vectorized hidden-state adjoint, even with symmetric `A = I_2`,
invertible `W = -I_2`, and every entry of both `H` and `A * H * W` nonzero. -/
theorem erratum_eq30_step_arg_counterexample :
    erratumAᵀ = erratumA ∧
    (∀ i j, erratumH i j ≠ 0) ∧
    (∀ i j, (erratumA * erratumH * erratumW) i j ≠ 0) ∧
    vectorizedColPullback
        (-((jacobian (gcdeStateHat erratumA erratumW) (unrollCol erratumH))ᵀ *ᵥ
          unrollRow erratumDLdH)) ≠
      -(erratumA * (erratumDLdH ⊙ stepMatrix erratumH) * erratumWᵀ) := by
  refine ⟨erratumA_symm, ?_, erratumAHW_ne_zero, ?_⟩
  · intro i j
    simp [erratumH]
  · rw [vectorized_gcdeState_adjoint_symm erratumA_symm erratumW erratumH erratumDLdH
      erratumAHW_ne_zero]
    intro heq
    have hstep_ahw : stepMatrix (erratumA * erratumH * erratumW) = 0 := by
      ext k l
      rw [Matrix.zero_apply, stepMatrix_apply, step_of_nonpos]
      fin_cases k <;> fin_cases l <;> simp [erratumA, erratumH, erratumW, Matrix.mul_apply]
    have hstep_h : stepMatrix erratumH = Matrix.of fun _ _ ↦ 1 := by
      ext k l
      rw [Matrix.of_apply, stepMatrix_apply, step_of_pos]
      simp [erratumH]
    rw [hstep_ahw, hstep_h] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [erratumA, erratumW, erratumDLdH, Matrix.hadamard_apply] at h00

/-- Counterexample to `arXiv:2209.06886v1` Equation (33) (`main.tex:834–837`):
writing `-(A * H)ᵀ * (dLdW ⊙ stepMatrix H)` instead of `-(A * H)ᵀ * (dLdH ⊙ stepMatrix (A * H * W))`
fails even when `N = C = 2`, `A = I_2` is symmetric, and `H` and `A * H * W` have all entries
nonzero. -/
theorem erratum_eq33_counterexample :
    erratumAᵀ = erratumA ∧
    (∀ i j, erratumH i j ≠ 0) ∧
    (∀ i j, (erratumA * erratumH * erratumW) i j ≠ 0) ∧
    vectorizedColPullback
        (-((jacobian (gcdeParamHat erratumA erratumH) (unrollCol erratumW))ᵀ *ᵥ
          unrollRow erratumDLdH)) ≠
      -((erratumA * erratumH)ᵀ * (erratumDLdW ⊙ stepMatrix erratumH)) := by
  refine ⟨erratumA_symm, ?_, erratumAHW_ne_zero, ?_⟩
  · intro i j
    simp [erratumH]
  · rw [vectorized_gcdeParam_adjoint erratumA erratumH erratumDLdH erratumW erratumAHW_ne_zero]
    intro heq
    have hstep_ahw : stepMatrix (erratumA * erratumH * erratumW) = 0 := by
      ext k l
      rw [Matrix.zero_apply, stepMatrix_apply, step_of_nonpos]
      fin_cases k <;> fin_cases l <;> simp [erratumA, erratumH, erratumW, Matrix.mul_apply]
    have hstep_h : stepMatrix erratumH = Matrix.of fun _ _ ↦ 1 := by
      ext k l
      rw [Matrix.of_apply, stepMatrix_apply, step_of_pos]
      simp [erratumH]
    rw [hstep_ahw, hstep_h] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [erratumA, erratumH, erratumDLdH, erratumDLdW, Matrix.mul_apply,
      Matrix.hadamard_apply, Function.swap] at h00
    norm_num at h00

end Papers.arxiv_2209_06886
