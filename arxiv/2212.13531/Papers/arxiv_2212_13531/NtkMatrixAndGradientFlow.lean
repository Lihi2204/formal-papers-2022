module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Neural Tangent Kernel Block Matrix and Gradient-Flow Evolution ODE

This module formalizes parameter partial derivatives (`coordDeriv`), the four NTK subblocks
(`ntkUU`, `ntkBB`, `ntkUB`, `ntkBU`), the stacked block matrix `ntkMatrix`, symmetry and positive
semidefiniteness of `ntkUU`/`ntkBB`, the guarded scaled-transpose identity for `ntkBU`, and the
gradient-flow residual ODE (Lemma 3.1) from Arnav Gangal, Luis Kim, and Sean P. Carney,
*Physics informed neural networks for elliptic equations with oscillatory differential operators*,
`arXiv:2212.13531v2` (2023). See `NtkGradientFlowWitnesses.lean` and
`README.md#formalization-notes` for the counterexample to the unguarded `K^\epsilon_{bu}`
display in Lemma 3.1. All results are proved under standard Lean axioms.

## Main declarations

- **Parameter partial derivatives and NTK matrix**:
  `Papers.arxiv_2212_13531.coordDeriv`,
  `Papers.arxiv_2212_13531.coordDeriv_eq_fderiv_single`,
  `Papers.arxiv_2212_13531.hasDerivAt_eval_comp_pi`,
  `Papers.arxiv_2212_13531.ntkUU`, `Papers.arxiv_2212_13531.ntkBB`,
  `Papers.arxiv_2212_13531.ntkUB`, `Papers.arxiv_2212_13531.ntkBU`,
  `Papers.arxiv_2212_13531.ntkMatrix`,
  `Papers.arxiv_2212_13531.ntkUU_isHermitian`, `Papers.arxiv_2212_13531.ntkUU_posSemidef`,
  `Papers.arxiv_2212_13531.ntkBB_isHermitian`, `Papers.arxiv_2212_13531.ntkBB_posSemidef`,
  `Papers.arxiv_2212_13531.ntkUB_zero_lam`,
  `Papers.arxiv_2212_13531.ntkBU_eq_scale_transpose_ntkUB`.
- **Gradient-flow residual ODE (Lemma 3.1)**:
  `Papers.arxiv_2212_13531.residualVec`,
  `Papers.arxiv_2212_13531.hasDerivAt_darcyLoss_coord`,
  `Papers.arxiv_2212_13531.coordDeriv_darcyLoss_eq`,
  `Papers.arxiv_2212_13531.ntk_residual_evolution`.

## Source correspondence

- `ntk_theory.tex:59–124` & `lemma_proof.tex:1–41` (Lemma 3.1): `ntkUU`, `ntkBB`, `ntkUB`,
  `ntkBU`, `ntkMatrix`, `coordDeriv_darcyLoss_eq`, `ntk_residual_evolution`,
  `ntkBU_eq_scale_transpose_ntkUB`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix

/-! ### Parameter Partial Derivatives and the PINN NTK Matrix -/

section CoordDeriv

/-- Coordinate partial derivative `∂_{θ_l} eval(th)` defined via univariate differentiation along
`Function.update th l`. -/
noncomputable def coordDeriv {ι_p : Type*} [DecidableEq ι_p] (eval : (ι_p → ℝ) → ℝ)
    (th : ι_p → ℝ) (l : ι_p) : ℝ :=
  deriv (fun w ↦ eval (Function.update th l w)) (th l)

lemma coordDeriv_def {ι_p : Type*} [DecidableEq ι_p] (eval : (ι_p → ℝ) → ℝ)
    (th : ι_p → ℝ) (l : ι_p) :
    coordDeriv eval th l = deriv (fun w ↦ eval (Function.update th l w)) (th l) := rfl

/-- When `eval` has Fréchet derivative `ev'` at `th`, `coordDeriv eval th l` equals `ev'`
evaluated on the `l`-th standard basis vector `Pi.single l 1`. -/
theorem coordDeriv_eq_fderiv_single {ι_p : Type*} [Finite ι_p] [DecidableEq ι_p]
    {eval : (ι_p → ℝ) → ℝ} {ev' : (ι_p → ℝ) →L[ℝ] ℝ} {th : ι_p → ℝ}
    (heval : HasFDerivAt eval ev' th) (l : ι_p) :
    coordDeriv eval th l = ev' (Pi.single l 1) := by
  let _ := Fintype.ofFinite ι_p
  rw [coordDeriv_def]
  have hupd : HasFDerivAt (Function.update th l) (.pi (Pi.single l (.id ℝ ℝ))) (th l) :=
    hasFDerivAt_update th (th l)
  have heval' : HasFDerivAt eval ev' (Function.update th l (th l)) := by
    simpa only [Function.update_eq_self] using heval
  have hcomp := (heval'.comp (th l) hupd).hasDerivAt
  have hvec : (ContinuousLinearMap.pi (Pi.single l (ContinuousLinearMap.id ℝ ℝ))) 1 =
      Pi.single (M := fun _ ↦ ℝ) l 1 := by
    ext j
    rcases eq_or_ne j l with rfl | hjl
    · simp
    · simp [hjl]
  rw [ContinuousLinearMap.comp_apply, hvec] at hcomp
  exact hcomp.deriv

/-- Chain rule along a parameter trajectory `th : ℝ → (ι_p → ℝ)`: if `eval` is differentiable at
`th t` and each coordinate `τ ↦ th τ l` has derivative `th' l` at `t`, then `τ ↦ eval (th τ)` has
derivative `∑ l, coordDeriv eval (th t) l * th' l`. -/
theorem hasDerivAt_eval_comp_pi {ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    {eval : (ι_p → ℝ) → ℝ} {th : ℝ → (ι_p → ℝ)} {th' : ι_p → ℝ} {t : ℝ}
    (heval : DifferentiableAt ℝ eval (th t))
    (hdiff_th : ∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) t) :
    HasDerivAt (fun τ ↦ eval (th τ))
      (∑ l : ι_p, coordDeriv eval (th t) l * th' l) t := by
  have hcomp := heval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hdiff_th)
  refine hcomp.congr_deriv ?_
  have hsum : th' = ∑ l : ι_p, th' l • Pi.single (M := fun _ ↦ ℝ) l 1 :=
    pi_eq_sum_univ' th'
  conv_lhs => rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordDeriv_eq_fderiv_single heval.hasFDerivAt l, mul_comm]

end CoordDeriv

section NTKBlocks

private lemma gramMatrix_isHermitian {ι ι_p : Type*} [Fintype ι_p] (c : ℝ)
    (v : ι → ι_p → ℝ) :
    (Matrix.of fun i j ↦ c * ∑ l : ι_p, v i l * v j l).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma gramMatrix_posSemidef {ι ι_p : Type*} [Fintype ι_p] {c : ℝ} (hc : 0 ≤ c)
    (v : ι → ι_p → ℝ) :
    (Matrix.of fun i j ↦ c * ∑ l : ι_p, v i l * v j l).PosSemidef := by
  refine ⟨gramMatrix_isHermitian c v, fun x ↦ ?_⟩
  have hid : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (c * ∑ l : ι_p, v i l * v j l) * xj) =
      c * ∑ l : ι_p, (∑ i ∈ x.support, x i * v i l) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ l : ι_p, x i * (c * (v i l * v j l)) * x j
          = ∑ i ∈ x.support, ∑ l : ι_p, ∑ j ∈ x.support,
              c * ((x i * v i l) * (x j * v j l)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ l : ι_p, ∑ i ∈ x.support, ∑ j ∈ x.support,
            c * ((x i * v i l) * (x j * v j l)) := Finset.sum_comm
      _ = ∑ l : ι_p, c * (∑ i ∈ x.support, x i * v i l) ^ 2 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Matrix.of_apply]
  rw [hid]
  exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Collocation-collocation NTK block
`(K_uu)_{ij} = N_c⁻¹ ∑_l ∂_{θ_l} (L^ε u)(x_i) ∂_{θ_l} (L^ε u)(x_j)`. -/
noncomputable def ntkUU {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ) : Matrix ι_c ι_c ℝ :=
  Matrix.of fun i j ↦
    N_c⁻¹ * ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l * coordDeriv (fun w ↦ opPts w j) th l

lemma ntkUU_def {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ) :
    ntkUU N_c opPts th =
      Matrix.of fun i j ↦
        N_c⁻¹ *
          ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l *
            coordDeriv (fun w ↦ opPts w j) th l := rfl

@[simp, grind =]
lemma ntkUU_apply {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ) (i j : ι_c) :
    ntkUU N_c opPts th i j =
      N_c⁻¹ *
        ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l * coordDeriv (fun w ↦ opPts w j) th l :=
  rfl

/-- Boundary-boundary NTK block `(K_bb)_{ij} = (λ / N_b) ∑_l ∂_{θ_l} u(s_i) ∂_{θ_l} u(s_j)`. -/
noncomputable def ntkBB {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) : Matrix ι_b ι_b ℝ :=
  Matrix.of fun i j ↦
    (lam / N_b) *
      ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ bPts w j) th l

lemma ntkBB_def {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) :
    ntkBB N_b lam bPts th =
      Matrix.of fun i j ↦
        (lam / N_b) *
          ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l *
            coordDeriv (fun w ↦ bPts w j) th l := rfl

@[simp, grind =]
lemma ntkBB_apply {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) (i j : ι_b) :
    ntkBB N_b lam bPts th i j =
      (lam / N_b) *
        ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ bPts w j) th l :=
  rfl

/-- Collocation-boundary NTK block
`(K_ub)_{ij} = (λ / N_b) ∑_l ∂_{θ_l} (L^ε u)(x_i) ∂_{θ_l} u(s_j)`. -/
noncomputable def ntkUB {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) : Matrix ι_c ι_b ℝ :=
  Matrix.of fun i j ↦
    (lam / N_b) *
      ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l * coordDeriv (fun w ↦ bPts w j) th l

lemma ntkUB_def {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) :
    ntkUB N_b lam opPts bPts th =
      Matrix.of fun i j ↦
        (lam / N_b) *
          ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l *
            coordDeriv (fun w ↦ bPts w j) th l := rfl

@[simp, grind =]
lemma ntkUB_apply {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) (i : ι_c) (j : ι_b) :
    ntkUB N_b lam opPts bPts th i j =
      (lam / N_b) *
        ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) th l * coordDeriv (fun w ↦ bPts w j) th l :=
  rfl

/-- Boundary-collocation NTK block
`(K_bu)_{ij} = N_c⁻¹ ∑_l ∂_{θ_l} u(s_i) ∂_{θ_l} (L^ε u)(x_j)`. -/
noncomputable def ntkBU {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) : Matrix ι_b ι_c ℝ :=
  Matrix.of fun i j ↦
    N_c⁻¹ *
      ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ opPts w j) th l

lemma ntkBU_def {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) :
    ntkBU N_c opPts bPts th =
      Matrix.of fun i j ↦
        N_c⁻¹ *
          ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l *
            coordDeriv (fun w ↦ opPts w j) th l := rfl

@[simp, grind =]
lemma ntkBU_apply {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) (i : ι_b) (j : ι_c) :
    ntkBU N_c opPts bPts th i j =
      N_c⁻¹ *
        ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ opPts w j) th l :=
  rfl

/-- Full block neural tangent kernel matrix `[[K_uu, K_ub], [K_bu, K_bb]]`. -/
noncomputable def ntkMatrix {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) : Matrix (ι_c ⊕ ι_b) (ι_c ⊕ ι_b) ℝ :=
  Matrix.fromBlocks (ntkUU N_c opPts th) (ntkUB N_b lam opPts bPts th)
    (ntkBU N_c opPts bPts th) (ntkBB N_b lam bPts th)

lemma ntkMatrix_def {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) :
    ntkMatrix N_c N_b lam opPts bPts th =
      Matrix.fromBlocks (ntkUU N_c opPts th) (ntkUB N_b lam opPts bPts th)
        (ntkBU N_c opPts bPts th) (ntkBB N_b lam bPts th) := rfl

/-- `ntkUU` is real symmetric (`IsHermitian`). -/
theorem ntkUU_isHermitian {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_c : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ) :
    (ntkUU N_c opPts th).IsHermitian :=
  gramMatrix_isHermitian N_c⁻¹ fun i l ↦ coordDeriv (fun w ↦ opPts w i) th l

/-- `ntkUU` is positive semidefinite whenever `0 ≤ N_c`. -/
theorem ntkUU_posSemidef {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    {N_c : ℝ} (hNc : 0 ≤ N_c) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ) :
    (ntkUU N_c opPts th).PosSemidef :=
  gramMatrix_posSemidef (inv_nonneg.mpr hNc) fun i l ↦ coordDeriv (fun w ↦ opPts w i) th l

/-- `ntkBB` is real symmetric (`IsHermitian`). -/
theorem ntkBB_isHermitian {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) :
    (ntkBB N_b lam bPts th).IsHermitian :=
  gramMatrix_isHermitian (lam / N_b) fun i l ↦ coordDeriv (fun w ↦ bPts w i) th l

/-- `ntkBB` is positive semidefinite whenever `0 ≤ lam` and `0 ≤ N_b`. -/
theorem ntkBB_posSemidef {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    {N_b lam : ℝ} (hlam : 0 ≤ lam) (hNb : 0 ≤ N_b) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) :
    (ntkBB N_b lam bPts th).PosSemidef :=
  gramMatrix_posSemidef (div_nonneg hlam hNb) fun i l ↦ coordDeriv (fun w ↦ bPts w i) th l

/-- When the boundary penalty `lam = 0`, the cross block `ntkUB` vanishes identically. -/
@[simp, grind =]
theorem ntkUB_zero_lam {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (N_b : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) :
    ntkUB N_b 0 opPts bPts th = 0 := by
  ext i j
  simp

/-- Scaled-transpose relation between `ntkBU` and `ntkUB` whenever `lam ≠ 0` and `N_b ≠ 0`. -/
theorem ntkBU_eq_scale_transpose_ntkUB {ι_c ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    {lam N_c N_b : ℝ} (hlam : lam ≠ 0) (hNb : N_b ≠ 0)
    (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ)
    (i : ι_b) (j : ι_c) :
    ntkBU N_c opPts bPts th i j =
      (N_b / (lam * N_c)) * ntkUB N_b lam opPts bPts th j i := by
  rw [ntkBU_apply, ntkUB_apply]
  have hsum :
      (∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ opPts w j) th l) =
        ∑ l : ι_p, coordDeriv (fun w ↦ opPts w j) th l * coordDeriv (fun w ↦ bPts w i) th l :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hsum, ← mul_assoc]
  congr 1
  field_simp [hlam, hNb]

end NTKBlocks

/-! ### Gradient-Flow Evolution of the PINN Residual Vector -/

section GradientFlow

/-- Stacked vector of collocation PDE residuals and boundary residuals. -/
def residualVec {ι_c ι_b Θ : Type*} (opPts : Θ → ι_c → ℝ) (bPts : Θ → ι_b → ℝ)
    (fVals : ι_c → ℝ) (gVals : ι_b → ℝ) (th : Θ) : ι_c ⊕ ι_b → ℝ :=
  Sum.elim (fun i ↦ opPts th i - fVals i) (fun j ↦ bPts th j - gVals j)

lemma residualVec_def {ι_c ι_b Θ : Type*} (opPts : Θ → ι_c → ℝ) (bPts : Θ → ι_b → ℝ)
    (fVals : ι_c → ℝ) (gVals : ι_b → ℝ) (th : Θ) :
    residualVec opPts bPts fVals gVals th =
      Sum.elim (fun i ↦ opPts th i - fVals i) (fun j ↦ bPts th j - gVals j) := rfl

@[simp, grind =]
lemma residualVec_inl {ι_c ι_b Θ : Type*} (opPts : Θ → ι_c → ℝ) (bPts : Θ → ι_b → ℝ)
    (fVals : ι_c → ℝ) (gVals : ι_b → ℝ) (th : Θ) (i : ι_c) :
    residualVec opPts bPts fVals gVals th (Sum.inl i) = opPts th i - fVals i := rfl

@[simp, grind =]
lemma residualVec_inr {ι_c ι_b Θ : Type*} (opPts : Θ → ι_c → ℝ) (bPts : Θ → ι_b → ℝ)
    (fVals : ι_c → ℝ) (gVals : ι_b → ℝ) (th : Θ) (j : ι_b) :
    residualVec opPts bPts fVals gVals th (Sum.inr j) = bPts th j - gVals j := rfl

private lemma hasDerivAt_half_sq_sub_update {ι_p : Type*} [Finite ι_p] [DecidableEq ι_p]
    {eval : (ι_p → ℝ) → ℝ} {th : ι_p → ℝ} (heval : DifferentiableAt ℝ eval th)
    (c : ℝ) (l : ι_p) :
    HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (eval (Function.update th l w) - c) ^ 2)
      ((eval th - c) * coordDeriv eval th l) (th l) := by
  let _ := Fintype.ofFinite ι_p
  have hupd : HasFDerivAt (Function.update th l) (.pi (Pi.single l (.id ℝ ℝ))) (th l) :=
    hasFDerivAt_update th (th l)
  have heval' : HasFDerivAt eval (fderiv ℝ eval th) (Function.update th l (th l)) := by
    simpa only [Function.update_eq_self] using heval.hasFDerivAt
  have hcomp : HasDerivAt (fun w ↦ eval (Function.update th l w))
      (coordDeriv eval th l) (th l) := by
    have hd := (heval'.comp (th l) hupd).hasDerivAt
    have hvec : (ContinuousLinearMap.pi (Pi.single l (ContinuousLinearMap.id ℝ ℝ))) 1 =
        Pi.single (M := fun _ ↦ ℝ) l 1 := by
      ext j
      rcases eq_or_ne j l with rfl | hjl
      · simp
      · simp [hjl]
    rw [ContinuousLinearMap.comp_apply, hvec] at hd
    rwa [coordDeriv_eq_fderiv_single heval.hasFDerivAt l]
  have hhalf := ((hcomp.sub_const c).pow 2).const_mul (1 / 2 : ℝ)
  refine hhalf.congr_deriv ?_
  simp only [Function.update_eq_self]
  ring

/-- Derivative of `darcyLoss` along parameter coordinate `l`. -/
theorem hasDerivAt_darcyLoss_coord {X ι_c ι_b ι_p : Type*}
    [Fintype ι_c] [Fintype ι_b] [Finite ι_p] [DecidableEq ι_p]
    {L_op : (X → ℝ) → X → ℝ} {u : (ι_p → ℝ) → X → ℝ} {f g : X → ℝ}
    {pts_c : ι_c → X} {pts_b : ι_b → X} {lam : ℝ} {th : ι_p → ℝ}
    (hop_diff : ∀ i, DifferentiableAt ℝ (fun w ↦ L_op (u w) (pts_c i)) th)
    (hb_diff : ∀ j, DifferentiableAt ℝ (fun w ↦ u w (pts_b j)) th)
    (l : ι_p) :
    HasDerivAt (fun w ↦ darcyLoss L_op u f g pts_c pts_b lam (Function.update th l w))
      ((1 / (Fintype.card ι_c : ℝ)) *
          ∑ j : ι_c, residualPde L_op u f (pts_c j) th *
            coordDeriv (fun w ↦ L_op (u w) (pts_c j)) th l +
        (lam / (Fintype.card ι_b : ℝ)) *
          ∑ j : ι_b, residualB u g (pts_b j) th *
            coordDeriv (fun w ↦ u w (pts_b j)) th l)
      (th l) := by
  have hc : HasDerivAt
      (fun w ↦ (1 / (Fintype.card ι_c : ℝ)) *
        ∑ j : ι_c, (1 / 2 : ℝ) * (L_op (u (Function.update th l w)) (pts_c j) - f (pts_c j)) ^ 2)
      ((1 / (Fintype.card ι_c : ℝ)) *
        ∑ j : ι_c, residualPde L_op u f (pts_c j) th *
          coordDeriv (fun w ↦ L_op (u w) (pts_c j)) th l) (th l) := by
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / (Fintype.card ι_c : ℝ))
    exact hasDerivAt_half_sq_sub_update (hop_diff j) (f (pts_c j)) l
  have hb : HasDerivAt
      (fun w ↦ (lam / (Fintype.card ι_b : ℝ)) *
        ∑ j : ι_b, (1 / 2 : ℝ) * (u (Function.update th l w) (pts_b j) - g (pts_b j)) ^ 2)
      ((lam / (Fintype.card ι_b : ℝ)) *
        ∑ j : ι_b, residualB u g (pts_b j) th *
          coordDeriv (fun w ↦ u w (pts_b j)) th l) (th l) := by
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (lam / (Fintype.card ι_b : ℝ))
    exact hasDerivAt_half_sq_sub_update (hb_diff j) (g (pts_b j)) l
  have hloss : (fun w ↦ darcyLoss L_op u f g pts_c pts_b lam (Function.update th l w)) =
      (fun w ↦ (1 / (Fintype.card ι_c : ℝ)) *
        ∑ j : ι_c, (1 / 2 : ℝ) * (L_op (u (Function.update th l w)) (pts_c j) - f (pts_c j)) ^ 2 +
        (lam / (Fintype.card ι_b : ℝ)) *
        ∑ j : ι_b, (1 / 2 : ℝ) * (u (Function.update th l w) (pts_b j) - g (pts_b j)) ^ 2) := by
    ext w
    rw [darcyLoss_def]
    simp only [residualPde_apply, residualB_apply, Real.norm_eq_abs, sq_abs]
  rw [hloss]
  exact hc.add hb

/-- Gradient formula for `darcyLoss` with respect to parameter coordinate `l`. -/
theorem coordDeriv_darcyLoss_eq {X ι_c ι_b ι_p : Type*}
    [Fintype ι_c] [Fintype ι_b] [Finite ι_p] [DecidableEq ι_p]
    {L_op : (X → ℝ) → X → ℝ} {u : (ι_p → ℝ) → X → ℝ} {f g : X → ℝ}
    {pts_c : ι_c → X} {pts_b : ι_b → X} {lam : ℝ} {th : ι_p → ℝ}
    (hop_diff : ∀ i, DifferentiableAt ℝ (fun w ↦ L_op (u w) (pts_c i)) th)
    (hb_diff : ∀ j, DifferentiableAt ℝ (fun w ↦ u w (pts_b j)) th)
    (l : ι_p) :
    coordDeriv (darcyLoss L_op u f g pts_c pts_b lam) th l =
      (Fintype.card ι_c : ℝ)⁻¹ *
          ∑ j : ι_c, residualPde L_op u f (pts_c j) th *
            coordDeriv (fun w ↦ L_op (u w) (pts_c j)) th l +
        (lam / (Fintype.card ι_b : ℝ)) *
          ∑ j : ι_b, residualB u g (pts_b j) th *
            coordDeriv (fun w ↦ u w (pts_b j)) th l := by
  rw [coordDeriv_def, (hasDerivAt_darcyLoss_coord hop_diff hb_diff l).deriv, one_div]

private lemma sum_bilinear_swap {ι ι_p : Type*} [Fintype ι] [Fintype ι_p]
    (s : ℝ) (a : ι_p → ℝ) (b : ι → ι_p → ℝ) (r : ι → ℝ) :
    ∑ l : ι_p, a l * (s * ∑ j : ι, r j * b j l) =
      ∑ j : ι, (s * ∑ l : ι_p, a l * b j l) * r j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Neural tangent kernel gradient-flow evolution ODE: under gradient flow
`θ' = -∇_θ L`, the stacked residual vector `y(t)` satisfies `dy/dt = -K(t) y(t)` with NTK block
matrix `ntkMatrix`. -/
theorem ntk_residual_evolution {X ι_c ι_b ι_p : Type*}
    [Fintype ι_c] [Fintype ι_b] [Fintype ι_p] [DecidableEq ι_p]
    {L_op : (X → ℝ) → X → ℝ} {u : (ι_p → ℝ) → X → ℝ} {f g : X → ℝ}
    {pts_c : ι_c → X} {pts_b : ι_b → X} {lam : ℝ}
    {th : ℝ → (ι_p → ℝ)} {th' : ι_p → ℝ} {t : ℝ}
    (hdiff_th : ∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) t)
    (hgrad : ∀ l, th' l = -coordDeriv (darcyLoss L_op u f g pts_c pts_b lam) (th t) l)
    (hop_diff : ∀ i, DifferentiableAt ℝ (fun w ↦ L_op (u w) (pts_c i)) (th t))
    (hb_diff : ∀ j, DifferentiableAt ℝ (fun w ↦ u w (pts_b j)) (th t)) :
    HasDerivAt
      (fun τ ↦ residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
        (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th τ))
      (-(ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
          (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th t) *ᵥ
        residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th t)))
      t := by
  let opPts : (ι_p → ℝ) → ι_c → ℝ := fun w i ↦ L_op (u w) (pts_c i)
  let bPts : (ι_p → ℝ) → ι_b → ℝ := fun w j ↦ u w (pts_b j)
  let fVals : ι_c → ℝ := fun i ↦ f (pts_c i)
  let gVals : ι_b → ℝ := fun j ↦ g (pts_b j)
  let rP : ι_c → ℝ := fun j ↦ residualPde L_op u f (pts_c j) (th t)
  let rB : ι_b → ℝ := fun j ↦ residualB u g (pts_b j) (th t)
  have hloss_l : ∀ l, th' l =
      -((Fintype.card ι_c : ℝ)⁻¹ *
          ∑ j : ι_c, rP j * coordDeriv (fun w ↦ opPts w j) (th t) l +
        (lam / (Fintype.card ι_b : ℝ)) *
          ∑ j : ι_b, rB j * coordDeriv (fun w ↦ bPts w j) (th t) l) :=
    fun l ↦ (hgrad l).trans (congrArg Neg.neg (coordDeriv_darcyLoss_eq hop_diff hb_diff l))
  rw [hasDerivAt_pi]
  intro k
  cases k with
  | inl i =>
    have hcomp := (hasDerivAt_eval_comp_pi (hop_diff i) hdiff_th).sub_const (fVals i)
    refine hcomp.congr_deriv ?_
    rw [Pi.neg_apply, ntkMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl]
    change ∑ l : ι_p, coordDeriv (fun w ↦ opPts w i) (th t) l * th' l =
      -((ntkUU (Fintype.card ι_c : ℝ) opPts (th t) *ᵥ rP +
        ntkUB (Fintype.card ι_b : ℝ) lam opPts bPts (th t) *ᵥ rB) i)
    simp_rw [hloss_l, mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ntkUU_apply, ntkUB_apply]
    rw [sum_bilinear_swap, sum_bilinear_swap]
  | inr i =>
    have hcomp := (hasDerivAt_eval_comp_pi (hb_diff i) hdiff_th).sub_const (gVals i)
    refine hcomp.congr_deriv ?_
    rw [Pi.neg_apply, ntkMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr]
    change ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) (th t) l * th' l =
      -((ntkBU (Fintype.card ι_c : ℝ) opPts bPts (th t) *ᵥ rP +
        ntkBB (Fintype.card ι_b : ℝ) lam bPts (th t) *ᵥ rB) i)
    simp_rw [hloss_l, mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ntkBU_apply, ntkBB_apply]
    rw [sum_bilinear_swap, sum_bilinear_swap]

end GradientFlow

end Papers.arxiv_2212_13531
