module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer,
   Christian Ebenbauer, "Robust Differential Dynamic Programming", arXiv:2205.12632,
   https://arxiv.org/abs/2205.12632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12632.Problem
public import Papers.arxiv_2205_12632.Robustness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Robust DDP: Q-Function Approximations by Taylor Expansion and Affine Linearization

Formalization of Section 5 of *Robust Differential Dynamic Programming* (`arXiv:2205.12632`):

1. **Affine linearization and quadratic stage cost (Section 5.2)**: `augCostVec`, `quadStageCost`,
   and `affineLinearDynamics`, with `_def` and `@[simp, grind =]` evaluation APIs.
2. **Exact congruence Q-matrix (Section 5.2)**: `affineLinearQProjection` and
   `affineLinearQMatrix` (`Cᵀ * fromBlocks P_next 0 0 R_t * C`), block and vector evaluation APIs,
   and exact quadratic identities `quadQApprox_affineLinearQMatrix_eq`,
   `quadQApprox_affineLinearDynamics_eq`, and `quadQApprox_affineLinearDynamics_zero_next_ref`.
3. **Symmetry and positive semidefiniteness preservation (Section 5.2)**:
   `isSymm_affineLinearQMatrix`, `posSemidef_fromBlocks_diag`, and
   `posSemidef_affineLinearQMatrix`.
4. **Taylor expansion Q-approximation and regularization (Section 5.1)**: `taylorBasis`,
   `taylorQMatrix`, `approxBellmanObj`, and `taylorBellmanQMatrix`, symmetry `taylorQMatrix_isSymm`,
   exact second-order agreement `quadQApprox_taylorQMatrix_eq`, little-o remainder bounds
   `quadQApprox_taylorQMatrix_isLittleO` and `quadQApprox_taylorQMatrix_isLittleO_sum_sq`,
   counterexamples `exists_taylorQ_violates_upperBounding` and `exists_taylorQ_not_posSemidef`, and
   diagonal positive-definite regularization `exists_add_smul_one_posDef`.
5. **End-to-end Section 2–3–5.2 witness**: `exists_affineLinear_robustDDP_witness_fin_one`
   constructing an affine plant, quadratic stage/terminal costs, and `Q₀` via
   `affineLinearQMatrix`, proving `Q₀.PosSemidef`, and certifying `IsWellPosed`,
   `IsMultiplierRelaxation`, `IsBackwardLMIFeasible`,
   `robustnessDDP_upper_bound_of_mem_conicMultiplierCone`, and `closedLoopCost_le_quadVApprox`.

All results hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix
open scoped BigOperators

/-! ## Part 1: Affine Linearization and Quadratic Stage Cost -/

section StageCostAndDynamics

variable {X U W : Type*}

/-- Augmented stage-cost deviation vector `(1, δx, δu) : (Unit ⊕ X) ⊕ U → ℝ`. -/
def augCostVec (dx : X → ℝ) (du : U → ℝ) : (Unit ⊕ X) ⊕ U → ℝ :=
  Sum.elim (augStateVec dx) du

/-- Definitional expansion of `augCostVec`. -/
theorem augCostVec_def (dx : X → ℝ) (du : U → ℝ) :
    augCostVec dx du = Sum.elim (augStateVec dx) du := rfl

/-- Constant entry of `augCostVec` on `Sum.inl (Sum.inl u)`. -/
@[simp, grind =] theorem augCostVec_inl_inl (dx : X → ℝ) (du : U → ℝ) (u : Unit) :
    augCostVec dx du (Sum.inl (Sum.inl u)) = 1 := rfl

/-- State-deviation entry of `augCostVec` on `Sum.inl (Sum.inr i)`. -/
@[simp, grind =] theorem augCostVec_inl_inr (dx : X → ℝ) (du : U → ℝ) (i : X) :
    augCostVec dx du (Sum.inl (Sum.inr i)) = dx i := rfl

/-- Control-deviation entry of `augCostVec` on `Sum.inr j`. -/
@[simp, grind =] theorem augCostVec_inr (dx : X → ℝ) (du : U → ℝ) (j : U) :
    augCostVec dx du (Sum.inr j) = du j := rfl

/-- Left block restriction of `augCostVec` recovers `augStateVec`. -/
theorem augCostVec_inl (dx : X → ℝ) (du : U → ℝ) (i : Unit ⊕ X) :
    augCostVec dx du (Sum.inl i) = augStateVec dx i := rfl

section QuadStageCost

variable [Fintype X] [Fintype U]

/-- Quadratic approximation of the stage cost around `(x_ref, u_ref)`. -/
def quadStageCost (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (x : X → ℝ) (u : U → ℝ) : ℝ :=
  augCostVec (x - x_ref) (u - u_ref) ⬝ᵥ R_t *ᵥ augCostVec (x - x_ref) (u - u_ref)

/-- Definitional expansion of `quadStageCost`. -/
theorem quadStageCost_def (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (x : X → ℝ) (u : U → ℝ) :
    quadStageCost R_t x_ref u_ref x u =
      augCostVec (x - x_ref) (u - u_ref) ⬝ᵥ
        R_t *ᵥ augCostVec (x - x_ref) (u - u_ref) := rfl

/-- Zero-matrix simplification for `quadStageCost`. -/
@[simp, grind =] theorem quadStageCost_zero (x_ref : X → ℝ) (u_ref : U → ℝ)
    (x : X → ℝ) (u : U → ℝ) :
    quadStageCost (0 : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ) x_ref u_ref x u = 0 := by
  simp [quadStageCost_def]

/-- Additivity of `quadStageCost` in the weighting matrix. -/
theorem quadStageCost_add (R₁ R₂ : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (x : X → ℝ) (u : U → ℝ) :
    quadStageCost (R₁ + R₂) x_ref u_ref x u =
      quadStageCost R₁ x_ref u_ref x u + quadStageCost R₂ x_ref u_ref x u := by
  simp only [quadStageCost_def, add_mulVec, dotProduct_add]

/-- Nonnegativity of `quadStageCost` when `R_t` is positive semidefinite. -/
theorem quadStageCost_nonneg {R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ}
    (hR : R_t.PosSemidef) (x_ref : X → ℝ) (u_ref : U → ℝ) (x : X → ℝ) (u : U → ℝ) :
    0 ≤ quadStageCost R_t x_ref u_ref x u := by
  rw [quadStageCost_def]
  simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (augCostVec (x - x_ref) (u - u_ref))

end QuadStageCost

section AffineDynamics

variable [Fintype X] [Fintype U] [Fintype W]

/-- Affine linearization of the discrete-time dynamics around `(x_ref, u_ref, w_ref)` with
nominal value `f_t` and linear sensitivity matrices `A_t`, `B_u`, and `B_w`. -/
def affineLinearDynamics (f_t : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ)
    (B_w : Matrix X W ℝ) (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) : X → ℝ :=
  f_t + A_t *ᵥ (x - x_ref) + B_u *ᵥ (u - u_ref) + B_w *ᵥ (w - w_ref)

/-- Definitional expansion of `affineLinearDynamics`. -/
theorem affineLinearDynamics_def (f_t : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ)
    (B_w : Matrix X W ℝ) (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x u w =
      f_t + A_t *ᵥ (x - x_ref) + B_u *ᵥ (u - u_ref) + B_w *ᵥ (w - w_ref) := rfl

/-- Evaluation of `affineLinearDynamics` at the reference point `(x_ref, u_ref, w_ref)`. -/
@[simp, grind =] theorem affineLinearDynamics_ref (f_t : X → ℝ) (A_t : Matrix X X ℝ)
    (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (x_ref : X → ℝ) (u_ref : U → ℝ)
    (w_ref : W → ℝ) :
    affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x_ref u_ref w_ref = f_t := by
  simp [affineLinearDynamics_def]

/-- Coordinate evaluation of `affineLinearDynamics`. -/
@[simp, grind =] theorem affineLinearDynamics_apply (f_t : X → ℝ) (A_t : Matrix X X ℝ)
    (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (x_ref : X → ℝ) (u_ref : U → ℝ)
    (w_ref : W → ℝ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) (i : X) :
    affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x u w i =
      f_t i + (A_t *ᵥ (x - x_ref)) i + (B_u *ᵥ (u - u_ref)) i + (B_w *ᵥ (w - w_ref)) i := rfl

/-- Deviation of `affineLinearDynamics` relative to a successor reference state `x_next_ref`. -/
theorem affineLinearDynamics_sub_ref (f_t : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ)
    (B_w : Matrix X W ℝ) (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x u w - x_next_ref =
      (f_t - x_next_ref) + A_t *ᵥ (x - x_ref) + B_u *ᵥ (u - u_ref) + B_w *ᵥ (w - w_ref) := by
  rw [affineLinearDynamics_def]; abel

end AffineDynamics

end StageCostAndDynamics

/-! ## Part 2: Exact Congruence Q-Matrix and Algebraic Q-Identity -/

section QMatrix

variable {X U W : Type*}

section Projection

variable [DecidableEq X] [DecidableEq U]

/-- Block congruence projection matrix mapping `(1, δx, δu, δw)` to `((1, δx₊), (1, δx, δu))`
for the affine linearization with offset `f_dev` and Jacobian blocks `A_t`, `B_u`, and `B_w`. -/
def affineLinearQProjection (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ)
    (B_w : Matrix X W ℝ) : Matrix ((Unit ⊕ X) ⊕ ((Unit ⊕ X) ⊕ U)) (QIdx X U W) ℝ :=
  fromRows
    (fromCols (fromBlocks (1 : Matrix Unit Unit ℝ) 0 (replicateCol Unit f_dev) A_t)
      (fromBlocks (0 : Matrix Unit U ℝ) 0 B_u B_w))
    (fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (0 : Matrix (Unit ⊕ X) (U ⊕ W) ℝ)
      (0 : Matrix U (Unit ⊕ X) ℝ) (fromCols (1 : Matrix U U ℝ) (0 : Matrix U W ℝ)))

/-- Definitional expansion of `affineLinearQProjection`. -/
theorem affineLinearQProjection_def (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ)
    (B_w : Matrix X W ℝ) :
    affineLinearQProjection f_dev A_t B_u B_w =
      fromRows
        (fromCols (fromBlocks (1 : Matrix Unit Unit ℝ) 0 (replicateCol Unit f_dev) A_t)
          (fromBlocks (0 : Matrix Unit U ℝ) 0 B_u B_w))
        (fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (0 : Matrix (Unit ⊕ X) (U ⊕ W) ℝ)
          (0 : Matrix U (Unit ⊕ X) ℝ) (fromCols (1 : Matrix U U ℝ) (0 : Matrix U W ℝ))) := rfl

@[simp, grind =] theorem affineLinearQProjection_inl_inl_inl_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (u v : Unit) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) =
      1 := by simp [affineLinearQProjection_def]
@[simp, grind =] theorem affineLinearQProjection_inl_inl_inl_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (u : Unit) (j : X) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inr j)) =
      0 := rfl
@[simp, grind =] theorem affineLinearQProjection_inl_inl_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (u : Unit) (j : U ⊕ W) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inl u)) (Sum.inr j) = 0 := by
  rcases j with _ | _ <;> rfl
@[simp, grind =] theorem affineLinearQProjection_inl_inr_inl_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : X) (u : Unit) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl u)) =
      f_dev i := rfl
@[simp, grind =] theorem affineLinearQProjection_inl_inr_inl_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i j : X) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
      A_t i j := rfl
@[simp, grind =] theorem affineLinearQProjection_inl_inr_inr_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : X) (j : U) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inl j)) =
      B_u i j := rfl
@[simp, grind =] theorem affineLinearQProjection_inl_inr_inr_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : X) (k : W) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inr k)) =
      B_w i k := rfl
@[simp, grind =] theorem affineLinearQProjection_inr_inl_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i j : Unit ⊕ X) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inr (Sum.inl i)) (Sum.inl j) =
      if i = j then 1 else 0 := by simp [affineLinearQProjection_def, Matrix.one_apply]
@[simp, grind =] theorem affineLinearQProjection_inr_inl_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : Unit ⊕ X)
    (j : U ⊕ W) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inr (Sum.inl i)) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem affineLinearQProjection_inr_inr_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : U) (j : Unit ⊕ X) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inr (Sum.inr i)) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem affineLinearQProjection_inr_inr_inr_inl (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i j : U) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) =
      if i = j then 1 else 0 := by simp [affineLinearQProjection_def, Matrix.one_apply]
@[simp, grind =] theorem affineLinearQProjection_inr_inr_inr_inr (f_dev : X → ℝ)
    (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) (i : U) (k : W) :
    affineLinearQProjection f_dev A_t B_u B_w (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr k)) =
      0 := rfl

/-- Block-vector action of `affineLinearQProjection` on `Sum.elim (Sum.elim s dx) (Sum.elim du dw)`.
-/
@[simp, grind =] theorem affineLinearQProjection_mulVec_sumElim [Fintype X] [Fintype U] [Fintype W]
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (s : Unit → ℝ) (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    affineLinearQProjection f_dev A_t B_u B_w *ᵥ Sum.elim (Sum.elim s dx) (Sum.elim du dw) =
      Sum.elim (Sum.elim s (s () • f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw))
        (Sum.elim (Sum.elim s dx) du) := by
  ext ((u | i) | (i | i))
  · simp [mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [mulVec, dotProduct, Fintype.sum_sum_type, smul_eq_mul, mul_comm, add_assoc]
  · simp [mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `affineLinearQProjection` on `augQVec dx du dw`. -/
@[simp, grind =] theorem affineLinearQProjection_mulVec_augQVec [Fintype X] [Fintype U] [Fintype W]
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    affineLinearQProjection f_dev A_t B_u B_w *ᵥ augQVec dx du dw =
      Sum.elim (augStateVec (f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw)) (augCostVec dx du) := by
  rw [augQVec_def, affineLinearQProjection_mulVec_sumElim, augStateVec_def, augCostVec_def,
    augStateVec_def, one_smul]

end Projection

section CongruenceQMatrix

variable [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]

/-- Exact congruence Q-matrix `Cᵀ * fromBlocks P_next 0 0 R_t * C` induced by affine
linearization of the dynamics and quadratic approximation of the stage cost. -/
def affineLinearQMatrix (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  let C := affineLinearQProjection f_dev A_t B_u B_w
  Cᵀ * fromBlocks P_next (0 : Matrix (Unit ⊕ X) ((Unit ⊕ X) ⊕ U) ℝ) 0 R_t * C

/-- Definitional expansion of `affineLinearQMatrix`. -/
theorem affineLinearQMatrix_def (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    affineLinearQMatrix P_next R_t f_dev A_t B_u B_w =
      (affineLinearQProjection f_dev A_t B_u B_w)ᵀ *
        fromBlocks P_next (0 : Matrix (Unit ⊕ X) ((Unit ⊕ X) ⊕ U) ℝ) 0 R_t *
        affineLinearQProjection f_dev A_t B_u B_w := rfl

/-- Zero-matrix simplification for `affineLinearQMatrix`. -/
@[simp, grind =] theorem affineLinearQMatrix_zero_zero (f_dev : X → ℝ) (A_t : Matrix X X ℝ)
    (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    affineLinearQMatrix (0 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
      (0 : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ) f_dev A_t B_u B_w = 0 := by
  simp [affineLinearQMatrix_def, fromBlocks_zero]

/-- Bottom-right disturbance block `qbar44` of `affineLinearQMatrix` equals `B_wᵀ * P_next²² * B_w`.
-/
theorem qbar44_affineLinearQMatrix (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    qbar44 (affineLinearQMatrix P_next R_t f_dev A_t B_u B_w) = B_wᵀ * P_next.toBlocks₂₂ * B_w := by
  ext i j
  simp [qbar44_apply, affineLinearQMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₂₂]

/-- Quadratic-form evaluation of `affineLinearQMatrix` on block vectors. -/
@[simp, grind =] theorem dotProduct_affineLinearQMatrix_mulVec_sumElim [Fintype W]
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (s : Unit → ℝ) (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    Sum.elim (Sum.elim s dx) (Sum.elim du dw) ⬝ᵥ
        affineLinearQMatrix P_next R_t f_dev A_t B_u B_w *ᵥ
          Sum.elim (Sum.elim s dx) (Sum.elim du dw) =
      Sum.elim (Sum.elim s dx) du ⬝ᵥ R_t *ᵥ Sum.elim (Sum.elim s dx) du +
        Sum.elim s (s () • f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw) ⬝ᵥ
          P_next *ᵥ Sum.elim s (s () • f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw) := by
  rw [affineLinearQMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, affineLinearQProjection_mulVec_sumElim]
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [add_comm]

/-- Quadratic-form evaluation of `affineLinearQMatrix` on `augQVec dx du dw`. -/
@[simp, grind =] theorem dotProduct_affineLinearQMatrix_mulVec_augQVec [Fintype W]
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    augQVec dx du dw ⬝ᵥ
        affineLinearQMatrix P_next R_t f_dev A_t B_u B_w *ᵥ augQVec dx du dw =
      augCostVec dx du ⬝ᵥ R_t *ᵥ augCostVec dx du +
        augStateVec (f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw) ⬝ᵥ
          P_next *ᵥ augStateVec (f_dev + A_t *ᵥ dx + B_u *ᵥ du + B_w *ᵥ dw) := by
  rw [augQVec_def, dotProduct_affineLinearQMatrix_mulVec_sumElim, augCostVec_def, augStateVec_def,
    augStateVec_def, one_smul]

/-- Exact quadratic Q-function identity whenever `f x u w - x_next_ref` matches the affine
expansion `f_dev + A_t *ᵥ (x - x_ref) + B_u *ᵥ (u - u_ref) + B_w *ᵥ (w - w_ref)`. -/
theorem quadQApprox_affineLinearQMatrix_eq [Fintype W]
    {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)}
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ)
    (hf : f x u w - x_next_ref =
      f_dev + A_t *ᵥ (x - x_ref) + B_u *ᵥ (u - u_ref) + B_w *ᵥ (w - w_ref)) :
    quadQApprox (affineLinearQMatrix P_next R_t f_dev A_t B_u B_w) x_ref u_ref w_ref x u w =
      quadStageCost R_t x_ref u_ref x u + quadVApprox P_next x_next_ref (f x u w) := by
  rw [quadQApprox_def, dotProduct_affineLinearQMatrix_mulVec_augQVec, ← hf,
    quadStageCost_def, quadVApprox_def]

/-- Exact quadratic Q-function identity for `affineLinearDynamics` around `(x_ref, u_ref, w_ref)`
and successor reference `x_next_ref`. -/
theorem quadQApprox_affineLinearDynamics_eq [Fintype W]
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_t : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox (affineLinearQMatrix P_next R_t (f_t - x_next_ref) A_t B_u B_w)
        x_ref u_ref w_ref x u w =
      quadStageCost R_t x_ref u_ref x u +
        quadVApprox P_next x_next_ref
          (affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x u w) :=
  quadQApprox_affineLinearQMatrix_eq P_next R_t (f_t - x_next_ref) A_t B_u B_w x_ref x_next_ref
    u_ref w_ref x u w
    (affineLinearDynamics_sub_ref f_t A_t B_u B_w x_ref x_next_ref u_ref w_ref x u w)

/-- Specialization of `quadQApprox_affineLinearDynamics_eq` at `x_next_ref = 0`, where the
projection offset entry reduces directly to `f_t`. -/
theorem quadQApprox_affineLinearDynamics_zero_next_ref [Fintype W]
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ)
    (f_t : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox (affineLinearQMatrix P_next R_t f_t A_t B_u B_w) x_ref u_ref w_ref x u w =
      quadStageCost R_t x_ref u_ref x u +
        quadVApprox P_next 0 (affineLinearDynamics f_t A_t B_u B_w x_ref u_ref w_ref x u w) := by
  simpa only [sub_zero] using
    quadQApprox_affineLinearDynamics_eq P_next R_t f_t A_t B_u B_w x_ref 0 u_ref w_ref x u w

end CongruenceQMatrix

end QMatrix

/-! ## Part 3: Symmetry and Positive Semidefiniteness Preservation -/

section SymmetryAndPSD

/-- Symmetry preservation for `affineLinearQMatrix`. -/
theorem isSymm_affineLinearQMatrix {X U W : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U]
    {P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ}
    (hP : P_next.IsSymm) (hR : R_t.IsSymm)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    (affineLinearQMatrix P_next R_t f_dev A_t B_u B_w).IsSymm := by
  rw [affineLinearQMatrix_def, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    fromBlocks_transpose]
  simp only [transpose_zero, hP.eq, hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of a block-diagonal matrix `fromBlocks A 0 0 D`. -/
theorem posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A (0 : Matrix m n ℝ) 0 D).PosSemidef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, fromBlocks_transpose]
    simp only [transpose_zero, (isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      (isHermitian_iff_isSymm.mp hD.isHermitian).eq]
  · have hA' : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have hD' : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
      simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    have heq : star v ⬝ᵥ fromBlocks A (0 : Matrix m n ℝ) 0 D *ᵥ v =
        (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
      conv_lhs => rw [← Sum.elim_comp_inl_inr v]
      simp only [star_trivial, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
        sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [heq]; exact add_nonneg hA' hD'

/-- Congruence positive semidefiniteness preservation for `affineLinearQMatrix`: if `P_next` and
`R_t` are positive semidefinite, then `affineLinearQMatrix P_next R_t f_dev A_t B_u B_w` is
positive semidefinite. -/
theorem posSemidef_affineLinearQMatrix {X U W : Type*} [Fintype X] [Fintype U] [Finite W]
    [DecidableEq X] [DecidableEq U]
    {P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {R_t : Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ}
    (hP : P_next.PosSemidef) (hR : R_t.PosSemidef)
    (f_dev : X → ℝ) (A_t : Matrix X X ℝ) (B_u : Matrix X U ℝ) (B_w : Matrix X W ℝ) :
    (affineLinearQMatrix P_next R_t f_dev A_t B_u B_w).PosSemidef := by
  rw [affineLinearQMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_fromBlocks_diag hP hR).conjTranspose_mul_mul_same
    (affineLinearQProjection f_dev A_t B_u B_w)

end SymmetryAndPSD

/-! ## Part 4: Section 5.1 — Taylor Expansion Q-Approximation and Regularization -/

section TaylorApproximation

open Asymptotics Filter Set
open scoped Topology ContDiff

section TaylorMatrixDefs

variable {X U W : Type*}

/-- Standard coordinate basis vectors on `(X → ℝ) × (U → ℝ) × (W → ℝ)` indexed by
`X ⊕ (U ⊕ W)`. -/
def taylorBasis [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    X ⊕ (U ⊕ W) → (X → ℝ) × (U → ℝ) × (W → ℝ)
  | Sum.inl i => (Pi.single i 1, 0, 0)
  | Sum.inr (Sum.inl j) => (0, Pi.single j 1, 0)
  | Sum.inr (Sum.inr k) => (0, 0, Pi.single k 1)

/-- Definitional expansion of `taylorBasis`. -/
theorem taylorBasis_def [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    (taylorBasis : X ⊕ (U ⊕ W) → (X → ℝ) × (U → ℝ) × (W → ℝ)) = fun v ↦
      match v with
      | Sum.inl i => (Pi.single i 1, 0, 0)
      | Sum.inr (Sum.inl j) => (0, Pi.single j 1, 0)
      | Sum.inr (Sum.inr k) => (0, 0, Pi.single k 1) := by
  funext v; rcases v with i | (j | k) <;> rfl

/-- State-basis vector in `taylorBasis`. -/
@[simp, grind =] theorem taylorBasis_inl [DecidableEq X] [DecidableEq U] [DecidableEq W] (i : X) :
    taylorBasis (U := U) (W := W) (Sum.inl i) = (Pi.single i 1, 0, 0) := rfl

/-- Control-basis vector in `taylorBasis`. -/
@[simp, grind =] theorem taylorBasis_inr_inl [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (j : U) :
    taylorBasis (X := X) (W := W) (Sum.inr (Sum.inl j)) = (0, Pi.single j 1, 0) := rfl

/-- Disturbance-basis vector in `taylorBasis`. -/
@[simp, grind =] theorem taylorBasis_inr_inr [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (k : W) :
    taylorBasis (X := X) (U := U) (Sum.inr (Sum.inr k)) = (0, 0, Pi.single k 1) := rfl

/-- Symmetric second-order Taylor Q-matrix of `φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ` around
`ref = (x_ref, u_ref, w_ref)` (`main.tex:1112-1125`). Its constant block is `φ ref`, its linear
cross-blocks are `(1 / 2) * fderiv ℝ φ ref (taylorBasis ·)`, and its quadratic block is the
symmetrized half-Hessian `(1 / 4) * (H e_i e_j + H e_j e_i)` where
`H = fderiv ℝ (fderiv ℝ φ) ref`. -/
def taylorQMatrix [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (W → ℝ)) :
    Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  (Matrix.of fun a b : Unit ⊕ (X ⊕ (U ⊕ W)) ↦
    match a, b with
    | Sum.inl _, Sum.inl _ => φ ref
    | Sum.inl _, Sum.inr j => (1 / 2 : ℝ) * fderiv ℝ φ ref (taylorBasis j)
    | Sum.inr i, Sum.inl _ => (1 / 2 : ℝ) * fderiv ℝ φ ref (taylorBasis i)
    | Sum.inr i, Sum.inr j =>
      (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ φ) ref (taylorBasis i) (taylorBasis j) +
        fderiv ℝ (fderiv ℝ φ) ref (taylorBasis j) (taylorBasis i))).submatrix
    (Equiv.sumAssoc Unit X (U ⊕ W)) (Equiv.sumAssoc Unit X (U ⊕ W))

/-- Definitional expansion of `taylorQMatrix`. -/
theorem taylorQMatrix_def [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (W → ℝ)) :
    taylorQMatrix φ ref =
      (Matrix.of fun a b : Unit ⊕ (X ⊕ (U ⊕ W)) ↦
        match a, b with
        | Sum.inl _, Sum.inl _ => φ ref
        | Sum.inl _, Sum.inr j => (1 / 2 : ℝ) * fderiv ℝ φ ref (taylorBasis j)
        | Sum.inr i, Sum.inl _ => (1 / 2 : ℝ) * fderiv ℝ φ ref (taylorBasis i)
        | Sum.inr i, Sum.inr j =>
          (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ φ) ref (taylorBasis i) (taylorBasis j) +
            fderiv ℝ (fderiv ℝ φ) ref (taylorBasis j) (taylorBasis i))).submatrix
        (Equiv.sumAssoc Unit X (U ⊕ W)) (Equiv.sumAssoc Unit X (U ⊕ W)) := rfl

section TaylorQEntries

variable [DecidableEq X] [DecidableEq U] [DecidableEq W]
  (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (W → ℝ))

@[simp, grind =] theorem taylorQMatrix_inl_inl_inl_inl (u v : Unit) :
    taylorQMatrix φ ref (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) = φ ref := rfl

@[simp, grind =] theorem taylorQMatrix_inl_inl_inl_inr (u : Unit) (j : X) :
    taylorQMatrix φ ref (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inr j)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (Pi.single j 1, 0, 0) := rfl

@[simp, grind =] theorem taylorQMatrix_inl_inl_inr_inl (u : Unit) (j : U) :
    taylorQMatrix φ ref (Sum.inl (Sum.inl u)) (Sum.inr (Sum.inl j)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (0, Pi.single j 1, 0) := rfl

@[simp, grind =] theorem taylorQMatrix_inl_inl_inr_inr (u : Unit) (k : W) :
    taylorQMatrix φ ref (Sum.inl (Sum.inl u)) (Sum.inr (Sum.inr k)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (0, 0, Pi.single k 1) := rfl

@[simp, grind =] theorem taylorQMatrix_inl_inr_inl_inl (i : X) (v : Unit) :
    taylorQMatrix φ ref (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl v)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (Pi.single i 1, 0, 0) := rfl

@[simp, grind =] theorem taylorQMatrix_inr_inl_inl_inl (i : U) (v : Unit) :
    taylorQMatrix φ ref (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inl v)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (0, Pi.single i 1, 0) := rfl

@[simp, grind =] theorem taylorQMatrix_inr_inr_inl_inl (i : W) (v : Unit) :
    taylorQMatrix φ ref (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl v)) =
      (1 / 2 : ℝ) * fderiv ℝ φ ref (0, 0, Pi.single i 1) := rfl

/-- Hessian block entry of `taylorQMatrix` simplifies to `(1 / 2) * D²φ(ref)(e_i, e_j)` under
`ContDiffAt ℝ 2 φ ref` via symmetry of the second derivative. -/
theorem taylorQMatrix_hessian_eq_of_contDiffAt [Fintype X] [Fintype U] [Fintype W]
    {φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ}
    {ref : (X → ℝ) × (U → ℝ) × (W → ℝ)} (hφ : ContDiffAt ℝ 2 φ ref) (v w : X ⊕ (U ⊕ W)) :
    taylorQMatrix φ ref ((Equiv.sumAssoc Unit X (U ⊕ W)).symm (Sum.inr v))
        ((Equiv.sumAssoc Unit X (U ⊕ W)).symm (Sum.inr w)) =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) ref (taylorBasis v) (taylorBasis w) := by
  have hsymm := (hφ.isSymmSndFDerivAt (by simp)).eq (taylorBasis v) (taylorBasis w)
  simp only [taylorQMatrix_def, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.of_apply]
  rw [hsymm]; ring

/-- `taylorQMatrix φ ref` is always symmetric. -/
theorem taylorQMatrix_isSymm : (taylorQMatrix φ ref).IsSymm := by
  ext a b
  rcases a with (_ | i) | (j | k) <;> rcases b with (_ | i') | (j' | k') <;>
    simp [taylorQMatrix_def, add_comm]

end TaylorQEntries

end TaylorMatrixDefs

section TaylorExpansionTheorems

variable {X U W : Type*}
  [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq U] [DecidableEq W]

private lemma sum_elim_smul_taylorBasis (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    ∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v = (dx, du, dw) := by
  let pX : ((X → ℝ) × (U → ℝ) × (W → ℝ)) →ₗ[ℝ] (X → ℝ) :=
    LinearMap.fst ℝ (X → ℝ) ((U → ℝ) × (W → ℝ))
  let pU : ((X → ℝ) × (U → ℝ) × (W → ℝ)) →ₗ[ℝ] (U → ℝ) :=
    (LinearMap.fst ℝ (U → ℝ) (W → ℝ)).comp (LinearMap.snd ℝ (X → ℝ) ((U → ℝ) × (W → ℝ)))
  let pW : ((X → ℝ) × (U → ℝ) × (W → ℝ)) →ₗ[ℝ] (W → ℝ) :=
    (LinearMap.snd ℝ (U → ℝ) (W → ℝ)).comp (LinearMap.snd ℝ (X → ℝ) ((U → ℝ) × (W → ℝ)))
  have h1 : (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v).1 = dx := by
    change pX (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v) = dx
    rw [map_sum]
    simp only [pX, LinearMap.fst_apply, Prod.smul_fst, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, taylorBasis_inl, taylorBasis_inr_inl, taylorBasis_inr_inr, smul_zero,
      Finset.sum_const_zero, add_zero]
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v).2.1 = du := by
    change pU (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v) = du
    rw [map_sum]
    simp only [pU, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
      Prod.smul_snd, Prod.smul_fst, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      taylorBasis_inl, taylorBasis_inr_inl, taylorBasis_inr_inr, smul_zero,
      Finset.sum_const_zero, zero_add, add_zero]
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  have h3 : (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v).2.2 = dw := by
    change pW (∑ v : X ⊕ (U ⊕ W), Sum.elim dx (Sum.elim du dw) v • taylorBasis v) = dw
    rw [map_sum]
    simp only [pW, LinearMap.comp_apply, LinearMap.snd_apply, Prod.smul_snd,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, taylorBasis_inl, taylorBasis_inr_inl,
      taylorBasis_inr_inr, smul_zero, Finset.sum_const_zero, zero_add]
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Exact agreement between `quadQApprox (taylorQMatrix φ (x_ref, u_ref, w_ref))` and the
second-order Taylor polynomial of `φ` at `(x_ref, u_ref, w_ref)` (`main.tex:1112-1125`). -/
theorem quadQApprox_taylorQMatrix_eq (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox (taylorQMatrix φ (x_ref, u_ref, w_ref)) x_ref u_ref w_ref x u w =
      φ (x_ref, u_ref, w_ref) +
        fderiv ℝ φ (x_ref, u_ref, w_ref) (x - x_ref, u - u_ref, w - w_ref) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_ref, u_ref, w_ref)
          (x - x_ref, u - u_ref, w - w_ref) (x - x_ref, u - u_ref, w - w_ref) := by
  let ref : (X → ℝ) × (U → ℝ) × (W → ℝ) := (x_ref, u_ref, w_ref)
  let dx := x - x_ref
  let du := u - u_ref
  let dw := w - w_ref
  let δ : (X → ℝ) × (U → ℝ) × (W → ℝ) := (dx, du, dw)
  let c : X ⊕ (U ⊕ W) → ℝ := Sum.elim dx (Sum.elim du dw)
  let g := fderiv ℝ φ ref
  let H := fderiv ℝ (fderiv ℝ φ) ref
  let e := Equiv.sumAssoc Unit X (U ⊕ W)
  have hsum_basis : ∑ v : X ⊕ (U ⊕ W), c v • taylorBasis v = δ :=
    sum_elim_smul_taylorBasis dx du dw
  have hlin : ∑ v : X ⊕ (U ⊕ W), c v * g (taylorBasis v) = g δ := by
    rw [← hsum_basis, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, smul_eq_mul]
  have hquad₁ :
      ∑ a : X ⊕ (U ⊕ W), ∑ b : X ⊕ (U ⊕ W),
        c a * (H (taylorBasis a) (taylorBasis b)) * c b = H δ δ := by
    have hinner : ∀ a : X ⊕ (U ⊕ W),
        ∑ b : X ⊕ (U ⊕ W), c a * H (taylorBasis a) (taylorBasis b) * c b =
          c a * H (taylorBasis a) δ := fun a ↦ by
      rw [← hsum_basis, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [map_smul, smul_eq_mul]; ring
    simp_rw [hinner]
    have houter : (∑ a : X ⊕ (U ⊕ W), H (c a • taylorBasis a)) = H δ := by
      rw [← map_sum, hsum_basis]
    rw [← houter, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul]
  have hquad₂ :
      ∑ a : X ⊕ (U ⊕ W), ∑ b : X ⊕ (U ⊕ W),
        c a * (H (taylorBasis b) (taylorBasis a)) * c b = H δ δ := by
    rw [Finset.sum_comm]
    calc
      ∑ b : X ⊕ (U ⊕ W), ∑ a : X ⊕ (U ⊕ W),
          c a * (H (taylorBasis b) (taylorBasis a)) * c b
          = ∑ b : X ⊕ (U ⊕ W), ∑ a : X ⊕ (U ⊕ W),
              c b * (H (taylorBasis b) (taylorBasis a)) * c a :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = H δ δ := hquad₁
  let v : Unit ⊕ (X ⊕ (U ⊕ W)) → ℝ := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) c
  let M : Unit ⊕ (X ⊕ (U ⊕ W)) → Unit ⊕ (X ⊕ (U ⊕ W)) → ℝ := fun a' b' ↦
    match a', b' with
    | Sum.inl _, Sum.inl _ => φ ref
    | Sum.inl _, Sum.inr j => (1 / 2 : ℝ) * g (taylorBasis j)
    | Sum.inr i, Sum.inl _ => (1 / 2 : ℝ) * g (taylorBasis i)
    | Sum.inr i, Sum.inr j =>
      (1 / 4 : ℝ) * (H (taylorBasis i) (taylorBasis j) + H (taylorBasis j) (taylorBasis i))
  have hq : augQVec dx du dw = v ∘ e := by
    ext ((_ | i) | (j | k)) <;> rfl
  have hsum_eq :
      quadQApprox (taylorQMatrix φ ref) x_ref u_ref w_ref x u w =
        ∑ a' : Unit ⊕ (X ⊕ (U ⊕ W)), v a' * ∑ b' : Unit ⊕ (X ⊕ (U ⊕ W)), M a' b' * v b' := by
    rw [quadQApprox_def, hq]
    have hmat : ∀ a b : QIdx X U W, taylorQMatrix φ ref a b = M (e a) (e b) := fun _ _ ↦ rfl
    simp only [dotProduct, mulVec, Function.comp_apply, hmat]
    have h1 : ∀ a : QIdx X U W,
        (∑ b : QIdx X U W, M (e a) (e b) * v (e b)) =
          ∑ b' : Unit ⊕ (X ⊕ (U ⊕ W)), M (e a) b' * v b' := fun a ↦
      e.sum_comp (fun b' ↦ M (e a) b' * v b')
    simp_rw [h1]
    exact e.sum_comp (fun a' ↦ v a' * ∑ b' : Unit ⊕ (X ⊕ (U ⊕ W)), M a' b' * v b')
  have hsplit : ∀ f : Unit ⊕ (X ⊕ (U ⊕ W)) → ℝ,
      (∑ x : Unit ⊕ (X ⊕ (U ⊕ W)), f x) = f (Sum.inl ()) + ∑ y : X ⊕ (U ⊕ W), f (Sum.inr y) := by
    intro f; rw [Fintype.sum_sum_type, Fintype.sum_unique]
  rw [hsum_eq, hsplit]
  simp_rw [hsplit]
  simp only [v, M, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one]
  have hmix₁ :
      ∑ b : X ⊕ (U ⊕ W), ((1 / 2 : ℝ) * g (taylorBasis b)) * c b = (1 / 2 : ℝ) * g δ := by
    rw [← hlin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hmix₂ :
      ∑ a : X ⊕ (U ⊕ W), c a * ((1 / 2 : ℝ) * g (taylorBasis a)) = (1 / 2 : ℝ) * g δ := by
    rw [← hlin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hhess :
      ∑ a : X ⊕ (U ⊕ W), c a * ∑ b : X ⊕ (U ⊕ W),
          ((1 / 4 : ℝ) * (H (taylorBasis a) (taylorBasis b) +
            H (taylorBasis b) (taylorBasis a))) * c b =
        (1 / 2 : ℝ) * H δ δ := by
    have hexp :
        ∑ a : X ⊕ (U ⊕ W), c a * ∑ b : X ⊕ (U ⊕ W),
            ((1 / 4 : ℝ) * (H (taylorBasis a) (taylorBasis b) +
              H (taylorBasis b) (taylorBasis a))) * c b =
          (1 / 4 : ℝ) * ((∑ a : X ⊕ (U ⊕ W), ∑ b : X ⊕ (U ⊕ W),
              c a * H (taylorBasis a) (taylorBasis b) * c b) +
            (∑ a : X ⊕ (U ⊕ W), ∑ b : X ⊕ (U ⊕ W),
              c a * H (taylorBasis b) (taylorBasis a) * c b)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp, hquad₁, hquad₂]; ring
  rw [hmix₁, show (∑ a : X ⊕ (U ⊕ W), c a * ((1 / 2 : ℝ) * g (taylorBasis a) +
      ∑ b : X ⊕ (U ⊕ W), ((1 / 4 : ℝ) * (H (taylorBasis a) (taylorBasis b) +
        H (taylorBasis b) (taylorBasis a))) * c b)) =
      (∑ a : X ⊕ (U ⊕ W), c a * ((1 / 2 : ℝ) * g (taylorBasis a))) +
      (∑ a : X ⊕ (U ⊕ W), c a * ∑ b : X ⊕ (U ⊕ W),
        ((1 / 4 : ℝ) * (H (taylorBasis a) (taylorBasis b) +
          H (taylorBasis b) (taylorBasis a))) * c b) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring]
  rw [hmix₂, hhess]
  change φ ref + (1 / 2 : ℝ) * g δ + ((1 / 2 : ℝ) * g δ + (1 / 2 : ℝ) * H δ δ) =
    φ ref + g δ + (1 / 2 : ℝ) * H δ δ
  ring

/-- Shifted-deviation form of `quadQApprox_taylorQMatrix_eq` around `ref`. -/
theorem quadQApprox_taylorQMatrix_add (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ)
    (ref δ : (X → ℝ) × (U → ℝ) × (W → ℝ)) :
    quadQApprox (taylorQMatrix φ ref) ref.1 ref.2.1 ref.2.2
        (ref.1 + δ.1) (ref.2.1 + δ.2.1) (ref.2.2 + δ.2.2) =
      φ ref + fderiv ℝ φ ref δ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) ref δ δ := by
  have heq := quadQApprox_taylorQMatrix_eq φ ref.1 ref.2.1 ref.2.2
    (ref.1 + δ.1) (ref.2.1 + δ.2.1) (ref.2.2 + δ.2.2)
  simpa [add_sub_cancel_left] using heq

private lemma contDiffAt_two_taylor_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {ref : E} (hφ : ContDiffAt ℝ 2 φ ref) :
    (fun δ : E ↦
      φ (ref + δ) - (φ ref + fderiv ℝ φ ref δ +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) ref δ δ)) =o[𝓝 (0 : E)]
      (fun δ ↦ ‖δ‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨u, hu, hφ_on⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁u⟩ := Metric.mem_nhds_iff.mp hu
  have hcont₂ : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) ref :=
    ((hφ.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  obtain ⟨r₂, hr₂, hr₂c⟩ := Metric.mem_nhds_iff.mp
    (hcont₂.tendsto.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ φ) ref) hc))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with δ hδ
  have hδr : ‖δ‖ < r := mem_ball_zero_iff.mp hδ
  let H₀ : ℝ := fderiv ℝ (fderiv ℝ φ) ref δ δ
  let γ : ℝ → E := fun t ↦ ref + t • δ
  let ψ : ℝ → ℝ := fun t ↦ φ (γ t) - (t ^ 2 / 2) * H₀
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball ref r₁ ∧ γ t ∈ Metric.ball ref r₂ := by
    intro t ht
    have hdist : dist (γ t) ref ≤ ‖δ‖ := by
      simp only [γ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg δ) ht.2
    exact ⟨Metric.mem_ball.mpr (hdist.trans_lt (hδr.trans_le (min_le_left _ _))),
      Metric.mem_ball.mpr (hdist.trans_lt (hδr.trans_le (min_le_right _ _)))⟩
  have hφ_γ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (γ t) := fun t ht ↦
    (hφ_on.mono hr₁u).contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_ball t ht).1)
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hq_cd : ContDiff ℝ 2 (fun t : ℝ ↦ (t ^ 2 / 2) * H₀) :=
    ((contDiff_id.pow 2).div_const 2).mul contDiff_const
  have hψ_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 ψ t := fun t ht ↦
    ((hφ_γ t ht).comp t hγ_cd.contDiffAt).sub hq_cd.contDiffAt
  have hψ_on : ContDiffOn ℝ (((1 : ℕ) + 1 : ℕ) : ℕ∞ω) ψ (Icc 0 1) := by
    intro t ht
    simpa using (hψ_at t ht).contDiffWithinAt
  have hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (1 + 1) ψ (Icc 0 1) t‖ ≤ c * ‖δ‖ ^ 2 := by
    intro t ht
    have hwithin : iteratedDerivWithin (1 + 1) ψ (Icc 0 1) t = iteratedDeriv 2 ψ t := by
      rw [show (1 + 1 : ℕ) = 2 by rfl, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) (hψ_at t ht) ht,
        ← iteratedDeriv_eq_iteratedFDeriv]
    have hcomp : iteratedDeriv 2 (φ ∘ γ) t = fderiv ℝ (fderiv ℝ φ) (γ t) δ δ := by
      have hd1 : deriv γ t = δ := by
        have hd := ((hasDerivAt_id t).smul_const δ).const_add ref
        simpa [γ] using hd.deriv
      have hd2 : iteratedDeriv 2 γ t = 0 := by simp [γ]
      rw [TauCeti.iteratedDeriv_two_comp (hφ_γ t ht) hγ_cd.contDiffAt, hd1, hd2, map_zero, add_zero]
    have hquad : iteratedDeriv 2 (fun s : ℝ ↦ (s ^ 2 / 2) * H₀) t = H₀ := by
      have hfn : (fun s : ℝ ↦ (s ^ 2 / 2) * H₀) = fun s ↦ 0 + 0 * s + (H₀ / 2) * s ^ 2 := by
        funext s; ring
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfn,
        TauCeti.deriv_deriv_quadratic 0 0 (H₀ / 2) t]
      ring
    have hsub : iteratedDeriv 2 ψ t =
        (fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref) δ δ := by
      have hψ_eq : ψ = (φ ∘ γ) - fun s : ℝ ↦ (s ^ 2 / 2) * H₀ := by funext s; rfl
      rw [hψ_eq, iteratedDeriv_sub ((hφ_γ t ht).comp t hγ_cd.contDiffAt) hq_cd.contDiffAt,
        hcomp, hquad]
      simp [H₀]
    rw [hwithin, hsub]
    have h1 : ‖(fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref) δ δ‖ ≤
        ‖(fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref) δ‖ * ‖δ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖(fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref) δ‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref‖ * ‖δ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref‖ ≤ c := by
      rw [← dist_eq_norm]
      exact (hr₂c (hγ_ball t ht).2).le
    calc
      ‖(fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref) δ δ‖
          ≤ (‖fderiv ℝ (fderiv ℝ φ) (γ t) - fderiv ℝ (fderiv ℝ φ) ref‖ * ‖δ‖) * ‖δ‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg δ))
      _ ≤ (c * ‖δ‖) * ‖δ‖ := by gcongr
      _ = c * ‖δ‖ ^ 2 := by ring
  have hrem := taylor_mean_remainder_bound (n := 1) hψ_on
    (right_mem_Icc.mpr zero_le_one) hC
  have hγ0 : HasDerivAt γ δ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add ref
    rw [one_smul] at h
    exact h
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ ref) (γ 0) := by
    simpa [γ] using (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hq0 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * H₀) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const H₀
  have hψ0 : HasDerivAt ψ (fderiv ℝ φ ref δ) 0 := by
    have hψ_eq : ψ = (φ ∘ γ) - fun s : ℝ ↦ (s ^ 2 / 2) * H₀ := by funext s; rfl
    have hsub := (hφ0.comp_hasDerivAt 0 hγ0).sub hq0
    rw [sub_zero] at hsub
    rw [hψ_eq]
    convert hsub
  have hd0 : derivWithin ψ (Icc 0 1) 0 = fderiv ℝ φ ref δ :=
    hψ0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
  have htay : taylorWithinEval ψ 1 (Icc 0 1) 0 1 = φ ref + fderiv ℝ φ ref δ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul, Nat.factorial_one, sub_zero, pow_one,
      iteratedDerivWithin_one, hd0]
    simp [ψ, γ]
  rw [htay] at hrem
  have hψ1 : ψ 1 - (φ ref + fderiv ℝ φ ref δ) =
      φ (ref + δ) - (φ ref + fderiv ℝ φ ref δ + (1 / 2 : ℝ) * H₀) := by
    simp only [ψ, γ, one_smul, one_pow]; ring
  rw [hψ1] at hrem
  rw [Real.norm_of_nonneg (sq_nonneg ‖δ‖)]
  simpa using hrem

/-- Second-order Taylor approximation remainder bound (`main.tex:1112-1125`):
`φ (ref + δ) - quadQApprox (taylorQMatrix φ ref) ref ... (ref + δ) = o(‖δ‖²)` as `δ → 0`
whenever `φ` is `C²` at `ref`. -/
theorem quadQApprox_taylorQMatrix_isLittleO
    {φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ} {ref : (X → ℝ) × (U → ℝ) × (W → ℝ)}
    (hφ : ContDiffAt ℝ 2 φ ref) :
    (fun δ : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦
      φ (ref + δ) - quadQApprox (taylorQMatrix φ ref) ref.1 ref.2.1 ref.2.2
        (ref.1 + δ.1) (ref.2.1 + δ.2.1) (ref.2.2 + δ.2.2)) =o[𝓝 0]
      (fun δ ↦ ‖δ‖ ^ 2) := by
  simpa only [quadQApprox_taylorQMatrix_add] using contDiffAt_two_taylor_isLittleO hφ

/-- Sum-of-squares norm form of `quadQApprox_taylorQMatrix_isLittleO` matching
`o(‖δ_x‖² + ‖δ_u‖² + ‖δ_w‖²)` in `main.tex:1124`. -/
theorem quadQApprox_taylorQMatrix_isLittleO_sum_sq
    {φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ} {ref : (X → ℝ) × (U → ℝ) × (W → ℝ)}
    (hφ : ContDiffAt ℝ 2 φ ref) :
    (fun δ : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦
      φ (ref + δ) - quadQApprox (taylorQMatrix φ ref) ref.1 ref.2.1 ref.2.2
        (ref.1 + δ.1) (ref.2.1 + δ.2.1) (ref.2.2 + δ.2.2)) =o[𝓝 0]
      (fun δ ↦ ‖δ.1‖ ^ 2 + ‖δ.2.1‖ ^ 2 + ‖δ.2.2‖ ^ 2) := by
  have hbig : (fun δ : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦ ‖δ‖ ^ 2) =O[𝓝 0]
      (fun δ ↦ ‖δ.1‖ ^ 2 + ‖δ.2.1‖ ^ 2 + ‖δ.2.2‖ ^ 2) := by
    refine Asymptotics.isBigO_of_le' (c := 1) _ fun δ ↦ ?_
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖δ‖ = max ‖δ.1‖ (max ‖δ.2.1‖ ‖δ.2.2‖) := rfl
    rw [hnorm]
    rcases le_total ‖δ.2.1‖ ‖δ.2.2‖ with h23 | h32
    · rw [max_eq_right h23]
      rcases le_total ‖δ.1‖ ‖δ.2.2‖ with h13 | h31
      · rw [max_eq_right h13]; linarith [sq_nonneg ‖δ.1‖, sq_nonneg ‖δ.2.1‖]
      · rw [max_eq_left h31]; linarith [sq_nonneg ‖δ.2.1‖, sq_nonneg ‖δ.2.2‖]
    · rw [max_eq_left h32]
      rcases le_total ‖δ.1‖ ‖δ.2.1‖ with h12 | h21
      · rw [max_eq_right h12]; linarith [sq_nonneg ‖δ.1‖, sq_nonneg ‖δ.2.2‖]
      · rw [max_eq_left h21]; linarith [sq_nonneg ‖δ.2.1‖, sq_nonneg ‖δ.2.2‖]
  exact (quadQApprox_taylorQMatrix_isLittleO hφ).trans_isBigO hbig

end TaylorExpansionTheorems

section TaylorBellmanObj

variable {X U W : Type*} [Fintype X]

/-- Bellman one-step objective `φ(x, u, w) = f₀(x, u) + \widetilde{V}_{t+1}(f(x, u, w))` on
`(X → ℝ) × (U → ℝ) × (W → ℝ)` (`main.tex:1115`). -/
def approxBellmanObj (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_next_ref : X → ℝ) (z : (X → ℝ) × (U → ℝ) × (W → ℝ)) : ℝ :=
  f₀ z.1 z.2.1 + quadVApprox P_next x_next_ref (f z.1 z.2.1 z.2.2)

/-- Definitional expansion of `approxBellmanObj`. -/
theorem approxBellmanObj_def (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_next_ref : X → ℝ) (z : (X → ℝ) × (U → ℝ) × (W → ℝ)) :
    approxBellmanObj f f₀ P_next x_next_ref z =
      f₀ z.1 z.2.1 + quadVApprox P_next x_next_ref (f z.1 z.2.1 z.2.2) := rfl

/-- Evaluation of `approxBellmanObj` at `(x, u, w)`. -/
@[simp, grind =] theorem approxBellmanObj_apply (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_next_ref : X → ℝ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    approxBellmanObj f f₀ P_next x_next_ref (x, u, w) =
      f₀ x u + quadVApprox P_next x_next_ref (f x u w) := rfl

/-- Smoothness (`ContDiff ℝ n`) of `quadVApprox P_next x_next_ref` for any smoothness order
`n : ℕ∞ω`. -/
theorem quadVApprox_contDiff (n : ℕ∞ω) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_next_ref : X → ℝ) : ContDiff ℝ n (quadVApprox P_next x_next_ref) := by
  have hexp : quadVApprox P_next x_next_ref = fun x ↦
      ∑ i : Unit ⊕ X, ∑ j : Unit ⊕ X,
        augStateVec (x - x_next_ref) i * (P_next i j * augStateVec (x - x_next_ref) j) := by
    funext x
    simp only [quadVApprox_def, dotProduct, mulVec, Finset.mul_sum]
  rw [hexp]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have haug : ∀ k : Unit ⊕ X, ContDiff ℝ n (fun x : X → ℝ ↦ augStateVec (x - x_next_ref) k) := by
    intro k
    rcases k with _ | i'
    · simpa [augStateVec_def] using contDiff_const
    · simpa [augStateVec_def] using (contDiff_apply ℝ (fun _ : X ↦ ℝ) i').sub contDiff_const
  exact (haug i).mul (contDiff_const.mul (haug j))

section ContDiffSection

variable [Fintype U] [Fintype W]

/-- `ContDiffAt ℝ 2` regularity of `approxBellmanObj` from `ContDiffAt ℝ 2` of `f₀` and `f`. -/
theorem approxBellmanObj_contDiffAt {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)}
    {f₀ : (X → ℝ) → (U → ℝ) → ℝ} (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (hf₀ : ContDiffAt ℝ 2 (fun p : (X → ℝ) × (U → ℝ) ↦ f₀ p.1 p.2) (x_ref, u_ref))
    (hf : ContDiffAt ℝ 2 (fun z : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦ f z.1 z.2.1 z.2.2)
      (x_ref, u_ref, w_ref)) :
    ContDiffAt ℝ 2 (approxBellmanObj f f₀ P_next x_next_ref) (x_ref, u_ref, w_ref) := by
  have hp : ContDiff ℝ 2 (fun z : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦ (z.1, z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (hf₀.comp (x_ref, u_ref, w_ref) hp.contDiffAt).add
    ((quadVApprox_contDiff 2 P_next x_next_ref).contDiffAt.comp (x_ref, u_ref, w_ref) hf)

end ContDiffSection

variable [DecidableEq X] [DecidableEq U] [DecidableEq W]

/-- Second-order Taylor Q-matrix for `f₀(x, u) + quadVApprox P_next x_next_ref (f x u w)` around
`(x_ref, u_ref, w_ref)` (`main.tex:1112-1125`). -/
def taylorBellmanQMatrix (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ) :
    Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  taylorQMatrix (approxBellmanObj f f₀ P_next x_next_ref) (x_ref, u_ref, w_ref)

/-- Definitional expansion of `taylorBellmanQMatrix`. -/
theorem taylorBellmanQMatrix_def (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ) :
    taylorBellmanQMatrix f f₀ P_next x_ref x_next_ref u_ref w_ref =
      taylorQMatrix (approxBellmanObj f f₀ P_next x_next_ref) (x_ref, u_ref, w_ref) := rfl

/-- Symmetry of `taylorBellmanQMatrix`. -/
theorem taylorBellmanQMatrix_isSymm (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ) :
    (taylorBellmanQMatrix f f₀ P_next x_ref x_next_ref u_ref w_ref).IsSymm :=
  taylorQMatrix_isSymm _ _

/-- Second-order Taylor approximation remainder bound specialized to `approxBellmanObj`. -/
theorem quadQApprox_taylorBellmanQMatrix_isLittleO [Fintype U] [Fintype W]
    {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)} {f₀ : (X → ℝ) → (U → ℝ) → ℝ}
    (P_next : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x_next_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (hf₀ : ContDiffAt ℝ 2 (fun p : (X → ℝ) × (U → ℝ) ↦ f₀ p.1 p.2) (x_ref, u_ref))
    (hf : ContDiffAt ℝ 2 (fun z : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦ f z.1 z.2.1 z.2.2)
      (x_ref, u_ref, w_ref)) :
    (fun δ : (X → ℝ) × (U → ℝ) × (W → ℝ) ↦
      f₀ (x_ref + δ.1) (u_ref + δ.2.1) +
        quadVApprox P_next x_next_ref (f (x_ref + δ.1) (u_ref + δ.2.1) (w_ref + δ.2.2)) -
        quadQApprox (taylorBellmanQMatrix f f₀ P_next x_ref x_next_ref u_ref w_ref)
          x_ref u_ref w_ref (x_ref + δ.1) (u_ref + δ.2.1) (w_ref + δ.2.2)) =o[𝓝 0]
      (fun δ ↦ ‖δ.1‖ ^ 2 + ‖δ.2.1‖ ^ 2 + ‖δ.2.2‖ ^ 2) :=
  quadQApprox_taylorQMatrix_isLittleO_sum_sq
    (approxBellmanObj_contDiffAt P_next x_ref x_next_ref u_ref w_ref hf₀ hf)

end TaylorBellmanObj

section TaylorDisadvantagesAndRegularization

private abbrev Fin1Prod := (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)

private def fin1ProjX : Fin1Prod →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))

private lemma fin1ProjX_apply (z : Fin1Prod) : fin1ProjX z = z.1 0 := rfl

/-- Disadvantage 1 (`main.tex:1128`): the second-order Taylor Q-approximation can violate the
global upper-bounding requirement \eqref{eq:upperBounding}, even for `C^∞` dynamics and costs
with `P₁ ≻ 0` (cubic counterexample `f₀(x, u) = (x 0) ^ 3`, `f = 0`, `P₁ = 1`). -/
theorem exists_taylorQ_violates_upperBounding :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (x_ref x_next_ref : Fin 1 → ℝ) (u_ref : Fin 1 → ℝ) (w_ref : Fin 1 → ℝ)
      (x : Fin 1 → ℝ) (u : Fin 1 → ℝ) (w : Fin 1 → ℝ),
      P₁.PosDef ∧
      ContDiff ℝ ⊤ (approxBellmanObj f f₀ P₁ x_next_ref) ∧
      quadQApprox (taylorBellmanQMatrix f f₀ P₁ x_ref x_next_ref u_ref w_ref)
        x_ref u_ref w_ref x u w <
        f₀ x u + quadVApprox P₁ x_next_ref (f x u w) := by
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ (x 0) ^ 3
  let P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hP₁ : P₁.PosDef := Matrix.PosDef.one
  have hobj_eq : approxBellmanObj f f₀ P₁ 0 = fun z : Fin1Prod ↦ (fin1ProjX z) ^ 3 + 1 := by
    funext z
    simp [approxBellmanObj_def, f, f₀, P₁, fin1ProjX_apply, quadVApprox_def, augStateVec_def,
      dotProduct, mulVec, Fintype.sum_sum_type]
  have hcd : ContDiff ℝ ⊤ (approxBellmanObj f f₀ P₁ 0) := by
    rw [hobj_eq]
    exact (fin1ProjX.contDiff.pow 3).add contDiff_const
  have hf1 : ∀ z : Fin1Prod,
      HasFDerivAt (approxBellmanObj f f₀ P₁ 0) ((3 * (fin1ProjX z) ^ 2) • fin1ProjX) z := by
    intro z
    rw [hobj_eq]
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3 + 1) (3 * (fin1ProjX z) ^ 2) (fin1ProjX z) := by
      convert (hasDerivAt_pow 3 (fin1ProjX z)).add_const (1 : ℝ) using 1
    exact hpow.comp_hasFDerivAt z fin1ProjX.hasFDerivAt
  have hfderiv_eq : fderiv ℝ (approxBellmanObj f f₀ P₁ 0) =
      fun z : Fin1Prod ↦ (3 * (fin1ProjX z) ^ 2) • fin1ProjX :=
    funext fun z ↦ (hf1 z).fderiv
  have hfderiv0 : fderiv ℝ (approxBellmanObj f f₀ P₁ 0) 0 = 0 := by
    rw [hfderiv_eq]; simp [fin1ProjX_apply]
  have hsnd0 : fderiv ℝ (fderiv ℝ (approxBellmanObj f f₀ P₁ 0)) 0 = 0 := by
    have hcoef : HasFDerivAt (fun z : Fin1Prod ↦ 3 * (fin1ProjX z) ^ 2)
        (0 : Fin1Prod →L[ℝ] ℝ) 0 := by
      have hsq : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) 0 (fin1ProjX 0) := by
        convert (hasDerivAt_pow 2 (fin1ProjX 0)).const_mul (3 : ℝ) using 1
        simp [fin1ProjX_apply]
      have hcomp := hsq.comp_hasFDerivAt 0 fin1ProjX.hasFDerivAt
      rw [zero_smul] at hcomp
      exact hcomp
    have h2 : HasFDerivAt (fderiv ℝ (approxBellmanObj f f₀ P₁ 0))
        (0 : Fin1Prod →L[ℝ] (Fin1Prod →L[ℝ] ℝ)) 0 := by
      rw [hfderiv_eq]
      have hsmul := hcoef.smul_const fin1ProjX
      rw [ContinuousLinearMap.zero_smulRight] at hsmul
      exact hsmul
    exact h2.fderiv
  refine ⟨f, f₀, P₁, 0, 0, 0, 0, x₁, 0, 0, hP₁, hcd, ?_⟩
  rw [taylorBellmanQMatrix_def, quadQApprox_taylorQMatrix_eq,
    show (0, 0, 0) = (0 : Fin1Prod) from rfl, hfderiv0, hsnd0]
  have hval0 : approxBellmanObj f f₀ P₁ 0 0 = 1 := by
    rw [hobj_eq]; simp [fin1ProjX_apply]
  have hval1 : f₀ x₁ 0 + quadVApprox P₁ 0 (f x₁ 0 0) = 2 := by
    change approxBellmanObj f f₀ P₁ 0 (x₁, 0, 0) = 2
    rw [hobj_eq]; simp [fin1ProjX_apply, x₁]; norm_num
  rw [hval0, hval1]; norm_num

/-- Disadvantage 2 (`main.tex:1129`): the second-order Taylor Q-matrix is not guaranteed to be
positive semidefinite, even for `C^∞` dynamics and costs with `P₁ ≻ 0` (concave counterexample
`f₀(x, u) = -(x 0) ^ 2`, `f = 0`, `P₁ = 1`). -/
theorem exists_taylorQ_not_posSemidef :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (x_ref x_next_ref : Fin 1 → ℝ) (u_ref : Fin 1 → ℝ) (w_ref : Fin 1 → ℝ),
      P₁.PosDef ∧
      ContDiff ℝ ⊤ (approxBellmanObj f f₀ P₁ x_next_ref) ∧
      ¬ (taylorBellmanQMatrix f f₀ P₁ x_ref x_next_ref u_ref w_ref).PosSemidef := by
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ -(x 0) ^ 2
  let P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
  have hP₁ : P₁.PosDef := Matrix.PosDef.one
  have hobj_eq : approxBellmanObj f f₀ P₁ 0 = fun z : Fin1Prod ↦ -(fin1ProjX z) ^ 2 + 1 := by
    funext z
    simp [approxBellmanObj_def, f, f₀, P₁, fin1ProjX_apply, quadVApprox_def, augStateVec_def,
      dotProduct, mulVec, Fintype.sum_sum_type]
  have hcd : ContDiff ℝ ⊤ (approxBellmanObj f f₀ P₁ 0) := by
    rw [hobj_eq]
    exact ((fin1ProjX.contDiff.pow 2).neg).add contDiff_const
  have hf1 : ∀ z : Fin1Prod,
      HasFDerivAt (approxBellmanObj f f₀ P₁ 0) ((-2 * fin1ProjX z) • fin1ProjX) z := by
    intro z
    rw [hobj_eq]
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 + 1) (-2 * fin1ProjX z) (fin1ProjX z) := by
      convert ((hasDerivAt_pow 2 (fin1ProjX z)).neg).add_const (1 : ℝ) using 1
      ring
    exact hsq.comp_hasFDerivAt z fin1ProjX.hasFDerivAt
  have hfderiv_eq : fderiv ℝ (approxBellmanObj f f₀ P₁ 0) =
      fun z : Fin1Prod ↦ (-2 * fin1ProjX z) • fin1ProjX :=
    funext fun z ↦ (hf1 z).fderiv
  have hfderiv0 : fderiv ℝ (approxBellmanObj f f₀ P₁ 0) 0 = 0 := by
    rw [hfderiv_eq]; simp [fin1ProjX_apply]
  have hsnd0 : fderiv ℝ (fderiv ℝ (approxBellmanObj f f₀ P₁ 0)) 0 =
      ((-2 : ℝ) • fin1ProjX).smulRight fin1ProjX := by
    have hcoef : HasFDerivAt (fun z : Fin1Prod ↦ -2 * fin1ProjX z) ((-2 : ℝ) • fin1ProjX) 0 :=
      (fin1ProjX.hasFDerivAt (x := 0)).const_mul (-2 : ℝ)
    have h2 : HasFDerivAt (fderiv ℝ (approxBellmanObj f f₀ P₁ 0))
        (((-2 : ℝ) • fin1ProjX).smulRight fin1ProjX) 0 := by
      rw [hfderiv_eq]
      exact hcoef.smul_const fin1ProjX
    exact h2.fderiv
  refine ⟨f, f₀, P₁, 0, 0, 0, 0, hP₁, hcd, fun hpsd ↦ ?_⟩
  let x₂ : Fin 1 → ℝ := fun _ ↦ 2
  have hnonneg : 0 ≤ quadQApprox (taylorBellmanQMatrix f f₀ P₁ 0 0 0 0) 0 0 0 x₂ 0 0 := by
    rw [quadQApprox_def]
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (augQVec (x₂ - 0) (0 - 0) (0 - 0))
  rw [taylorBellmanQMatrix_def, quadQApprox_taylorQMatrix_eq,
    show (0, 0, 0) = (0 : Fin1Prod) from rfl, hfderiv0, hsnd0] at hnonneg
  have hval0 : approxBellmanObj f f₀ P₁ 0 0 = 1 := by
    rw [hobj_eq]; simp [fin1ProjX_apply]
  simp only [hval0, zero_apply, add_zero, sub_zero, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, fin1ProjX_apply] at hnonneg
  norm_num [x₂] at hnonneg

/-- Explicit threshold for diagonal regularization (`main.tex:1131`): if `Q : Matrix ι ι ℝ` is
symmetric and `∑ i, ∑ j, |Q i j| < μ`, then `(Q + μ • 1).PosDef`. -/
theorem add_smul_one_posDef_of_sum_abs_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {μ : ℝ} (hμ : ∑ i : ι, ∑ j : ι, |Q i j| < μ) :
    (Q + μ • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_add, transpose_smul, transpose_one,
      hQ.eq]
  · simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have hv_pos : 0 < v ⬝ᵥ v := by
      have hne : ∃ i₀ : ι, v i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      have hsq : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
      have hle : v i₀ * v i₀ ≤ ∑ i : ι, v i * v i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
      exact hsq.trans_le hle
    have hbound : -(v ⬝ᵥ Q *ᵥ v) ≤ (∑ i : ι, ∑ j : ι, |Q i j|) * (v ⬝ᵥ v) := by
      have hterm : ∀ i j : ι, -(v i * (Q i j * v j)) ≤ |Q i j| * (v ⬝ᵥ v) := fun i j ↦ by
        have hij : |v i * v j| ≤ v ⬝ᵥ v := by
          have h2 : 2 * |v i * v j| ≤ v i * v i + v j * v j := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|v i| - |v j|), abs_mul_abs_self (v i), abs_mul_abs_self (v j)]
          have hi : v i * v i ≤ v ⬝ᵥ v :=
            Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ i)
          have hj : v j * v j ≤ v ⬝ᵥ v :=
            Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ j)
          linarith
        have habs : -(v i * (Q i j * v j)) ≤ |Q i j| * |v i * v j| := by
          calc
            -(v i * (Q i j * v j)) ≤ |v i * (Q i j * v j)| := neg_le_abs _
            _ = |Q i j| * |v i * v j| := by simp only [abs_mul]; ring
        exact habs.trans (mul_le_mul_of_nonneg_left hij (abs_nonneg (Q i j)))
      calc
        -(v ⬝ᵥ Q *ᵥ v) = ∑ i : ι, ∑ j : ι, -(v i * (Q i j * v j)) := by
          simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ ∑ i : ι, ∑ j : ι, |Q i j| * (v ⬝ᵥ v) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (∑ i : ι, ∑ j : ι, |Q i j|) * (v ⬝ᵥ v) := by
          simp only [← Finset.sum_mul]
    nlinarith [mul_pos (sub_pos.mpr hμ) hv_pos]

/-- Regularization of an arbitrary real symmetric matrix (`main.tex:1131`): adding `μ • 1` with
sufficiently large `μ > 0` guarantees `(Q + μ • 1).PosDef`. -/
theorem exists_add_smul_one_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    ∃ μ : ℝ, 0 < μ ∧ (Q + μ • (1 : Matrix ι ι ℝ)).PosDef := by
  cases nonempty_fintype ι
  let μ : ℝ := 1 + ∑ i : ι, ∑ j : ι, |Q i j|
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, |Q i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  exact ⟨μ, by linarith, add_smul_one_posDef_of_sum_abs_lt hQ (by linarith)⟩

/-- Adding `μ • 1` (`0 ≤ μ`) increases `quadQApprox` globally by at least `μ`, improving the
upper-bounding margin (`main.tex:1131`). -/
theorem quadQApprox_add_smul_one_ge {X U W : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox Q x_ref u_ref w_ref x u w + μ ≤
      quadQApprox (Q + μ • (1 : Matrix (QIdx X U W) (QIdx X U W) ℝ))
        x_ref u_ref w_ref x u w := by
  let q := augQVec (x - x_ref) (u - u_ref) (w - w_ref)
  have hq : 1 ≤ q ⬝ᵥ q := by
    change (1 : ℝ) ≤ ∑ i : QIdx X U W, q i * q i
    calc
      (1 : ℝ) = q (Sum.inl (Sum.inl ())) * q (Sum.inl (Sum.inl ())) := by
        simp [q, augQVec_inl_inl]
      _ ≤ ∑ i : QIdx X U W, q i * q i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (q i)) (Finset.mem_univ _)
  rw [quadQApprox_def, quadQApprox_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  change q ⬝ᵥ Q *ᵥ q + μ ≤ q ⬝ᵥ Q *ᵥ q + μ * (q ⬝ᵥ q)
  nlinarith

/-- Regularization of `taylorQMatrix φ ref` (`main.tex:1131`): there exists `μ > 0` such that
`taylorQMatrix φ ref + μ • 1` is positive definite and strictly dominates `taylorQMatrix φ ref`
globally. -/
theorem exists_taylorQMatrix_regularized_posDef {X U W : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (φ : ((X → ℝ) × (U → ℝ) × (W → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (W → ℝ)) :
    ∃ μ : ℝ, 0 < μ ∧
      (taylorQMatrix φ ref + μ • (1 : Matrix (QIdx X U W) (QIdx X U W) ℝ)).PosDef ∧
      ∀ x u w,
        quadQApprox (taylorQMatrix φ ref) ref.1 ref.2.1 ref.2.2 x u w + μ ≤
          quadQApprox (taylorQMatrix φ ref + μ • (1 : Matrix (QIdx X U W) (QIdx X U W) ℝ))
            ref.1 ref.2.1 ref.2.2 x u w := by
  obtain ⟨μ, hμ, hpd⟩ := exists_add_smul_one_posDef (taylorQMatrix_isSymm φ ref)
  exact ⟨μ, hμ, hpd, fun x u w ↦ quadQApprox_add_smul_one_ge _ hμ.le _ _ _ x u w⟩

/-- Index equivalence swapping `U` and `W` blocks (`main.tex:1116,1121`). -/
def swapUWEquiv (X U W : Type*) : QIdx X U W ≃ QIdx X W U :=
  ⟨Sum.map id Sum.swap, Sum.map id Sum.swap,
    by rintro ((u | x) | (u | w)) <;> rfl, by rintro ((u | x) | (u | w)) <;> rfl⟩

/-- Swapped `(δ_t^w, δ_t^u)` Taylor Q-matrix from `main.tex:1116,1121` when `W = U`. -/
def taylorQMatrixSwappedUWErratum {X U : Type*} [DecidableEq X] [DecidableEq U]
    (φ : ((X → ℝ) × (U → ℝ) × (U → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (U → ℝ)) :
    Matrix (QIdx X U U) (QIdx X U U) ℝ :=
  (taylorQMatrix φ ref).submatrix (swapUWEquiv X U U) (swapUWEquiv X U U)

/-- Definitional expansion of `taylorQMatrixSwappedUWErratum`. -/
theorem taylorQMatrixSwappedUWErratum_def {X U : Type*} [DecidableEq X] [DecidableEq U]
    (φ : ((X → ℝ) × (U → ℝ) × (U → ℝ)) → ℝ) (ref : (X → ℝ) × (U → ℝ) × (U → ℝ)) :
    taylorQMatrixSwappedUWErratum φ ref =
      (taylorQMatrix φ ref).submatrix (swapUWEquiv X U U) (swapUWEquiv X U U) := rfl

private def fin1ProjU : Fin1Prod →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
private lemma quadQApprox_taylorQMatrixSwappedUWErratum_fin1 (t : ℝ) :
    quadQApprox (taylorQMatrixSwappedUWErratum fin1ProjU 0) 0 0 0 0 (fun _ ↦ t) 0 = 0 := by
  let e := swapUWEquiv (Fin 1) (Fin 1) (Fin 1)
  have hq : augQVec 0 (fun _ : Fin 1 ↦ t) 0 = augQVec 0 0 (fun _ ↦ t) ∘ e := by
    ext ((u | x) | (u | w)) <;> rfl
  have hsub :
      quadQApprox (taylorQMatrixSwappedUWErratum fin1ProjU (0, 0, 0)) 0 0 0 0 (fun _ ↦ t) 0 =
        quadQApprox (taylorQMatrix fin1ProjU (0, 0, 0)) 0 0 0 0 0 (fun _ ↦ t) := by
    simp only [quadQApprox_def, taylorQMatrixSwappedUWErratum_def, sub_zero, hq, dotProduct,
      mulVec, submatrix_apply, Function.comp_apply]
    refine Fintype.sum_equiv e _ _ fun x ↦ by congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have h2 : fderiv ℝ (fderiv ℝ fin1ProjU) (0, 0, 0) = 0 := by
    rw [show fderiv ℝ fin1ProjU = fun _ ↦ fin1ProjU from funext fun _ ↦ fin1ProjU.fderiv]
    exact (hasFDerivAt_const fin1ProjU ((0, 0, 0) : Fin1Prod)).fderiv
  rw [show (0 : Fin1Prod) = (0, 0, 0) from rfl, hsub, quadQApprox_taylorQMatrix_eq, h2]
  simp [fin1ProjU]

/-- Counterexample (`main.tex:1116,1121`): evaluating `\eqref{eq:quadraticQ}` (`quadQApprox`)
with `taylorQMatrixSwappedUWErratum` fails `o(‖δ_x‖² + ‖δ_u‖² + ‖δ_w‖²)` on `φ(x, u, w) = u 0`. -/
theorem erratum_taylorQ_swappedUW :
    let φ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun z ↦ z.2.1 0
    ContDiff ℝ ⊤ φ ∧ ¬ ((fun δ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ φ (0 + δ) -
      quadQApprox (taylorQMatrixSwappedUWErratum φ 0) 0 0 0 (0 + δ.1) (0 + δ.2.1) (0 + δ.2.2))
      =o[𝓝 0] fun δ ↦ ‖δ.1‖ ^ 2 + ‖δ.2.1‖ ^ 2 + ‖δ.2.2‖ ^ 2) := by
  refine ⟨fin1ProjU.contDiff, fun ho ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2))
  let t : ℝ := min (r / 2) 1; have ht : 0 < t := lt_min (half_pos hr) one_pos
  have hpi : ‖(fun _ : Fin 1 ↦ t)‖ = t := by simp [Pi.norm_def, Real.norm_of_nonneg ht.le]
  have hle := hball (a := (0, fun _ ↦ t, 0)) (by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, Prod.norm_mk, norm_zero, hpi,
      max_eq_left ht.le, max_eq_right ht.le]; exact (min_le_left _ _).trans_lt (half_lt_self hr))
  simp only [Set.mem_ofPred_eq, zero_add, show (fun z : Fin1Prod ↦ z.2.1 0) = fin1ProjU from rfl,
    quadQApprox_taylorQMatrixSwappedUWErratum_fin1, sub_zero, Real.norm_of_nonneg ht.le,
    norm_zero, hpi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.norm_of_nonneg (sq_nonneg t)] at hle; nlinarith [ht, min_le_right (r / 2) 1]

end TaylorDisadvantagesAndRegularization

end TaylorApproximation

/-! ## Part 5: Integrated End-to-End Section 2–3–5.2 Witness -/

section IntegratedWitness

private abbrev QWitnessIdx := QIdx (Fin 1) (Fin 1) (Fin 1)

private def outerMatQ {ι : Type*} (c : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ c * u i * u j

private lemma outerMatQ_isSymm {ι : Type*} (c : ℝ) (u : ι → ℝ) : (outerMatQ c u).IsSymm := by
  ext i j; simp [outerMatQ, mul_left_comm, mul_comm]

private lemma dotProduct_outerMatQ_mulVec {ι : Type*} [Fintype ι] (c : ℝ) (u q : ι → ℝ) :
    q ⬝ᵥ outerMatQ c u *ᵥ q = c * (u ⬝ᵥ q) ^ 2 := by
  simp only [dotProduct, mulVec, outerMatQ, Matrix.of_apply]
  have h1 : ∀ i : ι, q i * ∑ j : ι, c * u i * u j * q j =
      (c * (u i * q i)) * ∑ j : ι, u j * q j := fun i ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring

private def qVec4 (a b c d : ℝ) : QWitnessIdx → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (Sum.elim (fun _ ↦ c) (fun _ ↦ d))

private lemma qVec4_dot (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    qVec4 a₁ b₁ c₁ d₁ ⬝ᵥ qVec4 a₂ b₂ c₂ d₂ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
  simp [qVec4, dotProduct, add_assoc]

private def affDrift : Fin 1 → ℝ := fun _ ↦ 1
private def affF (x u w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  affineLinearDynamics affDrift 1 1 1 0 0 0 x u w
private def affG (x u _w : Fin 1 → ℝ) : Fin 1 → ℝ := x + u
private def affR0 : Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) (fun _ ↦ 1))
private def affF0 (x u : Fin 1 → ℝ) : ℝ := quadStageCost affR0 0 0 x u
private def affP0 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (fun _ ↦ (3 : ℝ)) (fun _ ↦ 3))
private def affP1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1))
private def affVT (x : Fin 1 → ℝ) : ℝ := quadVApprox affP1 0 x
private def affC (z : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {w | (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2}
private def affQ0 : Matrix QWitnessIdx QWitnessIdx ℝ :=
  affineLinearQMatrix affP1 affR0 affDrift 1 1 1
private def affMGen : Matrix QWitnessIdx QWitnessIdx ℝ :=
  outerMatQ (1 / 4) (qVec4 0 1 1 0) - outerMatQ 1 (qVec4 0 0 0 1)
private def affM0 : Matrix QWitnessIdx QWitnessIdx ℝ := (2 : ℝ) • affMGen
private def affK0 : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ :=
  affineGainMatrix (fun _ ↦ -1) (Matrix.of ![![-(1 / 2 : ℝ)]])
private def affPSeq : ℕ → Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  fun k ↦ if k = 0 then affP0 else affP1

private lemma aff_isWellPosed : IsWellPosed affG affC :=
  (isWellPosed_def affG affC).mpr fun x u Δ _ ↦ ⟨(Δ (affG x u 0), affG x u 0), ⟨rfl, rfl⟩,
    fun ⟨_, _⟩ ⟨hz', hw'⟩ ↦ Prod.ext (hw'.trans (congrArg Δ hz')) hz'⟩

private lemma aff_isMultiplierRelaxation : IsMultiplierRelaxation affG affC 0 0 0 affMGen := by
  refine (isMultiplierRelaxation_def affG affC 0 0 0 affMGen).mpr
    ⟨(outerMatQ_isSymm _ _).sub (outerMatQ_isSymm _ _), fun x u w Δ hΔ hw ↦ ?_⟩
  have hmem : (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (x 0 + u 0) ^ 2 := by rw [hw]; exact hΔ (affG x u w)
  have hq : augQVec (x - 0) (u - 0) (w - 0) = qVec4 1 (x 0) (u 0) (w 0) := by
    ext ((_ | i) | (j | k)) <;> simp [qVec4, sub_zero, Fin.eq_zero]
  rw [hq, affMGen, sub_mulVec, dotProduct_sub, dotProduct_outerMatQ_mulVec,
    dotProduct_outerMatQ_mulVec, qVec4_dot, qVec4_dot]
  simp only [zero_mul, one_mul, zero_add, add_zero]; linarith

private lemma aff_isBackwardLMIFeasible : IsBackwardLMIFeasible affQ0 affM0 affP0 affK0 := by
  have hP1 : affP1.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hR0 : affR0.PosSemidef := PosSemidef.diagonal fun i ↦ by
    rcases i with (_ | i) | i <;> norm_num
  have hQ0 : affQ0.IsSymm := isSymm_affineLinearQMatrix
    (isHermitian_iff_isSymm.mp hP1.isHermitian) (isHermitian_iff_isSymm.mp hR0.isHermitian)
    affDrift 1 1 1
  rw [isBackwardLMIFeasible_def, posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_neg]; congr 1
    refine backwardLMIKernel_isSymm affK0 ?_
    have hM0symm : affM0.IsSymm := by
      simpa [affM0, Matrix.IsSymm] using congrArg ((2 : ℝ) • ·) aff_isMultiplierRelaxation.isSymm.eq
    rw [Matrix.IsSymm, transpose_sub, transpose_add, hQ0.eq, hM0symm.eq,
      (padValueMatrix_isSymm (P := affP0) (isSymm_diagonal _)).eq]
  · simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos]
    let a := v (Sum.inl (Sum.inl ())); let b := v (Sum.inl (Sum.inr 0)); let c := v (Sum.inr 0)
    have hv_split : v = Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ c) := by
      ext ((_ | i) | j) <;> simp [a, b, c, Fin.eq_zero]
    let u₀ := -a - (1 / 2 : ℝ) * b
    let q : QWitnessIdx → ℝ := Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b))
      (Sum.elim (fun _ ↦ u₀) (fun _ ↦ c))
    have hproj : backwardProj affK0 *ᵥ v = q := by
      rw [hv_split, backwardProj_mulVec_sumElim]; congr 1; congr 1; ext i
      simp [affK0, u₀, mulVec, dotProduct, Fintype.sum_sum_type, Fin.eq_zero]; ring
    rw [backwardLMIKernel_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hproj]
    have hQ_val : q ⬝ᵥ affQ0 *ᵥ q =
        (3 / 2 : ℝ) * a ^ 2 + a * b + (3 / 2 : ℝ) * b ^ 2 + b * c + c ^ 2 := by
      dsimp only [q, affQ0]; rw [dotProduct_affineLinearQMatrix_mulVec_sumElim]
      have hR_val : Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ u₀) ⬝ᵥ
          affR0 *ᵥ Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ u₀) = b ^ 2 + u₀ ^ 2 := by
        simp [affR0, dotProduct, mulVec, Fintype.sum_sum_type]; ring
      have hstate : a • affDrift + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ b) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ u₀) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ c) = fun _ ↦ b / 2 + c := by
        ext i; simp [affDrift, u₀, Fin.eq_zero]; ring
      have hP_val : Sum.elim (fun _ ↦ a) (a • affDrift +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ b) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ u₀) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ c)) ⬝ᵥ affP1 *ᵥ
          Sum.elim (fun _ ↦ a) (a • affDrift +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ b) +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ u₀) +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ c)) =
          (1 / 2 : ℝ) * a ^ 2 + (b / 2 + c) ^ 2 := by
        rw [hstate]; simp [affP1, dotProduct, mulVec, Fintype.sum_sum_type]; ring
      rw [hR_val, hP_val]; dsimp only [u₀]; ring
    have hM_val : q ⬝ᵥ affM0 *ᵥ q =
        (1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * a * b + (1 / 8 : ℝ) * b ^ 2 - 2 * c ^ 2 := by
      have hq_eq : q = qVec4 a b u₀ c := rfl
      rw [hq_eq, affM0, affMGen, smul_sub, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_outerMatQ_mulVec,
        dotProduct_outerMatQ_mulVec, qVec4_dot, qVec4_dot]
      dsimp only [u₀]; ring
    have hP0_val : q ⬝ᵥ padValueMatrix affP0 *ᵥ q = 3 * a ^ 2 + 3 * b ^ 2 := by
      simp [q, padValueMatrix_def, affP0, dotProduct, mulVec, Fintype.sum_sum_type]; ring
    have htot : q ⬝ᵥ (affQ0 + affM0 - padValueMatrix affP0) *ᵥ q =
        -((a - b / 4) ^ 2 + (17 / 16 : ℝ) * b ^ 2 + (b / 2 - c) ^ 2) := by
      rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hQ_val, hM_val, hP0_val]; ring
    rw [htot]; by_contra hle; push Not at hle
    have hb : b = 0 := by nlinarith [sq_nonneg (a - b / 4), sq_nonneg (b / 2 - c)]
    rw [hb] at hle
    have ha : a = 0 := by nlinarith [sq_nonneg (0 / 2 - c)]
    have hc : c = 0 := by nlinarith [sq_nonneg (a - 0 / 4)]
    apply hv; rw [hv_split, ha, hb, hc]; ext ((_ | i) | j) <;> simp

/-- End-to-end Section 2–3–5.2 witness on `Fin 1`: constructs an affine plant `f`, quadratic
stage and terminal costs `f₀` and `V_T`, and `Q₀` via `affineLinearQMatrix`, proves
`Q₀.PosSemidef`, and certifies `IsWellPosed`, `IsMultiplierRelaxation`, `IsBackwardLMIFeasible`,
`robustnessDDP_upper_bound_of_mem_conicMultiplierCone`, and `closedLoopCost_le_quadVApprox`. -/
theorem exists_affineLinear_robustDDP_witness_fin_one :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (V_T : (Fin 1 → ℝ) → ℝ)
      (C : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)) (hwp : IsWellPosed g C)
      (R₀ : Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ)
      (M_gen Q₀ M₀ : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (P₀ P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) (K₀ : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ)
      (f_t : Fin 1 → ℝ) (A_t B_u B_w : Matrix (Fin 1) (Fin 1) ℝ),
      f = affineLinearDynamics f_t A_t B_u B_w 0 0 0 ∧ g = (fun x u _ ↦ x + u) ∧
      f₀ = quadStageCost R₀ 0 0 ∧ V_T = quadVApprox P₁ 0 ∧
      C = (fun z ↦ {w | (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2}) ∧
      Q₀ = affineLinearQMatrix P₁ R₀ f_t A_t B_u B_w ∧
      Q₀.PosSemidef ∧ R₀.PosSemidef ∧ P₀.PosDef ∧ P₁.PosDef ∧
      M₀ = (2 : ℝ) • M_gen ∧ M₀ ∈ conicMultiplierCone ({()} : Finset Unit) (fun _ ↦ M_gen) ∧
      M₀ ≠ 0 ∧ K₀ ≠ 0 ∧ f_t ≠ 0 ∧
      IsMultiplierRelaxation g C 0 0 0 M_gen ∧ IsBackwardLMIFeasible Q₀ M₀ P₀ K₀ ∧
      (∀ t ≤ 1, ∀ x : Fin 1 → ℝ,
        let P : ℕ → Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := fun k ↦ if k = 0 then P₀ else P₁
        let π := fun _ ↦ affinePolicy 0 0 K₀
        optimalValue f g f₀ V_T C hwp (1 - t) x ≤ policyValue f g f₀ V_T C hwp π t (1 - t) x ∧
          policyValue f g f₀ V_T C hwp π t (1 - t) x ≤ (quadVApprox (P t) 0 x : EReal)) ∧
      (∀ (Δ : ℕ → admissibleUncertainties C) (x₀ : Fin 1 → ℝ),
        closedLoopCost f g f₀ V_T C hwp (fun _ ↦ affinePolicy 0 0 K₀) Δ 1 x₀ ≤
          quadVApprox P₀ 0 x₀) := by
  have hP0 : affP0.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hP1 : affP1.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hR0 : affR0.PosSemidef := PosSemidef.diagonal fun i ↦ by
    rcases i with (_ | i) | i <;> norm_num
  have hQ0_psd : affQ0.PosSemidef :=
    posSemidef_affineLinearQMatrix hP1.posSemidef hR0 affDrift 1 1 1
  have hM0_mem : affM0 ∈ conicMultiplierCone ({()} : Finset Unit) (fun _ ↦ affMGen) :=
    (mem_conicMultiplierCone_iff ({()} : Finset Unit) (fun _ ↦ affMGen) affM0).mpr
      ⟨fun _ ↦ 2, fun _ _ ↦ by norm_num, by simp [affM0]⟩
  have hM0_ne : affM0 ≠ 0 := fun h0 ↦ by
    simpa [affM0, affMGen, outerMatQ, qVec4] using
      congrFun (congrFun h0 (Sum.inr (Sum.inr 0))) (Sum.inr (Sum.inr 0))
  have hK0_ne : affK0 ≠ 0 := fun h0 ↦ by
    simpa [affK0] using congrFun (congrFun h0 0) (Sum.inr 0)
  have hft_ne : affDrift ≠ 0 := fun h0 ↦ by simpa [affDrift] using congrFun h0 0
  have hVT_le : ∀ x : Fin 1 → ℝ, affVT x ≤ quadVApprox (affPSeq 1) 0 x := fun x ↦ by
    simp [affVT, affPSeq]
  have hQ_le : ∀ t < 1, ∀ x u w : Fin 1 → ℝ,
      affF0 x u + quadVApprox (affPSeq (t + 1)) 0 (affF x u w) ≤
        quadQApprox ((fun _ ↦ affQ0) t) 0 0 0 x u w := fun t ht x u w ↦ by
    obtain rfl : t = 0 := by omega
    exact (quadQApprox_affineLinearDynamics_zero_next_ref
      affP1 affR0 affDrift 1 1 1 0 0 0 x u w).ge
  have hLMI_t : ∀ t < 1, IsBackwardLMIFeasible ((fun _ ↦ affQ0) t) ((fun _ ↦ affM0) t)
      (affPSeq t) ((fun _ ↦ affK0) t) := fun t ht ↦ by
    obtain rfl : t = 0 := by omega
    exact aff_isBackwardLMIFeasible
  refine ⟨affF, affG, affF0, affVT, affC, aff_isWellPosed, affR0, affMGen, affQ0, affM0, affP0,
    affP1, affK0, affDrift, 1, 1, 1, rfl, rfl, rfl, rfl, rfl, rfl, hQ0_psd, hR0, hP0, hP1, rfl,
    hM0_mem, hM0_ne, hK0_ne, hft_ne, aff_isMultiplierRelaxation, aff_isBackwardLMIFeasible, ?_, ?_⟩
  · exact robustnessDDP_upper_bound_of_mem_conicMultiplierCone aff_isWellPosed 1
      (P := affPSeq) (x_ref := fun _ ↦ 0) (u_ref := fun _ ↦ 0) (w_ref := fun _ ↦ 0)
      (Q := fun _ ↦ affQ0) (M := fun _ ↦ affM0) (K := fun _ ↦ affK0)
      hVT_le hQ_le (fun _ _ _ _ ↦ aff_isMultiplierRelaxation) (fun _ _ ↦ hM0_mem) hLMI_t
  · exact closedLoopCost_le_quadVApprox aff_isWellPosed 1
      (P := affPSeq) (x_ref := fun _ ↦ 0) (u_ref := fun _ ↦ 0) (w_ref := fun _ ↦ 0)
      (Q := fun _ ↦ affQ0) (M := fun _ ↦ affM0) (K := fun _ ↦ affK0)
      hVT_le hQ_le (fun _ _ ↦ isMultiplierRelaxation_of_mem_conicMultiplierCone
        (fun _ _ ↦ aff_isMultiplierRelaxation) hM0_mem) hLMI_t

end IntegratedWitness

end

end Papers.arxiv_2205_12632
