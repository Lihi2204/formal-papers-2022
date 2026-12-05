module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl Henrik
   Johansson, "Observer Design for the State Estimation of Epidemic Processes",
   arXiv:2207.11977, https://arxiv.org/abs/2207.11977v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# SIDARTHE-V Epidemic Model Construction and Observer ARI Certificates

This module formalizes the concrete 9-compartment SIDARTHE-V epidemic model and observer gain
matrices, establishes mass conservation, forward invariance, and global well-posedness on the
unit probability simplex, determines the exact Lipschitz constants of the bilinear infection map on
both the unit simplex and the unit hypercube, and certifies the algebraic Riccati inequality (ARI)
for the published observer gains in Lean with standard axioms.

## Main declarations

- **Model parameters and rational/real matrices**:
  `sidartheVαQ`–`sidartheVφQ` (with `sidartheVLambdaQ`), `sidartheVα`–`sidartheVφ` (with
  `sidartheVLambda`), `sidartheVAQ`, `sidartheVA`, `sidartheVGQ`, `sidartheVG`, `sidartheVHQ`,
  `sidartheVH`, `sidartheVCQ`, `sidartheVC`, `sidartheVJQ`, `sidartheVJ`, `sidartheVLQ`,
  `sidartheVL`, `sidartheVKQ`, `sidartheVK`.
- **Vector field, decomposition, invariance, and global well-posedness**:
  `sidartheVF`, `sidartheVRhs`, `sidartheVRhs_eq_matrix`, `sum_sidartheVRhs_eq_zero`,
  `sidartheVRhs_inward`, `sidartheVRhs_lipschitzOn_boxCube`,
  `sidartheVRhs_mem_massSimplex_of_sol`, `existsUnique_sidartheV_simplex_sol_on_Icc`.
- **Lipschitz constants and hypercube discrepancy**:
  `sidartheVF_lipschitzOn_massSimplex`, `erratum_sidartheVF_not_lipschitzOne_on_boxCube`,
  `sidartheVF_lipschitzOn_boxCube`.
- **Algebraic positivity criteria and ARI certificates**:
  `posDef_of_isHermitian_strictDiagDom`, `posDef_of_congruence_of_isUnit`,
  `isUnit_of_unitUpperTriangular`, `sidartheVMQ`, `sidartheVNQ`, `sidartheVM`, `sidartheVN`,
  `sidartheVAriMatrixQ`, `sidartheVAriMatrix`, `sidartheVP₁`, `sidartheVT₁`, `sidartheVP₁_posDef`,
  `neg_sidartheVAriMatrix_one_posDef`, `sidartheVP₅`, `sidartheVT₅`, `sidartheVP₅_posDef`,
  `neg_sidartheVAriMatrix_five_posDef`.

## Source correspondence

- Source preprint: `arXiv-CDC22-25Jul22.tex` (`arXiv:2207.11977`).
- Section 6: SIDARTHE-V ODE `\label{eq:sidarthe-v}` (eq. (24)),
  parameter table, output matrix $C$, nonlinearity $f(Hx)$, and observer gain matrices
  $J \in \mathbb{R}^{9 \times 7}$, $L \in \mathbb{R}^{9 \times 7}$, $K \in \mathbb{R}^{5 \times 7}$.
- Section 5: algebraic Riccati inequality `\label{eq:ari}` (eq. (17))
  and error matrices $M = A - LCA - JC$, $N = I - LC$ in `\label{eq:our_matrices}` (eq. (15)).

## Formalization Notes

- **Erratum 5** (`arXiv:2207.11977v1`, Section 6): Section 6 specifies $\mathcal{X} = [0, 1]^9$
  and states that the Lipschitz constant of $f(Hx) = [\mathrm{SI}, \mathrm{SD}, \mathrm{SA},
  \mathrm{SR}]$ is $\ell = 1$. That bound holds on the probability simplex $\Delta^9$
  (`sidartheVF_lipschitzOn_massSimplex`), whereas on $[0, 1]^9$ the sharp constant is
  $\ell = \sqrt{5}$ (`sidartheVF_lipschitzOn_boxCube`), as witnessed by
  `erratum_sidartheVF_not_lipschitzOne_on_boxCube`. The published matrices $J, L, K$ nonetheless
  remain feasible for the ARI with $\ell^2 = 5$ (`neg_sidartheVAriMatrix_five_posDef`).
-/

@[expose] public section

open Filter Function Matrix Metric Real Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2207_11977

/-! ## Rational and Real Model Parameters -/

section Parameters

/-- Rational infection rate parameter `α = 0.3872`. -/
def sidartheVαQ : ℚ := 3872 / 10000
/-- Rational infection rate parameter `β = 0.0053`. -/
def sidartheVβQ : ℚ := 53 / 10000
/-- Rational infection rate parameter `γ = 0.1485`. -/
def sidartheVγQ : ℚ := 1485 / 10000
/-- Rational infection rate parameter `δ = 0.0050`. -/
def sidartheVδQ : ℚ := 50 / 10000
/-- Rational diagnosis rate parameter `ε = 0.2988`. -/
def sidartheVεQ : ℚ := 2988 / 10000
/-- Rational recognition rate parameter `θ = 0.3700`. -/
def sidartheVθQ : ℚ := 3700 / 10000
/-- Rational symptom onset rate parameter `ζ = 0.0025`. -/
def sidartheVζQ : ℚ := 25 / 10000
/-- Rational symptom onset rate parameter `η = 0.0018`. -/
def sidartheVηQ : ℚ := 18 / 10000
/-- Rational acute progression rate parameter `μ = 0.1200`. -/
def sidartheVμQ : ℚ := 1200 / 10000
/-- Rational acute progression rate parameter `ν = 0.0200`. -/
def sidartheVνQ : ℚ := 200 / 10000
/-- Rational mortality rate parameter `τ₁ = 0.0050`. -/
def sidartheVτ₁Q : ℚ := 50 / 10000
/-- Rational mortality rate parameter `τ₂ = 0.1700`. -/
def sidartheVτ₂Q : ℚ := 1700 / 10000
/-- Rational recovery rate parameter `λ = 0.1128`. -/
def sidartheVLambdaQ : ℚ := 1128 / 10000
/-- Rational recovery rate parameter `ρ = 0.0320`. -/
def sidartheVρQ : ℚ := 320 / 10000
/-- Rational recovery rate parameter `κ = 0.0200`. -/
def sidartheVκQ : ℚ := 200 / 10000
/-- Rational recovery rate parameter `ξ = 0.0120`. -/
def sidartheVξQ : ℚ := 120 / 10000
/-- Rational recovery rate parameter `σ = 0.0240`. -/
def sidartheVσQ : ℚ := 240 / 10000
/-- Rational vaccination rate parameter `φ = 0.0500`. -/
def sidartheVφQ : ℚ := 500 / 10000

/-- Real infection rate parameter `α = 0.3872`. -/
noncomputable def sidartheVα : ℝ := sidartheVαQ
/-- Real infection rate parameter `β = 0.0053`. -/
noncomputable def sidartheVβ : ℝ := sidartheVβQ
/-- Real infection rate parameter `γ = 0.1485`. -/
noncomputable def sidartheVγ : ℝ := sidartheVγQ
/-- Real infection rate parameter `δ = 0.0050`. -/
noncomputable def sidartheVδ : ℝ := sidartheVδQ
/-- Real diagnosis rate parameter `ε = 0.2988`. -/
noncomputable def sidartheVε : ℝ := sidartheVεQ
/-- Real recognition rate parameter `θ = 0.3700`. -/
noncomputable def sidartheVθ : ℝ := sidartheVθQ
/-- Real symptom onset rate parameter `ζ = 0.0025`. -/
noncomputable def sidartheVζ : ℝ := sidartheVζQ
/-- Real symptom onset rate parameter `η = 0.0018`. -/
noncomputable def sidartheVη : ℝ := sidartheVηQ
/-- Real acute progression rate parameter `μ = 0.1200`. -/
noncomputable def sidartheVμ : ℝ := sidartheVμQ
/-- Real acute progression rate parameter `ν = 0.0200`. -/
noncomputable def sidartheVν : ℝ := sidartheVνQ
/-- Real mortality rate parameter `τ₁ = 0.0050`. -/
noncomputable def sidartheVτ₁ : ℝ := sidartheVτ₁Q
/-- Real mortality rate parameter `τ₂ = 0.1700`. -/
noncomputable def sidartheVτ₂ : ℝ := sidartheVτ₂Q
/-- Real recovery rate parameter `λ = 0.1128`. -/
noncomputable def sidartheVLambda : ℝ := sidartheVLambdaQ
/-- Real recovery rate parameter `ρ = 0.0320`. -/
noncomputable def sidartheVρ : ℝ := sidartheVρQ
/-- Real recovery rate parameter `κ = 0.0200`. -/
noncomputable def sidartheVκ : ℝ := sidartheVκQ
/-- Real recovery rate parameter `ξ = 0.0120`. -/
noncomputable def sidartheVξ : ℝ := sidartheVξQ
/-- Real recovery rate parameter `σ = 0.0240`. -/
noncomputable def sidartheVσ : ℝ := sidartheVσQ
/-- Real vaccination rate parameter `φ = 0.0500`. -/
noncomputable def sidartheVφ : ℝ := sidartheVφQ

end Parameters

/-! ## Rational and Real System and Observer Matrices -/

section Matrices

/-- Rational state transition matrix `A ∈ ℚ^{9 × 9}` of the SIDARTHE-V linear part. -/
def sidartheVAQ : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of
    ![ ![-sidartheVφQ, 0, 0, 0, 0, 0, 0, 0, 0]
     , ![0, -(sidartheVεQ + sidartheVζQ + sidartheVLambdaQ), 0, 0, 0, 0, 0, 0, 0]
     , ![0, sidartheVεQ, -(sidartheVηQ + sidartheVρQ), 0, 0, 0, 0, 0, 0]
     , ![0, sidartheVζQ, 0, -(sidartheVθQ + sidartheVμQ + sidartheVκQ), 0, 0, 0, 0, 0]
     , ![0, 0, sidartheVηQ, sidartheVθQ, -(sidartheVνQ + sidartheVξQ + sidartheVτ₁Q),
          0, 0, 0, 0]
     , ![0, 0, 0, sidartheVμQ, sidartheVνQ, -(sidartheVσQ + sidartheVτ₂Q), 0, 0, 0]
     , ![0, sidartheVLambdaQ, sidartheVρQ, sidartheVκQ, sidartheVξQ, sidartheVσQ, 0, 0, 0]
     , ![0, 0, 0, 0, sidartheVτ₁Q, sidartheVτ₂Q, 0, 0, 0]
     , ![sidartheVφQ, 0, 0, 0, 0, 0, 0, 0, 0] ]

/-- Real state transition matrix `A ∈ ℝ^{9 × 9}` of the SIDARTHE-V linear part. -/
noncomputable def sidartheVA : Matrix (Fin 9) (Fin 9) ℝ := sidartheVAQ.map (Rat.castHom ℝ)

/-- Rational nonlinear input distribution matrix `G ∈ ℚ^{9 × 4}`. -/
def sidartheVGQ : Matrix (Fin 9) (Fin 4) ℚ :=
  Matrix.of
    ![ ![-sidartheVαQ, -sidartheVβQ, -sidartheVγQ, -sidartheVδQ]
     , ![sidartheVαQ, sidartheVβQ, sidartheVγQ, sidartheVδQ]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0]
     , ![0, 0, 0, 0] ]

/-- Real nonlinear input distribution matrix `G ∈ ℝ^{9 × 4}`. -/
noncomputable def sidartheVG : Matrix (Fin 9) (Fin 4) ℝ := sidartheVGQ.map (Rat.castHom ℝ)

/-- Rational projection matrix `H = [I₅ | 0_{5 × 4}] ∈ ℚ^{5 × 9}`. -/
def sidartheVHQ : Matrix (Fin 5) (Fin 9) ℚ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Real projection matrix `H = [I₅ | 0_{5 × 4}] ∈ ℝ^{5 × 9}`. -/
noncomputable def sidartheVH : Matrix (Fin 5) (Fin 9) ℝ := sidartheVHQ.map (Rat.castHom ℝ)

/-- Rational measurement matrix `C ∈ ℚ^{7 × 9}`. -/
def sidartheVCQ : Matrix (Fin 7) (Fin 9) ℚ :=
  Matrix.of
    ![ ![0, sidartheVεQ, 0, sidartheVθQ + sidartheVμQ, 0, 0, 0, 0, 0]
     , ![0, 0, 1, 0, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 1, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 1, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 1, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 1]
     , ![1, 1, 1, 1, 1, 1, 1, 1, 1] ]

/-- Real measurement matrix `C ∈ ℝ^{7 × 9}`. -/
noncomputable def sidartheVC : Matrix (Fin 7) (Fin 9) ℝ := sidartheVCQ.map (Rat.castHom ℝ)

/-- Rational observer gain matrix `J ∈ ℚ^{9 × 7}`. -/
def sidartheVJQ : Matrix (Fin 9) (Fin 7) ℚ :=
  Matrix.of
    ![ ![0, 0, 0, 0, 0, 0, 0]
     , ![1041222 / 10000, 0, 0, 0, 0, 0, 0]
     , ![0, 7771 / 10000, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0]
     , ![0, -202 / 10000, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0]
     , ![-404200 / 10000, 0, 0, 0, -11936 / 10000, -11936 / 10000, 11936 / 10000]
     , ![0, 0, 0, 0, 11508 / 10000, 0, 0]
     , ![0, 0, 0, 0, 0, 11508 / 10000, 0] ]

/-- Real observer gain matrix `J ∈ ℝ^{9 × 7}`. -/
noncomputable def sidartheVJ : Matrix (Fin 9) (Fin 7) ℝ := sidartheVJQ.map (Rat.castHom ℝ)

/-- Rational feedforward output-injection matrix `L ∈ ℚ^{9 × 7}`. -/
def sidartheVLQ : Matrix (Fin 9) (Fin 7) ℚ :=
  Matrix.of
    ![ ![-33467 / 10000, -775 / 10000, -14559 / 10000, -20955 / 10000,
          -23914 / 10000, 1190938 / 10000, 0]
     , ![33467 / 10000, -998836 / 10000, -956678 / 10000, -1117653 / 10000,
          -1272438 / 10000, -462617 / 10000, 0]
     , ![0, -97224 / 10000, 0, 0, 0, 0, 0]
     , ![0, -51274 / 10000, -962807 / 10000, 3025176 / 10000, 3563921 / 10000, 0, 0]
     , ![0, -22362 / 10000, -297965 / 10000, 0, 0, 0, 0]
     , ![0, -1708 / 10000, -32065 / 10000, -49320 / 10000, 0, 0, 0]
     , ![0, 367216 / 10000, 442257 / 10000, 190293 / 10000,
          148359 / 10000, -1278999 / 10000, 0]
     , ![0, 0, 0, 0, 1, 0, 0]
     , ![0, 0, 0, 0, 0, 1, 0] ]

/-- Real feedforward output-injection matrix `L ∈ ℝ^{9 × 7}`. -/
noncomputable def sidartheVL : Matrix (Fin 9) (Fin 7) ℝ := sidartheVLQ.map (Rat.castHom ℝ)

/-- Rational nonlinearity innovation gain matrix `K ∈ ℚ^{5 × 7}`. -/
def sidartheVKQ : Matrix (Fin 5) (Fin 7) ℚ :=
  Matrix.of
    ![ ![-9283 / 10000, -3876 / 10000, -3876 / 10000, -3876 / 10000,
          -3876 / 10000, -3876 / 10000, 3876 / 10000]
     , ![4916 / 10000, -1103 / 10000, -1103 / 10000, -1103 / 10000,
          -1103 / 10000, -1103 / 10000, 1103 / 10000]
     , ![0, 8329 / 10000, 0, 0, 0, 0, 0]
     , ![14001 / 10000, 672 / 10000, 672 / 10000, 672 / 10000,
          672 / 10000, 672 / 10000, -672 / 10000]
     , ![0, 0, 8329 / 10000, 0, 0, 0, 0] ]

/-- Real nonlinearity innovation gain matrix `K ∈ ℝ^{5 × 7}`. -/
noncomputable def sidartheVK : Matrix (Fin 5) (Fin 7) ℝ := sidartheVKQ.map (Rat.castHom ℝ)

/-- Defining equality for `sidartheVH`. -/
theorem sidartheVH_def : sidartheVH = sidartheVHQ.map (Rat.castHom ℝ) := rfl

/-- Coordinatewise action of `sidartheVH.toEuclideanLin`: extracts the first five coordinates. -/
@[simp, grind =]
theorem sidartheVH_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 9)) (i : Fin 5) :
    sidartheVH.toEuclideanLin x i = x (Fin.castAdd 4 i) := by
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  simp only [sidartheVH, sidartheVHQ, Matrix.map_apply, Matrix.of_apply, apply_ite,
    map_one, map_zero]
  rw [Finset.sum_eq_single (Fin.castAdd 4 i)]
  · simp
  · intro j _ hne
    have hnat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext (by simpa using h.symm))
    simp [hnat]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

end Matrices

/-! ## ODE Vector Field, Matrix Decomposition, Mass Conservation, and Invariance -/

section VectorField

/-- Nonlinear infection monomial map `f(z) = [z₀ z₁, z₀ z₂, z₀ z₃, z₀ z₄]ᵀ` on `ℝ⁵`. -/
def sidartheVF (z : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z 0 * z 1, z 0 * z 2, z 0 * z 3, z 0 * z 4]

/-- Defining equality for `sidartheVF`. -/
theorem sidartheVF_def (z : EuclideanSpace ℝ (Fin 5)) :
    sidartheVF z = WithLp.toLp 2 ![z 0 * z 1, z 0 * z 2, z 0 * z 3, z 0 * z 4] := rfl

/-- Coordinatewise evaluation of `sidartheVF`. -/
@[simp, grind =]
theorem sidartheVF_apply (z : EuclideanSpace ℝ (Fin 5)) (i : Fin 4) :
    sidartheVF z i = z 0 * z i.succ := by
  fin_cases i <;> rfl

/-- Right-hand side vector field of the 9-compartment SIDARTHE-V epidemic ODE. -/
noncomputable def sidartheVRhs (x : EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2
    ![ -x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
         sidartheVφ * x 0
     , x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
         (sidartheVε + sidartheVζ + sidartheVLambda) * x 1
     , sidartheVε * x 1 - (sidartheVη + sidartheVρ) * x 2
     , sidartheVζ * x 1 - (sidartheVθ + sidartheVμ + sidartheVκ) * x 3
     , sidartheVη * x 2 + sidartheVθ * x 3 - (sidartheVν + sidartheVξ + sidartheVτ₁) * x 4
     , sidartheVμ * x 3 + sidartheVν * x 4 - (sidartheVσ + sidartheVτ₂) * x 5
     , sidartheVLambda * x 1 + sidartheVρ * x 2 + sidartheVκ * x 3 +
         sidartheVξ * x 4 + sidartheVσ * x 5
     , sidartheVτ₁ * x 4 + sidartheVτ₂ * x 5
     , sidartheVφ * x 0 ]

/-- Defining equality for `sidartheVRhs`. -/
theorem sidartheVRhs_def (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x = WithLp.toLp 2
      ![ -x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
           sidartheVφ * x 0
       , x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
           (sidartheVε + sidartheVζ + sidartheVLambda) * x 1
       , sidartheVε * x 1 - (sidartheVη + sidartheVρ) * x 2
       , sidartheVζ * x 1 - (sidartheVθ + sidartheVμ + sidartheVκ) * x 3
       , sidartheVη * x 2 + sidartheVθ * x 3 - (sidartheVν + sidartheVξ + sidartheVτ₁) * x 4
       , sidartheVμ * x 3 + sidartheVν * x 4 - (sidartheVσ + sidartheVτ₂) * x 5
       , sidartheVLambda * x 1 + sidartheVρ * x 2 + sidartheVκ * x 3 +
           sidartheVξ * x 4 + sidartheVσ * x 5
       , sidartheVτ₁ * x 4 + sidartheVτ₂ * x 5
       , sidartheVφ * x 0 ] := rfl

@[simp, grind =] theorem sidartheVRhs_apply_0 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 0 =
      -x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
        sidartheVφ * x 0 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_1 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 1 =
      x 0 * (sidartheVα * x 1 + sidartheVβ * x 2 + sidartheVγ * x 3 + sidartheVδ * x 4) -
        (sidartheVε + sidartheVζ + sidartheVLambda) * x 1 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_2 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 2 = sidartheVε * x 1 - (sidartheVη + sidartheVρ) * x 2 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_3 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 3 = sidartheVζ * x 1 - (sidartheVθ + sidartheVμ + sidartheVκ) * x 3 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_4 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 4 =
      sidartheVη * x 2 + sidartheVθ * x 3 - (sidartheVν + sidartheVξ + sidartheVτ₁) * x 4 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_5 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 5 =
      sidartheVμ * x 3 + sidartheVν * x 4 - (sidartheVσ + sidartheVτ₂) * x 5 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_6 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 6 = sidartheVLambda * x 1 + sidartheVρ * x 2 + sidartheVκ * x 3 +
      sidartheVξ * x 4 + sidartheVσ * x 5 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_7 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 7 = sidartheVτ₁ * x 4 + sidartheVτ₂ * x 5 := rfl
@[simp, grind =] theorem sidartheVRhs_apply_8 (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x 8 = sidartheVφ * x 0 := rfl

/-- Matrix-nonlinearity decomposition `sidartheVRhs x = A x + G f(H x)`. -/
theorem sidartheVRhs_eq_matrix (x : EuclideanSpace ℝ (Fin 9)) :
    sidartheVRhs x =
      sidartheVA.toEuclideanLin x +
        sidartheVG.toEuclideanLin (sidartheVF (sidartheVH.toEuclideanLin x)) := by
  suffices h : ∀ i : Fin 9, sidartheVRhs x i =
      (sidartheVA.toEuclideanLin x +
        sidartheVG.toEuclideanLin (sidartheVF (sidartheVH.toEuclideanLin x))) i from
    PiLp.ext h
  have hs0 {n : ℕ} : Fin.succ (0 : Fin (n + 1)) = 1 := rfl
  have hs1 {n : ℕ} : Fin.succ (1 : Fin (n + 2)) = 2 := rfl
  have hs2 {n : ℕ} : Fin.succ (2 : Fin (n + 3)) = 3 := rfl
  have hs3 {n : ℕ} : Fin.succ (3 : Fin (n + 4)) = 4 := rfl
  have hs4 {n : ℕ} : Fin.succ (4 : Fin (n + 5)) = 5 := rfl
  have hs5 {n : ℕ} : Fin.succ (5 : Fin (n + 6)) = 6 := rfl
  have hs6 {n : ℕ} : Fin.succ (6 : Fin (n + 7)) = 7 := rfl
  have hs7 : Fin.succ (7 : Fin 8) = 8 := rfl
  have hc0 : (Fin.castAdd 4 0 : Fin 9) = 0 := rfl
  have hc1 : (Fin.castAdd 4 1 : Fin 9) = 1 := rfl
  have hc2 : (Fin.castAdd 4 2 : Fin 9) = 2 := rfl
  have hc3 : (Fin.castAdd 4 3 : Fin 9) = 3 := rfl
  have hc4 : (Fin.castAdd 4 4 : Fin 9) = 4 := rfl
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [PiLp.add_apply, Matrix.toLpLin_apply (M := sidartheVA),
      Matrix.toLpLin_apply (M := sidartheVG)]
     simp only [PiLp.toLp_apply, Matrix.mulVec, dotProduct, sidartheVF_apply,
       sidartheVH_toEuclideanLin_apply, sidartheVA, sidartheVG, Matrix.map_apply, Rat.coe_castHom,
       Fin.sum_univ_succ, Fin.sum_univ_zero, sidartheVRhs, sidartheVAQ, sidartheVGQ, sidartheVα,
       sidartheVβ, sidartheVγ, sidartheVδ, sidartheVε, sidartheVθ, sidartheVζ, sidartheVη,
       sidartheVμ, sidartheVν, sidartheVτ₁, sidartheVτ₂, sidartheVLambda, sidartheVρ, sidartheVκ,
       sidartheVξ, sidartheVσ, sidartheVφ, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_succ, Rat.cast_neg, Rat.cast_add, Rat.cast_zero]
     simp only [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hc0, hc1, hc2, hc3, hc4]
     ring)

/-- The SIDARTHE-V vector field conserves total population mass across all nine compartments. -/
theorem sum_sidartheVRhs_eq_zero (x : EuclideanSpace ℝ (Fin 9)) :
    ∑ i, sidartheVRhs x i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change sidartheVRhs x 0 + (sidartheVRhs x 1 + (sidartheVRhs x 2 + (sidartheVRhs x 3 +
    (sidartheVRhs x 4 + (sidartheVRhs x 5 + (sidartheVRhs x 6 + (sidartheVRhs x 7 +
      (sidartheVRhs x 8 + 0)))))))) = 0
  simp only [sidartheVRhs_apply_0, sidartheVRhs_apply_1, sidartheVRhs_apply_2,
    sidartheVRhs_apply_3, sidartheVRhs_apply_4, sidartheVRhs_apply_5, sidartheVRhs_apply_6,
    sidartheVRhs_apply_7, sidartheVRhs_apply_8]
  ring

/-- The SIDARTHE-V vector field points inward on all boundary faces of the nonnegative orthant. -/
theorem sidartheVRhs_inward :
    ∀ x ∈ ODE.nonnegOrthant (Fin 9), ∀ i, x i = 0 → 0 ≤ sidartheVRhs x i := by
  intro x hx i hxi
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  have h5 := hx 5
  have hα : 0 ≤ sidartheVα := by unfold sidartheVα sidartheVαQ; norm_num
  have hβ : 0 ≤ sidartheVβ := by unfold sidartheVβ sidartheVβQ; norm_num
  have hγ : 0 ≤ sidartheVγ := by unfold sidartheVγ sidartheVγQ; norm_num
  have hδ : 0 ≤ sidartheVδ := by unfold sidartheVδ sidartheVδQ; norm_num
  have hε : 0 ≤ sidartheVε := by unfold sidartheVε sidartheVεQ; norm_num
  have hθ : 0 ≤ sidartheVθ := by unfold sidartheVθ sidartheVθQ; norm_num
  have hζ : 0 ≤ sidartheVζ := by unfold sidartheVζ sidartheVζQ; norm_num
  have hη : 0 ≤ sidartheVη := by unfold sidartheVη sidartheVηQ; norm_num
  have hμ : 0 ≤ sidartheVμ := by unfold sidartheVμ sidartheVμQ; norm_num
  have hν : 0 ≤ sidartheVν := by unfold sidartheVν sidartheVνQ; norm_num
  have hτ₁ : 0 ≤ sidartheVτ₁ := by unfold sidartheVτ₁ sidartheVτ₁Q; norm_num
  have hτ₂ : 0 ≤ sidartheVτ₂ := by unfold sidartheVτ₂ sidartheVτ₂Q; norm_num
  have hLam : 0 ≤ sidartheVLambda := by unfold sidartheVLambda sidartheVLambdaQ; norm_num
  have hρ : 0 ≤ sidartheVρ := by unfold sidartheVρ sidartheVρQ; norm_num
  have hκ : 0 ≤ sidartheVκ := by unfold sidartheVκ sidartheVκQ; norm_num
  have hξ : 0 ≤ sidartheVξ := by unfold sidartheVξ sidartheVξQ; norm_num
  have hσ : 0 ≤ sidartheVσ := by unfold sidartheVσ sidartheVσQ; norm_num
  have hφ : 0 ≤ sidartheVφ := by unfold sidartheVφ sidartheVφQ; norm_num
  fin_cases i
  · change x 0 = 0 at hxi; change 0 ≤ sidartheVRhs x 0; rw [sidartheVRhs_apply_0, hxi]; simp
  · change x 1 = 0 at hxi; change 0 ≤ sidartheVRhs x 1; rw [sidartheVRhs_apply_1, hxi]
    simp only [mul_zero, zero_add, sub_zero]; positivity
  · change x 2 = 0 at hxi; change 0 ≤ sidartheVRhs x 2; rw [sidartheVRhs_apply_2, hxi]
    simp only [mul_zero, sub_zero]; positivity
  · change x 3 = 0 at hxi; change 0 ≤ sidartheVRhs x 3; rw [sidartheVRhs_apply_3, hxi]
    simp only [mul_zero, sub_zero]; positivity
  · change x 4 = 0 at hxi; change 0 ≤ sidartheVRhs x 4; rw [sidartheVRhs_apply_4, hxi]
    simp only [mul_zero, sub_zero]; positivity
  · change x 5 = 0 at hxi; change 0 ≤ sidartheVRhs x 5; rw [sidartheVRhs_apply_5, hxi]
    simp only [mul_zero, sub_zero]; positivity
  · change 0 ≤ sidartheVRhs x 6; rw [sidartheVRhs_apply_6]; positivity
  · change 0 ≤ sidartheVRhs x 7; rw [sidartheVRhs_apply_7]; positivity
  · change 0 ≤ sidartheVRhs x 8; rw [sidartheVRhs_apply_8]; positivity

end VectorField

/-! ## Exact Lipschitz Bounds for `sidartheVF` and `sidartheVRhs` -/

section LipschitzBounds

/-- Quadratic midpoint identity: `‖f(z) - f(ẑ)‖^2 ≤ ‖(z + ẑ) / 2‖^2 * ‖z - ẑ‖^2` for all
`z, ẑ ∈ ℝ⁵`. -/
private lemma norm_sq_sidartheVF_sub_le (z zhat : EuclideanSpace ℝ (Fin 5)) :
    ‖sidartheVF z - sidartheVF zhat‖ ^ 2 ≤
      ‖(1 / 2 : ℝ) • (z + zhat)‖ ^ 2 * ‖z - zhat‖ ^ 2 := by
  let m : EuclideanSpace ℝ (Fin 5) := (1 / 2 : ℝ) • (z + zhat)
  let d : EuclideanSpace ℝ (Fin 5) := z - zhat
  have hdiff (i : Fin 4) :
      (sidartheVF z - sidartheVF zhat) i = m 0 * d i.succ + m i.succ * d 0 := by
    simp only [PiLp.sub_apply, sidartheVF_apply, m, d, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
    ring
  have hcs : (∑ i : Fin 4, m i.succ * d i.succ) ^ 2 ≤
      (∑ i : Fin 4, m i.succ ^ 2) * (∑ i : Fin 4, d i.succ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 4 ↦ m i.succ) (fun i : Fin 4 ↦ d i.succ)
  have hsq_m : ‖m‖ ^ 2 = m 0 ^ 2 + ∑ i : Fin 4, m i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hsq_d : ‖d‖ ^ 2 = d 0 ^ 2 + ∑ i : Fin 4, d i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [hdiff, add_sq, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin 4, (m 0 * d i.succ) ^ 2 = m 0 ^ 2 * ∑ i : Fin 4, d i.succ ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
  have h2 : ∑ i : Fin 4, 2 * (m 0 * d i.succ) * (m i.succ * d 0) =
      2 * (m 0 * d 0) * ∑ i : Fin 4, m i.succ * d i.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : ∑ i : Fin 4, (m i.succ * d 0) ^ 2 = d 0 ^ 2 * ∑ i : Fin 4, m i.succ ^ 2 := by
    simp only [mul_pow, mul_comm _ (d 0 ^ 2), ← Finset.mul_sum]
  rw [h1, h2, h3, hsq_m, hsq_d]
  nlinarith [sq_nonneg (m 0 * d 0 - ∑ i : Fin 4, m i.succ * d i.succ)]

/-- `‖H v‖ ≤ ‖v‖` for `H = [I₅ | 0_{5 × 4}]`. -/
private lemma norm_sidartheVH_le (v : EuclideanSpace ℝ (Fin 9)) :
    ‖sidartheVH.toEuclideanLin v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [sidartheVH_toEuclideanLin_apply]
  have hinj : Function.Injective (Fin.castAdd 4 : Fin 5 → Fin 9) := Fin.castAdd_injective 5 4
  calc ∑ i : Fin 5, v (Fin.castAdd 4 i) ^ 2
    _ = ∑ j ∈ Finset.univ.image (Fin.castAdd 4), v j ^ 2 :=
        (Finset.sum_image (f := fun j ↦ v j ^ 2) fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ j : Fin 9, v j ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Frobenius norm bound for linear maps induced by real matrices. -/
private lemma norm_toEuclideanLin_le_of_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∑ i, ∑ j, M i j ^ 2 ≤ C ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hrow (i : Fin m) : (M.toEuclideanLin v i) ^ 2 ≤ (∑ j, M i j ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j, M i j * v j) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)
  calc ∑ i : Fin m, (M.toEuclideanLin v i) ^ 2
    _ ≤ ∑ i : Fin m, (∑ j, M i j ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i, ∑ j, M i j ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ C ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)

/-- On the unit mass simplex `ODE.massSimplex (Fin 9) 1`, the nonlinearity `sidartheVF ∘ H`
satisfies the Lipschitz bound with constant `ℓ = 1`. -/
theorem sidartheVF_lipschitzOn_massSimplex :
    ∀ x ∈ ODE.massSimplex (Fin 9) 1, ∀ xhat ∈ ODE.massSimplex (Fin 9) 1,
      ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ ≤
        1 * ‖sidartheVH.toEuclideanLin (x - xhat)‖ := by
  intro x hx xhat hxhat
  have hsub : sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat =
      sidartheVH.toEuclideanLin (x - xhat) := (map_sub _ _ _).symm
  rw [← hsub, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hm_norm :
      ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)‖ ^ 2 ≤
        1 := by
    set m := (1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)
    have hm_nonneg : ∀ i : Fin 5, 0 ≤ m i := fun i ↦ by
      simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sidartheVH_toEuclideanLin_apply]
      linarith [hx.1 (Fin.castAdd 4 i), hxhat.1 (Fin.castAdd 4 i)]
    have hm_sum_le : ∑ i : Fin 5, m i ≤ 1 := by
      have hsum_part (y : EuclideanSpace ℝ (Fin 9)) (hy : y ∈ ODE.massSimplex (Fin 9) 1) :
          ∑ i : Fin 5, y (Fin.castAdd 4 i) ≤ 1 := by
        have hinj : Function.Injective (Fin.castAdd 4 : Fin 5 → Fin 9) := Fin.castAdd_injective 5 4
        calc ∑ i : Fin 5, y (Fin.castAdd 4 i)
          _ = ∑ j ∈ Finset.univ.image (Fin.castAdd 4), y j :=
              (Finset.sum_image (f := fun j ↦ y j) fun _ _ _ _ h ↦ hinj h).symm
          _ ≤ ∑ j : Fin 9, y j := Finset.sum_le_univ_sum_of_nonneg hy.1
          _ = 1 := hy.2
      simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sidartheVH_toEuclideanLin_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hsum_part x hx, hsum_part xhat hxhat]
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 5, m i ^ 2
      _ ≤ ∑ i : Fin 5, m i * ∑ j : Fin 5, m j := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hm_nonneg j) (Finset.mem_univ i)) (hm_nonneg i)
      _ = (∑ i : Fin 5, m i) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ 1 ^ 2 := by
          gcongr
          exact Finset.sum_nonneg fun i _ ↦ hm_nonneg i
      _ = 1 := one_pow 2
  calc ‖sidartheVF (sidartheVH.toEuclideanLin x) -
        sidartheVF (sidartheVH.toEuclideanLin xhat)‖ ^ 2
    _ ≤ ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)‖ ^ 2 *
          ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖ ^ 2 :=
        norm_sq_sidartheVF_sub_le _ _
    _ ≤ 1 * ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm_norm (sq_nonneg _)
    _ = ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖ ^ 2 := one_mul _

/-- Counterexample on `ODE.boxCube (Fin 9) 0 1` showing that `sidartheVF ∘ H` does not have
Lipschitz constant `1` on `[0, 1]⁹`: `x = (1,1,1,1,1,0,0,0,0)` and `x̂ = (0,1,1,1,1,0,0,0,0)`
satisfy `‖f(Hx) - f(Hx̂)‖ = 2 > 1 = 1 * ‖H(x - x̂)‖`. -/
theorem erratum_sidartheVF_not_lipschitzOne_on_boxCube :
    ∃ x ∈ ODE.boxCube (Fin 9) 0 1, ∃ xhat ∈ ODE.boxCube (Fin 9) 0 1,
      ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ = 2 ∧
      ‖sidartheVH.toEuclideanLin (x - xhat)‖ = 1 ∧
      1 * ‖sidartheVH.toEuclideanLin (x - xhat)‖ <
        ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ := by
  let x : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![1, 1, 1, 1, 1, 0, 0, 0, 0]
  let xhat : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![0, 1, 1, 1, 1, 0, 0, 0, 0]
  have hx : x ∈ ODE.boxCube (Fin 9) 0 1 := fun i ↦ by fin_cases i <;> simp [x]
  have hxhat : xhat ∈ ODE.boxCube (Fin 9) 0 1 := fun i ↦ by fin_cases i <;> simp [xhat]
  have hnorm_f :
      ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four]
    simp only [PiLp.sub_apply, sidartheVF_apply, sidartheVH_toEuclideanLin_apply]
    norm_num [x, xhat]
  have hnorm_H : ‖sidartheVH.toEuclideanLin (x - xhat)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_five]
    simp only [sidartheVH_toEuclideanLin_apply, PiLp.sub_apply]
    norm_num [x, xhat]
  exact ⟨x, hx, xhat, hxhat, hnorm_f, hnorm_H, by linarith⟩

/-- General Lipschitz bound for `sidartheVF ∘ H` on the symmetric hypercube
`ODE.boxCube (Fin 9) (-R) R`. -/
private lemma sidartheVF_lipschitzOn_symmCube {R : ℝ} (hR : 0 ≤ R) :
    ∀ x ∈ ODE.boxCube (Fin 9) (-R) R, ∀ xhat ∈ ODE.boxCube (Fin 9) (-R) R,
      ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ ≤
        (Real.sqrt 5 * R) * ‖sidartheVH.toEuclideanLin (x - xhat)‖ := by
  intro x hx xhat hxhat
  have hsub : sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat =
      sidartheVH.toEuclideanLin (x - xhat) := (map_sub _ _ _).symm
  rw [← hsub, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hm_norm :
      ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)‖ ^ 2 ≤
        5 * R ^ 2 := by
    set m := (1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)
    rw [EuclideanSpace.real_norm_sq_eq]
    have hentry (i : Fin 5) : m i ^ 2 ≤ R ^ 2 := by
      have hxi := hx (Fin.castAdd 4 i)
      have hxhati := hxhat (Fin.castAdd 4 i)
      have hmi : -R ≤ m i ∧ m i ≤ R := by
        simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sidartheVH_toEuclideanLin_apply]
        constructor <;> linarith
      exact sq_le_sq' hmi.1 hmi.2
    calc ∑ i : Fin 5, m i ^ 2
      _ ≤ ∑ _i : Fin 5, R ^ 2 := Finset.sum_le_sum fun i _ ↦ hentry i
      _ = 5 * R ^ 2 := by simp
  calc ‖sidartheVF (sidartheVH.toEuclideanLin x) -
        sidartheVF (sidartheVH.toEuclideanLin xhat)‖ ^ 2
    _ ≤ ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin x + sidartheVH.toEuclideanLin xhat)‖ ^ 2 *
          ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖ ^ 2 :=
        norm_sq_sidartheVF_sub_le _ _
    _ ≤ (5 * R ^ 2) * ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm_norm (sq_nonneg _)
    _ = ((Real.sqrt 5 * R) *
          ‖sidartheVH.toEuclideanLin x - sidartheVH.toEuclideanLin xhat‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- On the unit hypercube `ODE.boxCube (Fin 9) 0 1`, `sidartheVF ∘ H` has exact Lipschitz constant
`√5`. -/
theorem sidartheVF_lipschitzOn_boxCube :
    ∀ x ∈ ODE.boxCube (Fin 9) 0 1, ∀ xhat ∈ ODE.boxCube (Fin 9) 0 1,
      ‖sidartheVF (sidartheVH.toEuclideanLin x) -
          sidartheVF (sidartheVH.toEuclideanLin xhat)‖ ≤
        Real.sqrt 5 * ‖sidartheVH.toEuclideanLin (x - xhat)‖ := by
  intro x hx xhat hxhat
  have hsub1 : ODE.boxCube (Fin 9) 0 1 ⊆ ODE.boxCube (Fin 9) (-1) 1 :=
    fun y hy i ↦ ⟨by linarith [(hy i).1], (hy i).2⟩
  simpa only [mul_one] using
    sidartheVF_lipschitzOn_symmCube zero_le_one x (hsub1 hx) xhat (hsub1 hxhat)

private def sidartheVAZ : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![-500, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -4141, 0, 0, 0, 0, 0, 0, 0]
     , ![0, 2988, -338, 0, 0, 0, 0, 0, 0], ![0, 25, 0, -5100, 0, 0, 0, 0, 0]
     , ![0, 0, 18, 3700, -370, 0, 0, 0, 0], ![0, 0, 0, 1200, 200, -1940, 0, 0, 0]
     , ![0, 1128, 320, 200, 120, 240, 0, 0, 0], ![0, 0, 0, 0, 50, 1700, 0, 0, 0]
     , ![500, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def sidartheVGZ : Matrix (Fin 9) (Fin 4) ℤ :=
  Matrix.of
    ![ ![-3872, -53, -1485, -50], ![3872, 53, 1485, 50]
     , ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]
     , ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0] ]

private lemma sidartheVAQ_eq_int :
    sidartheVAQ = ((1 / 10000 : ℚ) • sidartheVAZ.map (Int.castRingHom ℚ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sidartheVAQ, sidartheVAZ, sidartheVεQ, sidartheVζQ, sidartheVLambdaQ,
      sidartheVηQ, sidartheVρQ, sidartheVθQ, sidartheVμQ, sidartheVκQ, sidartheVνQ,
      sidartheVξQ, sidartheVτ₁Q, sidartheVσQ, sidartheVτ₂Q, sidartheVφQ]

private lemma sidartheVGQ_eq_int :
    sidartheVGQ = ((1 / 10000 : ℚ) • sidartheVGZ.map (Int.castRingHom ℚ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sidartheVGQ, sidartheVGZ, sidartheVαQ, sidartheVβQ, sidartheVγQ, sidartheVδQ]

/-- Frobenius norm squares of `sidartheVA` and `sidartheVG` are at most `1`. -/
private lemma sidartheVA_sum_sq_le_one :
    ∑ i : Fin 9, ∑ j : Fin 9, sidartheVA i j ^ 2 ≤ 1 := by
  have hZ : ∑ i : Fin 9, ∑ j : Fin 9, sidartheVAZ i j ^ 2 ≤ 10000 ^ 2 := by decide
  have hZR : (∑ i : Fin 9, ∑ j : Fin 9, (sidartheVAZ i j : ℝ) ^ 2) ≤ (10000 : ℝ) ^ 2 := by
    exact_mod_cast hZ
  have hA : sidartheVA = ((1 / 10000 : ℝ) • sidartheVAZ.map (Int.castRingHom ℝ)) := by
    rw [sidartheVA, sidartheVAQ_eq_int]
    ext i j; simp
  rw [hA]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast, mul_pow,
    ← Finset.mul_sum]
  nlinarith

private lemma sidartheVG_sum_sq_le_one :
    ∑ i : Fin 9, ∑ j : Fin 4, sidartheVG i j ^ 2 ≤ 1 := by
  have hZ : ∑ i : Fin 9, ∑ j : Fin 4, sidartheVGZ i j ^ 2 ≤ 10000 ^ 2 := by decide
  have hZR : (∑ i : Fin 9, ∑ j : Fin 4, (sidartheVGZ i j : ℝ) ^ 2) ≤ (10000 : ℝ) ^ 2 := by
    exact_mod_cast hZ
  have hG : sidartheVG = ((1 / 10000 : ℝ) • sidartheVGZ.map (Int.castRingHom ℝ)) := by
    rw [sidartheVG, sidartheVGQ_eq_int]
    ext i j; simp
  rw [hG]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast, mul_pow,
    ← Finset.mul_sum]
  nlinarith

/-- Explicit Lipschitz bound for `sidartheVRhs` on any symmetric cube
`ODE.boxCube (Fin 9) (-R) R`. -/
private lemma sidartheVRhs_lipschitzOn_symmCube {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨1 + 3 * R, by positivity⟩ sidartheVRhs (ODE.boxCube (Fin 9) (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx xhat hxhat ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, sidartheVRhs_eq_matrix x, sidartheVRhs_eq_matrix xhat]
  have hlin : sidartheVA.toEuclideanLin x +
      sidartheVG.toEuclideanLin (sidartheVF (sidartheVH.toEuclideanLin x)) -
      (sidartheVA.toEuclideanLin xhat +
        sidartheVG.toEuclideanLin (sidartheVF (sidartheVH.toEuclideanLin xhat))) =
      sidartheVA.toEuclideanLin (x - xhat) +
        sidartheVG.toEuclideanLin
          (sidartheVF (sidartheVH.toEuclideanLin x) -
            sidartheVF (sidartheVH.toEuclideanLin xhat)) := by
    simp only [map_sub]; abel
  rw [hlin]
  have hA : ‖sidartheVA.toEuclideanLin (x - xhat)‖ ≤ 1 * ‖x - xhat‖ :=
    norm_toEuclideanLin_le_of_sum_sq sidartheVA zero_le_one
      (by simpa using sidartheVA_sum_sq_le_one) (x - xhat)
  have hG : ‖sidartheVG.toEuclideanLin
      (sidartheVF (sidartheVH.toEuclideanLin x) -
        sidartheVF (sidartheVH.toEuclideanLin xhat))‖ ≤
      1 * ‖sidartheVF (sidartheVH.toEuclideanLin x) -
        sidartheVF (sidartheVH.toEuclideanLin xhat)‖ :=
    norm_toEuclideanLin_le_of_sum_sq sidartheVG zero_le_one
      (by simpa using sidartheVG_sum_sq_le_one) _
  have hF := sidartheVF_lipschitzOn_symmCube hR x hx xhat hxhat
  have hsqrt5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hH := norm_sidartheVH_le (x - xhat)
  have hGF : ‖sidartheVG.toEuclideanLin
      (sidartheVF (sidartheVH.toEuclideanLin x) -
        sidartheVF (sidartheVH.toEuclideanLin xhat))‖ ≤ (3 * R) * ‖x - xhat‖ := by
    calc _ ≤ 1 * ‖sidartheVF (sidartheVH.toEuclideanLin x) -
              sidartheVF (sidartheVH.toEuclideanLin xhat)‖ := hG
      _ ≤ 1 * ((Real.sqrt 5 * R) * ‖sidartheVH.toEuclideanLin (x - xhat)‖) :=
          mul_le_mul_of_nonneg_left hF zero_le_one
      _ ≤ 1 * ((3 * R) * ‖x - xhat‖) := by gcongr
      _ = (3 * R) * ‖x - xhat‖ := one_mul _
  calc ‖sidartheVA.toEuclideanLin (x - xhat) +
        sidartheVG.toEuclideanLin
          (sidartheVF (sidartheVH.toEuclideanLin x) -
            sidartheVF (sidartheVH.toEuclideanLin xhat))‖
    _ ≤ ‖sidartheVA.toEuclideanLin (x - xhat)‖ +
        ‖sidartheVG.toEuclideanLin
          (sidartheVF (sidartheVH.toEuclideanLin x) -
            sidartheVF (sidartheVH.toEuclideanLin xhat))‖ := norm_add_le _ _
    _ ≤ 1 * ‖x - xhat‖ + (3 * R) * ‖x - xhat‖ := add_le_add hA hGF
    _ = (1 + 3 * R) * ‖x - xhat‖ := by ring

/-- `sidartheVRhs` is `4`-Lipschitz on the unit hypercube `ODE.boxCube (Fin 9) 0 1`. -/
theorem sidartheVRhs_lipschitzOn_boxCube :
    LipschitzOnWith 4 sidartheVRhs (ODE.boxCube (Fin 9) 0 1) := by
  have hL := sidartheVRhs_lipschitzOn_symmCube zero_le_one
  have hsub : ODE.boxCube (Fin 9) 0 1 ⊆ ODE.boxCube (Fin 9) (-1) 1 :=
    fun y hy i ↦ ⟨by linarith [(hy i).1], (hy i).2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h := hL.dist_le_mul _ (hsub hx) _ (hsub hy)
  refine h.trans_eq ?_
  change (1 + 3 * (1 : ℝ)) * dist x y = (4 : ℝ) * dist x y
  ring

/-- Every solution of the SIDARTHE-V ODE starting in `ODE.massSimplex (Fin 9) 1` remains in
`ODE.massSimplex (Fin 9) 1` on `[a, b]`. -/
theorem sidartheVRhs_mem_massSimplex_of_sol {a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 9)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (sidartheVRhs (x t)) t)
    (hxa : x a ∈ ODE.massSimplex (Fin 9) 1) :
    ∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin 9) 1 := by
  by_cases hab : a ≤ b
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    let R : ℝ := max B 1
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right B 1)
    have hRR : -R ≤ R := by linarith
    have hx_cube : ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 9) (-R) R := by
      intro t ht i
      have hnorm_le : |x t i| ≤ R := by
        have hcoord_sq : (x t i) ^ 2 ≤ ‖x t‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j)) (Finset.mem_univ i)
        have habs : |x t i| ≤ ‖x t‖ := by
          rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]; exact hcoord_sq
        exact habs.trans ((hB t ht).trans (le_max_left B 1))
      exact abs_le.mp hnorm_le
    have hL := sidartheVRhs_lipschitzOn_symmCube hR0
    let vClamp : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9) :=
      fun z ↦ sidartheVRhs (ODE.clampCube hRR z)
    have hvClamp_eq : ∀ t ∈ Ioo a b, vClamp (x t) = sidartheVRhs (x t) := fun t ht ↦ by
      dsimp only [vClamp]
      rw [ODE.clampCube_eq_self hRR (hx_cube t (Ioo_subset_Icc_self ht))]
    have hvClamp_lip : ∀ y z, ‖vClamp y - vClamp z‖ ≤ (1 + 3 * R) * ‖y - z‖ := fun y z ↦ by
      have h1 := hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hRR y) _
        (ODE.clampCube_mem_boxCube hRR z)
      have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 9) hRR).dist_le_mul y z
      simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))
    have hvClamp_inward :
        ∀ y ∈ ODE.nonnegOrthant (Fin 9), ∀ i, y i = 0 → 0 ≤ vClamp y i := by
      intro y hy i hyi
      have hc_nonneg : ODE.clampCube hRR y ∈ ODE.nonnegOrthant (Fin 9) := fun j ↦ by
        rw [ODE.clampCube_apply]
        exact le_trans (le_min hR0 (hy j)) (le_max_right _ _)
      have hc_zero : ODE.clampCube hRR y i = 0 := by
        rw [ODE.clampCube_apply, hyi]
        simp [Set.projIcc_of_mem hRR ⟨by linarith, hR0⟩]
      exact sidartheVRhs_inward _ hc_nonneg i hc_zero
    exact ODE.mem_massSimplex_of_inward_conservative hx_cont
      (fun t ht ↦ hvClamp_eq t ht ▸ hx_deriv t ht) hxa (fun _ _ ↦ hvClamp_lip)
      (fun _ _ y ↦ sum_sidartheVRhs_eq_zero _) (fun _ _ ↦ hvClamp_inward)
  · intro t ht
    exact False.elim (hab (ht.1.trans ht.2))

/-- Global existence, uniqueness, and simplex invariance on `[a, b]` for the SIDARTHE-V ODE
starting from any point `x₀ ∈ ODE.massSimplex (Fin 9) 1`. -/
theorem existsUnique_sidartheV_simplex_sol_on_Icc {a b : ℝ} (hab : a ≤ b)
    {x₀ : EuclideanSpace ℝ (Fin 9)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 9) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 9),
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin 9) 1) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (sidartheVRhs (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (sidartheVRhs (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 9), ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, HasDerivAt y (sidartheVRhs (y t)) t) → EqOn y x (Icc a b) := by
  obtain ⟨x, hx_cont, hx_a, hx_simp, hx_dIcc, hx_dIoo, hx_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ sidartheVRhs) (N := 1) hab zero_le_one hx₀
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ sidartheVRhs_lipschitzOn_boxCube)
      (fun _ _ z _ ↦ sum_sidartheVRhs_eq_zero z)
      (fun _ _ z hz i hzi ↦ sidartheVRhs_inward z (fun j ↦ (hz j).1) i hzi)
  refine ⟨x, hx_cont, hx_a, hx_simp, hx_dIcc, hx_dIoo, fun y hy_cont hy_a hy_deriv ↦ ?_⟩
  have hy_simp := sidartheVRhs_mem_massSimplex_of_sol hy_cont hy_deriv (hy_a ▸ hx₀)
  exact hx_uniq y hy_cont hy_a
    (fun t ht ↦ ODE.massSimplex_subset_boxCube (Fin 9) 1 (hy_simp t (Ioo_subset_Icc_self ht)))
    hy_deriv

end LipschitzBounds

/-! ## Strict Diagonal Dominance, Congruence, and Unit Upper-Triangular Criteria -/

section MatrixPosDefCriteria

/-- A real symmetric (`IsHermitian`) strictly diagonally dominant matrix is positive definite. -/
theorem posDef_of_isHermitian_strictDiagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hH : S.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |S i j| < S i i) : S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hsym : ∀ i j, S i j = S j i := fun i j ↦ by
    have hij := congr_fun (congr_fun hH.eq i) j
    simpa using hij.symm
  have hquad : star x ⬝ᵥ S *ᵥ x =
      ∑ i : ι, S i i * x i ^ 2 +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * S i j * x j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x i * (S i j * x j)) (Finset.mem_univ i)]
    ring_nf
  have hoff :
      -(∑ i : ι, (∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2) ≤
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * S i j * x j := by
    have hpoint (i j : ι) :
        -(|S i j| * ((x i ^ 2 + x j ^ 2) / 2)) ≤ x i * S i j * x j := by
      have hab : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
      have hmul : |x i * S i j * x j| ≤ |S i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        calc |x i * S i j * x j|
          _ = |S i j| * |x i * x j| := by rw [← abs_mul]; ring_nf
          _ ≤ |S i j| * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      exact (abs_le.mp hmul).1
    have hsum_le :
        -(∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * ((x i ^ 2 + x j ^ 2) / 2)) ≤
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * S i j * x j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hpoint i j
    have hsplit :
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * ((x i ^ 2 + x j ^ 2) / 2) =
          ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 := by
      have hsplit_term :
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * ((x i ^ 2 + x j ^ 2) / 2) =
            (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * x i ^ 2 +
              (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * x j ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hswap :
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * x j ^ 2 =
            ∑ j : ι, ∑ i ∈ Finset.univ.erase j, |S j i| * x j ^ 2 := by
        have hite : ∀ f : ι → ι → ℝ,
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j) =
              ∑ i : ι, ∑ j : ι, if i = j then 0 else f i j := fun f ↦
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f i j)
              (Finset.mem_univ i)]
            simp only [ite_true, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [Finset.ne_of_mem_erase hj |>.symm]
        rw [hite (fun i j ↦ |S i j| * x j ^ 2), Finset.sum_comm,
          hite (fun j i ↦ |S j i| * x j ^ 2)]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij, hsym i j]
      rw [hsplit_term, hswap]
      have hcomb :
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |S i j| * x i ^ 2 +
            (1 / 2 : ℝ) * ∑ j : ι, ∑ i ∈ Finset.univ.erase j, |S j i| * x j ^ 2 =
          ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 := by
        simp_rw [← Finset.sum_mul]
        ring
      exact hcomb
    linarith
  have hlower :
      ∑ i : ι, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 ≤ star x ⬝ᵥ S *ᵥ x := by
    have heq :
        ∑ i : ι, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 =
          ∑ i : ι, S i i * x i ^ 2 -
            ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  obtain ⟨k, hxk⟩ : ∃ k : ι, x k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hterm_pos : 0 < (S k k - ∑ j ∈ Finset.univ.erase k, |S k j|) * x k ^ 2 :=
    mul_pos (sub_pos.mpr (hdom k)) (sq_pos_of_ne_zero hxk)
  have hsum_pos : 0 < ∑ i : ι, (S i i - ∑ j ∈ Finset.univ.erase i, |S i j|) * x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le) (sq_nonneg _))
      ⟨k, Finset.mem_univ k, hterm_pos⟩
  exact lt_of_lt_of_le hsum_pos hlower

/-- Congruence positivity criterion: if `R` is real symmetric, `T` is invertible, and `Tᵀ * R * T`
is positive definite, then `R` is positive definite. -/
theorem posDef_of_congruence_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R T : Matrix ι ι ℝ} (hR : R.IsHermitian) (hT : IsUnit T) (hS : (Tᵀ * R * T).PosDef) :
    R.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hR fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := hT
  let y : ι → ℝ := ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ x
  have hy_ne : y ≠ 0 := fun hy ↦ hx <| by
    have hmul : (u : Matrix ι ι ℝ) *ᵥ y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec]
      simp
    simpa [hy] using hmul.symm
  have hux : (u : Matrix ι ι ℝ) *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec]
    simp
  have hquad :
      star x ⬝ᵥ R *ᵥ x = star y ⬝ᵥ (((u : Matrix ι ι ℝ)ᵀ * R * (u : Matrix ι ι ℝ)) *ᵥ y) := by
    symm
    simp only [star_trivial, ← hux, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  exact hS.dotProduct_mulVec_pos hy_ne

/-- Any unit upper-triangular matrix over a commutative ring is a unit. -/
theorem isUnit_of_unitUpperTriangular {ι R : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι]
    [CommRing R] {T : Matrix ι ι R}
    (hdiag : ∀ i, T i i = 1) (htri : ∀ i j, j < i → T i j = 0) : IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (M := T) fun _ _ hji ↦ htri _ _ hji]
  simp [hdiag]

end MatrixPosDefCriteria

/-! ## Section 6 ARI Matrix and Rational/Real Positivity Certificates -/

section AriCertificates

/-- Rational error-dynamics matrix `M_ℚ = A - L C A - J C`. -/
def sidartheVMQ : Matrix (Fin 9) (Fin 9) ℚ :=
  sidartheVAQ - sidartheVLQ * sidartheVCQ * sidartheVAQ - sidartheVJQ * sidartheVCQ

/-- Rational filtered-input matrix `N_ℚ = I - L C`. -/
def sidartheVNQ : Matrix (Fin 9) (Fin 9) ℚ :=
  1 - sidartheVLQ * sidartheVCQ

/-- Real error-dynamics matrix `M = A - L C A - J C`. -/
noncomputable def sidartheVM : Matrix (Fin 9) (Fin 9) ℝ :=
  sidartheVA - sidartheVL * sidartheVC * sidartheVA - sidartheVJ * sidartheVC

/-- Real filtered-input matrix `N = I - L C`. -/
noncomputable def sidartheVN : Matrix (Fin 9) (Fin 9) ℝ :=
  1 - sidartheVL * sidartheVC

/-- Rational algebraic Riccati inequality matrix
`(Mᵀ P + P M) + (P N G) (P N G)ᵀ + l2 • (H - K C)ᵀ (H - K C)`. -/
def sidartheVAriMatrixQ (P : Matrix (Fin 9) (Fin 9) ℚ) (l2 : ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  (sidartheVMQᵀ * P + P * sidartheVMQ) +
    (P * sidartheVNQ * sidartheVGQ) * (P * sidartheVNQ * sidartheVGQ)ᵀ +
    l2 • ((sidartheVHQ - sidartheVKQ * sidartheVCQ)ᵀ * (sidartheVHQ - sidartheVKQ * sidartheVCQ))

/-- Real algebraic Riccati inequality matrix
`(Mᵀ P + P M) + (P N G) (P N G)ᵀ + l2 • (H - K C)ᵀ (H - K C)`. -/
noncomputable def sidartheVAriMatrix (P : Matrix (Fin 9) (Fin 9) ℝ) (l2 : ℝ) :
    Matrix (Fin 9) (Fin 9) ℝ :=
  (sidartheVMᵀ * P + P * sidartheVM) +
    (P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ +
    l2 • ((sidartheVH - sidartheVK * sidartheVC)ᵀ * (sidartheVH - sidartheVK * sidartheVC))

/-- Defining equality for `sidartheVAriMatrix`. -/
theorem sidartheVAriMatrix_def (P : Matrix (Fin 9) (Fin 9) ℝ) (l2 : ℝ) :
    sidartheVAriMatrix P l2 = (sidartheVMᵀ * P + P * sidartheVM) +
      (P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ +
      l2 • ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
        (sidartheVH - sidartheVK * sidartheVC)) := rfl

private lemma sidartheVM_eq_map : sidartheVM = sidartheVMQ.map (Rat.castHom ℝ) := by
  ext i j
  simp [sidartheVM, sidartheVMQ, sidartheVA, sidartheVL, sidartheVC, sidartheVJ, Matrix.mul_apply]

private lemma sidartheVN_eq_map : sidartheVN = sidartheVNQ.map (Rat.castHom ℝ) := by
  ext i j
  simp [sidartheVN, sidartheVNQ, sidartheVL, sidartheVC, Matrix.mul_apply, Matrix.one_apply,
    apply_ite]

private lemma sidartheVAriMatrix_eq_map (PQ : Matrix (Fin 9) (Fin 9) ℚ) (l2 : ℚ) :
    sidartheVAriMatrix (PQ.map (Rat.castHom ℝ)) (l2 : ℝ) =
      (sidartheVAriMatrixQ PQ l2).map (Rat.castHom ℝ) := by
  ext i j
  simp [sidartheVAriMatrix, sidartheVAriMatrixQ, sidartheVM_eq_map, sidartheVN_eq_map,
    sidartheVG, sidartheVH, sidartheVK, sidartheVC, Matrix.mul_apply]

/-- For every real symmetric matrix `P`, `-sidartheVAriMatrix P l2` is symmetric. -/
private lemma neg_sidartheVAriMatrix_isHermitian {P : Matrix (Fin 9) (Fin 9) ℝ}
    (hP : P.IsHermitian) (l2 : ℝ) : (-sidartheVAriMatrix P l2).IsHermitian := by
  have hPsym : Pᵀ = P := hP.eq
  have h1 : (sidartheVMᵀ * P + P * sidartheVM)ᵀ = sidartheVMᵀ * P + P * sidartheVM := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPsym, add_comm]
  have h2 : ((P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ)ᵀ =
      (P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h3 : (l2 • ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
      (sidartheVH - sidartheVK * sidartheVC)))ᵀ =
      l2 • ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
        (sidartheVH - sidartheVK * sidartheVC)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  change (-sidartheVAriMatrix P l2)ᵀ = -sidartheVAriMatrix P l2
  rw [Matrix.transpose_neg, sidartheVAriMatrix, Matrix.transpose_add, Matrix.transpose_add,
    h1, h2, h3]

private def sidartheVHZ : Matrix (Fin 5) (Fin 9) ℤ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def sidartheVCZ : Matrix (Fin 7) (Fin 9) ℤ :=
  Matrix.of
    ![ ![0, 2988, 0, 4900, 0, 0, 0, 0, 0], ![0, 0, 10000, 0, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 10000, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 10000, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 10000, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 10000]
     , ![10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000] ]

private def sidartheVJZ : Matrix (Fin 9) (Fin 7) ℤ :=
  Matrix.of
    ![ ![0, 0, 0, 0, 0, 0, 0], ![1041222, 0, 0, 0, 0, 0, 0], ![0, 7771, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0], ![0, -202, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]
     , ![-404200, 0, 0, 0, -11936, -11936, 11936]
     , ![0, 0, 0, 0, 11508, 0, 0], ![0, 0, 0, 0, 0, 11508, 0] ]

private def sidartheVLZ : Matrix (Fin 9) (Fin 7) ℤ :=
  Matrix.of
    ![ ![-33467, -775, -14559, -20955, -23914, 1190938, 0]
     , ![33467, -998836, -956678, -1117653, -1272438, -462617, 0]
     , ![0, -97224, 0, 0, 0, 0, 0]
     , ![0, -51274, -962807, 3025176, 3563921, 0, 0]
     , ![0, -22362, -297965, 0, 0, 0, 0], ![0, -1708, -32065, -49320, 0, 0, 0]
     , ![0, 367216, 442257, 190293, 148359, -1278999, 0]
     , ![0, 0, 0, 0, 10000, 0, 0], ![0, 0, 0, 0, 0, 10000, 0] ]

private def sidartheVKZ : Matrix (Fin 5) (Fin 7) ℤ :=
  Matrix.of
    ![ ![-9283, -3876, -3876, -3876, -3876, -3876, 3876]
     , ![4916, -1103, -1103, -1103, -1103, -1103, 1103], ![0, 8329, 0, 0, 0, 0, 0]
     , ![14001, 672, 672, 672, 672, 672, -672], ![0, 0, 8329, 0, 0, 0, 0] ]

private lemma sidartheVHQ_eq_int : sidartheVHQ = sidartheVHZ.map (Int.castRingHom ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVHQ, sidartheVHZ]

private lemma sidartheVCQ_eq_int :
    sidartheVCQ = ((1 / 10000 : ℚ) • sidartheVCZ.map (Int.castRingHom ℚ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sidartheVCQ, sidartheVCZ, sidartheVεQ, sidartheVθQ, sidartheVμQ]

private lemma sidartheVJQ_eq_int :
    sidartheVJQ = ((1 / 10000 : ℚ) • sidartheVJZ.map (Int.castRingHom ℚ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVJQ, sidartheVJZ]

private lemma sidartheVLQ_eq_int :
    sidartheVLQ = ((1 / 10000 : ℚ) • sidartheVLZ.map (Int.castRingHom ℚ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVLQ, sidartheVLZ]

private lemma sidartheVKQ_eq_int :
    sidartheVKQ = ((1 / 10000 : ℚ) • sidartheVKZ.map (Int.castRingHom ℚ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVKQ, sidartheVKZ]

private def sidartheVLCZ : Matrix (Fin 9) (Fin 9) ℤ := sidartheVLZ * sidartheVCZ

private def sidartheVMZ : Matrix (Fin 9) (Fin 9) ℤ :=
  (10 ^ 8 : ℤ) • sidartheVAZ - sidartheVLCZ * sidartheVAZ -
    (10 ^ 4 : ℤ) • (sidartheVJZ * sidartheVCZ)

private def sidartheVNGZ : Matrix (Fin 9) (Fin 4) ℤ :=
  ((10 ^ 8 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) - sidartheVLCZ) * sidartheVGZ

private def sidartheVHKCZ : Matrix (Fin 5) (Fin 9) ℤ :=
  (10 ^ 8 : ℤ) • sidartheVHZ - sidartheVKZ * sidartheVCZ

private def sidartheVMZVal : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![-6004690000000, -386840791336, 1120000, -46197330000, -1300000, 11000000, 0, 0, 0]
     , ![2313085000000, -1270595888664, -3203863640000, -1374615670000, -668183600000,
         -51022200000, 0, 0, 0]
     , ![0, 3203853120000, -1139517120000, 0, 0, 0, 0, 0, 0]
     , ![0, 1534567120000, -860000, -1188253000000, -11394698400000, -1898242600000, 0, 0, 0]
     , ![0, 668176560000, 50140000, 11394705000000, -1139470500000, 0, 0, 0, 0]
     , ![0, 51035040000, -1340000, 1898245000000, -500000, -1150808000000, 0, 0, 0]
     , ![5201395000000, 24281920000, -16180000, -14825000000, -14600000, -18800000,
         -1193600000000, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, -1150800000000, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1150800000000] ]

private def sidartheVNGZVal : Matrix (Fin 9) (Fin 4) ℤ :=
  Matrix.of
    ![ ![-2338688, -32012, -896940, -30200], ![2338688, 32012, 896940, 30200]
     , ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]
     , ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0] ]

private def sidartheVHKCZVal : Matrix (Fin 5) (Fin 9) ℤ :=
  Matrix.of
    ![ ![61240000, -11022396, 0, 6726700, 0, 0, -38760000, 0, 0]
     , ![-11030000, 74280992, 0, -35118400, 0, 0, -11030000, 0, 0]
     , ![0, 0, 16710000, 0, 0, 0, 0, 0, 0]
     , ![6720000, -35114988, 0, 38115100, 0, 0, 6720000, 0, 0]
     , ![0, 0, 0, 0, 16710000, 0, 0, 0, 0] ]

private lemma sidartheVMZ_eq_val : sidartheVMZ = sidartheVMZVal := by decide
private lemma sidartheVNGZ_eq_val : sidartheVNGZ = sidartheVNGZVal := by decide
private lemma sidartheVHKCZ_eq_val : sidartheVHKCZ = sidartheVHKCZVal := by decide

private lemma smul_map_intCast {m n : Type*} (k : ℤ) (c₁ c₂ : ℚ) (M : Matrix m n ℤ)
    (hc : c₁ = c₂ * (k : ℚ)) :
    c₁ • M.map (Int.castRingHom ℚ) = c₂ • (k • M).map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, Int.cast_mul, hc]
  ring

private lemma sidartheVMQ_eq_int :
    sidartheVMQ = ((1 / 10 ^ 12 : ℚ) • sidartheVMZ.map (Int.castRingHom ℚ)) := by
  rw [sidartheVMQ, sidartheVAQ_eq_int, sidartheVLQ_eq_int, sidartheVCQ_eq_int, sidartheVJQ_eq_int]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
  rw [smul_map_intCast (10 ^ 8) (1 / 10000) (1 / 10 ^ 12) sidartheVAZ (by norm_num),
    show (1 / 10000 * (1 / 10000 * (1 / 10000)) : ℚ) = 1 / 10 ^ 12 by norm_num,
    smul_map_intCast (10 ^ 4) (1 / 10000 * (1 / 10000)) (1 / 10 ^ 12) _ (by norm_num)]
  ext i j
  simp only [sidartheVMZ, sidartheVLCZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    eq_intCast, smul_eq_mul, Int.cast_sub]
  ring

private lemma sidartheVNGQ_eq_int :
    sidartheVNQ * sidartheVGQ = ((1 / 10 ^ 12 : ℚ) • sidartheVNGZ.map (Int.castRingHom ℚ)) := by
  rw [sidartheVNQ, sidartheVGQ_eq_int, sidartheVLQ_eq_int, sidartheVCQ_eq_int]
  have h1 : (1 : Matrix (Fin 9) (Fin 9) ℚ) =
      (1 / 10 ^ 8 : ℚ) • ((10 ^ 8 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ)).map
        (Int.castRingHom ℚ) := by
    rw [← smul_map_intCast (10 ^ 8) 1 (1 / 10 ^ 8) 1 (by norm_num), one_smul]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h2 : ((1 / 10000 : ℚ) • sidartheVLZ.map (Int.castRingHom ℚ)) *
      ((1 / 10000 : ℚ) • sidartheVCZ.map (Int.castRingHom ℚ)) =
      (1 / 10 ^ 8 : ℚ) • sidartheVLCZ.map (Int.castRingHom ℚ) := by
    simp only [sidartheVLCZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
    norm_num
  have hsub : (1 : Matrix (Fin 9) (Fin 9) ℚ) -
      ((1 / 10000 : ℚ) • sidartheVLZ.map (Int.castRingHom ℚ)) *
        ((1 / 10000 : ℚ) • sidartheVCZ.map (Int.castRingHom ℚ)) =
      (1 / 10 ^ 8 : ℚ) • (((10 ^ 8 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) - sidartheVLCZ).map
        (Int.castRingHom ℚ)) := by
    rw [h1, h2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul,
      Int.cast_sub]
    ring
  rw [hsub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
  norm_num [sidartheVNGZ]

private lemma sidartheVHKCQ_eq_int :
    sidartheVHQ - sidartheVKQ * sidartheVCQ =
      ((1 / 10 ^ 8 : ℚ) • sidartheVHKCZ.map (Int.castRingHom ℚ)) := by
  rw [sidartheVHQ_eq_int, sidartheVKQ_eq_int, sidartheVCQ_eq_int]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
  rw [← one_smul ℚ (sidartheVHZ.map (Int.castRingHom ℚ)),
    smul_map_intCast (10 ^ 8) 1 (1 / 10 ^ 8) sidartheVHZ (by norm_num),
    show (1 / 10000 * (1 / 10000) : ℚ) = 1 / 10 ^ 8 by norm_num]
  ext i j
  simp only [sidartheVHKCZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
    smul_eq_mul, Int.cast_sub]
  ring

private def sidartheVNegAriZ (PZ : Matrix (Fin 9) (Fin 9) ℤ) (qPZ l2Z : ℤ) :
    Matrix (Fin 9) (Fin 9) ℤ :=
  -((qPZ * 10 ^ 12 : ℤ) • (sidartheVMZValᵀ * PZ + PZ * sidartheVMZVal) +
    (PZ * sidartheVNGZVal) * (PZ * sidartheVNGZVal)ᵀ +
    (l2Z * qPZ ^ 2 * 10 ^ 8 : ℤ) • (sidartheVHKCZValᵀ * sidartheVHKCZVal))

private lemma neg_sidartheVAriMatrixQ_eq_int (PQ : Matrix (Fin 9) (Fin 9) ℚ)
    (PZZ : Matrix (Fin 9) (Fin 9) ℤ) (qPZ l2Z : ℤ) (hqPZ : (0 : ℚ) < qPZ)
    (hPQ : PQ = ((1 / (qPZ : ℚ)) • PZZ.map (Int.castRingHom ℚ))) :
    -sidartheVAriMatrixQ PQ (l2Z : ℚ) =
      ((1 / ((qPZ : ℚ) ^ 2 * 10 ^ 24)) •
        (sidartheVNegAriZ PZZ qPZ l2Z).map (Int.castRingHom ℚ)) := by
  have hq0 : (qPZ : ℚ) ≠ 0 := hqPZ.ne'
  rw [sidartheVAriMatrixQ, Matrix.mul_assoc PQ sidartheVNQ sidartheVGQ, hPQ, sidartheVMQ_eq_int,
    sidartheVNGQ_eq_int, sidartheVHKCQ_eq_int, sidartheVMZ_eq_val, sidartheVNGZ_eq_val,
    sidartheVHKCZ_eq_val]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul,
    ← Matrix.transpose_map, ← Matrix.map_mul]
  ext i j
  simp only [sidartheVNegAriZ, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, eq_intCast, smul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  field_simp

private lemma isUnit_of_int_unitUpperTriangular (TZ : Matrix (Fin 9) (Fin 9) ℤ) (qTZ : ℤ)
    (hq : (qTZ : ℝ) ≠ 0) (hdiag : ∀ i, TZ i i = qTZ)
    (htri : ∀ i : Fin 9, (∑ j : Fin 9, if j < i then |TZ i j| else 0) = 0) :
    IsUnit (((1 / (qTZ : ℚ)) • TZ.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) := by
  have hzero (i j : Fin 9) (hij : j < i) : TZ i j = 0 := by
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      split_ifs <;> positivity).mp (htri i) j (Finset.mem_univ j)
    have habs : |TZ i j| = 0 := by simpa [hij] using hsum
    exact abs_eq_zero.mp habs
  refine isUnit_of_unitUpperTriangular (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · simp [hdiag i, hq]
  · simp [hzero i j hij]

/-- General integer-scaled ARI congruence certificate lemma. -/
private lemma posDef_neg_ari_of_intCert
    (PQ TQ : Matrix (Fin 9) (Fin 9) ℚ) (PZZ TZZ SZ : Matrix (Fin 9) (Fin 9) ℤ)
    (qPZ qTZ l2Z : ℤ) (hqPZ : (0 : ℤ) < qPZ) (hqTZ : (0 : ℤ) < qTZ)
    (hPQ : PQ = ((1 / (qPZ : ℚ)) • PZZ.map (Int.castRingHom ℚ)))
    (hTQ : TQ = ((1 / (qTZ : ℚ)) • TZZ.map (Int.castRingHom ℚ)))
    (P T : Matrix (Fin 9) (Fin 9) ℝ)
    (hP : P = PQ.map (Rat.castHom ℝ)) (hT : T = TQ.map (Rat.castHom ℝ))
    (hPherm : P.IsHermitian) (hTunit : IsUnit T)
    (hSZ : TZZᵀ * sidartheVNegAriZ PZZ qPZ l2Z * TZZ = SZ)
    (hSymm : SZᵀ = SZ)
    (hDom : ∀ i : Fin 9, ∑ j ∈ Finset.univ.erase i, |SZ i j| < SZ i i) :
    (-sidartheVAriMatrix P (l2Z : ℝ)).PosDef := by
  have hqPQ : (0 : ℚ) < qPZ := Int.cast_pos.mpr hqPZ
  have hqTQ : (0 : ℚ) < qTZ := Int.cast_pos.mpr hqTZ
  have hSQ : TQᵀ * (-sidartheVAriMatrixQ PQ (l2Z : ℚ)) * TQ =
      ((1 / ((qTZ : ℚ) ^ 2 * (qPZ : ℚ) ^ 2 * 10 ^ 24)) • SZ.map (Int.castRingHom ℚ)) := by
    have hneg := neg_sidartheVAriMatrixQ_eq_int PQ PZZ qPZ l2Z hqPQ hPQ
    rw [hneg, hTQ, ← hSZ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    have hq0 : (qPZ : ℚ) ≠ 0 := hqPQ.ne'
    have ht0 : (qTZ : ℚ) ≠ 0 := hqTQ.ne'
    field_simp
  let c : ℝ := (((qTZ : ℝ) ^ 2 * (qPZ : ℝ) ^ 2 * 10 ^ 24)⁻¹)
  have hc_pos : 0 < c := by
    have hqPR : (0 : ℝ) < qPZ := Int.cast_pos.mpr hqPZ
    have hqTR : (0 : ℝ) < qTZ := Int.cast_pos.mpr hqTZ
    positivity
  have hS : Tᵀ * (-sidartheVAriMatrix P (l2Z : ℝ)) * T =
      c • SZ.map (Int.castRingHom ℝ) := by
    rw [hP, hT, ← Rat.cast_intCast l2Z, sidartheVAriMatrix_eq_map PQ l2Z]
    have hmap : (TQᵀ * (-sidartheVAriMatrixQ PQ (l2Z : ℚ)) * TQ).map (Rat.castHom ℝ) =
        (TQ.map (Rat.castHom ℝ))ᵀ *
          (-((sidartheVAriMatrixQ PQ (l2Z : ℚ)).map (Rat.castHom ℝ))) *
          (TQ.map (Rat.castHom ℝ)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [← hmap, hSQ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.coe_castHom, eq_intCast,
      Rat.cast_inv, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat, c, one_div]
  have hSHerm : (Tᵀ * (-sidartheVAriMatrix P (l2Z : ℝ)) * T).IsHermitian := by
    rw [hS]
    change (c • SZ.map (Int.castRingHom ℝ))ᵀ = c • SZ.map (Int.castRingHom ℝ)
    rw [Matrix.transpose_smul, ← Matrix.transpose_map, hSymm]
  have hSDom : ∀ i : Fin 9,
      ∑ j ∈ Finset.univ.erase i, |(Tᵀ * (-sidartheVAriMatrix P (l2Z : ℝ)) * T) i j| <
        (Tᵀ * (-sidartheVAriMatrix P (l2Z : ℝ)) * T) i i := by
    intro i
    rw [hS]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast, abs_mul,
      abs_of_pos hc_pos, ← Finset.mul_sum]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    have hdomR : ((∑ j ∈ Finset.univ.erase i, |SZ i j| : ℤ) : ℝ) < ((SZ i i : ℤ) : ℝ) :=
      Int.cast_lt.mpr (hDom i)
    simpa only [Int.cast_sum, Int.cast_abs] using hdomR
  have hSpos : (Tᵀ * (-sidartheVAriMatrix P (l2Z : ℝ)) * T).PosDef :=
    posDef_of_isHermitian_strictDiagDom hSHerm hSDom
  exact posDef_of_congruence_of_isUnit (neg_sidartheVAriMatrix_isHermitian hPherm _) hTunit hSpos

/-- Rational diagonal Lyapunov matrix `P₁` for Lipschitz constant `ℓ = 1`. -/
def sidartheVP₁Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.diagonal ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 10, 1 / 2, 1 / 2]

/-- Real diagonal Lyapunov matrix `P₁` for Lipschitz constant `ℓ = 1`. -/
noncomputable def sidartheVP₁ : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 10, 1 / 2, 1 / 2]

/-- Rational unit upper-triangular congruence matrix `T₁` for `P₁` and `ℓ² = 1`. -/
def sidartheVT₁Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of
    ![ ![1, 7 / 50, 0, -2 / 25, 0, 0, 1 / 25, 0, 0]
     , ![0, 1, 0, -33 / 50, 0, 0, -2 / 25, 0, 0]
     , ![0, 0, 1, 0, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 1, 0, 0, 2 / 25, 0, 0]
     , ![0, 0, 0, 0, 1, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 1, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 1, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 1, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 1] ]

/-- Real unit upper-triangular congruence matrix `T₁` for `P₁` and `ℓ² = 1`. -/
noncomputable def sidartheVT₁ : Matrix (Fin 9) (Fin 9) ℝ := sidartheVT₁Q.map (Rat.castHom ℝ)

private def sidartheVP₁Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.diagonal ![5, 5, 5, 5, 5, 5, 1, 5, 5]

private def sidartheVT₁Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![50, 7, 0, -4, 0, 0, 2, 0, 0], ![0, 50, 0, -33, 0, 0, -4, 0, 0]
     , ![0, 0, 50, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 50, 0, 0, 4, 0, 0]
     , ![0, 0, 0, 0, 50, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 50, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 50, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 50, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 50] ]

private def sidartheVS₁ZVal : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![1403243577499607756266682000000, -1068835428662670389346520000,
         -140000000000000000000000, -2505495306087501365324440000, 162500000000000000000000,
         -1375000000000000000000000, -4581111261727069247998160000, 0, 0]
     , ![-1068835428662670389346520000, 118040589918464296534838007200,
         1295400000000000000000000, -269904248881852825820981600, 902750000000000000000000,
         -1797500000000000000000000, 1327659679104927553278417600, 0, 0]
     , ![-140000000000000000000000, 1295400000000000000000000, 277898677500000000000000000000,
         -749200000000000000000000, -6267500000000000000000000, 167500000000000000000000,
         302300000000000000000000, 0, 0]
     , ![-2505495306087501365324440000, -269904248881852825820981600, -749200000000000000000000,
         177422864939177337848111824800, -1418800000000000000000000, 869300000000000000000000,
         903635991735732156161067200, 0, 0]
     , ![162500000000000000000000, 902750000000000000000000, -6267500000000000000000000,
         -1418800000000000000000000, 277887022500000000000000000000, 62500000000000000000000,
         235100000000000000000000, 0, 0]
     , ![-1375000000000000000000000, -1797500000000000000000000, 167500000000000000000000,
         869300000000000000000000, 62500000000000000000000, 287702000000000000000000000000,
         519400000000000000000000, 0, 0]
     , ![-4581111261727069247998160000, 1327659679104927553278417600, 302300000000000000000000,
         903635991735732156161067200, 235100000000000000000000, 519400000000000000000000,
         12819256493518411850240220800, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 287700000000000000000000000000, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 287700000000000000000000000000] ]

/-- The diagonal Lyapunov matrix `sidartheVP₁` is positive definite. -/
theorem sidartheVP₁_posDef : sidartheVP₁.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Positivity certificate for `-sidartheVAriMatrix sidartheVP₁ 1` (the `ℓ = 1` ARI). -/
theorem neg_sidartheVAriMatrix_one_posDef : (-sidartheVAriMatrix sidartheVP₁ 1).PosDef := by
  have hP1 : sidartheVP₁ = sidartheVP₁Q.map (Rat.castHom ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVP₁, sidartheVP₁Q]
  have hP1Q : sidartheVP₁Q = ((1 / (10 : ℤ) : ℚ) • sidartheVP₁Z.map (Int.castRingHom ℚ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVP₁Q, sidartheVP₁Z]
  have hT1Q : sidartheVT₁Q = ((1 / (50 : ℤ) : ℚ) • sidartheVT₁Z.map (Int.castRingHom ℚ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVT₁Q, sidartheVT₁Z]
  have hT1unit : IsUnit sidartheVT₁ := by
    rw [sidartheVT₁, hT1Q]
    exact isUnit_of_int_unitUpperTriangular sidartheVT₁Z 50 (by norm_num) (by decide) (by decide)
  have hS1 : sidartheVT₁Zᵀ * sidartheVNegAriZ sidartheVP₁Z 10 1 * sidartheVT₁Z =
      sidartheVS₁ZVal := by decide
  have hSymm : sidartheVS₁ZValᵀ = sidartheVS₁ZVal := by decide
  have hDom : ∀ i : Fin 9,
      ∑ j ∈ Finset.univ.erase i, |sidartheVS₁ZVal i j| < sidartheVS₁ZVal i i := by decide
  simpa only [Int.cast_one] using
    posDef_neg_ari_of_intCert sidartheVP₁Q sidartheVT₁Q sidartheVP₁Z sidartheVT₁Z
      sidartheVS₁ZVal 10 50 1 (by norm_num) (by norm_num) hP1Q hT1Q sidartheVP₁ sidartheVT₁
      hP1 rfl sidartheVP₁_posDef.isHermitian hT1unit hS1 hSymm hDom

/-- Rational diagonal Lyapunov matrix `P₅` for squared Lipschitz constant `ℓ² = 5`. -/
def sidartheVP₅Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.diagonal ![2, 2, 2, 2, 2, 2, 1, 2, 2]

/-- Real diagonal Lyapunov matrix `P₅` for squared Lipschitz constant `ℓ² = 5`. -/
noncomputable def sidartheVP₅ : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.diagonal ![2, 2, 2, 2, 2, 2, 1, 2, 2]

/-- Rational unit upper-triangular congruence matrix `T₅` for `P₅` and `ℓ² = 5`. -/
def sidartheVT₅Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of
    ![ ![1, 7 / 50, 0, -4 / 25, 0, 0, 11 / 50, 0, 0]
     , ![0, 1, 0, -33 / 25, 0, 0, 8 / 25, 0, 0]
     , ![0, 0, 1, 0, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 1, 0, 0, -2 / 25, 0, 0]
     , ![0, 0, 0, 0, 1, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 1, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 1, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 1, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 1] ]

/-- Real unit upper-triangular congruence matrix `T₅` for `P₅` and `ℓ² = 5`. -/
noncomputable def sidartheVT₅ : Matrix (Fin 9) (Fin 9) ℝ := sidartheVT₅Q.map (Rat.castHom ℝ)

private def sidartheVP₅Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.diagonal ![2, 2, 2, 2, 2, 2, 1, 2, 2]

private def sidartheVT₅Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![50, 7, 0, -8, 0, 0, 11, 0, 0], ![0, 50, 0, -66, 0, 0, 16, 0, 0]
     , ![0, 0, 50, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 50, 0, 0, -4, 0, 0]
     , ![0, 0, 0, 0, 50, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 50, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 50, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 50, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 50] ]

private def sidartheVS₅ZVal : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![55150453874937241002669120000, 252721989433972737704556800, -5600000000000000000000,
         -54165784954400436903820800, 6500000000000000000000, -55000000000000000000000,
         -414638748292124100266912000, 0, 0]
     , ![252721989433972737704556800, 3105495437263703445574081152, 51816000000000000000000,
         -18624759269126024262714112, 36110000000000000000000, -71900000000000000000000,
         2170978166737126229544320, 0, 0]
     , ![-5600000000000000000000, 51816000000000000000000, 11046141075000000000000000000,
         -64236000000000000000000, -250700000000000000000000, 6700000000000000000000,
         55706000000000000000000, 0, 0]
     , ![-54165784954400436903820800, -18624759269126024262714112, -64236000000000000000000,
         3086484771264457221191567872, -80504000000000000000000, 81544000000000000000000,
         -18885776593817684309617920, 0, 0]
     , ![6500000000000000000000, 36110000000000000000000, -250700000000000000000000,
         -80504000000000000000000, 11045674875000000000000000000, 2500000000000000000000,
         51834000000000000000000, 0, 0]
     , ![-55000000000000000000000, -71900000000000000000000, 6700000000000000000000,
         81544000000000000000000, 2500000000000000000000, 11508080000000000000000000000,
         15316000000000000000000, 0, 0]
     , ![-414638748292124100266912000, 2170978166737126229544320, 55706000000000000000000,
         -18885776593817684309617920, 51834000000000000000000, 15316000000000000000000,
         1823288759433062138026691200, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 11508000000000000000000000000, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 0, 11508000000000000000000000000] ]

/-- The diagonal Lyapunov matrix `sidartheVP₅` is positive definite. -/
theorem sidartheVP₅_posDef : sidartheVP₅.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Positivity certificate for `-sidartheVAriMatrix sidartheVP₅ 5` (the `ℓ² = 5` ARI). -/
theorem neg_sidartheVAriMatrix_five_posDef : (-sidartheVAriMatrix sidartheVP₅ 5).PosDef := by
  have hP5 : sidartheVP₅ = sidartheVP₅Q.map (Rat.castHom ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVP₅, sidartheVP₅Q]
  have hP5Q : sidartheVP₅Q = ((1 / (1 : ℤ) : ℚ) • sidartheVP₅Z.map (Int.castRingHom ℚ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVP₅Q, sidartheVP₅Z]
  have hT5Q : sidartheVT₅Q = ((1 / (50 : ℤ) : ℚ) • sidartheVT₅Z.map (Int.castRingHom ℚ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sidartheVT₅Q, sidartheVT₅Z]
  have hT5unit : IsUnit sidartheVT₅ := by
    rw [sidartheVT₅, hT5Q]
    exact isUnit_of_int_unitUpperTriangular sidartheVT₅Z 50 (by norm_num) (by decide) (by decide)
  have hS5 : sidartheVT₅Zᵀ * sidartheVNegAriZ sidartheVP₅Z 1 5 * sidartheVT₅Z =
      sidartheVS₅ZVal := by decide
  have hSymm : sidartheVS₅ZValᵀ = sidartheVS₅ZVal := by decide
  have hDom : ∀ i : Fin 9,
      ∑ j ∈ Finset.univ.erase i, |sidartheVS₅ZVal i j| < sidartheVS₅ZVal i i := by decide
  simpa only [Int.cast_ofNat] using
    posDef_neg_ari_of_intCert sidartheVP₅Q sidartheVT₅Q sidartheVP₅Z sidartheVT₅Z
      sidartheVS₅ZVal 1 50 5 (by norm_num) (by norm_num) hP5Q hT5Q sidartheVP₅ sidartheVT₅
      hP5 rfl sidartheVP₅_posDef.isHermitian hT5unit hS5 hSymm hDom

end AriCertificates

end Papers.arxiv_2207_11977
