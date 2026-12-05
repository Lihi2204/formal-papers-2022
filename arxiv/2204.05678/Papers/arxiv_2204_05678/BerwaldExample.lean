module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Bucataru, Oana Constantinescu,
   Georgeta Cretu, "First integrals for Finsler metrics with vanishing $\chi$-curvature",
   arXiv:2204.05678, https://arxiv.org/abs/2204.05678, DOI:
   https://doi.org/10.1007/s10455-022-09872-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Curvature
public import PaperLib.Geometry.Finsler.ProjectiveFlatness
public import PaperLib.Geometry.Finsler.SCurvature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4.3: The 3-Dimensional Berwald Metric Example and Case-1 Repairs

Formalizes Section 4.3 (`main.tex:464-500`) of Bucataru, Constantinescu, and Cretu
(`arXiv:2204.05678`): the projectively flat, $R$-flat 3-dimensional Berwald metric `F` on
`B³ = Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin 3)` with Funk projective factor `P`, its smoothness
and positive-definite fundamental tensor via an exact sum-of-squares decomposition, its spray
`G = P • y`, vanishing Riemann curvature, constant flag curvature `0`, mean Berwald curvature
`E = 2 • D²_y P`, exact characteristic polynomial invariants `trueG1` and `trueG2` of `2 F g⁻¹ E`,
spray-invariance and Poisson commutativity of `trueG1` and `trueG2`, and Case-1 disproofs of the
displayed formulas for `g₁`, `g₂`, and `{g₁, g₂}` in `main.tex:487, 492, 497`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2204_05678

open PaperLib FinslerGeometry Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Definitions of the Berwald Metric, Funk Factor, and First Integrals -/
/-- The radicand `|y|² - (|x|²|y|² - ⟪x, y⟫²)` appearing in the 3D Berwald and Funk metrics. -/
noncomputable def berwaldRadicand (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖y‖ ^ 2 - (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2)
/-- Definitional formula for `berwaldRadicand`. -/
theorem berwaldRadicand_def : berwaldRadicand = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    ‖y‖ ^ 2 - (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) := by rfl
/-- Evaluation formula for `berwaldRadicand`. -/
@[simp, grind =] theorem berwaldRadicand_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    berwaldRadicand x y = ‖y‖ ^ 2 - (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) := by rfl
/-- The Funk projective factor `P(x, y) = (√(berwaldRadicand x y) + ⟪x, y⟫) / (1 - |x|²)`. -/
noncomputable def funkFactorP (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) / (1 - ‖x‖ ^ 2)
/-- Definitional formula for `funkFactorP`. -/
theorem funkFactorP_def : funkFactorP = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) / (1 - ‖x‖ ^ 2) := by rfl
/-- Evaluation formula for `funkFactorP`. -/
@[simp, grind =] theorem funkFactorP_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    funkFactorP x y = (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) / (1 - ‖x‖ ^ 2) := by rfl
/-- The 3-dimensional Berwald metric `F(x, y)` on the open unit ball `B³`. -/
noncomputable def berwaldExampleF (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) ^ 2 /
    ((1 - ‖x‖ ^ 2) ^ 2 * Real.sqrt (berwaldRadicand x y))
/-- Definitional formula for `berwaldExampleF`. -/
theorem berwaldExampleF_def : berwaldExampleF = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) ^ 2 /
      ((1 - ‖x‖ ^ 2) ^ 2 * Real.sqrt (berwaldRadicand x y)) := by rfl
/-- Evaluation formula for `berwaldExampleF`. -/
@[simp, grind =] theorem berwaldExampleF_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    berwaldExampleF x y = (Real.sqrt (berwaldRadicand x y) + ⟪x, y⟫) ^ 2 /
      ((1 - ‖x‖ ^ 2) ^ 2 * Real.sqrt (berwaldRadicand x y)) := by rfl
/-- The projective invariant `u(x, y) = |x|² - ⟪x, y⟫² / |y|²`. -/
noncomputable def berwaldExampleU (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 - ⟪x, y⟫ ^ 2 / ‖y‖ ^ 2
/-- Definitional formula for `berwaldExampleU`. -/
theorem berwaldExampleU_def : berwaldExampleU = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    ‖x‖ ^ 2 - ⟪x, y⟫ ^ 2 / ‖y‖ ^ 2 := by rfl
/-- Evaluation formula for `berwaldExampleU`. -/
@[simp, grind =] theorem berwaldExampleU_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    berwaldExampleU x y = ‖x‖ ^ 2 - ⟪x, y⟫ ^ 2 / ‖y‖ ^ 2 := by rfl
/-- True first characteristic-polynomial invariant `g₁(x, y) = 8(1 - u²)/(1 + 2u)`. -/
noncomputable def trueG1 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  8 * (1 - berwaldExampleU x y ^ 2) / (1 + 2 * berwaldExampleU x y)
/-- Definitional formula for `trueG1`. -/
theorem trueG1_def : trueG1 = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    8 * (1 - berwaldExampleU x y ^ 2) / (1 + 2 * berwaldExampleU x y) := by rfl
/-- Evaluation formula for `trueG1`. -/
@[simp, grind =] theorem trueG1_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    trueG1 x y = 8 * (1 - berwaldExampleU x y ^ 2) / (1 + 2 * berwaldExampleU x y) := by rfl
/-- True second characteristic-polynomial invariant `g₂(x, y) = 16(1 - u)²/(1 + 2u)`. -/
noncomputable def trueG2 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  16 * (1 - berwaldExampleU x y) ^ 2 / (1 + 2 * berwaldExampleU x y)
/-- Definitional formula for `trueG2`. -/
theorem trueG2_def : trueG2 = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    16 * (1 - berwaldExampleU x y) ^ 2 / (1 + 2 * berwaldExampleU x y) := by rfl
/-- Evaluation formula for `trueG2`. -/
@[simp, grind =] theorem trueG2_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    trueG2 x y = 16 * (1 - berwaldExampleU x y) ^ 2 / (1 + 2 * berwaldExampleU x y) := by rfl
/-- Coordinate matrix of the mean Berwald endomorphism `ℰ^i_j = 2 F g^{ik} E_{kj}`. -/
noncomputable def berwaldExampleEndoMat (x y : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * berwaldExampleF x y) • ((fundamentalMatrix (berwaldExampleF x) y)⁻¹ *
    Matrix.of fun i j : Fin 3 ↦ meanBerwaldCurvature berwaldExampleF x y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
/-- Definitional formula for `berwaldExampleEndoMat`. -/
theorem berwaldExampleEndoMat_def : berwaldExampleEndoMat = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    (2 * berwaldExampleF x y) • ((fundamentalMatrix (berwaldExampleF x) y)⁻¹ *
      Matrix.of fun i j : Fin 3 ↦ meanBerwaldCurvature berwaldExampleF x y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by rfl
/-- Evaluation formula for `berwaldExampleEndoMat`. -/
@[simp, grind =] theorem berwaldExampleEndoMat_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    berwaldExampleEndoMat x y = (2 * berwaldExampleF x y) •
      ((fundamentalMatrix (berwaldExampleF x) y)⁻¹ * Matrix.of fun i j : Fin 3 ↦
        meanBerwaldCurvature berwaldExampleF x y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by rfl
/-- Derivative of a scalar function `f` along the geodesic spray of `F`. -/
noncomputable def sprayDeriv (F f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (Function.uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)
/-- Definitional formula for `sprayDeriv`. -/
theorem sprayDeriv_def (F f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    sprayDeriv F f = fun x y ↦
      fderiv ℝ (Function.uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) := by rfl
/-- Evaluation formula for `sprayDeriv`. -/
@[simp, grind =] theorem sprayDeriv_apply
    (F f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : sprayDeriv F f x y =
      fderiv ℝ (Function.uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) := by rfl
/-- Finsler Poisson bracket `{f₁, f₂}_{h, N}` with contravariant tensor `h` and connection `N`. -/
noncomputable def finslerPoissonBracket (h : Matrix (Fin 3) (Fin 3) ℝ)
    (N : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, h i j *
    (fderiv ℝ (f₁ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₂ z y) x
        (EuclideanSpace.single i 1) - fderiv ℝ (f₂ x) y (N (EuclideanSpace.single i 1))) -
      fderiv ℝ (f₂ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₁ z y) x
        (EuclideanSpace.single i 1) - fderiv ℝ (f₁ x) y (N (EuclideanSpace.single i 1))))
/-- Definitional formula for `finslerPoissonBracket`. -/
theorem finslerPoissonBracket_def (h : Matrix (Fin 3) (Fin 3) ℝ)
    (N : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    finslerPoissonBracket h N f₁ f₂ = fun x y ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, h i j *
      (fderiv ℝ (f₁ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₂ z y) x
          (EuclideanSpace.single i 1) - fderiv ℝ (f₂ x) y (N (EuclideanSpace.single i 1))) -
        fderiv ℝ (f₂ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₁ z y) x
          (EuclideanSpace.single i 1) - fderiv ℝ (f₁ x) y (N (EuclideanSpace.single i 1)))) := by
  rfl
/-- Evaluation formula for `finslerPoissonBracket`. -/
@[simp, grind =] theorem finslerPoissonBracket_apply (h : Matrix (Fin 3) (Fin 3) ℝ)
    (N : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : finslerPoissonBracket h N f₁ f₂ x y =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, h i j *
        (fderiv ℝ (f₁ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₂ z y) x
            (EuclideanSpace.single i 1) - fderiv ℝ (f₂ x) y (N (EuclideanSpace.single i 1))) -
          fderiv ℝ (f₂ x) y (EuclideanSpace.single j 1) * (fderiv ℝ (fun z ↦ f₁ z y) x
            (EuclideanSpace.single i 1) - fderiv ℝ (f₁ x) y (N (EuclideanSpace.single i 1)))) := by
  rfl
/-- The source paper's displayed formula for the first invariant `g₁` of the 3D Berwald example. -/
noncomputable def paperExampleG1 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((-2 * ⟪x, y⟫ * Real.sqrt (berwaldRadicand x y) - 2 * ⟪x, y⟫ ^ 2 -
      ‖y‖ ^ 2 * (1 - ‖x‖ ^ 2)) * berwaldRadicand x y ^ 2) /
    (8 * ((1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫ ^ 2) *
      ‖y‖ ^ 2 * (⟪x, y⟫ + Real.sqrt (berwaldRadicand x y)) ^ 2)
/-- Definitional formula for `paperExampleG1`. -/
theorem paperExampleG1_def : paperExampleG1 = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    ((-2 * ⟪x, y⟫ * Real.sqrt (berwaldRadicand x y) - 2 * ⟪x, y⟫ ^ 2 -
        ‖y‖ ^ 2 * (1 - ‖x‖ ^ 2)) * berwaldRadicand x y ^ 2) /
      (8 * ((1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫ ^ 2) *
        ‖y‖ ^ 2 * (⟪x, y⟫ + Real.sqrt (berwaldRadicand x y)) ^ 2) := by rfl
/-- Evaluation formula for `paperExampleG1`. -/
@[simp, grind =] theorem paperExampleG1_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    paperExampleG1 x y = ((-2 * ⟪x, y⟫ * Real.sqrt (berwaldRadicand x y) - 2 * ⟪x, y⟫ ^ 2 -
        ‖y‖ ^ 2 * (1 - ‖x‖ ^ 2)) * berwaldRadicand x y ^ 2) /
      (8 * ((1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫ ^ 2) *
        ‖y‖ ^ 2 * (⟪x, y⟫ + Real.sqrt (berwaldRadicand x y)) ^ 2) := by rfl
/-- The source paper's displayed formula for the second invariant `g₂` of the 3D Berwald example. -/
noncomputable def paperExampleG2 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + ((2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2)) /
      (2 * ‖y‖ ^ 2 * (-(1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖ ^ 2 * (1 + ‖x‖ ^ 2) - ⟪x, y⟫ ^ 2))
/-- Definitional formula for `paperExampleG2`. -/
theorem paperExampleG2_def : paperExampleG2 = fun x y : EuclideanSpace ℝ (Fin 3) ↦
    1 + ((2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2)) /
        (2 * ‖y‖ ^ 2 * (-(1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖ ^ 2 * (1 + ‖x‖ ^ 2) - ⟪x, y⟫ ^ 2)) := by rfl
/-- Evaluation formula for `paperExampleG2`. -/
@[simp, grind =] theorem paperExampleG2_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    paperExampleG2 x y = 1 + ((2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) *
        (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2)) /
      (2 * ‖y‖ ^ 2 * (-(1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖ ^ 2 * (1 + ‖x‖ ^ 2) - ⟪x, y⟫ ^ 2)) := by rfl

/-! ### 2. Positivity, Homogeneity, Smoothness, and Calculus Identities -/
private noncomputable abbrev B3 : Set E3 := Metric.ball (0 : E3) 1
private abbrev C0 : Set E3 := {(0 : E3)}ᶜ
private noncomputable abbrev eVec (i : Fin 3) : E3 := EuclideanSpace.single i 1
private lemma ev_compl {α : Type*} {y : E3} (hy : y ≠ 0) {f g : E3 → α}
    (h : ∀ z ≠ 0, f z = g z) : f =ᶠ[𝓝 y] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, isOpen_compl_singleton.mem_nhds hy, h⟩
private lemma ev_ball {α : Type*} {x : E3} (hx : x ∈ B3) {f g : E3 → α}
    (h : ∀ z ∈ B3, f z = g z) : f =ᶠ[𝓝 x] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Metric.isOpen_ball.mem_nhds hx, h⟩
private lemma one_sub_norm_sq_pos {x : E3} (hx : x ∈ B3) : 0 < 1 - ‖x‖ ^ 2 := by
  have h : ‖x‖ < 1 := by simpa [B3, Metric.mem_ball, dist_zero_right] using hx
  nlinarith [norm_nonneg x]
/-- On `B³ × (ℝ³ \ {0})`, `berwaldRadicand x y` is strictly positive. -/
theorem berwaldRadicand_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    0 < berwaldRadicand x y := by
  have h1 := one_sub_norm_sq_pos hx; have h2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [berwaldRadicand_apply, show ‖y‖ ^ 2 - (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) =
    (1 - ‖x‖ ^ 2) * ‖y‖ ^ 2 + ⟪x, y⟫ ^ 2 by ring]; positivity
/-- The Funk factor `funkFactorP x y` is strictly positive on `B³ × (ℝ³ \ {0})`. -/
theorem funkFactorP_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    0 < funkFactorP x y := by
  have h1 := one_sub_norm_sq_pos hx; have h2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have habs : |⟪x, y⟫| < Real.sqrt (berwaldRadicand x y) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [berwaldRadicand_apply]; nlinarith)
  rw [funkFactorP_apply]; exact div_pos (by linarith [neg_abs_le ⟪x, y⟫]) h1
private lemma funkFactorP_mul_one_sub {x y : E3} (hx : x ∈ B3) :
    (1 - ‖x‖ ^ 2) * funkFactorP x y - ⟪x, y⟫ = Real.sqrt (berwaldRadicand x y) := by
  rw [funkFactorP_apply, mul_div_cancel₀ _ (one_sub_norm_sq_pos hx).ne']; ring
private lemma funkFactorP_quad_eq {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    (1 - ‖x‖ ^ 2) * funkFactorP x y ^ 2 - 2 * ⟪x, y⟫ * funkFactorP x y - ‖y‖ ^ 2 = 0 := by
  have hsq : ((1 - ‖x‖ ^ 2) * funkFactorP x y - ⟪x, y⟫) ^ 2 = berwaldRadicand x y := by
    rw [funkFactorP_mul_one_sub hx, Real.sq_sqrt (berwaldRadicand_pos hx hy).le]
  rw [berwaldRadicand_apply] at hsq
  exact (mul_eq_zero.mp (show (1 - ‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) * funkFactorP x y ^ 2 -
    2 * ⟪x, y⟫ * funkFactorP x y - ‖y‖ ^ 2) = 0 by linear_combination hsq)).resolve_left
    (one_sub_norm_sq_pos hx).ne'
/-- On `B³ × ℝ³`, `berwaldExampleF x y = funkFactorP x y ^ 2 / √(berwaldRadicand x y)`. -/
theorem berwaldExampleF_eq_sq_div {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    berwaldExampleF x y = funkFactorP x y ^ 2 / Real.sqrt (berwaldRadicand x y) := by
  rw [berwaldExampleF_apply, funkFactorP_apply]; field_simp [(one_sub_norm_sq_pos hx).ne']
/-- `berwaldExampleF x 0 = 0` for all `x`. -/
theorem berwaldExampleF_zero (x : EuclideanSpace ℝ (Fin 3)) : berwaldExampleF x 0 = 0 := by
  simp [berwaldExampleF_apply, berwaldRadicand_apply]
/-- `berwaldExampleF x y` is nonnegative for all `x ∈ B³` and `y ∈ ℝ³`. -/
theorem berwaldExampleF_nonneg {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ berwaldExampleF x y := by
  by_cases hy : y = 0; · subst hy; simp
  · rw [berwaldExampleF_eq_sq_div hx]; positivity
/-- `berwaldExampleF x y` is strictly positive on `B³ × (ℝ³ \ {0})`. -/
theorem berwaldExampleF_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    0 < berwaldExampleF x y := by
  rw [berwaldExampleF_eq_sq_div hx]
  exact div_pos (sq_pos_of_pos (funkFactorP_pos hx hy))
    (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy))
private lemma sqrt_berwaldRadicand_smul_pos (x y : E3) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (berwaldRadicand x (t • y)) = t * Real.sqrt (berwaldRadicand x y) := by
  rw [show berwaldRadicand x (t • y) = t ^ 2 * berwaldRadicand x y by
    simp only [berwaldRadicand_apply, norm_smul, Real.norm_of_nonneg ht.le,
      real_inner_smul_right]; ring, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
/-- `funkFactorP x` is positively `1`-homogeneous on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_funkFactorP (x : EuclideanSpace ℝ (Fin 3)) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _)
      (funkFactorP x) := fun y _ t ht ↦ by
  simp only [funkFactorP_apply, sqrt_berwaldRadicand_smul_pos x y ht, real_inner_smul_right,
    Real.rpow_one, smul_eq_mul]; ring
/-- `berwaldExampleF x` is positively `1`-homogeneous on `{0}ᶜ` for `x ∈ B³`. -/
theorem isPosHomogeneousOn_berwaldExampleF {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _)
      (berwaldExampleF x) := fun y hy t ht ↦ by
  have hP := isPosHomogeneousOn_funkFactorP x hy ht; simp only [Real.rpow_one, smul_eq_mul] at hP ⊢
  rw [berwaldExampleF_eq_sq_div hx, berwaldExampleF_eq_sq_div hx, hP,
    sqrt_berwaldRadicand_smul_pos x y ht]
  field_simp [ht.ne', (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne']
private lemma contDiff_norm_sq' : ContDiff ℝ ∞ (fun z : E3 ↦ ‖z‖ ^ 2) := by
  rw [show (fun z : E3 ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫ from
    funext fun z ↦ (real_inner_self_eq_norm_sq z).symm]; exact contDiff_id.inner ℝ contDiff_id
private lemma contDiffOn_sqrt_berwaldRadicand :
    ContDiffOn ℝ ∞ (fun p : E3 × E3 ↦ Real.sqrt (berwaldRadicand p.1 p.2)) (B3 ×ˢ C0) :=
  ((contDiff_norm_sq'.comp contDiff_snd).sub
    (((contDiff_norm_sq'.comp contDiff_fst).mul (contDiff_norm_sq'.comp contDiff_snd)).sub
      ((contDiff_fst.inner ℝ contDiff_snd).pow 2))).contDiffOn.sqrt fun _ hp ↦
    (berwaldRadicand_pos hp.1 hp.2).ne'
/-- `funkFactorP` is `C^∞` on `B³ × (ℝ³ \ {0})`. -/
theorem contDiffOn_funkFactorP :
    ContDiffOn ℝ ∞ (Function.uncurry funkFactorP)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
        ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _)) :=
  (contDiffOn_sqrt_berwaldRadicand.add (contDiff_fst.inner ℝ contDiff_snd).contDiffOn).div
    (contDiffOn_const.sub (contDiff_norm_sq'.comp contDiff_fst).contDiffOn)
    fun _ hp ↦ (one_sub_norm_sq_pos hp.1).ne'
/-- `berwaldExampleF` is `C^∞` on `B³ × (ℝ³ \ {0})`. -/
theorem contDiffOn_berwaldExampleF :
    ContDiffOn ℝ ∞ (Function.uncurry berwaldExampleF)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
        ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _)) :=
  ((contDiffOn_funkFactorP.pow 2).div contDiffOn_sqrt_berwaldRadicand fun _ hp ↦
    (Real.sqrt_pos.mpr (berwaldRadicand_pos hp.1 hp.2)).ne').congr fun _ hp ↦
    berwaldExampleF_eq_sq_div hp.1

private lemma contDiffOn_slice_vel' {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x : E3} (hx : x ∈ B3) :
    ContDiffOn ℝ ∞ (f x) C0 := hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨hx, hz⟩
private lemma contDiffAt_slice_vel {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (f x) y :=
  (contDiffOn_slice_vel' hf hx).contDiffAt (isOpen_compl_singleton.mem_nhds hy)
private lemma diffAt_vel {f : E3 → E3 → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0))
    {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) : DifferentiableAt ℝ (f x) y :=
  (contDiffAt_slice_vel hf hx hy).differentiableAt (by simp)
private lemma diffAt_fderiv_vel {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fderiv ℝ (f x)) y :=
  ((contDiffAt_slice_vel hf hx hy).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
private lemma diffAt_pos {f : E3 → E3 → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0))
    {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) : DifferentiableAt ℝ (fun z ↦ f z y) x :=
  ((hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hy⟩).contDiffAt
    (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
private lemma hasFDerivAt_norm_sq' (z : E3) :
    HasFDerivAt (fun w : E3 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  rw [show (fun w : E3 ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫ from
    funext fun w ↦ (real_inner_self_eq_norm_sq w).symm]
  exact ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv
    (by ext v; simp [real_inner_comm]; ring)
private lemma hasFDerivAt_inner_left' (a z : E3) :
    HasFDerivAt (fun w : E3 ↦ ⟪w, a⟫) (innerSL ℝ a) z := by
  rw [show (fun w : E3 ↦ ⟪w, a⟫) = fun w ↦ ⟪a, w⟫ from funext fun w ↦ real_inner_comm a w]
  exact (innerSL ℝ a).hasFDerivAt
private lemma hasFDerivAt_div' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {z : E}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hgz : g z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((g z)⁻¹ • f' - (f z / g z ^ 2) • g') z := by
  rw [show (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ from funext fun w ↦ div_eq_mul_inv _ _]
  exact (hf.fun_mul ((hasDerivAt_inv hgz).comp_hasFDerivAt z hg)).congr_fderiv (by
    ext v; simp only [add_apply, sub_apply, smul_apply, Function.comp_apply, smul_eq_mul]; ring)
private lemma fderiv_half_sq_at {f : E3 → ℝ} {z : E3} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * f w ^ 2) z = f z • fderiv ℝ f z := by
  ext u; rw [((hf.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring
private lemma hasFDerivAt_sqrt_radicand_vel {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    HasFDerivAt (fun w ↦ Real.sqrt (berwaldRadicand x w))
      ((Real.sqrt (berwaldRadicand x y))⁻¹ •
        ((1 - ‖x‖ ^ 2) • innerSL ℝ y + ⟪x, y⟫ • innerSL ℝ x)) y := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hrad : HasFDerivAt (berwaldRadicand x)
      ((2 * (1 - ‖x‖ ^ 2)) • innerSL ℝ y + (2 * ⟪x, y⟫) • innerSL ℝ x) y := by
    rw [show berwaldRadicand x = fun w ↦ (1 - ‖x‖ ^ 2) * ‖w‖ ^ 2 + ⟪x, w⟫ ^ 2 from
      funext fun w ↦ by rw [berwaldRadicand_apply]; ring]
    exact (((hasFDerivAt_norm_sq' y).const_mul (1 - ‖x‖ ^ 2)).fun_add
      ((innerSL ℝ x).hasFDerivAt.pow 2)).congr_fderiv (by
        ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  exact (hrad.sqrt (berwaldRadicand_pos hx hy).ne').congr_fderiv (by
    ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hD])
private lemma hasFDerivAt_sqrt_radicand_pos {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    HasFDerivAt (fun z ↦ Real.sqrt (berwaldRadicand z y))
      ((Real.sqrt (berwaldRadicand x y))⁻¹ •
        ((-‖y‖ ^ 2) • innerSL ℝ x + ⟪x, y⟫ • innerSL ℝ y)) x := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hrad : HasFDerivAt (fun z ↦ berwaldRadicand z y)
      ((-(2 * ‖y‖ ^ 2)) • innerSL ℝ x + (2 * ⟪x, y⟫) • innerSL ℝ y) x := by
    rw [show (fun z ↦ berwaldRadicand z y) = fun z ↦ ‖y‖ ^ 2 - ‖y‖ ^ 2 * ‖z‖ ^ 2 + ⟪z, y⟫ ^ 2 from
      funext fun z ↦ by rw [berwaldRadicand_apply]; ring]
    exact (((hasFDerivAt_const (‖y‖ ^ 2) x).fun_sub ((hasFDerivAt_norm_sq' x).const_mul
      (‖y‖ ^ 2))).fun_add ((hasFDerivAt_inner_left' y x).pow 2)).congr_fderiv (by
        ext v; simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]; ring)
  exact (hrad.sqrt (berwaldRadicand_pos hx hy).ne').congr_fderiv (by
    ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hD])
private lemma hasFDerivAt_funkFactorP_vel {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    HasFDerivAt (funkFactorP x)
      ((Real.sqrt (berwaldRadicand x y))⁻¹ • (innerSL ℝ y + funkFactorP x y • innerSL ℝ x)) y := by
  have h1 := (one_sub_norm_sq_pos hx).ne'
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  rw [show funkFactorP x = fun w ↦ (Real.sqrt (berwaldRadicand x w) + ⟪x, w⟫) * (1 - ‖x‖ ^ 2)⁻¹
    from funext fun w ↦ by rw [funkFactorP_apply, div_eq_mul_inv]]
  exact (((hasFDerivAt_sqrt_radicand_vel hx hy).fun_add (innerSL ℝ x).hasFDerivAt).mul_const
    (1 - ‖x‖ ^ 2)⁻¹).congr_fderiv (by
      ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [h1, hD]; rw [← funkFactorP_mul_one_sub (y := y) hx]; ring)
private lemma hasFDerivAt_funkFactorP_pos {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    HasFDerivAt (fun z ↦ funkFactorP z y)
      ((funkFactorP x y / Real.sqrt (berwaldRadicand x y)) •
        (innerSL ℝ y + funkFactorP x y • innerSL ℝ x)) x := by
  have h1 := (one_sub_norm_sq_pos hx).ne'
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hy2 : ‖y‖ ^ 2 = (1 - ‖x‖ ^ 2) * funkFactorP x y ^ 2 - 2 * ⟪x, y⟫ * funkFactorP x y := by
    linarith [funkFactorP_quad_eq hx hy]
  have hden : HasFDerivAt (fun z : E3 ↦ 1 - ‖z‖ ^ 2) ((-(2 : ℝ)) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (1 : ℝ) x).fun_sub (hasFDerivAt_norm_sq' x)).congr_fderiv (by
      ext v; simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul]; ring)
  exact (hasFDerivAt_div' ((hasFDerivAt_sqrt_radicand_pos hx hy).fun_add
    (hasFDerivAt_inner_left' y x)) hden h1).congr_fderiv (by
    ext v; simp only [smul_apply, add_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [h1, hD]; rw [← funkFactorP_mul_one_sub (y := y) hx, hy2]; ring)
/-- The Funk PDE: `D_x P(x, y) = P(x, y) • D_y P(x, y)` on `B³ × (ℝ³ \ {0})`. -/
theorem fderiv_funkFactorP_pos_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    fderiv ℝ (fun z ↦ funkFactorP z y) x = funkFactorP x y • fderiv ℝ (funkFactorP x) y := by
  rw [(hasFDerivAt_funkFactorP_pos hx hy).fderiv, (hasFDerivAt_funkFactorP_vel hx hy).fderiv,
    smul_smul, div_eq_mul_inv]

private lemma fderiv_funkFactorP_vel_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (v : E3) :
    fderiv ℝ (funkFactorP x) y v =
      (⟪y, v⟫ + funkFactorP x y * ⟪x, v⟫) / Real.sqrt (berwaldRadicand x y) := by
  rw [(hasFDerivAt_funkFactorP_vel hx hy).fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]
private lemma fderiv_sqrt_radicand_vel_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (v : E3) :
    fderiv ℝ (fun w ↦ Real.sqrt (berwaldRadicand x w)) y v =
      ((1 - ‖x‖ ^ 2) * ⟪y, v⟫ + ⟪x, y⟫ * ⟪x, v⟫) / Real.sqrt (berwaldRadicand x y) := by
  rw [(hasFDerivAt_sqrt_radicand_vel hx hy).fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]
private lemma fderiv2_eval_eq {f : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ (fderiv ℝ f) y)
    (v w : E3) : fderiv ℝ (fderiv ℝ f) y w v = fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w :=
  (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
    hf.hasFDerivAt).fderiv w).symm
private lemma fderiv2_funkFactorP_vel_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (v w : E3) :
    fderiv ℝ (fderiv ℝ (funkFactorP x)) y w v = (⟪w, v⟫ + fderiv ℝ (funkFactorP x) y w * ⟪x, v⟫ -
      fderiv ℝ (funkFactorP x) y v * fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y w) /
        Real.sqrt (berwaldRadicand x y) := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hP := hasFDerivAt_funkFactorP_vel hx hy; have hden := hasFDerivAt_sqrt_radicand_vel hx hy
  rw [fderiv2_eval_eq (diffAt_fderiv_vel contDiffOn_funkFactorP hx hy),
    (ev_compl hy fun _ hz ↦ fderiv_funkFactorP_vel_apply hx hz v).fderiv_eq,
    (hasFDerivAt_div' ((hasFDerivAt_inner_left' v y).fun_add (hP.mul_const ⟪x, v⟫)) hden hD).fderiv,
    ← hP.fderiv, ← hden.fderiv]
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [fderiv_funkFactorP_vel_apply hx hy v, real_inner_comm v w]; field_simp [hD]
private lemma fderiv2_sqrt_radicand_vel_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (v w : E3) :
    fderiv ℝ (fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z))) y w v =
      ((1 - ‖x‖ ^ 2) * ⟪w, v⟫ + ⟪x, w⟫ * ⟪x, v⟫ -
        fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y v *
          fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y w) /
        Real.sqrt (berwaldRadicand x y) := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hnum : HasFDerivAt (fun z ↦ (1 - ‖x‖ ^ 2) * ⟪z, v⟫ + ⟪x, z⟫ * ⟪x, v⟫)
      ((1 - ‖x‖ ^ 2) • innerSL ℝ v + ⟪x, v⟫ • innerSL ℝ x) y :=
    ((hasFDerivAt_inner_left' v y).const_mul (1 - ‖x‖ ^ 2)).fun_add
      ((innerSL ℝ x).hasFDerivAt.mul_const ⟪x, v⟫)
  have hden := hasFDerivAt_sqrt_radicand_vel hx hy
  rw [fderiv2_eval_eq (diffAt_fderiv_vel (f := fun a b ↦ Real.sqrt (berwaldRadicand a b))
      contDiffOn_sqrt_berwaldRadicand hx hy),
    (ev_compl hy fun _ hz ↦ fderiv_sqrt_radicand_vel_apply hx hz v).fderiv_eq,
    (hasFDerivAt_div' hnum hden hD).fderiv, ← hden.fderiv]
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [fderiv_sqrt_radicand_vel_apply hx hy v, real_inner_comm v w]; field_simp [hD]
private lemma fderiv_berwaldExampleF_vel_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (v : E3) :
    fderiv ℝ (berwaldExampleF x) y v = (2 * funkFactorP x y * fderiv ℝ (funkFactorP x) y v -
      berwaldExampleF x y * fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y v) /
        Real.sqrt (berwaldRadicand x y) := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hP := hasFDerivAt_funkFactorP_vel hx hy; have hDr := hasFDerivAt_sqrt_radicand_vel hx hy
  rw [show berwaldExampleF x = fun z ↦ funkFactorP x z ^ 2 / Real.sqrt (berwaldRadicand x z) from
      funext fun z ↦ berwaldExampleF_eq_sq_div hx,
    (hasFDerivAt_div' (hP.pow 2) hDr hD).fderiv, ← hP.fderiv, ← hDr.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]; field_simp [hD]; ring
private lemma fundamentalTensor_berwaldExampleF_apply {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0)
    (v w : E3) : fundamentalTensor (berwaldExampleF x) y w v =
      fderiv ℝ (berwaldExampleF x) y v * fderiv ℝ (berwaldExampleF x) y w +
      berwaldExampleF x y * ((2 * fderiv ℝ (funkFactorP x) y v * fderiv ℝ (funkFactorP x) y w +
        2 * funkFactorP x y * fderiv ℝ (fderiv ℝ (funkFactorP x)) y w v -
        fderiv ℝ (berwaldExampleF x) y v *
          fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y w -
        fderiv ℝ (berwaldExampleF x) y w *
          fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y v -
        berwaldExampleF x y *
          fderiv ℝ (fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z))) y w v) /
        Real.sqrt (berwaldRadicand x y)) := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  have hd_F := diffAt_vel contDiffOn_berwaldExampleF hx hy
  have hd_dF := diffAt_fderiv_vel contDiffOn_berwaldExampleF hx hy
  have hgt : fundamentalTensor (berwaldExampleF x) y w v =
      fderiv ℝ (berwaldExampleF x) y w * fderiv ℝ (berwaldExampleF x) y v +
        berwaldExampleF x y * fderiv ℝ (fderiv ℝ (berwaldExampleF x)) y w v := by
    have hfd := (hd_F.hasFDerivAt.smul hd_dF.hasFDerivAt).fderiv
    change fderiv ℝ (fun z ↦ berwaldExampleF x z • fderiv ℝ (berwaldExampleF x) z) y = _ at hfd
    have heq : fderiv ℝ (halfSq (berwaldExampleF x)) =ᶠ[𝓝 y]
        fun z ↦ berwaldExampleF x z • fderiv ℝ (berwaldExampleF x) z :=
      ev_compl hy fun _ hz ↦ fderiv_half_sq_at (diffAt_vel contDiffOn_berwaldExampleF hx hz)
    rw [fundamentalTensor_apply, heq.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  have h_eq1 := ev_compl hy fun z hz ↦ show Real.sqrt (berwaldRadicand x z) *
      fderiv ℝ (berwaldExampleF x) z v +
      berwaldExampleF x z * fderiv ℝ (fun u ↦ Real.sqrt (berwaldRadicand x u)) z v =
      2 * funkFactorP x z * fderiv ℝ (funkFactorP x) z v by
    rw [fderiv_berwaldExampleF_vel_apply hx hz v,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hz)).ne']; ring
  have hLHS := ((diffAt_vel (f := fun a b ↦ Real.sqrt (berwaldRadicand a b))
      contDiffOn_sqrt_berwaldRadicand hx hy).hasFDerivAt.fun_mul
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hd_dF.hasFDerivAt)).fun_add
    (hd_F.hasFDerivAt.fun_mul ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
      (diffAt_fderiv_vel (f := fun a b ↦ Real.sqrt (berwaldRadicand a b))
        contDiffOn_sqrt_berwaldRadicand hx hy).hasFDerivAt))
  have hRHS := ((diffAt_vel contDiffOn_funkFactorP hx hy).hasFDerivAt.const_mul (2 : ℝ)).fun_mul
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
      (diffAt_fderiv_vel contDiffOn_funkFactorP hx hy).hasFDerivAt)
  have hde := DFunLike.congr_fun (hLHS.fderiv.symm.trans (h_eq1.fderiv_eq.trans hRHS.fderiv)) w
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Function.comp_apply, smul_eq_mul] at hde
  rw [hgt]; field_simp [hD]; linear_combination berwaldExampleF x y * hde

/-! ### 3. Adapted Orthonormal Frame, Exact SOS Positivity, and Smooth Finsler Structure -/

private noncomputable def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
private lemma cross3_inner (u v : E3) :
    ⟪u, cross3 u v⟫ = 0 ∧ ⟪v, cross3 u v⟫ = 0 ∧
      ⟪cross3 u v, cross3 u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.inner_apply, cross3, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]; ring)
private lemma exists_unit_orth (e₀ : E3) (he₀ : ⟪e₀, e₀⟫ = 1) :
    ∃ e₁ : E3, ⟪e₁, e₁⟫ = 1 ∧ ⟪e₀, e₁⟫ = 0 := by
  let b₀ : E3 := eVec 0; let v₀ : E3 := b₀ - ⟪b₀, e₀⟫ • e₀
  by_cases hv₀ : v₀ = 0
  · refine ⟨eVec 1, by simp [eVec], ?_⟩
    have hb : b₀ = ⟪b₀, e₀⟫ • e₀ := sub_eq_zero.mp hv₀
    have hne : ⟪b₀, e₀⟫ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hb
      have h1 : b₀ 0 = 1 := by simp [b₀, eVec]
      rw [hb] at h1; norm_num at h1
    have h01 : ⟪b₀, eVec 1⟫ = 0 := by simp [b₀, eVec, PiLp.inner_apply]
    rw [hb, real_inner_smul_left] at h01; exact (mul_eq_zero.mp h01).resolve_left hne
  · exact ⟨‖v₀‖⁻¹ • v₀, by rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr hv₀], by
      rw [real_inner_smul_right, mul_eq_zero]; right
      simp only [v₀, inner_sub_right, real_inner_smul_right, he₀, mul_one, real_inner_comm e₀ b₀,
        sub_self]⟩
private lemma exists_adapted_frame_eval {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    ∃ (e : Fin 3 → E3) (a b r s : ℝ), (∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0) ∧
      0 < r ∧ 0 < s ∧ s ^ 2 = 1 - b ^ 2 ∧ 0 < s - a ∧
      (∀ w : E3, w = ⟪w, e 0⟫ • e 0 + ⟪w, e 1⟫ • e 1 + ⟪w, e 2⟫ • e 2) ∧
      berwaldExampleU x y = 1 - s ^ 2 ∧ berwaldExampleF x y = r / (s * (s - a) ^ 2) ∧
      (∀ i : Fin 3, fderiv ℝ (berwaldExampleF x) y (e i) = match i with
        | 0 => 1 / (s * (s - a) ^ 2) | 1 => b * (2 * s - a) / (s ^ 3 * (s - a) ^ 2) | 2 => 0) ∧
      (∀ i j : Fin 3, fderiv ℝ (fderiv ℝ (funkFactorP x)) y (e i) (e j) =
        match i, j with | 1, 1 => 1 / (r * s ^ 3) | 2, 2 => 1 / (r * s) | _, _ => 0) ∧
      (∀ i j : Fin 3, fundamentalTensor (berwaldExampleF x) y (e i) (e j) = match i, j with
        | 0, 0 => 1 / (s ^ 2 * (s - a) ^ 4)
        | 0, 1 => b * (2 * s - a) / (s ^ 4 * (s - a) ^ 4)
        | 1, 0 => b * (2 * s - a) / (s ^ 4 * (s - a) ^ 4)
        | 1, 1 => ((3 - 2 * s ^ 2) * (s - a) ^ 2 + b ^ 2 * (2 * s - a) ^ 2) /
            (s ^ 6 * (s - a) ^ 4)
        | 2, 2 => 1 / (s ^ 4 * (s - a) ^ 2) | _, _ => 0) := by
  let r : ℝ := ‖y‖; have hr : 0 < r := norm_pos_iff.mpr hy; let e₀ : E3 := r⁻¹ • y
  have he₀ : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hr.ne']; rfl
  let a : ℝ := ⟪x, e₀⟫; let x_perp : E3 := x - a • e₀; let b : ℝ := ‖x_perp‖
  have hxp_orth : ⟪e₀, x_perp⟫ = 0 := by
    simp only [x_perp, a, inner_sub_right, real_inner_smul_right, he₀, mul_one,
      real_inner_comm e₀ x, sub_self]
  have hab_lt : a ^ 2 + b ^ 2 < 1 := by
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₀]
    have h1 : ‖x_perp‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 := by
      simp only [x_perp, a, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        he₀_norm, mul_one, real_inner_smul_right]; ring
    linarith [one_sub_norm_sq_pos hx]
  have h1b : 0 < 1 - b ^ 2 := by nlinarith [sq_nonneg a]
  let s : ℝ := Real.sqrt (1 - b ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr h1b
  have hs_sq : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b.le
  have hsa : 0 < s - a := by nlinarith
  have hb_sq : b ^ 2 = 1 - s ^ 2 := by linarith
  obtain ⟨e₁, he₁, h01, hxp_eq⟩ :
      ∃ e₁ : E3, ⟪e₁, e₁⟫ = 1 ∧ ⟪e₀, e₁⟫ = 0 ∧ x_perp = b • e₁ := by
    by_cases hxp : x_perp = 0
    · obtain ⟨e₁, he₁, h01⟩ := exists_unit_orth e₀ he₀; exact ⟨e₁, he₁, h01, by simp [b, hxp]⟩
    · have hb_pos : 0 < b := norm_pos_iff.mpr hxp
      exact ⟨b⁻¹ • x_perp, by rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [hb_pos.ne']; rfl,
        by rw [real_inner_smul_right, hxp_orth, mul_zero], by simp [smul_smul, hb_pos.ne']⟩
  let e : Fin 3 → E3 := ![e₀, e₁, cross3 e₀ e₁]; have ⟨hc0, hc1, hc2⟩ := cross3_inner e₀ e₁
  have horth : ∀ i j : Fin 3, ⟪e i, e j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [e]
    all_goals first
      | exact he₀ | exact h01 | exact hc0 | exact he₁ | exact hc1
      | (rwa [real_inner_comm]) | (rw [hc2, he₀, he₁, h01]; ring)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ e j i
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Q]; simpa [PiLp.inner_apply, mul_comm] using horth i j)
  have hy_eq : y = r • e 0 := by simp [e, e₀, smul_smul, hr.ne']
  have hx_eq : x = a • e 0 + b • e 1 := by simp [e, x_perp, ← hxp_eq]
  have hy_norm : ‖y‖ ^ 2 = r ^ 2 := rfl
  have hx_norm : ‖x‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hx_eq]; simp only [inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, horth, ↓reduceIte, Fin.reduceEq]; ring
  have hxy : ⟪x, y⟫ = a * r := by
    rw [hx_eq, hy_eq]; simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      horth, ↓reduceIte, Fin.reduceEq]; ring
  have hye : ∀ i : Fin 3, ⟪y, e i⟫ = if i = 0 then r else 0 := fun i ↦ by
    rw [hy_eq, real_inner_smul_left, horth 0 i]; fin_cases i <;> simp
  have hxe : ∀ i : Fin 3, ⟪x, e i⟫ = match i with | 0 => a | 1 => b | 2 => 0 := fun i ↦ by
    rw [hx_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth 0 i, horth 1 i]
    fin_cases i <;> simp
  have h1x : 1 - ‖x‖ ^ 2 = (s - a) * (s + a) := by rw [hx_norm]; nlinarith
  have hsp : 0 < s + a := by have := one_sub_norm_sq_pos hx; nlinarith
  have hD : Real.sqrt (berwaldRadicand x y) = r * s := by
    rw [show berwaldRadicand x y = (r * s) ^ 2 by
      rw [berwaldRadicand_apply, hy_norm, hx_norm, hxy]; nlinarith,
      Real.sqrt_sq (mul_pos hr hs).le]
  have hP : funkFactorP x y = r / (s - a) := by
    rw [funkFactorP_apply, hD, hxy, h1x]; field_simp [hsa.ne', hsp.ne']
  have hF : berwaldExampleF x y = r / (s * (s - a) ^ 2) := by
    rw [berwaldExampleF_eq_sq_div hx, hP, hD]; field_simp [hr.ne', hs.ne', hsa.ne']
  have hdP : ∀ i : Fin 3, fderiv ℝ (funkFactorP x) y (e i) =
      match i with | 0 => 1 / (s - a) | 1 => b / (s * (s - a)) | 2 => 0 := fun i ↦ by
    rw [fderiv_funkFactorP_vel_apply hx hy, hye, hxe, hP, hD]
    fin_cases i <;> (dsimp; field_simp; ring)
  have hdD : ∀ i : Fin 3, fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z)) y (e i) =
      match i with | 0 => s | 1 => a * b / s | 2 => 0 := fun i ↦ by
    rw [fderiv_sqrt_radicand_vel_apply hx hy, hye, hxe, h1x, hxy, hD]
    fin_cases i <;> (dsimp; field_simp; ring)
  have hdF : ∀ i : Fin 3, fderiv ℝ (berwaldExampleF x) y (e i) = match i with
      | 0 => 1 / (s * (s - a) ^ 2) | 1 => b * (2 * s - a) / (s ^ 3 * (s - a) ^ 2) | 2 => 0 := by
    intro i; rw [fderiv_berwaldExampleF_vel_apply hx hy, hP, hF, hdP, hdD, hD]
    fin_cases i
    · dsimp; field_simp; ring
    · dsimp; field_simp
    · simp
  have hPyy : ∀ i j : Fin 3, fderiv ℝ (fderiv ℝ (funkFactorP x)) y (e i) (e j) =
      match i, j with | 1, 1 => 1 / (r * s ^ 3) | 2, 2 => 1 / (r * s) | _, _ => 0 := fun i j ↦ by
    rw [fderiv2_funkFactorP_vel_apply hx hy, horth, hdP, hdP, hxe, hdD, hD]
    fin_cases i <;> fin_cases j <;> (dsimp; field_simp; (try rw [hb_sq]); (try field_simp); ring)
  have hDyy : ∀ i j : Fin 3,
      fderiv ℝ (fderiv ℝ (fun z ↦ Real.sqrt (berwaldRadicand x z))) y (e i) (e j) =
        match i, j with
        | 1, 1 => (s ^ 2 - a ^ 2) / (r * s ^ 3)
        | 2, 2 => (s ^ 2 - a ^ 2) / (r * s) | _, _ => 0 := fun i j ↦ by
    rw [fderiv2_sqrt_radicand_vel_apply hx hy, horth, h1x, hxe, hxe, hdD, hdD, hD]
    fin_cases i <;> fin_cases j <;> (dsimp; field_simp; (try rw [hb_sq]); (try field_simp); ring)
  refine ⟨e, a, b, r, s, horth, hr, hs, hs_sq, hsa, fun w ↦ by
      ext k; have hrow : ∑ j : Fin 3, (∑ i : Fin 3, e i k * e i j) * w j = w k := by
        simpa [Q, Matrix.mul_apply, Matrix.transpose_apply] using
          (show ∑ j : Fin 3, (Q * Qᵀ) k j * w j = w k by simp [hQQt, Matrix.one_apply])
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three] at hrow ⊢; linarith,
    by rw [berwaldExampleU_apply, hx_norm, hxy, hy_norm]; field_simp [hr.ne']; linarith,
    hF, hdF, hPyy, fun i j ↦ by
      rw [fundamentalTensor_berwaldExampleF_apply hx hy, hdF, hdF, hF, hdP, hdP, hP, hPyy,
        hdD, hdD, hDyy, hD]
      fin_cases i <;> fin_cases j <;> (dsimp; field_simp; field_simp; (try rw [hb_sq]); ring)⟩
/-- For every `x ∈ B³`, `berwaldExampleF x` is a Minkowski norm on `ℝ³` via the exact
sum-of-squares decomposition of its fundamental tensor. -/
theorem isMinkowskiNorm_berwaldExampleF {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsMinkowskiNorm (berwaldExampleF x) := by
  refine ⟨berwaldExampleF_nonneg hx, berwaldExampleF_zero x, fun y hy ↦ berwaldExampleF_pos hx hy,
    isPosHomogeneousOn_berwaldExampleF hx, contDiffOn_slice_vel' contDiffOn_berwaldExampleF hx,
    fun y hy w hw ↦ ?_⟩
  obtain ⟨e, a, b, _, s, _, _, hs, hs_sq, hsa, hexp, _, _, _, _, hg⟩ :=
    exists_adapted_frame_eval hx hy
  set w₀ := ⟪w, e 0⟫; set w₁ := ⟪w, e 1⟫; set w₂ := ⟪w, e 2⟫
  have hw_eq : w = w₀ • e 0 + w₁ • e 1 + w₂ • e 2 := hexp w
  set t1 := (w₀ + b * (2 * s - a) / s ^ 2 * w₁) ^ 2 / (s ^ 2 * (s - a) ^ 4)
  set t2 := (3 - 2 * s ^ 2) * w₁ ^ 2 / (s ^ 6 * (s - a) ^ 2)
  set t3 := w₂ ^ 2 / (s ^ 4 * (s - a) ^ 2)
  have hsos : fundamentalTensor (berwaldExampleF x) y w w = t1 + t2 + t3 := by
    have hlin : fundamentalTensor (berwaldExampleF x) y w w =
        w₀ ^ 2 * fundamentalTensor (berwaldExampleF x) y (e 0) (e 0) +
        2 * w₀ * w₁ * fundamentalTensor (berwaldExampleF x) y (e 0) (e 1) +
        w₁ ^ 2 * fundamentalTensor (berwaldExampleF x) y (e 1) (e 1) +
        w₂ ^ 2 * fundamentalTensor (berwaldExampleF x) y (e 2) (e 2) := by
      conv_lhs => rw [hw_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg 0 2, hg 2 0, hg 1 2,
        hg 2 1, show fundamentalTensor (berwaldExampleF x) y (e 1) (e 0) =
          fundamentalTensor (berwaldExampleF x) y (e 0) (e 1) by rw [hg 1 0, hg 0 1]; rfl]; ring
    rw [hlin, hg 0 0, hg 0 1, hg 1 1, hg 2 2]; dsimp [t1, t2, t3]; field_simp; field_simp; ring
  have h3s : 0 < 3 - 2 * s ^ 2 := by nlinarith [hs_sq, sq_nonneg b]
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  rw [hsos]; by_contra hle; push Not at hle
  have hw2 : w₂ = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (show t3 = 0 by linarith)).resolve_right (by positivity))
  have hw1 : w₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp
    (show t2 = 0 by linarith)).resolve_right (by positivity))).resolve_left h3s.ne')
  have hw0 : w₀ = 0 := by
    have h0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (show t1 = 0 by linarith)).resolve_right
      (by positivity))
    rw [hw1, mul_zero, add_zero] at h0; exact h0
  apply hw; rw [hw_eq, hw0, hw1, hw2]; simp
/-- `berwaldExampleF` is a smooth Finsler metric on the open unit ball `B³ = Metric.ball 0 1`. -/
theorem isSmoothFinslerMetricOn_berwaldExampleF :
    IsSmoothFinslerMetricOn berwaldExampleF (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨contDiffOn_berwaldExampleF, fun _ hx ↦ isMinkowskiNorm_berwaldExampleF hx⟩

/-! ### 4. Spray Coefficients, Projective Flatness, Vanishing Curvature, and Mean Berwald -/

private lemma hasFDerivAt_pair_left' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E3 × E3 → G} {x y : E3} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))
private lemma hasFDerivAt_pair_right' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E3 × E3 → G} {x y : E3} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E3 E3)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))
private lemma fderiv_slice_ev {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (x, y) ∧
    ((fun z ↦ fderiv ℝ (f z) y) =ᶠ[𝓝 x]
      fun z ↦ (fderiv ℝ (Function.uncurry f) (z, y)).comp (ContinuousLinearMap.inr ℝ E3 E3)) ∧
    ((fun u ↦ fderiv ℝ (fun z ↦ f z u) x) =ᶠ[𝓝 y]
      fun u ↦ (fderiv ℝ (Function.uncurry f) (x, u)).comp (ContinuousLinearMap.inl ℝ E3 E3)) := by
  have hS : IsOpen (B3 ×ˢ C0) := Metric.isOpen_ball.prod isOpen_compl_singleton
  have hmem : ∀ {a b : E3}, a ∈ B3 → b ≠ 0 → (a, b) ∈ B3 ×ˢ C0 := fun ha hb ↦ ⟨ha, hb⟩
  exact ⟨hf.contDiffAt (hS.mem_nhds (hmem hx hy)),
    ev_ball hx fun _ hz ↦ (hasFDerivAt_pair_right'
      ((hf.contDiffAt (hS.mem_nhds (hmem hz hy))).differentiableAt (by simp))).fderiv,
    ev_compl hy fun _ hu ↦ (hasFDerivAt_pair_left'
      ((hf.contDiffAt (hS.mem_nhds (hmem hx hu))).differentiableAt (by simp))).fderiv⟩
private lemma fderiv_mixed_pair' {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0)
    (v w : E3) :
    fderiv ℝ (fun u ↦ fderiv ℝ (fun z ↦ f z u) x v) y w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, w) (v, 0) ∧
    fderiv ℝ (fun z ↦ fderiv ℝ (f z) y w) x v =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun z ↦ f z u) x v) y w := by
  obtain ⟨hf_cd, hevx, hevy⟩ := fderiv_slice_ev hf hx hy
  have hd := (hf_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (f z) y w) x v =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (v, 0) (0, w) := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ ((0 : E3), w)).hasFDerivAt.comp (x, y) hd.hasFDerivAt
    have hev : (fun z ↦ fderiv ℝ (f z) y w) =ᶠ[𝓝 x]
        fun z ↦ fderiv ℝ (Function.uncurry f) (z, y) (0, w) :=
      hevx.mono fun _ hz ↦ by dsimp only at hz ⊢; rw [hz]; rfl
    rw [hev.fderiv_eq]
    exact (DFunLike.congr_fun (hasFDerivAt_pair_left' hc.differentiableAt).fderiv v).trans
      (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hc.fderiv]; rfl)
  have h2 : fderiv ℝ (fun u ↦ fderiv ℝ (fun z ↦ f z u) x v) y w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, w) (v, 0) := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ (v, (0 : E3))).hasFDerivAt.comp (x, y) hd.hasFDerivAt
    have hev : (fun u ↦ fderiv ℝ (fun z ↦ f z u) x v) =ᶠ[𝓝 y]
        fun u ↦ fderiv ℝ (Function.uncurry f) (x, u) (v, 0) :=
      hevy.mono fun _ hu ↦ by dsimp only at hu ⊢; rw [hu]; rfl
    rw [hev.fderiv_eq]
    exact (DFunLike.congr_fun (hasFDerivAt_pair_right' hc.differentiableAt).fderiv w).trans
      (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hc.fderiv]; rfl)
  exact ⟨h2, by rw [h1, h2,
    ((hf_cd.of_le (by simp) : ContDiffAt ℝ 2 _ (x, y)).isSymmSndFDerivAt (by simp)).eq (v, 0) (0,
      w)]⟩
private lemma fderiv_diag_pos_self' {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0)
    (w : E3) : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ f z v) x v) y w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, w) (y, 0) +
        fderiv ℝ (fun z ↦ f z y) x w := by
  obtain ⟨hf_cd, _, hevy⟩ := fderiv_slice_ev hf hx hy
  have hd := (hf_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hB : HasFDerivAt (fun v : E3 ↦ (v, (0 : E3))) (ContinuousLinearMap.inl ℝ E3 E3) y :=
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (0 : E3) y)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hev : (fun v ↦ fderiv ℝ (fun z ↦ f z v) x v) =ᶠ[𝓝 y]
      fun v ↦ fderiv ℝ (Function.uncurry f) (x, v) (v, 0) :=
    hevy.mono fun _ hv ↦ by dsimp only at hv ⊢; rw [hv]; rfl
  rw [hev.fderiv_eq, ((hasFDerivAt_pair_right' hd).clm_apply hB).fderiv]
  have hdx : fderiv ℝ (Function.uncurry f) (x, y) (w, 0) = fderiv ℝ (fun z ↦ f z y) x w :=
    (DFunLike.congr_fun (hasFDerivAt_pair_left' (hf_cd.differentiableAt (by simp))).fderiv w).symm
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, hdx]; ring
private lemma diffAt_vel_deriv_map_pos' {f : E3 → E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (B3 ×ˢ C0)) {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ (f z) y) x := by
  obtain ⟨hf_cd, hevx, _⟩ := fderiv_slice_ev hf hx hy
  let T : ((E3 × E3) →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip (ContinuousLinearMap.inr ℝ E3 E3)
  exact (hasFDerivAt_pair_left' (T.differentiableAt.comp (x, y)
    ((hf_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero))
    ).differentiableAt.congr_of_eventuallyEq hevx
private lemma fderiv_funkFactorP_self {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    fderiv ℝ (funkFactorP x) y y = funkFactorP x y := by
  simpa only [one_mul] using (isPosHomogeneousOn_funkFactorP x).fderiv_apply_self_real hy
    (diffAt_vel contDiffOn_funkFactorP hx hy)
private lemma fderiv_berwaldExampleF_pos_eq {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (w : E3) :
    fderiv ℝ (fun z ↦ berwaldExampleF z y) x w =
      fderiv ℝ (fun v ↦ funkFactorP x v * berwaldExampleF x v) y w := by
  have hD := (Real.sqrt_pos.mpr (berwaldRadicand_pos hx hy)).ne'
  rw [(ev_ball hx fun _ hz ↦ berwaldExampleF_eq_sq_div hz).fderiv_eq,
    (hasFDerivAt_div' ((hasFDerivAt_funkFactorP_pos hx hy).pow 2)
      (hasFDerivAt_sqrt_radicand_pos hx hy) hD).fderiv,
    show (fun v ↦ funkFactorP x v * berwaldExampleF x v) =
      fun v ↦ funkFactorP x v ^ 3 / Real.sqrt (berwaldRadicand x v) from
        funext fun v ↦ by rw [berwaldExampleF_eq_sq_div hx]; ring,
    (hasFDerivAt_div' ((hasFDerivAt_funkFactorP_vel hx hy).pow 3)
      (hasFDerivAt_sqrt_radicand_vel hx hy) hD).fderiv]
  simp only [sub_apply, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
  have hP_eq := funkFactorP_mul_one_sub (y := y) hx; have hQ_eq := funkFactorP_quad_eq hx hy
  field_simp [hD]; linear_combination funkFactorP x y ^ 2 * ⟪y, w⟫ * hP_eq +
    funkFactorP x y ^ 2 * ⟪x, w⟫ * (funkFactorP x y * hP_eq - hQ_eq)
private lemma fderiv_berwaldExampleF_pos_self {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    fderiv ℝ (fun z ↦ berwaldExampleF z y) x y = 2 * funkFactorP x y * berwaldExampleF x y := by
  rw [fderiv_berwaldExampleF_pos_eq hx hy y]
  have hhom : LorentzFinsler.IsPosHomogeneousOn 2 C0
      (fun v ↦ funkFactorP x v * berwaldExampleF x v) := by
    simpa only [one_add_one_eq_two] using
      (isPosHomogeneousOn_funkFactorP x).mul (isPosHomogeneousOn_berwaldExampleF hx)
  simpa only [mul_assoc] using hhom.fderiv_apply_self_real hy
    ((diffAt_vel contDiffOn_funkFactorP hx hy).fun_mul
      (diffAt_vel contDiffOn_berwaldExampleF hx hy))
private lemma hamel_berwaldExampleF {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (w : E3) :
    fderiv ℝ (fun z ↦ fderiv ℝ (berwaldExampleF z) y w) x y =
      fderiv ℝ (fun z ↦ berwaldExampleF z y) x w := by
  obtain ⟨h2, heq_mix⟩ := fderiv_mixed_pair' contDiffOn_berwaldExampleF hx hy y w
  have hdiag := fderiv_diag_pos_self' contDiffOn_berwaldExampleF hx hy w
  have hdiff := (diffAt_vel contDiffOn_funkFactorP hx hy).fun_mul
    (diffAt_vel contDiffOn_berwaldExampleF hx hy)
  have hphi : (fun v ↦ fderiv ℝ (fun z ↦ berwaldExampleF z v) x v) =ᶠ[𝓝 y]
      fun v ↦ 2 * (funkFactorP x v * berwaldExampleF x v) :=
    ev_compl hy fun _ hv ↦ by rw [fderiv_berwaldExampleF_pos_self hx hv]; ring
  have hphi_d : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ berwaldExampleF z v) x v) y w =
      2 * fderiv ℝ (fun z ↦ berwaldExampleF z y) x w := by
    rw [hphi.fderiv_eq, (hdiff.hasFDerivAt.const_mul 2).fderiv, smul_apply, smul_eq_mul,
      fderiv_berwaldExampleF_pos_eq hx hy w]
  linarith
/-- The geodesic spray coefficients of `berwaldExampleF` are `G(x, y) = P(x, y) • y`. -/
theorem sprayCoeff_berwaldExampleF {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    sprayCoeff berwaldExampleF x y = funkFactorP x y • y := by
  have hFx : IsMinkowskiNorm (berwaldExampleF x) := isMinkowskiNorm_berwaldExampleF hx
  have hrhs : ∀ w : E3,
      fundamentalTensor (berwaldExampleF x) y ((2 : ℝ) • sprayCoeff berwaldExampleF x y) w =
      fundamentalTensor (berwaldExampleF x) y ((2 : ℝ) • (funkFactorP x y • y)) w := fun w ↦ by
    rw [fundamentalTensor_two_smul_sprayCoeff hFx hy w, sprayRHS_apply]
    have hvel : ∀ z ∈ B3, velDerivHalfSq berwaldExampleF z y =
        berwaldExampleF z y • fderiv ℝ (berwaldExampleF z) y := fun z hz ↦
      fderiv_half_sq_at (diffAt_vel contDiffOn_berwaldExampleF hz hy)
    have hpos : posDerivHalfSq berwaldExampleF x y w =
        berwaldExampleF x y * fderiv ℝ (fun z ↦ berwaldExampleF z y) x w := by
      rw [posDerivHalfSq_apply, show (fun z ↦ halfSq (berwaldExampleF z) y) =
          fun z ↦ (1 / 2 : ℝ) * berwaldExampleF z y ^ 2 from
            funext fun _ ↦ by rw [halfSq_apply]; ring,
        fderiv_half_sq_at (diffAt_pos contDiffOn_berwaldExampleF hx hy)]
      simp only [smul_apply, smul_eq_mul]
    have hdx_F := diffAt_pos contDiffOn_berwaldExampleF hx hy
    have hdx_map := diffAt_vel_deriv_map_pos' contDiffOn_berwaldExampleF hx hy
    have hdx_dF : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (berwaldExampleF z) y w) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x hdx_map
    have hdx_vel : DifferentiableAt ℝ (fun z ↦ velDerivHalfSq berwaldExampleF z y) x :=
      (hdx_F.smul hdx_map).congr_of_eventuallyEq (ev_ball hx fun _ hz ↦ hvel _ hz)
    have hv_d : fderiv ℝ (fun z ↦ velDerivHalfSq berwaldExampleF z y) x y w =
        fderiv ℝ (fun z ↦ velDerivHalfSq berwaldExampleF z y w) x y :=
      (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
        hdx_vel.hasFDerivAt).fderiv y).symm
    have hev_v : (fun z ↦ velDerivHalfSq berwaldExampleF z y w) =ᶠ[𝓝 x]
        fun z ↦ berwaldExampleF z y * fderiv ℝ (berwaldExampleF z) y w :=
      ev_ball hx fun _ hz ↦ by rw [hvel _ hz]; simp
    rw [hv_d, hev_v.fderiv_eq, (hdx_F.hasFDerivAt.fun_mul hdx_dF.hasFDerivAt).fderiv, hpos]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_berwaldExampleF_pos_self hx hy,
      hamel_berwaldExampleF hx hy w, map_smul, hFx.fundamentalTensor_apply_self_left hy,
      ← velDerivHalfSq_apply, hvel x hx]; ring
  set d := (2 : ℝ) • sprayCoeff berwaldExampleF x y - (2 : ℝ) • (funkFactorP x y • y)
  have hd_zero : d = 0 := by
    by_contra hne
    exact (hFx.fundamentalTensor_pos hy hne).ne' (by simp only [d, map_sub, sub_apply, hrhs,
      sub_self])
  exact smul_right_injective E3 (by norm_num : (2 : ℝ) ≠ 0) (sub_eq_zero.mp hd_zero)
/-- `berwaldExampleF` is projectively flat on `B³ = Metric.ball 0 1`. -/
theorem isProjectivelyFlatOn_berwaldExampleF :
    IsProjectivelyFlatOn berwaldExampleF (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [isProjectivelyFlatOn_iff_sprayCoeff_collinear Metric.isOpen_ball
    isSmoothFinslerMetricOn_berwaldExampleF]
  exact ⟨funkFactorP, fun _ hx _ hy ↦ sprayCoeff_berwaldExampleF hx hy⟩
private lemma funkFactorP_mixed_deriv {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) (u : E3) :
    fderiv ℝ (fun z ↦ fderiv ℝ (funkFactorP z) y u) x y =
      funkFactorP x y * fderiv ℝ (funkFactorP x) y u := by
  have hd2 := diffAt_fderiv_vel contDiffOn_funkFactorP hx hy
  have hPe2 : fderiv ℝ (fderiv ℝ (funkFactorP x)) y u y = 0 := by
    have h0 : LorentzFinsler.IsPosHomogeneousOn 0 C0 (fderiv ℝ (funkFactorP x)) := by
      simpa only [sub_self] using (isPosHomogeneousOn_funkFactorP x).fderiv isOpen_compl_singleton
        LorentzFinsler.isPosCone_compl_singleton_zero fun w hw ↦
          (diffAt_vel contDiffOn_funkFactorP hx hw).differentiableWithinAt
    have he := h0.fderiv_apply_self hy hd2; rw [zero_smul] at he
    rw [(((contDiffAt_slice_vel contDiffOn_funkFactorP hx hy).of_le (by simp) :
      ContDiffAt ℝ 2 _ y).isSymmSndFDerivAt (by simp)).eq u y, he, zero_apply]
  have hev2 : (fun v ↦ fderiv ℝ (fun z ↦ funkFactorP z v) x y) =ᶠ[𝓝 y]
      fun v ↦ funkFactorP x v * fderiv ℝ (funkFactorP x) v y :=
    ev_compl hy fun _ hv ↦ by rw [fderiv_funkFactorP_pos_eq hx hv]; simp
  have hd_dPy : HasFDerivAt (fun v ↦ fderiv ℝ (funkFactorP x) v y)
      ((ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ (fderiv ℝ (funkFactorP x)) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp y hd2.hasFDerivAt
  rw [(fderiv_mixed_pair' contDiffOn_funkFactorP hx hy y u).2, hev2.fderiv_eq,
    ((diffAt_vel contDiffOn_funkFactorP hx hy).hasFDerivAt.fun_mul hd_dPy).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, fderiv_funkFactorP_self hx hy, hPe2]; ring
/-- `berwaldExampleF` is $R$-flat on `B³ = Metric.ball 0 1`. -/
theorem riemannCurvature_berwaldExampleF {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    riemannCurvature berwaldExampleF x y = 0 := by
  have hF₀ : IsSmoothFinslerMetricOn (fun _ v : E3 ↦ ‖v‖) B3 :=
    ⟨isSmoothFinslerMetric_euclidean.1.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl),
      fun _ _ ↦ isMinkowskiNorm_norm⟩
  ext u
  have hR := riemannCurvature_of_spray_add_smul Metric.isOpen_ball hF₀
    isSmoothFinslerMetricOn_berwaldExampleF contDiffOn_funkFactorP
    (fun z _ ↦ isPosHomogeneousOn_funkFactorP z) (fun z hz v hv ↦ by
      rw [sprayCoeff_euclidean, zero_add, sprayCoeff_berwaldExampleF hz hv]) hx hy u
  simp only [riemannCurvature_euclidean, nonlinearConn_euclidean, sub_zero, zero_apply,
    map_zero] at hR
  rw [hR, fderiv_funkFactorP_pos_eq hx hy, funkFactorP_mixed_deriv hx hy u]
  simp only [smul_apply, smul_eq_mul, fderiv_funkFactorP_self hx hy, ← sq, sub_self, zero_smul,
    zero_add]
  rw [show 2 * (funkFactorP x y * fderiv ℝ (funkFactorP x) y u) -
      funkFactorP x y * fderiv ℝ (funkFactorP x) y u -
      funkFactorP x y * fderiv ℝ (funkFactorP x) y u = 0 by ring, zero_smul, zero_apply]
/-- `berwaldExampleF` has constant flag curvature `0` on `B³ = Metric.ball 0 1`. -/
theorem isConstantFlagCurvatureOn_berwaldExampleF :
    IsConstantFlagCurvatureOn berwaldExampleF (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 := by
  rw [isConstantFlagCurvatureOn_iff]; intro x hx y hy u
  rw [riemannCurvature_berwaldExampleF hx hy, zero_apply, zero_smul]
private lemma nonlinearConn_berwaldExampleF {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    nonlinearConn berwaldExampleF x y =
      (fderiv ℝ (funkFactorP x) y).smulRight y + funkFactorP x y • ContinuousLinearMap.id ℝ E3 := by
  have hfd := ((diffAt_vel contDiffOn_funkFactorP hx hy).hasFDerivAt.smul (hasFDerivAt_id y)).fderiv
  change fderiv ℝ (fun w ↦ funkFactorP x w • w) y = _ at hfd
  rw [nonlinearConn_def, (ev_compl hy fun _ hw ↦ sprayCoeff_berwaldExampleF hx hw).fderiv_eq, hfd]
  ext u; simp [add_comm]
/-- The mean Berwald curvature of `berwaldExampleF` is `E = 2 • D²_y P`. -/
theorem meanBerwaldCurvature_berwaldExampleF {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    meanBerwaldCurvature berwaldExampleF x y =
      (2 : ℝ) • fderiv ℝ (fderiv ℝ (funkFactorP x)) y := by
  have hsprayDiv : ∀ v ≠ 0, sprayDiv berwaldExampleF x v = 4 * funkFactorP x v := fun v hv ↦ by
    have hsum1 : ∑ m : Fin 3, fderiv ℝ (funkFactorP x) v (eVec m) * v m =
        fderiv ℝ (funkFactorP x) v v := by
      have hc := congrArg (fderiv ℝ (funkFactorP x) v) (show v = ∑ m : Fin 3, v m • eVec m by
        ext k; simp [eVec, EuclideanSpace.single, Pi.single_apply])
      rw [map_sum] at hc; rw [hc]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [sprayDiv_apply, nonlinearConn_berwaldExampleF hx hv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, hsum1, fderiv_funkFactorP_self hx hv]
    rw [show ∑ m : Fin 3, funkFactorP x v * (eVec m) m = 3 * funkFactorP x v by
      simp [eVec, EuclideanSpace.single]]; ring
  have hev2 : fderiv ℝ (sprayDiv berwaldExampleF x) =ᶠ[𝓝 y]
      fun v ↦ (4 : ℝ) • fderiv ℝ (funkFactorP x) v := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with v hv
    rw [(ev_compl hv fun _ hw ↦ hsprayDiv _ hw).fderiv_eq,
      ((diffAt_vel contDiffOn_funkFactorP hx hv).hasFDerivAt.const_mul 4).fderiv]
  ext v w
  rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv Metric.isOpen_ball
    isSmoothFinslerMetricOn_berwaldExampleF hx hy v w, hev2.fderiv_eq,
    fderiv_fun_const_smul (diffAt_fderiv_vel contDiffOn_funkFactorP hx hy)]
  simp only [smul_apply, smul_eq_mul]; ring
/-! ### 5. Spectral Invariants `trueG1`, `trueG2`, First Integrals, and Poisson Commuting -/

private noncomputable def rankOneMat (x y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    2 * berwaldExampleF x y * meanBerwaldCurvature berwaldExampleF x y (eVec i) (eVec j) +
    fderiv ℝ (berwaldExampleF x) y (eVec i) * fderiv ℝ (berwaldExampleF x) y (eVec j)
private noncomputable def frameM (a b s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![0, -(4 * b * (2 * s - a) / (3 - 2 * s ^ 2)), 0],
    ![0, 4 * s ^ 2 / (3 - 2 * s ^ 2), 0], ![0, 0, 4 * s ^ 2]]
private noncomputable def frameM1 (a b s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![1, b * (2 * s - a) / s ^ 2 - 4 * b * (2 * s - a) / (3 - 2 * s ^ 2), 0],
    ![0, 4 * s ^ 2 / (3 - 2 * s ^ 2), 0], ![0, 0, 4 * s ^ 2]]
private lemma bilin_conj_eq (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (e : Fin 3 → E3) (i j : Fin 3) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l ↦ e l k
    (Qᵀ * (Matrix.of fun k l ↦ B (eVec k) (eVec l)) * Q) i j = B (e i) (e j) := by
  intro Q
  have hexp : ∀ v : E3, v = ∑ k : Fin 3, v k • eVec k := fun v ↦ by
    ext m; simp [eVec, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hexp (e i), hexp (e j)]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Q,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
private lemma berwaldExampleEndoMat_frame_eq {x y : E3} (hx : x ∈ B3) (hy : y ≠ 0) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b s : ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ 0 < s ∧ 0 < 3 - 2 * s ^ 2 ∧ berwaldExampleU x y = 1 - s ^ 2 ∧
      berwaldExampleEndoMat x y = Q * frameM a b s * Qᵀ ∧
      Qᵀ * rankOneMat x y * Q =
        (Qᵀ * fundamentalMatrix (berwaldExampleF x) y * Q) * frameM1 a b s := by
  obtain ⟨e, a, b, r, s, horth, hr, hs, hs_sq, hsa, _, hu, hF, hdF, hPyy, hg⟩ :=
    exists_adapted_frame_eval hx hy
  have h3s : 0 < 3 - 2 * s ^ 2 := by nlinarith [hs_sq, sq_nonneg b]
  have h3s_ne : 3 - 2 * s ^ 2 ≠ 0 := h3s.ne'
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l ↦ e l k
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Q]; simpa [PiLp.inner_apply, mul_comm] using horth i j
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  let g := fundamentalMatrix (berwaldExampleF x) y
  let E_low : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    meanBerwaldCurvature berwaldExampleF x y (eVec i) (eVec j)
  have hQgQ : ∀ i j, (Qᵀ * g * Q) i j = fundamentalTensor (berwaldExampleF x) y (e i) (e j) :=
    fun i j ↦ bilin_conj_eq (fundamentalTensor (berwaldExampleF x) y) e i j
  have hQEQ : ∀ i j, (Qᵀ * E_low * Q) i j =
      2 * fderiv ℝ (fderiv ℝ (funkFactorP x)) y (e i) (e j) := fun i j ↦ by
    rw [bilin_conj_eq (meanBerwaldCurvature berwaldExampleF x y) e i j,
      meanBerwaldCurvature_berwaldExampleF hx hy]; simp
  have hmat1 : Qᵀ * ((2 * berwaldExampleF x y) • E_low) * Q = (Qᵀ * g * Q) * frameM a b s := by
    ext i j
    rw [show (Qᵀ * ((2 * berwaldExampleF x y) • E_low) * Q) i j =
      (2 * berwaldExampleF x y) * (Qᵀ * E_low * Q) i j by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul],
      hQEQ, hF, hPyy, Matrix.mul_apply, Fin.sum_univ_three]; simp only [hQgQ, hg]
    fin_cases i <;> fin_cases j
    all_goals dsimp [frameM]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp
    all_goals ring
  have hg_inv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr
    ((isMinkowskiNorm_berwaldExampleF hx).fundamentalMatrix_posDef hy).det_pos.ne')
  have hendo : berwaldExampleEndoMat x y = Q * frameM a b s * Qᵀ := by
    have h1 := congrArg (fun A ↦ g⁻¹ * Q * A * Qᵀ) hmat1
    have hL : g⁻¹ * Q * (Qᵀ * ((2 * berwaldExampleF x y) • E_low) * Q) * Qᵀ =
        berwaldExampleEndoMat x y := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q, hQQt, Matrix.one_mul,
        Matrix.mul_one, berwaldExampleEndoMat_apply, Matrix.mul_smul]
    have hR : g⁻¹ * Q * ((Qᵀ * g * Q) * frameM a b s) * Qᵀ = Q * frameM a b s * Qᵀ := by
      calc _ = (g⁻¹ * ((Q * Qᵀ) * g)) * (Q * frameM a b s * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = Q * frameM a b s * Qᵀ := by rw [hQQt, Matrix.one_mul, hg_inv, Matrix.one_mul]
    exact hL.symm.trans (h1.trans hR)
  let B_rk : E3 →L[ℝ] E3 →L[ℝ] ℝ := (2 * berwaldExampleF x y) •
    meanBerwaldCurvature berwaldExampleF x y +
      (fderiv ℝ (berwaldExampleF x) y).smulRight (fderiv ℝ (berwaldExampleF x) y)
  have hQrkQ : ∀ i j, (Qᵀ * rankOneMat x y * Q) i j =
      2 * berwaldExampleF x y * (2 * fderiv ℝ (fderiv ℝ (funkFactorP x)) y (e i) (e j)) +
        fderiv ℝ (berwaldExampleF x) y (e i) * fderiv ℝ (berwaldExampleF x) y (e j) := by
    intro i j; rw [← (show (Matrix.of fun k l : Fin 3 ↦ B_rk (eVec k) (eVec l)) = rankOneMat x y by
      ext k l; simp [B_rk, rankOneMat]), bilin_conj_eq B_rk e i j]
    simp [B_rk, meanBerwaldCurvature_berwaldExampleF hx hy]
  refine ⟨Q, a, b, s, hQtQ, hQQt, hs, h3s, hu, hendo, ?_⟩
  change Qᵀ * rankOneMat x y * Q = (Qᵀ * g * Q) * frameM1 a b s
  ext i j; rw [hQrkQ, hF, hPyy, hdF, hdF, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hQgQ, hg]; fin_cases i <;> fin_cases j
  all_goals dsimp [frameM1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp
  all_goals ring
/-- The trace of `berwaldExampleEndoMat x y = 2 F g⁻¹ E` equals `trueG1 x y`. -/
theorem trace_berwaldExampleEndoMat {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    (berwaldExampleEndoMat x y).trace = trueG1 x y := by
  obtain ⟨Q, a, b, s, hQtQ, _, _, h3s, hu, hendo, _⟩ := berwaldExampleEndoMat_frame_eq hx hy
  rw [hendo, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, trueG1_apply, hu]
  simp only [frameM, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (1 : ℝ) + 2 * (1 - s ^ 2) = 3 - 2 * s ^ 2 by ring, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -(4 * s ^ 2) * mul_inv_cancel₀ h3s.ne'
/-- The shifted characteristic polynomial `det(2 F g⁻¹ E + Λ I)` equals
`Λ³ + trueG1 x y * Λ² + trueG2 x y * Λ` for every `Λ : ℝ`. -/
theorem det_add_smul_berwaldExampleEndoMat {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) (Λ : ℝ) :
    (berwaldExampleEndoMat x y + Λ • 1).det = Λ ^ 3 + trueG1 x y * Λ ^ 2 + trueG2 x y * Λ := by
  obtain ⟨Q, a, b, s, _, hQQt, _, h3s, hu, hendo, _⟩ := berwaldExampleEndoMat_frame_eq hx hy
  rw [show berwaldExampleEndoMat x y + Λ • 1 = Q * (frameM a b s + Λ • 1) * Qᵀ by
      rw [hendo, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQQt],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQQt, Matrix.det_one,
    one_mul, trueG1_apply, trueG2_apply, hu, Matrix.det_fin_three]
  simp only [frameM, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
  rw [show (1 : ℝ) + 2 * (1 - s ^ 2) = 3 - 2 * s ^ 2 by ring, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  linear_combination -(4 * s ^ 2 * Λ ^ 2) * mul_inv_cancel₀ h3s.ne'
/-- The rank-one determinant ratio `det(2 F E_{ij} + F_{y^i} F_{y^j}) / det g` equals
`trueG2 x y`. -/
theorem det_rankOne_berwaldExample {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    (Matrix.of fun i j : Fin 3 ↦
      2 * berwaldExampleF x y * meanBerwaldCurvature berwaldExampleF x y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (berwaldExampleF x) y (EuclideanSpace.single i 1) *
        fderiv ℝ (berwaldExampleF x) y (EuclideanSpace.single j 1)).det /
      (fundamentalMatrix (berwaldExampleF x) y).det = trueG2 x y := by
  change (rankOneMat x y).det / (fundamentalMatrix (berwaldExampleF x) y).det = trueG2 x y
  obtain ⟨Q, a, b, s, hQtQ, _, _, h3s, hu, _, hmat2⟩ := berwaldExampleEndoMat_frame_eq hx hy
  have hdet_eq := congrArg (Matrix.det (n := Fin 3) (R := ℝ)) hmat2
  have hQdet : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQtQ, Matrix.det_one]
  simp only [Matrix.det_mul] at hdet_eq
  rw [mul_right_comm Qᵀ.det (rankOneMat x y).det, hQdet, one_mul,
    mul_right_comm Qᵀ.det (fundamentalMatrix (berwaldExampleF x) y).det, hQdet, one_mul] at hdet_eq
  have hg_ne : (fundamentalMatrix (berwaldExampleF x) y).det ≠ 0 :=
    ((isMinkowskiNorm_berwaldExampleF hx).fundamentalMatrix_posDef hy).det_pos.ne'
  rw [hdet_eq, mul_div_cancel_left₀ _ hg_ne, Matrix.det_fin_three, trueG2_apply, hu]
  simp only [frameM1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h3s_ne : 3 - 2 * s ^ 2 ≠ 0 := h3s.ne'
  rw [show (1 : ℝ) + 2 * (1 - s ^ 2) = 3 - 2 * s ^ 2 by ring]; field_simp; ring

private lemma berwaldExampleU_nonneg {x y : E3} (hy : y ≠ 0) : 0 ≤ berwaldExampleU x y := by
  rw [berwaldExampleU_apply, sub_nonneg, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hy))]
  have h := abs_real_inner_le_norm x y
  nlinarith [sq_abs ⟪x, y⟫, abs_nonneg ⟪x, y⟫, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
private lemma hasFDerivAt_inner_prod (x y : E3) :
    HasFDerivAt (fun p : E3 × E3 ↦ ⟪p.1, p.2⟫)
      ((innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E3 E3) +
        (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ E3 E3)) (x, y) :=
  (((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt (x := (x, y))).inner ℝ
    ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt (x := (x, y)))).congr_fderiv (by
      apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp [real_inner_comm]; ring)
private lemma hasFDerivAt_norm_sq_fst (x y : E3) :
    HasFDerivAt (fun p : E3 × E3 ↦ ‖p.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E3 E3)) (x, y) := by
  simpa [Function.comp_def] using
    (hasFDerivAt_norm_sq' x).comp (x, y) (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
private lemma hasFDerivAt_norm_sq_snd (x y : E3) :
    HasFDerivAt (fun p : E3 × E3 ↦ ‖p.2‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ E3 E3)) (x, y) := by
  simpa [Function.comp_def] using
    (hasFDerivAt_norm_sq' y).comp (x, y) (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt
private lemma hasFDerivAt_berwaldExampleU {x y : E3} (hy : y ≠ 0) :
    HasFDerivAt (Function.uncurry berwaldExampleU)
      ((2 : ℝ) • (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E3 E3) -
        ((2 * ⟪x, y⟫ / ‖y‖ ^ 2) • ((innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E3 E3) +
          (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ E3 E3)) -
         (2 * ⟪x, y⟫ ^ 2 / ‖y‖ ^ 4) • (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ E3 E3)))
      (x, y) := by
  have hy2 : ‖y‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  exact ((hasFDerivAt_norm_sq_fst x y).fun_sub (hasFDerivAt_div'
    ((hasFDerivAt_inner_prod x y).pow 2) (hasFDerivAt_norm_sq_snd x y) hy2)).congr_fderiv (by
    apply ContinuousLinearMap.ext; rintro ⟨v, w⟩
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
    field_simp [hy2]; ring)
/-- The invariant `berwaldExampleU` is a first integral of `berwaldExampleF`. -/
theorem sprayDeriv_berwaldExampleU {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    sprayDeriv berwaldExampleF berwaldExampleU x y = 0 := by
  have hy2 : ‖y‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  rw [sprayDeriv_apply, sprayCoeff_berwaldExampleF hx hy, (hasFDerivAt_berwaldExampleU hy).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]; field_simp [hy2]; ring
private lemma diffAt_phi1_phi2 {u : ℝ} (hu : 0 ≤ u) :
    DifferentiableAt ℝ (fun t : ℝ ↦ 8 * (1 - t ^ 2) / (1 + 2 * t)) u ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ 16 * (1 - t) ^ 2 / (1 + 2 * t)) u := by
  have hden : (1 : ℝ) + 2 * u ≠ 0 := by linarith
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + 2 * t) u :=
    (differentiableAt_const (1 : ℝ)).fun_add (differentiableAt_id.const_mul 2)
  exact ⟨(((differentiableAt_const (1 : ℝ)).fun_sub (differentiableAt_id.pow 2)).const_mul
    8).fun_div hd hden, ((((differentiableAt_const (1 : ℝ)).fun_sub differentiableAt_id).pow
    2).const_mul 16).fun_div hd hden⟩
private lemma sprayDeriv_comp_U {φ : ℝ → ℝ} {f : E3 → E3 → ℝ}
    (hf : Function.uncurry f = φ ∘ Function.uncurry berwaldExampleU) {x y : E3} (hx : x ∈ B3)
    (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ (berwaldExampleU x y)) :
    sprayDeriv berwaldExampleF f x y = 0 := by
  have hcomp := hφ.hasDerivAt.comp_hasFDerivAt (x, y) (hasFDerivAt_berwaldExampleU hy)
  rw [← hf] at hcomp
  rw [sprayDeriv_apply, hcomp.fderiv, smul_apply, ← (hasFDerivAt_berwaldExampleU hy).fderiv,
    ← sprayDeriv_apply, sprayDeriv_berwaldExampleU hx hy, smul_zero]
/-- `trueG1` is a first integral of `berwaldExampleF` on `B³ × (ℝ³ \ {0})`. -/
theorem sprayDeriv_trueG1 {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    sprayDeriv berwaldExampleF trueG1 x y = 0 :=
  sprayDeriv_comp_U (φ := fun t ↦ 8 * (1 - t ^ 2) / (1 + 2 * t)) rfl hx hy
    (diffAt_phi1_phi2 (berwaldExampleU_nonneg (x := x) hy)).1
/-- `trueG2` is a first integral of `berwaldExampleF` on `B³ × (ℝ³ \ {0})`. -/
theorem sprayDeriv_trueG2 {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    sprayDeriv berwaldExampleF trueG2 x y = 0 :=
  sprayDeriv_comp_U (φ := fun t ↦ 16 * (1 - t) ^ 2 / (1 + 2 * t)) rfl hx hy
    (diffAt_phi1_phi2 (berwaldExampleU_nonneg (x := x) hy)).2
/-- `trueG1` and `trueG2` Poisson-commute with respect to every contravariant tensor matrix `h`
and nonlinear connection `N`, because both depend smoothly on `berwaldExampleU`. -/
theorem finslerPoissonBracket_trueG1_trueG2 (h : Matrix (Fin 3) (Fin 3) ℝ)
    (N : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    {x y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    finslerPoissonBracket h N trueG1 trueG2 x y = 0 := by
  obtain ⟨hφ₁, hφ₂⟩ := diffAt_phi1_phi2 (berwaldExampleU_nonneg (x := x) hy)
  have hdu := (hasFDerivAt_berwaldExampleU (x := x) hy).differentiableAt
  have hch : ∀ {φ : ℝ → ℝ} (f : E3 → E3 → ℝ), (∀ a b, f a b = φ (berwaldExampleU a b)) →
      DifferentiableAt ℝ φ (berwaldExampleU x y) →
      fderiv ℝ (fun z ↦ f z y) x = deriv φ (berwaldExampleU x y) •
        fderiv ℝ (fun z ↦ berwaldExampleU z y) x ∧
      fderiv ℝ (f x) y = deriv φ (berwaldExampleU x y) • fderiv ℝ (berwaldExampleU x) y :=
    fun {φ} f hfeq hφ ↦ ⟨by
      have h := (hφ.hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_pair_left' hdu).differentiableAt.hasFDerivAt).fderiv
      rwa [show φ ∘ (fun z ↦ Function.uncurry berwaldExampleU (z, y)) = fun z ↦ f z y from
        funext fun z ↦ (hfeq z y).symm] at h, by
      have h := (hφ.hasDerivAt.comp_hasFDerivAt y
        (hasFDerivAt_pair_right' hdu).differentiableAt.hasFDerivAt).fderiv
      rwa [show φ ∘ berwaldExampleU x = f x from funext fun w ↦ (hfeq x w).symm] at h⟩
  obtain ⟨h1x, h1y⟩ := hch trueG1 (fun _ _ ↦ rfl) hφ₁
  obtain ⟨h2x, h2y⟩ := hch trueG2 (fun _ _ ↦ rfl) hφ₂
  rw [finslerPoissonBracket_apply, h1x, h1y, h2x, h2y]; simp only [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by ring, mul_zero]
/-- `trueG1` and `trueG2` Poisson-commute with respect to the flat Euclidean metric `1`. -/
theorem finslerPoissonBracket_trueG1_trueG2_euclidean {x y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ≠ 0) : finslerPoissonBracket 1 0 trueG1 trueG2 x y = 0 :=
  finslerPoissonBracket_trueG1_trueG2 1 0 hy
/-- `trueG1` and `trueG2` Poisson-commute with respect to the Berwald metric `g(x, y)`. -/
theorem finslerPoissonBracket_trueG1_trueG2_berwald {x y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ≠ 0) :
    finslerPoissonBracket (fundamentalMatrix (berwaldExampleF x) y)⁻¹
      (nonlinearConn berwaldExampleF x y) trueG1 trueG2 x y = 0 :=
  finslerPoissonBracket_trueG1_trueG2 _ _ hy

/-! ### 6. Case-1 Disproofs of the Paper's Displayed Formulas (`main.tex:487, 492, 497`) -/
/-- Witness basepoint `x₀ = (0, 0, 0) ∈ B³`. -/
def witnessX0 : EuclideanSpace ℝ (Fin 3) := 0
/-- Definitional formula for `witnessX0`. -/
theorem witnessX0_def : witnessX0 = (0 : EuclideanSpace ℝ (Fin 3)) := by rfl
/-- Witness velocity `y₀ = (1, 0, 0) ≠ 0`. -/
def witnessY0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
/-- Definitional formula for `witnessY0`. -/
theorem witnessY0_def : witnessY0 = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by rfl
/-- Witness basepoint `x₁ = (3/5, 0, 0) ∈ B³`. -/
noncomputable def witnessX1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0]
/-- Definitional formula for `witnessX1`. -/
theorem witnessX1_def : witnessX1 = WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0] := by rfl
/-- Witness velocity `y₁ = (3, 5, 0) ≠ 0`. -/
def witnessY1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 : ℝ), 5, 0]
/-- Definitional formula for `witnessY1`. -/
theorem witnessY1_def : witnessY1 = WithLp.toLp 2 ![(3 : ℝ), 5, 0] := by rfl
private lemma inner_toLp3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, b₁, c₁] : E3), WithLp.toLp 2 ![a₂, b₂, c₂]⟫ =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring
private lemma norm_sq_toLp3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : E3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp3]; ring
private lemma witnessX0_mem : witnessX0 ∈ B3 := by simp [B3, witnessX0, Metric.mem_ball]
private lemma witnessY0_ne : witnessY0 ≠ 0 := fun h ↦ by
  have := congrArg (fun v : E3 ↦ v 0) h; simp [witnessY0] at this
private lemma witnessX1_mem : witnessX1 ∈ B3 := by
  have hsq : ‖witnessX1‖ ^ 2 = 9 / 25 := by rw [witnessX1_def, norm_sq_toLp3]; norm_num
  rw [B3, Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg witnessX1]
private lemma witnessY1_ne : witnessY1 ≠ 0 := fun h ↦ by
  have := congrArg (fun v : E3 ↦ v 0) h; simp [witnessY1] at this
private lemma witness0_vals : ‖witnessX0‖ ^ 2 = 0 ∧ ‖witnessY0‖ ^ 2 = 1 ∧
    ⟪witnessX0, witnessY0⟫ = 0 ∧ berwaldRadicand witnessX0 witnessY0 = 1 := by
  have hx0 : ‖witnessX0‖ ^ 2 = 0 := by simp [witnessX0]
  have hy0 : ‖witnessY0‖ ^ 2 = 1 := by rw [witnessY0_def, norm_sq_toLp3]; norm_num
  have hxy0 : ⟪witnessX0, witnessY0⟫ = 0 := by simp [witnessX0]
  exact ⟨hx0, hy0, hxy0, by rw [berwaldRadicand_apply, hx0, hy0, hxy0]; norm_num⟩
private lemma witness1_vals : ‖witnessX1‖ ^ 2 = 9 / 25 ∧ ‖witnessY1‖ ^ 2 = 34 ∧
    ⟪witnessX1, witnessY1⟫ = 9 / 5 ∧ berwaldRadicand witnessX1 witnessY1 = 25 ∧
    Real.sqrt (berwaldRadicand witnessX1 witnessY1) = 5 ∧ funkFactorP witnessX1 witnessY1 = 85 / 8 ∧
    berwaldExampleF witnessX1 witnessY1 = 1445 / 64 := by
  have hx2 : ‖witnessX1‖ ^ 2 = 9 / 25 := by rw [witnessX1_def, norm_sq_toLp3]; norm_num
  have hy2 : ‖witnessY1‖ ^ 2 = 34 := by rw [witnessY1_def, norm_sq_toLp3]; norm_num
  have hxy : ⟪witnessX1, witnessY1⟫ = 9 / 5 := by
    rw [witnessX1_def, witnessY1_def, inner_toLp3]; norm_num
  have hrad : berwaldRadicand witnessX1 witnessY1 = 25 := by
    rw [berwaldRadicand_apply, hx2, hy2, hxy]; norm_num
  have hD : Real.sqrt (berwaldRadicand witnessX1 witnessY1) = 5 := by
    rw [hrad, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hP : funkFactorP witnessX1 witnessY1 = 85 / 8 := by
    rw [funkFactorP_apply, hD, hxy, hx2]; norm_num
  exact ⟨hx2, hy2, hxy, hrad, hD, hP,
    by rw [berwaldExampleF_eq_sq_div witnessX1_mem, hP, hD]; norm_num⟩
private lemma witness1_basis_inner :
    (∀ i : Fin 3, ⟪witnessX1, eVec i⟫ = match i with | 0 => 3 / 5 | 1 => 0 | 2 => 0) ∧
    (∀ i : Fin 3, ⟪witnessY1, eVec i⟫ = match i with | 0 => 3 | 1 => 5 | 2 => 0) :=
  ⟨fun i ↦ by fin_cases i <;> simp [eVec, witnessX1, PiLp.inner_apply],
   fun i ↦ by fin_cases i <;> simp [eVec, witnessY1, PiLp.inner_apply]⟩
/-- Case-1 disproof for `paperExampleG1` at `(0, (1, 0, 0))`: `-1/4 ≠ 8 = trace`. -/
theorem paperExampleG1_witness0_ne_trace :
    paperExampleG1 witnessX0 witnessY0 = -(1 / 4 : ℝ) ∧
    (berwaldExampleEndoMat witnessX0 witnessY0).trace = 8 ∧
    paperExampleG1 witnessX0 witnessY0 ≠ (berwaldExampleEndoMat witnessX0 witnessY0).trace := by
  obtain ⟨hx0, hy0, hxy0, hr0⟩ := witness0_vals
  rw [trace_berwaldExampleEndoMat witnessX0_mem witnessY0_ne, paperExampleG1_apply, trueG1_apply,
    berwaldExampleU_apply, hr0, Real.sqrt_one, hx0, hy0, hxy0]; norm_num
/-- Case-1 disproof for `paperExampleG1` at `((3/5,0,0), (3,5,0))`: `-15625/154768 ≠ 1075/221`. -/
theorem paperExampleG1_witness1_ne_trace :
    paperExampleG1 witnessX1 witnessY1 = -(15625 / 154768 : ℝ) ∧
    (berwaldExampleEndoMat witnessX1 witnessY1).trace = 1075 / 221 ∧
    paperExampleG1 witnessX1 witnessY1 ≠ (berwaldExampleEndoMat witnessX1 witnessY1).trace := by
  obtain ⟨hx2, hy2, hxy, hrad, hD, _, _⟩ := witness1_vals
  rw [trace_berwaldExampleEndoMat witnessX1_mem witnessY1_ne, paperExampleG1_apply, trueG1_apply,
    berwaldExampleU_apply, hD, hrad, hx2, hy2, hxy]; norm_num
/-- Case-1 disproof for `paperExampleG2` at `(0, (1, 0, 0))`: `1 ≠ 16 = trueG2`. -/
theorem paperExampleG2_witness0_ne_trueG2 :
    paperExampleG2 witnessX0 witnessY0 = 1 ∧ trueG2 witnessX0 witnessY0 = 16 ∧
    paperExampleG2 witnessX0 witnessY0 ≠ trueG2 witnessX0 witnessY0 := by
  obtain ⟨hx0, hy0, hxy0, _⟩ := witness0_vals
  rw [paperExampleG2_apply, trueG2_apply, berwaldExampleU_apply, hx0, hy0, hxy0]; norm_num
/-- Case-1 disproof for `paperExampleG2` at `((3/5,0,0), (3,5,0))`: `2461/1768 ≠ 1250/221`. -/
theorem paperExampleG2_witness1_ne_trueG2 :
    paperExampleG2 witnessX1 witnessY1 = 2461 / 1768 ∧ trueG2 witnessX1 witnessY1 = 1250 / 221 ∧
    paperExampleG2 witnessX1 witnessY1 ≠ trueG2 witnessX1 witnessY1 := by
  obtain ⟨hx2, hy2, hxy, _, _, _, _⟩ := witness1_vals
  rw [paperExampleG2_apply, trueG2_apply, berwaldExampleU_apply, hx2, hy2, hxy]; norm_num

private def HasJet (da db dc : (E3 × E3) →L[ℝ] ℝ) (p : E3 × E3) (f : E3 × E3 → ℝ)
    (v α β γ : ℝ) : Prop := f p = v ∧ HasFDerivAt f (α • da + β • db + γ • dc) p
private lemma HasJet.const {da db dc p} (c : ℝ) : HasJet da db dc p (fun _ ↦ c) c 0 0 0 :=
  ⟨rfl, (hasFDerivAt_const c p).congr_fderiv (by simp)⟩
private lemma HasJet.add {da db dc p f g v₁ α₁ β₁ γ₁ v₂ α₂ β₂ γ₂}
    (hf : HasJet da db dc p f v₁ α₁ β₁ γ₁) (hg : HasJet da db dc p g v₂ α₂ β₂ γ₂) :
    HasJet da db dc p (fun q ↦ f q + g q) (v₁ + v₂) (α₁ + α₂) (β₁ + β₂) (γ₁ + γ₂) :=
  ⟨by dsimp only; rw [hf.1, hg.1], (hf.2.fun_add hg.2).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul]; ring)⟩
private lemma HasJet.sub {da db dc p f g v₁ α₁ β₁ γ₁ v₂ α₂ β₂ γ₂}
    (hf : HasJet da db dc p f v₁ α₁ β₁ γ₁) (hg : HasJet da db dc p g v₂ α₂ β₂ γ₂) :
    HasJet da db dc p (fun q ↦ f q - g q) (v₁ - v₂) (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) :=
  ⟨by dsimp only; rw [hf.1, hg.1], (hf.2.fun_sub hg.2).congr_fderiv (ContinuousLinearMap.ext
    fun _ ↦ by simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring)⟩
private lemma HasJet.cmul {da db dc p f v α β γ} (c : ℝ) (hf : HasJet da db dc p f v α β γ) :
    HasJet da db dc p (fun q ↦ c * f q) (c * v) (c * α) (c * β) (c * γ) :=
  ⟨by dsimp only; rw [hf.1], (hf.2.const_mul c).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul]; ring)⟩
private lemma HasJet.mul {da db dc p f g v₁ α₁ β₁ γ₁ v₂ α₂ β₂ γ₂}
    (hf : HasJet da db dc p f v₁ α₁ β₁ γ₁) (hg : HasJet da db dc p g v₂ α₂ β₂ γ₂) :
    HasJet da db dc p (fun q ↦ f q * g q) (v₁ * v₂)
      (v₂ * α₁ + v₁ * α₂) (v₂ * β₁ + v₁ * β₂) (v₂ * γ₁ + v₁ * γ₂) :=
  ⟨by dsimp only; rw [hf.1, hg.1], (hf.2.fun_mul hg.2).congr_fderiv (ContinuousLinearMap.ext
    fun _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul, hf.1, hg.1]; ring)⟩
private lemma HasJet.sq {da db dc p f v α β γ} (hf : HasJet da db dc p f v α β γ) :
    HasJet da db dc p (fun q ↦ f q ^ 2) (v ^ 2) (2 * v * α) (2 * v * β) (2 * v * γ) :=
  ⟨by dsimp only; rw [pow_two, pow_two, hf.1], ((hf.mul hf).2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ pow_two _)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul]; ring)⟩
private lemma HasJet.div {da db dc p f g v₁ α₁ β₁ γ₁ v₂ α₂ β₂ γ₂}
    (hf : HasJet da db dc p f v₁ α₁ β₁ γ₁) (hg : HasJet da db dc p g v₂ α₂ β₂ γ₂)
    (hv₂ : v₂ ≠ 0 := by norm_num) :
    HasJet da db dc p (fun q ↦ f q / g q) (v₁ / v₂) ((v₂ * α₁ - v₁ * α₂) / v₂ ^ 2)
      ((v₂ * β₁ - v₁ * β₂) / v₂ ^ 2) ((v₂ * γ₁ - v₁ * γ₂) / v₂ ^ 2) :=
  ⟨by dsimp only; rw [hf.1, hg.1],
    (hasFDerivAt_div' hf.2 hg.2 (by rw [hg.1]; exact hv₂)).congr_fderiv (ContinuousLinearMap.ext
      fun _ ↦ by
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hf.1, hg.1]
        field_simp [hv₂]; ring)⟩
private lemma HasJet.sqrt {da db dc p f v α β γ} (hf : HasJet da db dc p f v α β γ)
    {r : ℝ} (hr : 0 < r := by norm_num) (hr2 : v = r ^ 2 := by norm_num) :
    HasJet da db dc p (fun q ↦ Real.sqrt (f q)) r (α / (2 * r)) (β / (2 * r)) (γ / (2 * r)) := by
  have hfp : f p = r ^ 2 := hf.1.trans hr2
  have hsr : Real.sqrt (f p) = r := by rw [hfp, Real.sqrt_sq hr.le]
  exact ⟨hsr, (hf.2.sqrt (by rw [hfp]; positivity)).congr_fderiv (ContinuousLinearMap.ext
    fun _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul, hsr]; field_simp [hr.ne'])⟩
private lemma HasJet.n {da db dc p f v α β γ v' α' β' γ'} (h : HasJet da db dc p f v α β γ)
    (hv : v = v' := by norm_num) (hα : α = α' := by norm_num)
    (hβ : β = β' := by norm_num) (hγ : γ = γ' := by norm_num) :
    HasJet da db dc p f v' α' β' γ' := by subst hv hα hβ hγ; exact h

private lemma hasFDerivAt_paperG1_G2_witness1 :
    (∃ L₁ : (E3 × E3) →L[ℝ] ℝ, HasFDerivAt (Function.uncurry paperExampleG1) L₁
        (witnessX1, witnessY1) ∧
      L₁ (witnessY1, -(2 : ℝ) • (funkFactorP witnessX1 witnessY1 • witnessY1)) =
        -(703125 / 1295044 : ℝ) ∧ L₁ (0, witnessY1) = 0 ∧
      (∀ i : Fin 3, L₁ (eVec i, 0) =
        match i with | 0 => 7209375 / 22015748 | 1 => -(3358125 / 11007874) | 2 => 0) ∧
      (∀ j : Fin 3, L₁ (0, eVec j) =
        match j with | 0 => -(10074375 / 374267716) | 1 => 6044625 / 374267716 | 2 => 0)) ∧
    (∃ L₂ : (E3 × E3) →L[ℝ] ℝ, HasFDerivAt (Function.uncurry paperExampleG2) L₂
        (witnessX1, witnessY1) ∧ L₂ (0, witnessY1) = 0 ∧
      (∀ i : Fin 3, L₂ (eVec i, 0) =
        match i with | 0 => 23145 / 22984 | 1 => -(13887 / 22984) | 2 => 0) ∧
      (∀ j : Fin 3, L₂ (0, eVec j) =
        match j with | 0 => -(41661 / 781456) | 1 => 124983 / 3907280 | 2 => 0)) := by
  obtain ⟨hx2, hy2, hxy, _, _, hP, _⟩ := witness1_vals; obtain ⟨hxe, hye⟩ := witness1_basis_inner
  let p₁ : E3 × E3 := (witnessX1, witnessY1)
  let da : (E3 × E3) →L[ℝ] ℝ :=
    ((2 : ℝ) • innerSL ℝ witnessX1).comp (ContinuousLinearMap.fst ℝ E3 E3)
  let db : (E3 × E3) →L[ℝ] ℝ :=
    ((2 : ℝ) • innerSL ℝ witnessY1).comp (ContinuousLinearMap.snd ℝ E3 E3)
  let dc : (E3 × E3) →L[ℝ] ℝ := (innerSL ℝ witnessY1).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (innerSL ℝ witnessX1).comp (ContinuousLinearMap.snd ℝ E3 E3)
  have ha : HasJet da db dc p₁ (fun p ↦ ‖p.1‖ ^ 2) (9 / 25) 1 0 0 :=
    ⟨hx2, (hasFDerivAt_norm_sq_fst witnessX1 witnessY1).congr_fderiv (by simp [da])⟩
  have hb : HasJet da db dc p₁ (fun p ↦ ‖p.2‖ ^ 2) 34 0 1 0 :=
    ⟨hy2, (hasFDerivAt_norm_sq_snd witnessX1 witnessY1).congr_fderiv (by simp [db])⟩
  have hc : HasJet da db dc p₁ (fun p ↦ ⟪p.1, p.2⟫) (9 / 5) 0 0 1 :=
    ⟨hxy, (hasFDerivAt_inner_prod witnessX1 witnessY1).congr_fderiv (by simp [dc])⟩
  have hq : HasJet da db dc p₁ (fun p ↦ berwaldRadicand p.1 p.2) 25 (-34) (16 / 25) (18 / 5) :=
    (hb.sub ((ha.mul hb).sub hc.sq)).n
  have hd : HasJet da db dc p₁ (fun p ↦ Real.sqrt (berwaldRadicand p.1 p.2))
      5 (-(17 / 5)) (8 / 125) (9 / 25) := (hq.sqrt (r := 5)).n
  have hnum1 : HasJet da db dc p₁ _ (-28900) 107508 (-(50592 / 25)) (-(99416 / 5)) :=
    (((((hc.cmul (-2)).mul hd).sub (hc.sq.cmul 2)).sub (hb.mul ((HasJet.const 1).sub ha))).mul
      hq.sq).n
  have hden1 : HasJet da db dc p₁ _ (178911808 / 625) (88355392 / 625)
      (384753792 / 15625) (74834816 / 3125) :=
    ((((((hb.cmul (1 / 2)).add (ha.mul hb)).sub (hc.sq.cmul 2)).cmul 8).mul hb).mul
      (hc.add hd).sq).n
  have hG1 : HasJet da db dc p₁ (Function.uncurry paperExampleG1)
      (-(15625 / 154768)) (1101875 / 2590088) (1208925 / 748535432) (-(671625 / 11007874)) :=
    (hnum1.div hden1).n
  have hnum2 : HasJet da db dc p₁ _ 693 2924 (1224 / 25) (-(1548 / 5)) :=
    ((((hb.cmul 2).add (ha.mul hb)).sub hc.sq).mul ((ha.mul hb).sub hc.sq)).n
  have hden2 : HasJet da db dc p₁ _ 1768 2312 (2762 / 25) (-(1224 / 5)) :=
    ((hb.cmul 2).mul (((hb.cmul (-(1 / 2))).add (hb.mul ((HasJet.const 1).add ha))).sub hc.sq)).n
  have hG2 : HasJet da db dc p₁ (Function.uncurry paperExampleG2)
      (2461 / 1768) (1543 / 1352) (124983 / 39072800) (-(13887 / 114920)) :=
    ((HasJet.const 1).add (hnum2.div hden2)).n
  have hev : ∀ (α β γ : ℝ) (u v : E3), (α • da + β • db + γ • dc) (u, v) =
      2 * α * ⟪witnessX1, u⟫ + 2 * β * ⟪witnessY1, v⟫ + γ * (⟪witnessY1, u⟫ + ⟪witnessX1, v⟫) :=
    fun α β γ u v ↦ by
      simp only [da, db, dc, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        smul_eq_mul]; ring
  refine ⟨⟨_, hG1.2,
      by simp only [hev, real_inner_smul_right, real_inner_self_eq_norm_sq, hy2, hxy, hP]; norm_num,
      by simp only [hev, inner_zero_right, real_inner_self_eq_norm_sq, hy2, hxy]; norm_num,
      fun i ↦ by simp only [hev, inner_zero_right, hxe, hye]; fin_cases i <;> norm_num,
      fun j ↦ by simp only [hev, inner_zero_right, hxe, hye]; fin_cases j <;> norm_num⟩,
    ⟨_, hG2.2,
      by simp only [hev, inner_zero_right, real_inner_self_eq_norm_sq, hy2, hxy]; norm_num,
      fun i ↦ by simp only [hev, inner_zero_right, hxe, hye]; fin_cases i <;> norm_num,
      fun j ↦ by simp only [hev, inner_zero_right, hxe, hye]; fin_cases j <;> norm_num⟩⟩

/-- Case-1 disproof that `paperExampleG1` is a first integral: at
`x₁ = (3/5, 0, 0), y₁ = (3, 5, 0)`, its spray derivative equals `-703125/1295044 ≠ 0`. -/
theorem paperExampleG1_not_firstIntegral :
    sprayDeriv berwaldExampleF paperExampleG1 witnessX1 witnessY1 = -(703125 / 1295044 : ℝ) ∧
    sprayDeriv berwaldExampleF paperExampleG1 witnessX1 witnessY1 ≠ 0 := by
  obtain ⟨⟨L₁, hL₁, hspray, _, _, _⟩, _⟩ := hasFDerivAt_paperG1_G2_witness1
  have hval : sprayDeriv berwaldExampleF paperExampleG1 witnessX1 witnessY1 =
      -(703125 / 1295044 : ℝ) := by
    rw [sprayDeriv_apply, sprayCoeff_berwaldExampleF witnessX1_mem witnessY1_ne, hL₁.fderiv, hspray]
  exact ⟨hval, by linarith⟩
private lemma fderiv_slice_of_uncurry {f : E3 → E3 → ℝ} {L : (E3 × E3) →L[ℝ] ℝ} {x y : E3}
    (hL : HasFDerivAt (Function.uncurry f) L (x, y)) :
    (∀ u : E3, fderiv ℝ (fun z ↦ f z y) x u = L (u, 0)) ∧
    (∀ v : E3, fderiv ℝ (f x) y v = L (0, v)) := by
  have hx := (hasFDerivAt_pair_left' hL.differentiableAt).fderiv
  have hy := (hasFDerivAt_pair_right' hL.differentiableAt).fderiv
  change fderiv ℝ (fun z ↦ f z y) x = _ at hx; change fderiv ℝ (f x) y = _ at hy
  exact ⟨fun u ↦ by rw [hx, hL.fderiv]; rfl, fun v ↦ by rw [hy, hL.fderiv]; rfl⟩
/-- Case-1 disproof for the flat Euclidean Poisson bracket of `paperExampleG1` and `paperExampleG2`
at `((3/5,0,0), (3,5,0))`: it equals `-9764296875/2024039808128 ≠ 0`. -/
theorem paperPoissonBracket_euclidean_ne_zero :
    finslerPoissonBracket 1 0 paperExampleG1 paperExampleG2 witnessX1 witnessY1 =
      -(9764296875 / 2024039808128 : ℝ) ∧
    finslerPoissonBracket 1 0 paperExampleG1 paperExampleG2 witnessX1 witnessY1 ≠ 0 := by
  obtain ⟨⟨L₁, hL₁, _, _, h1x, h1y⟩, ⟨L₂, hL₂, _, h2x, h2y⟩⟩ := hasFDerivAt_paperG1_G2_witness1
  obtain ⟨hf1x, hf1y⟩ := fderiv_slice_of_uncurry hL₁
  obtain ⟨hf2x, hf2y⟩ := fderiv_slice_of_uncurry hL₂
  have hval : finslerPoissonBracket 1 0 paperExampleG1 paperExampleG2 witnessX1 witnessY1 =
      -(9764296875 / 2024039808128 : ℝ) := by
    rw [finslerPoissonBracket_apply]
    simp only [Fin.sum_univ_three, Matrix.one_apply, zero_apply, map_zero, sub_zero]
    simp only [hf1x, hf1y, hf2x, hf2y, h1x, h1y, h2x, h2y]; norm_num
  exact ⟨hval, by linarith⟩
/-- Case-1 disproof for the Berwald-metric Poisson bracket of `paperExampleG1` and `paperExampleG2`
at `((3/5,0,0), (3,5,0))`: it equals `-156228750000/1009948425822869 ≠ 0`. -/
theorem paperPoissonBracket_berwald_ne_zero :
    finslerPoissonBracket (fundamentalMatrix (berwaldExampleF witnessX1) witnessY1)⁻¹
      (nonlinearConn berwaldExampleF witnessX1 witnessY1)
      paperExampleG1 paperExampleG2 witnessX1 witnessY1 =
      -(156228750000 / 1009948425822869 : ℝ) ∧
    finslerPoissonBracket (fundamentalMatrix (berwaldExampleF witnessX1) witnessY1)⁻¹
      (nonlinearConn berwaldExampleF witnessX1 witnessY1)
      paperExampleG1 paperExampleG2 witnessX1 witnessY1 ≠ 0 := by
  obtain ⟨hx2, _, hxy, _, hD, hP, hF⟩ := witness1_vals; obtain ⟨hxe, hye⟩ := witness1_basis_inner
  obtain ⟨⟨L₁, hL₁, _, h1y0, h1x, h1y⟩, ⟨L₂, hL₂, h2y0, h2x, h2y⟩⟩ :=
    hasFDerivAt_paperG1_G2_witness1
  obtain ⟨hf1x, hf1y⟩ := fderiv_slice_of_uncurry hL₁
  obtain ⟨hf2x, hf2y⟩ := fderiv_slice_of_uncurry hL₂
  have hee : ∀ i j : Fin 3, ⟪eVec i, eVec j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [eVec, PiLp.inner_apply]
  have hg_mat : fundamentalMatrix (berwaldExampleF witnessX1) witnessY1 = Matrix.of
      ![![3794281 / 102400, 6069 / 4000, 0], ![6069 / 4000, 52309 / 10000, 0],
        ![0, 0, 4913 / 800]] := by
    ext i j
    rw [fundamentalMatrix_apply, fundamentalTensor_berwaldExampleF_apply witnessX1_mem witnessY1_ne]
    simp only [fderiv_berwaldExampleF_vel_apply witnessX1_mem witnessY1_ne,
      fderiv2_funkFactorP_vel_apply witnessX1_mem witnessY1_ne,
      fderiv2_sqrt_radicand_vel_apply witnessX1_mem witnessY1_ne,
      fderiv_funkFactorP_vel_apply witnessX1_mem witnessY1_ne,
      fderiv_sqrt_radicand_vel_apply witnessX1_mem witnessY1_ne,
      hx2, hxy, hD, hP, hF, hxe, hye, hee, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  let Ginv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![741376 / 27144325, -(43008 / 5428865), 0],
      ![-(43008 / 5428865), 210064 / 1085773, 0], ![0, 0, 800 / 4913]]
  have hg_inv : (fundamentalMatrix (berwaldExampleF witnessX1) witnessY1)⁻¹ = Ginv := by
    apply Matrix.inv_eq_right_inv; rw [hg_mat]; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Ginv, Matrix.of_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; fin_cases i <;> fin_cases j <;> norm_num
  have h1y_y : fderiv ℝ (paperExampleG1 witnessX1) witnessY1 witnessY1 = 0 := by rw [hf1y, h1y0]
  have h2y_y : fderiv ℝ (paperExampleG2 witnessX1) witnessY1 witnessY1 = 0 := by rw [hf2y, h2y0]
  have hval : finslerPoissonBracket (fundamentalMatrix (berwaldExampleF witnessX1) witnessY1)⁻¹
      (nonlinearConn berwaldExampleF witnessX1 witnessY1)
      paperExampleG1 paperExampleG2 witnessX1 witnessY1 =
      -(156228750000 / 1009948425822869 : ℝ) := by
    rw [finslerPoissonBracket_apply, hg_inv,
      nonlinearConn_berwaldExampleF witnessX1_mem witnessY1_ne]
    simp only [Fin.sum_univ_three, Ginv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      smul_eq_mul, h1y_y, h2y_y, mul_zero, zero_add]
    simp only [hf1x, hf1y, hf2x, hf2y, h1x, h1y, h2x, h2y, hP]; norm_num
  exact ⟨hval, by linarith⟩

end Papers.arxiv_2204_05678
