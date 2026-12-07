module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud Soufbaf, Gholam Reza Rokni Lamouki,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630v4,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2212_07630.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Hopf and Zero-Hopf Normal Forms and Bifurcation Catalog

Standard-form coordinate transformation (Eq. (29)), quadratic center manifold approximation
(Eq. (38)), first Lyapunov coefficient (Eq. (39)), the four Hopf bifurcation sign
regimes, and the truncated zero-Hopf normal form (Eq. (45)), its first integral, and the
six-type zero-Hopf catalog (`RO_LV-RM.tex`, Section 2.1 L355–403, L416–736 and Section 2.2
L784–1008) proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_07630.hopfStdMatrix`, `Papers.arxiv_2212_07630.stdFormNonlinear`,
  `Papers.arxiv_2212_07630.stdFormVectorField`,
  `Papers.arxiv_2212_07630.isIntegralCurveOn_stdForm_iff`: linear-conjugacy reduction of the
  shifted system to the Hopf standard form Eq. (29).
* `Papers.arxiv_2212_07630.quadCenterManifold`,
  `Papers.arxiv_2212_07630.quadCenterManifoldFDeriv`,
  `Papers.arxiv_2212_07630.hasFDerivAt_quadCenterManifold`,
  `Papers.arxiv_2212_07630.centerManifoldQuadCoeffs`,
  `Papers.arxiv_2212_07630.invarianceDefect_quadCenterManifold_eq_zero`,
  `Papers.arxiv_2212_07630.reducedPlanarField`: quadratic center manifold Eq. (38),
  exact homological solution, vanishing quasilinear invariance defect, and planar reduced field.
* `Papers.arxiv_2212_07630.firstLyapunovCoeff`,
  `Papers.arxiv_2212_07630.firstLyapunovCoeff_eq_re_complexNormalForm`,
  `Papers.arxiv_2212_07630.HopfBifurcationCase`,
  `Papers.arxiv_2212_07630.existsUnique_hopfBifurcationCase`: real and complex forms of the
  first Lyapunov coefficient Eq. (39) and partition into the four Hopf sign regimes.
* `Papers.arxiv_2212_07630.zeroHopfNormalFormField`,
  `Papers.arxiv_2212_07630.zeroHopfNormalFormField_rescaled`,
  `Papers.arxiv_2212_07630.zeroHopfFirstIntegral`,
  `Papers.arxiv_2212_07630.zeroHopfFirstIntegral_const_on`,
  `Papers.arxiv_2212_07630.ZeroHopfCatalogType`,
  `Papers.arxiv_2212_07630.existsUnique_zeroHopfCatalogType`: rescaled zero-Hopf planar normal
  form Eq. (45), conserved first integral, invariant subspaces, and six-type catalog.

## Source correspondence

- `RO_LV-RM.tex` (`arXiv:2212.07630v4`, Section 2.1 & Section 2.2):
  - Eq. `(stdf)` (L358–375): `hopfStdMatrix`, `stdFormNonlinear`, `stdFormVectorField`,
    `isIntegralCurveOn_stdForm_iff`.
  - Eq. `(eq13)` (L376–383): `quadCenterManifold`, `quadCenterManifoldFDeriv`,
    `hasFDerivAt_quadCenterManifold`, `centerManifoldQuadCoeffs`,
    `invarianceDefect_quadCenterManifold_eq_zero`, `reducedPlanarField`.
  - Eq. `(eq16)` (L384–403) & L416–736: `firstLyapunovCoeff`,
    `firstLyapunovCoeff_eq_re_complexNormalForm`, `HopfBifurcationCase`,
    `existsUnique_hopfBifurcationCase`.
  - Eq. `(eq44)` (L784–796) & L811–1008: `zeroHopfNormalFormField`,
    `zeroHopfNormalFormField_rescaled`, `zeroHopfFirstIntegral`, `zeroHopfFirstIntegral_const_on`,
    `ZeroHopfCatalogType`, `existsUnique_zeroHopfCatalogType`.

## Formalization Notes

`zeroHopfRescale` uses `-√|c₁ c₃| r` rather than the literal `-√(c₁ c₃) r` in `RO_LV-RM.tex`
L786 so that the rescaling conjugacy `zeroHopfNormalFormField_rescaled` covers both `b = +1`
(`c₁ c₃ > 0`) and `b = -1` (`c₁ c₃ < 0`) in Eq. (45). See `README.md#formalization-notes`.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

/-! ### 1. Standard Form Coordinate Transformation (Eq. (29)) -/

/-- Block-diagonal real normal-form matrix `diag([[0, -ω₀], [ω₀, 0]], lam3)` from Eq. (29). -/
@[expose] def hopfStdMatrix (ω₀ lam3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -ω₀, 0], ![ω₀, 0, 0], ![0, 0, lam3]]

lemma hopfStdMatrix_def :
    hopfStdMatrix = fun ω₀ lam3 ↦ ![![0, -ω₀, 0], ![ω₀, 0, 0], ![0, 0, lam3]] := rfl

@[simp, grind =] lemma hopfStdMatrix_mulVec (ω₀ lam3 : ℝ) (v : Fin 3 → ℝ) :
    (hopfStdMatrix ω₀ lam3).mulVec v = ![-ω₀ * v 1, ω₀ * v 0, lam3 * v 2] := by
  ext i; fin_cases i <;>
    simp [hopfStdMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] lemma hopfStdMatrix_00 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 0 0 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_01 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 0 1 = -ω₀ := rfl
@[simp, grind =] lemma hopfStdMatrix_02 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 0 2 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_10 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 1 0 = ω₀ := rfl
@[simp, grind =] lemma hopfStdMatrix_11 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 1 1 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_12 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 1 2 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_20 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 2 0 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_21 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 2 1 = 0 := rfl
@[simp, grind =] lemma hopfStdMatrix_22 (ω₀ lam3 : ℝ) : hopfStdMatrix ω₀ lam3 2 2 = lam3 := rfl

/-- Trace of `hopfStdMatrix ω₀ lam3` equals `lam3`. -/
theorem trace_hopfStdMatrix (ω₀ lam3 : ℝ) : (hopfStdMatrix ω₀ lam3).trace = lam3 := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- Determinant of `hopfStdMatrix ω₀ lam3` equals `ω₀ ^ 2 * lam3`. -/
theorem det_hopfStdMatrix (ω₀ lam3 : ℝ) : (hopfStdMatrix ω₀ lam3).det = ω₀ ^ 2 * lam3 := by
  rw [Matrix.det_fin_three]
  simp only [hopfStdMatrix_00, hopfStdMatrix_01, hopfStdMatrix_02, hopfStdMatrix_10,
    hopfStdMatrix_11, hopfStdMatrix_12, hopfStdMatrix_20, hopfStdMatrix_21, hopfStdMatrix_22]
  ring

/-- Characteristic polynomial `(X ^ 2 + ω₀ ^ 2) * (X - lam3)` of `hopfStdMatrix ω₀ lam3`. -/
theorem charpoly_hopfStdMatrix (ω₀ lam3 : ℝ) :
    (hopfStdMatrix ω₀ lam3).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) * (Polynomial.X - Polynomial.C lam3) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
    one_ne_zero, Fin.reduceEq, hopfStdMatrix_00, hopfStdMatrix_01, hopfStdMatrix_02,
    hopfStdMatrix_10, hopfStdMatrix_11, hopfStdMatrix_12, hopfStdMatrix_20, hopfStdMatrix_21,
    hopfStdMatrix_22, map_zero, map_neg, map_pow]
  ring

/-- Transformed nonlinear part `V ↦ M₁⁻¹ (Fhat (M₁ V))` in Eq. (29). -/
@[expose] def stdFormNonlinear (M₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  M₁⁻¹.mulVec (Fhat (M₁.mulVec V))

lemma stdFormNonlinear_def (M₁ : Matrix (Fin 3) (Fin 3) ℝ) (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    stdFormNonlinear M₁ Fhat = fun V ↦ M₁⁻¹.mulVec (Fhat (M₁.mulVec V)) := rfl

@[simp, grind =] lemma stdFormNonlinear_apply (M₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (V : Fin 3 → ℝ) :
    stdFormNonlinear M₁ Fhat V = M₁⁻¹.mulVec (Fhat (M₁.mulVec V)) := rfl

/-- Full standard-form vector field `(hopfStdMatrix ω₀ lam3) V + stdFormNonlinear M₁ Fhat V`. -/
@[expose] def stdFormVectorField (ω₀ lam3 : ℝ) (M₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (hopfStdMatrix ω₀ lam3).mulVec V + stdFormNonlinear M₁ Fhat V

lemma stdFormVectorField_def (ω₀ lam3 : ℝ) (M₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    stdFormVectorField ω₀ lam3 M₁ Fhat =
      fun V ↦ (hopfStdMatrix ω₀ lam3).mulVec V + stdFormNonlinear M₁ Fhat V := rfl

@[simp, grind =] lemma stdFormVectorField_apply (ω₀ lam3 : ℝ) (M₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (V : Fin 3 → ℝ) :
    stdFormVectorField ω₀ lam3 M₁ Fhat V =
      (hopfStdMatrix ω₀ lam3).mulVec V + stdFormNonlinear M₁ Fhat V := rfl

private lemma mul_inv_mulVec {M₁ : Matrix (Fin 3) (Fin 3) ℝ} (hM₁ : IsUnit M₁.det)
    (v : Fin 3 → ℝ) : M₁.mulVec (M₁⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hM₁, Matrix.one_mulVec]

/-- Algebraic conjugacy of `x ↦ J x + Fhat x` and `stdFormVectorField ω₀ lam3 M₁ Fhat` under
`V = M₁⁻¹ x`. -/
theorem stdFormVectorField_apply_inv_mulVec {ω₀ lam3 : ℝ} {M₁ J : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsUnit M₁.det) (hJ : M₁⁻¹ * J * M₁ = hopfStdMatrix ω₀ lam3)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    stdFormVectorField ω₀ lam3 M₁ Fhat (M₁⁻¹.mulVec x) = M₁⁻¹.mulVec (J.mulVec x + Fhat x) := by
  rw [stdFormVectorField_apply, stdFormNonlinear_apply, mul_inv_mulVec hM₁, ← hJ,
    Matrix.mulVec_mulVec, mul_assoc (M₁⁻¹ * J), Matrix.mul_nonsing_inv M₁ hM₁, mul_one,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add]

/-- Trajectory equivalence for Eq. (29): when `IsUnit M₁.det` and
`M₁⁻¹ * J * M₁ = hopfStdMatrix ω₀ lam3`, `χ` solves `χ' = J χ + Fhat χ` on `s` if and only if
`t ↦ M₁⁻¹ (χ t)` solves `stdFormVectorField ω₀ lam3 M₁ Fhat` on `s`. -/
theorem isIntegralCurveOn_stdForm_iff {ω₀ lam3 : ℝ} {M₁ J : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsUnit M₁.det) (hJ : M₁⁻¹ * J * M₁ = hopfStdMatrix ω₀ lam3)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (χ : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    IsIntegralCurveOn χ (fun _ x ↦ J.mulVec x + Fhat x) s ↔
      IsIntegralCurveOn (fun t ↦ M₁⁻¹.mulVec (χ t))
        (fun _ ↦ stdFormVectorField ω₀ lam3 M₁ Fhat) s := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := M₁.mulVecLin.toContinuousLinearMap
  let Linv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := M₁⁻¹.mulVecLin.toContinuousLinearMap
  constructor
  · intro h t ht
    have hd := Linv.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    have hval : Linv (J.mulVec (χ t) + Fhat (χ t)) =
        stdFormVectorField ω₀ lam3 M₁ Fhat (M₁⁻¹.mulVec (χ t)) :=
      (stdFormVectorField_apply_inv_mulVec hM₁ hJ Fhat (χ t)).symm
    simpa only [Function.comp_def, Linv, LinearMap.coe_toContinuousLinearMap',
      Matrix.coe_mulVecLin, hval] using hd
  · intro h t ht
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    have hfun : (fun τ ↦ L (M₁⁻¹.mulVec (χ τ))) = χ := by
      ext τ i; simp [L, mul_inv_mulVec hM₁]
    have hval : L (stdFormVectorField ω₀ lam3 M₁ Fhat (M₁⁻¹.mulVec (χ t))) =
        J.mulVec (χ t) + Fhat (χ t) := by
      rw [stdFormVectorField_apply_inv_mulVec hM₁ hJ Fhat (χ t)]
      exact mul_inv_mulVec hM₁ _
    rw [Function.comp_def, hfun, hval] at hd
    exact hd

/-- Global integral-curve equivalence for Eq. (29) on `Set.univ`. -/
theorem isIntegralCurve_stdForm_iff {ω₀ lam3 : ℝ} {M₁ J : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsUnit M₁.det) (hJ : M₁⁻¹ * J * M₁ = hopfStdMatrix ω₀ lam3)
    (Fhat : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (χ : ℝ → Fin 3 → ℝ) :
    IsIntegralCurve χ (fun _ x ↦ J.mulVec x + Fhat x) ↔
      IsIntegralCurve (fun t ↦ M₁⁻¹.mulVec (χ t))
        (fun _ ↦ stdFormVectorField ω₀ lam3 M₁ Fhat) := by
  simp only [← isIntegralCurveOn_univ]
  exact isIntegralCurveOn_stdForm_iff hM₁ hJ Fhat χ Set.univ

/-! ### 2. Quadratic Center Manifold Approximation (Eq. (38)) -/

/-- Quadratic center manifold graph approximation `H(u, v) = θ u^2 + κ u v + ι v^2` from
Eq. (38). -/
@[expose] def quadCenterManifold (θ κ ι : ℝ) (uv : ℝ × ℝ) : ℝ :=
  θ * uv.1 ^ 2 + κ * uv.1 * uv.2 + ι * uv.2 ^ 2

lemma quadCenterManifold_def (θ κ ι : ℝ) :
    quadCenterManifold θ κ ι = fun uv ↦ θ * uv.1 ^ 2 + κ * uv.1 * uv.2 + ι * uv.2 ^ 2 := rfl

@[simp, grind =] lemma quadCenterManifold_apply (θ κ ι : ℝ) (uv : ℝ × ℝ) :
    quadCenterManifold θ κ ι uv = θ * uv.1 ^ 2 + κ * uv.1 * uv.2 + ι * uv.2 ^ 2 := rfl

lemma quadCenterManifold_zero (θ κ ι : ℝ) : quadCenterManifold θ κ ι 0 = 0 := by simp

/-- Fréchet derivative `(du, dv) ↦ (2 θ u + κ v) du + (κ u + 2 ι v) dv` of
`quadCenterManifold θ κ ι` at `uv = (u, v)`. -/
@[expose] def quadCenterManifoldFDeriv (θ κ ι : ℝ) (uv : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * θ * uv.1 + κ * uv.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (κ * uv.1 + 2 * ι * uv.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma quadCenterManifoldFDeriv_def (θ κ ι : ℝ) :
    quadCenterManifoldFDeriv θ κ ι = fun uv ↦
      (2 * θ * uv.1 + κ * uv.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (κ * uv.1 + 2 * ι * uv.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := rfl

@[simp, grind =] lemma quadCenterManifoldFDeriv_apply (θ κ ι : ℝ) (uv w : ℝ × ℝ) :
    quadCenterManifoldFDeriv θ κ ι uv w =
      (2 * θ * uv.1 + κ * uv.2) * w.1 + (κ * uv.1 + 2 * ι * uv.2) * w.2 := rfl

@[simp] lemma quadCenterManifoldFDeriv_zero (θ κ ι : ℝ) :
    quadCenterManifoldFDeriv θ κ ι 0 = 0 := by
  apply ContinuousLinearMap.ext; intro w; simp

/-- Exact Fréchet differentiability of `quadCenterManifold θ κ ι` at every `uv : ℝ × ℝ`. -/
theorem hasFDerivAt_quadCenterManifold (θ κ ι : ℝ) (uv : ℝ × ℝ) :
    HasFDerivAt (quadCenterManifold θ κ ι) (quadCenterManifoldFDeriv θ κ ι uv) uv := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) uv :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) uv :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  convert (((h1.pow 2).const_mul θ).add ((h1.mul h2).const_mul κ)).add
    ((h2.pow 2).const_mul ι) using 1
  · funext p; simp [quadCenterManifold_apply]; ring
  · apply ContinuousLinearMap.ext; intro w; simp; ring

/-- Planar center linearization `(u, v) ↦ (-ω₀ v, ω₀ u)` in Eq. (29). -/
@[expose] def hopfCenterLinear (ω₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-ω₀) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ω₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma hopfCenterLinear_def (ω₀ : ℝ) :
    hopfCenterLinear ω₀ =
      ((-ω₀) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ω₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl

@[simp, grind =] lemma hopfCenterLinear_apply (ω₀ : ℝ) (uv : ℝ × ℝ) :
    hopfCenterLinear ω₀ uv = (-ω₀ * uv.2, ω₀ * uv.1) := rfl
@[simp, grind =] lemma hopfCenterLinear_fst (ω₀ : ℝ) (uv : ℝ × ℝ) :
    (hopfCenterLinear ω₀ uv).1 = -ω₀ * uv.2 := rfl
@[simp, grind =] lemma hopfCenterLinear_snd (ω₀ : ℝ) (uv : ℝ × ℝ) :
    (hopfCenterLinear ω₀ uv).2 = ω₀ * uv.1 := rfl

/-- Explicit rational solution `(θ, κ, ι)` to the quadratic center-manifold homological equations
`ω₀ κ - lam3 θ = h_uu / 2`, `-2 ω₀ θ + 2 ω₀ ι - lam3 κ = h_uv`, and `-ω₀ κ - lam3 ι = h_vv / 2`. -/
@[expose] def centerManifoldQuadCoeffs (ω₀ lam3 h_uu h_uv h_vv : ℝ) : ℝ × ℝ × ℝ :=
  let D := 2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2))
  let θ := (-((lam3 ^ 2 + 2 * ω₀ ^ 2) * h_uu) - 2 * ω₀ ^ 2 * h_vv - 2 * lam3 * ω₀ * h_uv) / D
  let κ := (2 * lam3 * (ω₀ * (h_uu - h_vv) - lam3 * h_uv)) / D
  let ι := (-2 * ω₀ ^ 2 * h_uu - (lam3 ^ 2 + 2 * ω₀ ^ 2) * h_vv + 2 * lam3 * ω₀ * h_uv) / D
  (θ, κ, ι)

lemma centerManifoldQuadCoeffs_def :
    centerManifoldQuadCoeffs = fun ω₀ lam3 h_uu h_uv h_vv ↦
      let D := 2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2))
      let θ := (-((lam3 ^ 2 + 2 * ω₀ ^ 2) * h_uu) - 2 * ω₀ ^ 2 * h_vv - 2 * lam3 * ω₀ * h_uv) / D
      let κ := (2 * lam3 * (ω₀ * (h_uu - h_vv) - lam3 * h_uv)) / D
      let ι := (-2 * ω₀ ^ 2 * h_uu - (lam3 ^ 2 + 2 * ω₀ ^ 2) * h_vv + 2 * lam3 * ω₀ * h_uv) / D
      (θ, κ, ι) := rfl

@[simp, grind =] lemma centerManifoldQuadCoeffs_fst (ω₀ lam3 h_uu h_uv h_vv : ℝ) :
    (centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv).1 =
      (-((lam3 ^ 2 + 2 * ω₀ ^ 2) * h_uu) - 2 * ω₀ ^ 2 * h_vv - 2 * lam3 * ω₀ * h_uv) /
        (2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2))) := rfl

@[simp, grind =] lemma centerManifoldQuadCoeffs_snd_fst (ω₀ lam3 h_uu h_uv h_vv : ℝ) :
    (centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv).2.1 =
      (2 * lam3 * (ω₀ * (h_uu - h_vv) - lam3 * h_uv)) /
        (2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2))) := rfl

@[simp, grind =] lemma centerManifoldQuadCoeffs_snd_snd (ω₀ lam3 h_uu h_uv h_vv : ℝ) :
    (centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv).2.2 =
      (-2 * ω₀ ^ 2 * h_uu - (lam3 ^ 2 + 2 * ω₀ ^ 2) * h_vv + 2 * lam3 * ω₀ * h_uv) /
        (2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2))) := rfl

/-- `centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv` satisfies the three quadratic homological
equations whenever `lam3 ≠ 0` and `lam3 ^ 2 + 4 * ω₀ ^ 2 ≠ 0`. -/
theorem centerManifoldQuadCoeffs_homological {ω₀ lam3 : ℝ} (hlam : lam3 ≠ 0)
    (hden : lam3 ^ 2 + 4 * ω₀ ^ 2 ≠ 0) (h_uu h_uv h_vv : ℝ) :
    let (θ, κ, ι) := centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv
    ω₀ * κ - lam3 * θ = h_uu / 2 ∧
      -2 * ω₀ * θ + 2 * ω₀ * ι - lam3 * κ = h_uv ∧
      -ω₀ * κ - lam3 * ι = h_vv / 2 := by
  have hD : 2 * (lam3 * (lam3 ^ 2 + 4 * ω₀ ^ 2)) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hlam hden)
  dsimp only [centerManifoldQuadCoeffs_fst, centerManifoldQuadCoeffs_snd_fst,
    centerManifoldQuadCoeffs_snd_snd]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hD]; ring

/-- Vanishing of `Dynamics.invarianceDefect` for the quadratic center manifold approximation
`quadCenterManifold θ κ ι` with `(θ, κ, ι) = centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv`. -/
theorem invarianceDefect_quadCenterManifold_eq_zero {ω₀ lam3 : ℝ} (hlam : lam3 ≠ 0)
    (hden : lam3 ^ 2 + 4 * ω₀ ^ 2 ≠ 0) (h_uu h_uv h_vv : ℝ) (uv : ℝ × ℝ) :
    let (θ, κ, ι) := centerManifoldQuadCoeffs ω₀ lam3 h_uu h_uv h_vv
    Dynamics.invarianceDefect
      (hopfCenterLinear ω₀)
      (lam3 • ContinuousLinearMap.id ℝ ℝ)
      (0 : (ℝ × ℝ) × ℝ → ℝ × ℝ)
      (fun uvw : (ℝ × ℝ) × ℝ ↦
        (h_uu / 2) * uvw.1.1 ^ 2 + h_uv * uvw.1.1 * uvw.1.2 + (h_vv / 2) * uvw.1.2 ^ 2)
      (quadCenterManifold θ κ ι)
      (quadCenterManifoldFDeriv θ κ ι uv)
      uv = 0 := by
  obtain ⟨heq1, heq2, heq3⟩ := centerManifoldQuadCoeffs_homological hlam hden h_uu h_uv h_vv
  dsimp only at heq1 heq2 heq3 ⊢
  rw [Dynamics.invarianceDefect_apply]
  simp only [Pi.zero_apply, add_zero, quadCenterManifoldFDeriv_apply, hopfCenterLinear_fst,
    hopfCenterLinear_snd, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    quadCenterManifold_apply, centerManifoldQuadCoeffs_fst, centerManifoldQuadCoeffs_snd_fst,
    centerManifoldQuadCoeffs_snd_snd]
  linear_combination uv.1 ^ 2 * heq1 + uv.1 * uv.2 * heq2 + uv.2 ^ 2 * heq3

/-- Two-dimensional reduced planar vector field `(u, v) ↦ (f(u, v, H(u, v)), g(u, v, H(u, v)))`
induced on the quadratic center manifold Eq. (38). -/
@[expose] def reducedPlanarField (f g : (Fin 3 → ℝ) → ℝ) (θ κ ι : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  (f ![uv.1, uv.2, quadCenterManifold θ κ ι uv], g ![uv.1, uv.2, quadCenterManifold θ κ ι uv])

lemma reducedPlanarField_def (f g : (Fin 3 → ℝ) → ℝ) (θ κ ι : ℝ) :
    reducedPlanarField f g θ κ ι = fun uv ↦
      (f ![uv.1, uv.2, quadCenterManifold θ κ ι uv],
        g ![uv.1, uv.2, quadCenterManifold θ κ ι uv]) := rfl

@[simp, grind =] lemma reducedPlanarField_apply (f g : (Fin 3 → ℝ) → ℝ) (θ κ ι : ℝ)
    (uv : ℝ × ℝ) :
    reducedPlanarField f g θ κ ι uv =
      (f ![uv.1, uv.2, quadCenterManifold θ κ ι uv],
        g ![uv.1, uv.2, quadCenterManifold θ κ ι uv]) := rfl

@[simp, grind =] lemma reducedPlanarField_fst (f g : (Fin 3 → ℝ) → ℝ) (θ κ ι : ℝ) (uv : ℝ × ℝ) :
    (reducedPlanarField f g θ κ ι uv).1 = f ![uv.1, uv.2, quadCenterManifold θ κ ι uv] := rfl

@[simp, grind =] lemma reducedPlanarField_snd (f g : (Fin 3 → ℝ) → ℝ) (θ κ ι : ℝ) (uv : ℝ × ℝ) :
    (reducedPlanarField f g θ κ ι uv).2 = g ![uv.1, uv.2, quadCenterManifold θ κ ι uv] := rfl

/-- Agreement between `reducedPlanarField` and `Dynamics.reducedVectorField` when the center
components decompose into `hopfCenterLinear ω₀` plus nonlinear terms `(fc_u, fc_v)`. -/
theorem reducedPlanarField_eq_reducedVectorField {ω₀ θ κ ι : ℝ} {f g : (Fin 3 → ℝ) → ℝ}
    {fc_u fc_v : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ∀ u v w : ℝ, f ![u, v, w] = -ω₀ * v + fc_u ((u, v), w))
    (hg : ∀ u v w : ℝ, g ![u, v, w] = ω₀ * u + fc_v ((u, v), w))
    (uv : ℝ × ℝ) :
    reducedPlanarField f g θ κ ι uv =
      Dynamics.reducedVectorField (hopfCenterLinear ω₀) (fun p ↦ (fc_u p, fc_v p))
        (quadCenterManifold θ κ ι) uv := by
  ext <;> simp [hf, hg]

/-! ### 3. First Lyapunov Coefficient (Eq. (39)) and Four Hopf Bifurcation Regimes -/

/-- First Lyapunov coefficient `\sigma` from Eq. (39) in terms of the second- and
third-order partial derivatives of the reduced planar vector field `(𝐟, 𝐠)`. -/
@[expose] def firstLyapunovCoeff
    (ω₀ f_uu f_uv f_vv f_uuu f_uvv g_uu g_uv g_vv g_uuv g_vvv : ℝ) : ℝ :=
  (1 / (16 * ω₀)) *
      (f_uv * (f_uu + f_vv) - f_uu * g_uu + f_vv * g_vv - g_uv * (g_uu + g_vv)) +
    (1 / 16) * (f_uuu + f_uvv + g_uuv + g_vvv)

lemma firstLyapunovCoeff_def :
    firstLyapunovCoeff = fun ω₀ f_uu f_uv f_vv f_uuu f_uvv g_uu g_uv g_vv g_uuv g_vvv ↦
      (1 / (16 * ω₀)) *
          (f_uv * (f_uu + f_vv) - f_uu * g_uu + f_vv * g_vv - g_uv * (g_uu + g_vv)) +
        (1 / 16) * (f_uuu + f_uvv + g_uuv + g_vvv) := rfl

@[simp, grind =] lemma firstLyapunovCoeff_apply
    (ω₀ f_uu f_uv f_vv f_uuu f_uvv g_uu g_uv g_vv g_uuv g_vvv : ℝ) :
    firstLyapunovCoeff ω₀ f_uu f_uv f_vv f_uuu f_uvv g_uu g_uv g_vv g_uuv g_vvv =
      (1 / (16 * ω₀)) *
          (f_uv * (f_uu + f_vv) - f_uu * g_uu + f_vv * g_vv - g_uv * (g_uu + g_vv)) +
        (1 / 16) * (f_uuu + f_uvv + g_uuv + g_vvv) := rfl

/-- Complex normal-form coefficient `g₂₀` in `z = u + i v` coordinates. -/
@[expose] def hopfComplexG20 (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (((f_uu - f_vv + 2 * g_uv : ℝ) : ℂ) +
    Complex.I * ((g_uu - g_vv - 2 * f_uv : ℝ) : ℂ))

/-- Complex normal-form coefficient `g₁₁` in `z = u + i v` coordinates. -/
@[expose] def hopfComplexG11 (f_uu f_vv g_uu g_vv : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (((f_uu + f_vv : ℝ) : ℂ) + Complex.I * ((g_uu + g_vv : ℝ) : ℂ))

/-- Complex normal-form coefficient `g₀₂` in `z = u + i v` coordinates. -/
@[expose] def hopfComplexG02 (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (((f_uu - f_vv - 2 * g_uv : ℝ) : ℂ) +
    Complex.I * ((g_uu - g_vv + 2 * f_uv : ℝ) : ℂ))

/-- Complex normal-form coefficient `g₂₁` in `z = u + i v` coordinates. -/
@[expose] def hopfComplexG21 (f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv : ℝ) : ℂ :=
  (1 / 8 : ℂ) * (((f_uuu + f_uvv + g_uuv + g_vvv : ℝ) : ℂ) +
    Complex.I * ((g_uuu + g_uvv - f_uuv - f_vvv : ℝ) : ℂ))

@[simp, grind =] lemma hopfComplexG20_re (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) :
    (hopfComplexG20 f_uu f_uv f_vv g_uu g_uv g_vv).re = (f_uu - f_vv + 2 * g_uv) / 4 := by
  simp [hopfComplexG20]; ring

@[simp, grind =] lemma hopfComplexG20_im (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) :
    (hopfComplexG20 f_uu f_uv f_vv g_uu g_uv g_vv).im = (g_uu - g_vv - 2 * f_uv) / 4 := by
  simp [hopfComplexG20]; ring

@[simp, grind =] lemma hopfComplexG11_re (f_uu f_vv g_uu g_vv : ℝ) :
    (hopfComplexG11 f_uu f_vv g_uu g_vv).re = (f_uu + f_vv) / 4 := by
  simp [hopfComplexG11]; ring

@[simp, grind =] lemma hopfComplexG11_im (f_uu f_vv g_uu g_vv : ℝ) :
    (hopfComplexG11 f_uu f_vv g_uu g_vv).im = (g_uu + g_vv) / 4 := by
  simp [hopfComplexG11]; ring

@[simp, grind =] lemma hopfComplexG02_re (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) :
    (hopfComplexG02 f_uu f_uv f_vv g_uu g_uv g_vv).re = (f_uu - f_vv - 2 * g_uv) / 4 := by
  simp [hopfComplexG02]; ring

@[simp, grind =] lemma hopfComplexG02_im (f_uu f_uv f_vv g_uu g_uv g_vv : ℝ) :
    (hopfComplexG02 f_uu f_uv f_vv g_uu g_uv g_vv).im = (g_uu - g_vv + 2 * f_uv) / 4 := by
  simp [hopfComplexG02]; ring

@[simp, grind =] lemma hopfComplexG21_re (f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv : ℝ) :
    (hopfComplexG21 f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv).re =
      (f_uuu + f_uvv + g_uuv + g_vvv) / 8 := by
  simp [hopfComplexG21]; ring

@[simp, grind =] lemma hopfComplexG21_im (f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv : ℝ) :
    (hopfComplexG21 f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv).im =
      (g_uuu + g_uvv - f_uuv - f_vvv) / 8 := by
  simp [hopfComplexG21]; ring

/-- Equivalence between the real first Lyapunov coefficient Eq. (39) and the complex
Poincaré–Andronov–Hopf formula `Re((i / (2 ω₀)) g₂₀ g₁₁ + (1 / 2) g₂₁)` for `ω₀ ≠ 0`. -/
theorem firstLyapunovCoeff_eq_re_complexNormalForm {ω₀ : ℝ} (hω : ω₀ ≠ 0)
    (f_uu f_uv f_vv f_uuu f_uuv f_uvv f_vvv g_uu g_uv g_vv g_uuu g_uuv g_uvv g_vvv : ℝ) :
    ((Complex.I / (2 * (ω₀ : ℂ))) * hopfComplexG20 f_uu f_uv f_vv g_uu g_uv g_vv *
        hopfComplexG11 f_uu f_vv g_uu g_vv +
      (1 / 2 : ℂ) * hopfComplexG21 f_uuu f_uuv f_uvv f_vvv g_uuu g_uuv g_uvv g_vvv).re =
      firstLyapunovCoeff ω₀ f_uu f_uv f_vv f_uuu f_uvv g_uu g_uv g_vv g_uuv g_vvv := by
  have hω2 : (2 * ω₀ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hω
  have hIdiv : Complex.I / (2 * (ω₀ : ℂ)) = ((1 / (2 * ω₀) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hIdiv, hhalf, mul_assoc (((1 / (2 * ω₀) : ℝ) : ℂ)) Complex.I,
    mul_assoc (((1 / (2 * ω₀) : ℝ) : ℂ)), Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hopfComplexG20_re,
    hopfComplexG20_im, hopfComplexG11_re, hopfComplexG11_im, hopfComplexG21_re,
    firstLyapunovCoeff_apply]
  field_simp [hω, hω2]
  ring

/-- The four sign regimes of `(lam3, σ)` for nondegenerate Hopf bifurcation in Section 2.1
(L402, L416–736). -/
inductive HopfBifurcationCase
  | case1
  | case2
  | case3
  | case4
  deriving DecidableEq, Repr

/-- Defining sign condition on `(lam3, σ)` for each `HopfBifurcationCase`. -/
@[expose] def HopfBifurcationCase.Matches (c : HopfBifurcationCase) (lam3 σ : ℝ) : Prop :=
  match c with
  | .case1 => lam3 < 0 ∧ σ < 0
  | .case2 => 0 < lam3 ∧ σ < 0
  | .case3 => 0 < lam3 ∧ 0 < σ
  | .case4 => lam3 < 0 ∧ 0 < σ

@[simp, grind =] lemma HopfBifurcationCase.matches_case1_iff (lam3 σ : ℝ) :
    HopfBifurcationCase.case1.Matches lam3 σ ↔ lam3 < 0 ∧ σ < 0 := Iff.rfl
@[simp, grind =] lemma HopfBifurcationCase.matches_case2_iff (lam3 σ : ℝ) :
    HopfBifurcationCase.case2.Matches lam3 σ ↔ 0 < lam3 ∧ σ < 0 := Iff.rfl
@[simp, grind =] lemma HopfBifurcationCase.matches_case3_iff (lam3 σ : ℝ) :
    HopfBifurcationCase.case3.Matches lam3 σ ↔ 0 < lam3 ∧ 0 < σ := Iff.rfl
@[simp, grind =] lemma HopfBifurcationCase.matches_case4_iff (lam3 σ : ℝ) :
    HopfBifurcationCase.case4.Matches lam3 σ ↔ lam3 < 0 ∧ 0 < σ := Iff.rfl

/-- Pairwise disjointness of the four Hopf sign regimes. -/
theorem HopfBifurcationCase.pairwise_disjoint {c₁ c₂ : HopfBifurcationCase} {lam3 σ : ℝ}
    (h₁ : c₁.Matches lam3 σ) (h₂ : c₂.Matches lam3 σ) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp at h₁ h₂ ⊢ <;> linarith

/-- Every nondegenerate Hopf point `(lam3, σ)` with `lam3 ≠ 0` and `σ ≠ 0` belongs to a unique
`HopfBifurcationCase`. -/
theorem existsUnique_hopfBifurcationCase {lam3 σ : ℝ} (hlam : lam3 ≠ 0) (hσ : σ ≠ 0) :
    ∃! c : HopfBifurcationCase, c.Matches lam3 σ := by
  rcases lt_or_gt_of_ne hlam with hlam_neg | hlam_pos <;>
    rcases lt_or_gt_of_ne hσ with hσ_neg | hσ_pos
  · exact ⟨.case1, ⟨hlam_neg, hσ_neg⟩,
      fun c hc ↦ HopfBifurcationCase.pairwise_disjoint hc ⟨hlam_neg, hσ_neg⟩⟩
  · exact ⟨.case4, ⟨hlam_neg, hσ_pos⟩,
      fun c hc ↦ HopfBifurcationCase.pairwise_disjoint hc ⟨hlam_neg, hσ_pos⟩⟩
  · exact ⟨.case2, ⟨hlam_pos, hσ_neg⟩,
      fun c hc ↦ HopfBifurcationCase.pairwise_disjoint hc ⟨hlam_pos, hσ_neg⟩⟩
  · exact ⟨.case3, ⟨hlam_pos, hσ_pos⟩,
      fun c hc ↦ HopfBifurcationCase.pairwise_disjoint hc ⟨hlam_pos, hσ_pos⟩⟩

/-! ### 4. Zero-Hopf Truncated Normal Form (Eq. (45)), First Integral, and 6-Type Catalog -/

/-- Unrescaled planar zero-Hopf truncated normal form `(r, z) ↦ (a₁ r z, c₁ r^2 + c₃ z^2)`
prior to the rescaling in L786. -/
@[expose] def zeroHopfUnrescaledField (a₁ c₁ c₃ : ℝ) (rz : ℝ × ℝ) : ℝ × ℝ :=
  (a₁ * rz.1 * rz.2, c₁ * rz.1 ^ 2 + c₃ * rz.2 ^ 2)

lemma zeroHopfUnrescaledField_def (a₁ c₁ c₃ : ℝ) :
    zeroHopfUnrescaledField a₁ c₁ c₃ = fun rz ↦ (a₁ * rz.1 * rz.2, c₁ * rz.1 ^ 2 + c₃ * rz.2 ^ 2) :=
  rfl

@[simp, grind =] lemma zeroHopfUnrescaledField_apply (a₁ c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    zeroHopfUnrescaledField a₁ c₁ c₃ rz = (a₁ * rz.1 * rz.2, c₁ * rz.1 ^ 2 + c₃ * rz.2 ^ 2) := rfl
@[simp, grind =] lemma zeroHopfUnrescaledField_fst (a₁ c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfUnrescaledField a₁ c₁ c₃ rz).1 = a₁ * rz.1 * rz.2 := rfl
@[simp, grind =] lemma zeroHopfUnrescaledField_snd (a₁ c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfUnrescaledField a₁ c₁ c₃ rz).2 = c₁ * rz.1 ^ 2 + c₃ * rz.2 ^ 2 := rfl

/-- Coordinate rescaling `(r, z) ↦ (-√|c₁ c₃| r, -c₃ z)`, repairing the missing absolute value
inside `√(c₁ c₃)` in `RO_LV-RM.tex` L786 so that Eq. (45) covers both `c₁ c₃ > 0`
(`b = +1`) and `c₁ c₃ < 0` (`b = -1`). -/
@[expose] def zeroHopfRescale (c₁ c₃ : ℝ) (rz : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.sqrt |c₁ * c₃| * rz.1, -c₃ * rz.2)

lemma zeroHopfRescale_def (c₁ c₃ : ℝ) :
    zeroHopfRescale c₁ c₃ = fun rz ↦ (-Real.sqrt |c₁ * c₃| * rz.1, -c₃ * rz.2) := rfl

@[simp, grind =] lemma zeroHopfRescale_apply (c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    zeroHopfRescale c₁ c₃ rz = (-Real.sqrt |c₁ * c₃| * rz.1, -c₃ * rz.2) := rfl
@[simp, grind =] lemma zeroHopfRescale_fst (c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfRescale c₁ c₃ rz).1 = -Real.sqrt |c₁ * c₃| * rz.1 := rfl
@[simp, grind =] lemma zeroHopfRescale_snd (c₁ c₃ : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfRescale c₁ c₃ rz).2 = -c₃ * rz.2 := rfl

/-- Rescaled planar zero-Hopf truncated normal form Eq. (45):
`r̄' = a r̄ z̄`, `z̄' = -b r̄^2 - z̄^2` with `a = -a₁ / c₃` and `b = (c₃ / |c₃|) * (c₁ / |c₁|)`. -/
@[expose] def zeroHopfNormalFormField (a b : ℝ) (rz : ℝ × ℝ) : ℝ × ℝ :=
  (a * rz.1 * rz.2, -b * rz.1 ^ 2 - rz.2 ^ 2)

lemma zeroHopfNormalFormField_def (a b : ℝ) :
    zeroHopfNormalFormField a b = fun rz ↦ (a * rz.1 * rz.2, -b * rz.1 ^ 2 - rz.2 ^ 2) := rfl

@[simp, grind =] lemma zeroHopfNormalFormField_apply (a b : ℝ) (rz : ℝ × ℝ) :
    zeroHopfNormalFormField a b rz = (a * rz.1 * rz.2, -b * rz.1 ^ 2 - rz.2 ^ 2) := rfl
@[simp, grind =] lemma zeroHopfNormalFormField_fst (a b : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfNormalFormField a b rz).1 = a * rz.1 * rz.2 := rfl
@[simp, grind =] lemma zeroHopfNormalFormField_snd (a b : ℝ) (rz : ℝ × ℝ) :
    (zeroHopfNormalFormField a b rz).2 = -b * rz.1 ^ 2 - rz.2 ^ 2 := rfl

/-- When `0 < c₁ * c₃`, the normal-form sign coefficient `(c₃ / |c₃|) * (c₁ / |c₁|)` is `+1`. -/
theorem zeroHopfSignCoeff_eq_one_of_pos {c₁ c₃ : ℝ} (hpos : 0 < c₁ * c₃) :
    (c₃ / |c₃|) * (c₁ / |c₁|) = 1 := by
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hc₃ : c₃ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hmul : c₃ * c₁ = |c₃| * |c₁| := by
    rw [← abs_mul, mul_comm c₃ c₁, abs_of_pos hpos]
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (abs_ne_zero.mpr hc₃) (abs_ne_zero.mpr hc₁))]
  exact hmul

/-- When `c₁ * c₃ < 0`, the normal-form sign coefficient `(c₃ / |c₃|) * (c₁ / |c₁|)` is `-1`. -/
theorem zeroHopfSignCoeff_eq_neg_one_of_neg {c₁ c₃ : ℝ} (hneg : c₁ * c₃ < 0) :
    (c₃ / |c₃|) * (c₁ / |c₁|) = -1 := by
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hneg.ne
  have hc₃ : c₃ ≠ 0 := right_ne_zero_of_mul hneg.ne
  have hmul : c₃ * c₁ = -(|c₃| * |c₁|) := by
    rw [← abs_mul, mul_comm c₃ c₁, abs_of_neg hneg]; ring
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (abs_ne_zero.mpr hc₃) (abs_ne_zero.mpr hc₁))]
  linarith

/-- Algebraic vector-field conjugacy between `zeroHopfUnrescaledField a₁ c₁ c₃` and
`zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|))` under `zeroHopfRescale c₁ c₃`
for all nonzero `c₁, c₃` (covering both `b = +1` and `b = -1`). -/
theorem zeroHopfNormalFormField_rescaled_apply {a₁ c₁ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (rz : ℝ × ℝ) :
    zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|)) (zeroHopfRescale c₁ c₃ rz) =
      zeroHopfRescale c₁ c₃ (zeroHopfUnrescaledField a₁ c₁ c₃ rz) := by
  have hsq : Real.sqrt |c₁ * c₃| ^ 2 = |c₁ * c₃| := Real.sq_sqrt (abs_nonneg _)
  have hb : (c₃ / |c₃|) * (c₁ / |c₁|) * |c₁ * c₃| = c₁ * c₃ := by
    calc
      (c₃ / |c₃|) * (c₁ / |c₁|) * |c₁ * c₃|
          = (c₃ / |c₃| * |c₃|) * (c₁ / |c₁| * |c₁|) := by rw [abs_mul]; ring
      _ = c₃ * c₁ := by
          rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hc₃), div_mul_cancel₀ _ (abs_ne_zero.mpr hc₁)]
      _ = c₁ * c₃ := mul_comm c₃ c₁
  ext
  · simp only [zeroHopfNormalFormField_fst, zeroHopfRescale_fst, zeroHopfRescale_snd,
      zeroHopfUnrescaledField_fst]
    field_simp [hc₃]
  · simp only [zeroHopfNormalFormField_snd, zeroHopfRescale_fst, zeroHopfRescale_snd,
      zeroHopfUnrescaledField_snd]
    calc
      -((c₃ / |c₃|) * (c₁ / |c₁|)) * (-Real.sqrt |c₁ * c₃| * rz.1) ^ 2 - (-c₃ * rz.2) ^ 2
          = -((c₃ / |c₃|) * (c₁ / |c₁|) * Real.sqrt |c₁ * c₃| ^ 2) * rz.1 ^ 2 -
              c₃ ^ 2 * rz.2 ^ 2 := by ring
      _ = -(c₁ * c₃) * rz.1 ^ 2 - c₃ ^ 2 * rz.2 ^ 2 := by rw [hsq, hb]
      _ = -c₃ * (c₁ * rz.1 ^ 2 + c₃ * rz.2 ^ 2) := by ring

/-- Rescaling equivalence Eq. (45): for any `c₁ ≠ 0` and `c₃ ≠ 0` (covering both `b = +1`
when `0 < c₁ * c₃` and `b = -1` when `c₁ * c₃ < 0`), a curve `rz` solves
`r' = a₁ r z`, `z' = c₁ r^2 + c₃ z^2` on `s` if and only if
`t ↦ (-√|c₁ c₃| (rz t).1, -c₃ (rz t).2)` solves
`zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|))` on `s`. -/
theorem zeroHopfNormalFormField_rescaled {a₁ c₁ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (rz : ℝ → ℝ × ℝ) (s : Set ℝ) :
    IsIntegralCurveOn rz (fun _ ↦ zeroHopfUnrescaledField a₁ c₁ c₃) s ↔
      IsIntegralCurveOn (fun t ↦ zeroHopfRescale c₁ c₃ (rz t))
        (fun _ ↦ zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|))) s := by
  have habs : 0 < |c₁ * c₃| := abs_pos.mpr (mul_ne_zero hc₁ hc₃)
  have hsq_ne : -Real.sqrt |c₁ * c₃| ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr habs).ne'
  have hc₃_ne : -c₃ ≠ 0 := neg_ne_zero.mpr hc₃
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-Real.sqrt |c₁ * c₃|) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-c₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-Real.sqrt |c₁ * c₃|)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-c₃)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_apply : ∀ p : ℝ × ℝ, L p = zeroHopfRescale c₁ c₃ p := fun _ ↦ rfl
  have hLinvL : ∀ p : ℝ × ℝ, Linv (zeroHopfRescale c₁ c₃ p) = p := fun p ↦ by
    ext
    · simp only [Linv, zeroHopfRescale_apply, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      exact inv_mul_cancel_left₀ hsq_ne p.1
    · simp only [Linv, zeroHopfRescale_apply, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      exact inv_mul_cancel_left₀ hc₃_ne p.2
  constructor
  · intro h t ht
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    have hfun : (L ∘ rz) = fun τ ↦ zeroHopfRescale c₁ c₃ (rz τ) := funext fun τ ↦ hL_apply (rz τ)
    have hval : L (zeroHopfUnrescaledField a₁ c₁ c₃ (rz t)) =
        zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|))
          (zeroHopfRescale c₁ c₃ (rz t)) :=
      (hL_apply _).trans (zeroHopfNormalFormField_rescaled_apply hc₁ hc₃ (rz t)).symm
    rw [hfun, hval] at hd
    exact hd
  · intro h t ht
    have hd := Linv.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    have hfun : (Linv ∘ fun τ ↦ zeroHopfRescale c₁ c₃ (rz τ)) = rz :=
      funext fun τ ↦ hLinvL (rz τ)
    have hval : Linv (zeroHopfNormalFormField (-a₁ / c₃) ((c₃ / |c₃|) * (c₁ / |c₁|))
        (zeroHopfRescale c₁ c₃ (rz t))) = zeroHopfUnrescaledField a₁ c₁ c₃ (rz t) := by
      rw [zeroHopfNormalFormField_rescaled_apply hc₁ hc₃ (rz t)]
      exact hLinvL _
    rw [hfun, hval] at hd
    exact hd

/-- First integral `I(r, z) = r^{2 / a} (b r^2 + (a + 1) z^2)` of the truncated zero-Hopf
normal form Eq. (45). -/
@[expose] def zeroHopfFirstIntegral (a b r z : ℝ) : ℝ :=
  Real.rpow r (2 / a) * (b * r ^ 2 + (a + 1) * z ^ 2)

lemma zeroHopfFirstIntegral_def :
    zeroHopfFirstIntegral = fun a b r z ↦ Real.rpow r (2 / a) * (b * r ^ 2 + (a + 1) * z ^ 2) :=
  rfl

@[simp, grind =] lemma zeroHopfFirstIntegral_apply (a b r z : ℝ) :
    zeroHopfFirstIntegral a b r z = Real.rpow r (2 / a) * (b * r ^ 2 + (a + 1) * z ^ 2) := rfl

/-- Along a trajectory `rz` solving `zeroHopfNormalFormField a b` at `t` with `(rz t).1 > 0` and
`a ≠ 0`, the time derivative of `zeroHopfFirstIntegral a b (rz t).1 (rz t).2` vanishes. -/
theorem hasDerivWithinAt_zeroHopfFirstIntegral_eq_zero {a b : ℝ} (ha : a ≠ 0) {rz : ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hrz : HasDerivWithinAt rz (zeroHopfNormalFormField a b (rz t)) s t)
    (hr : 0 < (rz t).1) :
    HasDerivWithinAt (fun τ ↦ zeroHopfFirstIntegral a b (rz τ).1 (rz τ).2) 0 s t := by
  have hr_deriv : HasDerivWithinAt (fun τ ↦ (rz τ).1) (a * (rz t).1 * (rz t).2) s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hrz
  have hz_deriv : HasDerivWithinAt (fun τ ↦ (rz τ).2) (-b * (rz t).1 ^ 2 - (rz t).2 ^ 2) s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hrz
  have hrpow : HasDerivWithinAt (fun τ ↦ (rz τ).1 ^ (2 / a))
      ((2 / a) * (rz t).1 ^ (2 / a - 1) * (a * (rz t).1 * (rz t).2)) s t :=
    HasDerivAt.comp_hasDerivWithinAt t (Real.hasDerivAt_rpow_const (Or.inl hr.ne')) hr_deriv
  have hquad : HasDerivWithinAt (fun τ ↦ b * (rz τ).1 ^ 2 + (a + 1) * (rz τ).2 ^ 2)
      (b * (2 * (rz t).1 ^ (2 - 1) * (a * (rz t).1 * (rz t).2)) +
        (a + 1) * (2 * (rz t).2 ^ (2 - 1) * (-b * (rz t).1 ^ 2 - (rz t).2 ^ 2))) s t :=
    ((hr_deriv.pow 2).const_mul b).add ((hz_deriv.pow 2).const_mul (a + 1))
  have hprod : HasDerivWithinAt
      (fun τ ↦ (rz τ).1 ^ (2 / a) * (b * (rz τ).1 ^ 2 + (a + 1) * (rz τ).2 ^ 2))
      (((2 / a) * (rz t).1 ^ (2 / a - 1) * (a * (rz t).1 * (rz t).2)) *
          (b * (rz t).1 ^ 2 + (a + 1) * (rz t).2 ^ 2) +
        (rz t).1 ^ (2 / a) *
          (b * (2 * (rz t).1 ^ (2 - 1) * (a * (rz t).1 * (rz t).2)) +
            (a + 1) * (2 * (rz t).2 ^ (2 - 1) * (-b * (rz t).1 ^ 2 - (rz t).2 ^ 2)))) s t :=
    hrpow.mul hquad
  have hrpow_mul : (rz t).1 ^ (2 / a - 1) * (rz t).1 = (rz t).1 ^ (2 / a) := by
    rw [Real.rpow_sub_one hr.ne' (2 / a), div_mul_cancel₀ _ hr.ne']
  have hterm1 : (2 / a) * (rz t).1 ^ (2 / a - 1) * (a * (rz t).1 * (rz t).2) =
      2 * (rz t).2 * (rz t).1 ^ (2 / a) := by
    calc
      (2 / a) * (rz t).1 ^ (2 / a - 1) * (a * (rz t).1 * (rz t).2)
          = ((2 / a) * a) * (rz t).2 * ((rz t).1 ^ (2 / a - 1) * (rz t).1) := by ring
      _ = 2 * (rz t).2 * (rz t).1 ^ (2 / a) := by rw [div_mul_cancel₀ _ ha, hrpow_mul]
  have hzero : ((2 / a) * (rz t).1 ^ (2 / a - 1) * (a * (rz t).1 * (rz t).2)) *
        (b * (rz t).1 ^ 2 + (a + 1) * (rz t).2 ^ 2) +
      (rz t).1 ^ (2 / a) *
        (b * (2 * (rz t).1 ^ (2 - 1) * (a * (rz t).1 * (rz t).2)) +
          (a + 1) * (2 * (rz t).2 ^ (2 - 1) * (-b * (rz t).1 ^ 2 - (rz t).2 ^ 2))) = 0 := by
    rw [hterm1]
    simp only [Nat.reduceSub, pow_one]
    ring
  rw [hzero] at hprod
  exact hprod

/-- Conservation of `zeroHopfFirstIntegral` along any integral curve of
`zeroHopfNormalFormField a b` on a convex time domain `s` in the open half-plane `r > 0`
when `a ≠ 0`. -/
theorem zeroHopfFirstIntegral_const_on {a b : ℝ} (ha : a ≠ 0) {rz : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hrz : IsIntegralCurveOn rz (fun _ ↦ zeroHopfNormalFormField a b) s)
    (hr : ∀ t ∈ s, 0 < (rz t).1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    zeroHopfFirstIntegral a b (rz t₁).1 (rz t₁).2 =
      zeroHopfFirstIntegral a b (rz t₂).1 (rz t₂).2 := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun t ht ↦ hasDerivWithinAt_zeroHopfFirstIntegral_eq_zero ha (hrz t ht) (hr t ht))
    (fun _ _ ↦ by simp) hs ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Invariance of the `z`-axis `r = 0` under `zeroHopfNormalFormField a b`. -/
theorem zeroHopfNormalFormField_zAxis (a b z : ℝ) :
    zeroHopfNormalFormField a b (0, z) = (0, -z ^ 2) := by
  ext <;> simp

/-- Evolution of the invariant quadratic form `Q(r, z) = b r^2 + (a + 1) z^2` along trajectories
of `zeroHopfNormalFormField a b`: `Q' = -2 z Q`, so the locus `Q = 0` is invariant. -/
theorem hasDerivWithinAt_zeroHopfInvariantQuad (a b : ℝ) {rz : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hrz : HasDerivWithinAt rz (zeroHopfNormalFormField a b (rz t)) s t) :
    HasDerivWithinAt (fun τ ↦ b * (rz τ).1 ^ 2 + (a + 1) * (rz τ).2 ^ 2)
      (-2 * (rz t).2 * (b * (rz t).1 ^ 2 + (a + 1) * (rz t).2 ^ 2)) s t := by
  have hr_deriv : HasDerivWithinAt (fun τ ↦ (rz τ).1) (a * (rz t).1 * (rz t).2) s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hrz
  have hz_deriv : HasDerivWithinAt (fun τ ↦ (rz τ).2) (-b * (rz t).1 ^ 2 - (rz t).2 ^ 2) s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hrz
  convert ((hr_deriv.pow 2).const_mul b).add ((hz_deriv.pow 2).const_mul (a + 1)) using 1
  simp only [Nat.reduceSub, pow_one]
  ring

/-- For `a ≠ 0` and `r > 0`, the zero-level set of `zeroHopfFirstIntegral` coincides with the
invariant locus `b r^2 + (a + 1) z^2 = 0`. -/
theorem zeroHopfFirstIntegral_eq_zero_iff {a b r z : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    zeroHopfFirstIntegral a b r z = 0 ↔ b * r ^ 2 + (a + 1) * z ^ 2 = 0 := by
  have _ := ha
  change r ^ (2 / a) * (b * r ^ 2 + (a + 1) * z ^ 2) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hr (2 / a)).ne']

/-- The six topological types in the Guckenheimer–Holmes zero-Hopf normal form catalog
(Section 2.2, L811–1008). -/
inductive ZeroHopfCatalogType
  | typeI
  | typeIIa
  | typeIIb
  | typeIII
  | typeIVa
  | typeIVb
  deriving DecidableEq, Repr

/-- Defining parameter region on `(a, b)` for each `ZeroHopfCatalogType`. -/
@[expose] def ZeroHopfCatalogType.Matches (τ : ZeroHopfCatalogType) (a b : ℝ) : Prop :=
  match τ with
  | .typeI => 0 < a ∧ b = 1
  | .typeIIa => -1 < a ∧ a < 0 ∧ b = 1
  | .typeIIb => a ≤ -1 ∧ b = 1
  | .typeIII => 0 < a ∧ b = -1
  | .typeIVa => -1 < a ∧ a < 0 ∧ b = -1
  | .typeIVb => a < -1 ∧ b = -1

@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeI_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeI.Matches a b ↔ 0 < a ∧ b = 1 := Iff.rfl
@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeIIa_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeIIa.Matches a b ↔ -1 < a ∧ a < 0 ∧ b = 1 := Iff.rfl
@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeIIb_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeIIb.Matches a b ↔ a ≤ -1 ∧ b = 1 := Iff.rfl
@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeIII_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeIII.Matches a b ↔ 0 < a ∧ b = -1 := Iff.rfl
@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeIVa_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeIVa.Matches a b ↔ -1 < a ∧ a < 0 ∧ b = -1 := Iff.rfl
@[simp, grind =] lemma ZeroHopfCatalogType.matches_typeIVb_iff (a b : ℝ) :
    ZeroHopfCatalogType.typeIVb.Matches a b ↔ a < -1 ∧ b = -1 := Iff.rfl

/-- Pairwise disjointness of the six zero-Hopf catalog parameter regions. -/
theorem ZeroHopfCatalogType.pairwise_disjoint {τ₁ τ₂ : ZeroHopfCatalogType} {a b : ℝ}
    (h₁ : τ₁.Matches a b) (h₂ : τ₂.Matches a b) : τ₁ = τ₂ := by
  cases τ₁ <;> cases τ₂ <;> simp at h₁ h₂ ⊢ <;> linarith

/-- Completeness and uniqueness of the six-type zero-Hopf catalog on
`{(a, b) | (b = 1 ∨ b = -1) ∧ a ≠ 0 ∧ (b = -1 → a ≠ -1)}`. -/
theorem existsUnique_zeroHopfCatalogType {a b : ℝ}
    (h : (b = 1 ∨ b = -1) ∧ a ≠ 0 ∧ (b = -1 → a ≠ -1)) :
    ∃! τ : ZeroHopfCatalogType, τ.Matches a b := by
  rcases h with ⟨hb, ha0, ha_neg1⟩
  rcases hb with rfl | rfl
  · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · rcases le_or_gt a (-1) with ha_le | ha_gt
      · exact ⟨.typeIIb, ⟨ha_le, rfl⟩,
          fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_le, rfl⟩⟩
      · exact ⟨.typeIIa, ⟨ha_gt, ha_neg, rfl⟩,
          fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_gt, ha_neg, rfl⟩⟩
    · exact ⟨.typeI, ⟨ha_pos, rfl⟩,
        fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_pos, rfl⟩⟩
  · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne (ha_neg1 rfl) with ha_lt | ha_gt
      · exact ⟨.typeIVb, ⟨ha_lt, rfl⟩,
          fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_lt, rfl⟩⟩
      · exact ⟨.typeIVa, ⟨ha_gt, ha_neg, rfl⟩,
          fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_gt, ha_neg, rfl⟩⟩
    · exact ⟨.typeIII, ⟨ha_pos, rfl⟩,
        fun τ hτ ↦ ZeroHopfCatalogType.pairwise_disjoint hτ ⟨ha_pos, rfl⟩⟩

end Papers.arxiv_2212_07630
