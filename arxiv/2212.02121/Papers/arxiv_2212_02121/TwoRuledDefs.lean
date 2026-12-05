module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02121.WalkerGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Extrinsic Hypersurface Invariants and Two-Ruled Hypersurfaces in a Walker 4-Manifold

This module defines the extrinsic hypersurface invariants in `(U, g_f)` (`\label{eq2.7}`–
`\label{eq2.12}`, `\label{eq3.19}`), connects `walkerSecondCovPartial` to the genuine manifold
covariant derivative along a curve `CovariantDerivative.alongCurve`, defines the three types of
`2`-ruled hypersurfaces (`\label{eq3.1}`, `\label{eq4.1}`, `\label{eq5.1}`), defines the auxiliary
quantities `E_{ij}`, `F_{ij}`, `G₁..G₄`, `A`, `a, b, c, e`, `B, C, D` (`\label{eq3.4}`–
`\label{eq3.12}`, `\label{eq4.6}`, `\label{eq5.6)}`), and proves Theorem 3.1 (`\label{thmGauss1}`,
`\label{eq3.6}`–`\label{eq3.8}`) for the ternary cross product, Gauss map, and normalization factor.

## Main declarations

- `Papers.«arxiv-2212.02121».walkerGaussMap`,
  `Papers.«arxiv-2212.02121».walkerFirstFundForm`,
  `Papers.«arxiv-2212.02121».walkerSecondCovPartial`,
  `Papers.«arxiv-2212.02121».walkerSecondCovPartial_eq_alongCurve`,
  `Papers.«arxiv-2212.02121».walkerSecondFundForm`,
  `Papers.«arxiv-2212.02121».walkerShapeOp`,
  `Papers.«arxiv-2212.02121».walkerGaussCurv`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv`,
  `Papers.«arxiv-2212.02121».IsFlatWalkerHypersurfaceOn`,
  `Papers.«arxiv-2212.02121».IsMinimalWalkerHypersurfaceOn`,
  `Papers.«arxiv-2212.02121».walkerLaplaceBeltrami`
- `Papers.«arxiv-2212.02121».twoRuledMap`,
  `Papers.«arxiv-2212.02121».IsTwoRuledType1`,
  `Papers.«arxiv-2212.02121».IsTwoRuledType2`,
  `Papers.«arxiv-2212.02121».IsTwoRuledType3`,
  `Papers.«arxiv-2212.02121».IsOrthogonalDirectors`
- `Papers.«arxiv-2212.02121».ruledE`, `Papers.«arxiv-2212.02121».ruledF`,
  `Papers.«arxiv-2212.02121».ruledG1`, `Papers.«arxiv-2212.02121».ruledG2`,
  `Papers.«arxiv-2212.02121».ruledG3`, `Papers.«arxiv-2212.02121».ruledG4`,
  `Papers.«arxiv-2212.02121».ruledNormalVec`, `Papers.«arxiv-2212.02121».ruledNormFactor`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_eq_sqrt_abs_det_firstFundForm`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_ne_zero_of_det_ne_zero`,
  `Papers.«arxiv-2212.02121».walkerCross_twoRuledMap`,
  `Papers.«arxiv-2212.02121».walkerGaussMap_twoRuledMap`
- `Papers.«arxiv-2212.02121».ruledA`, `Papers.«arxiv-2212.02121».ruledB`,
  `Papers.«arxiv-2212.02121».ruledC`, `Papers.«arxiv-2212.02121».ruledEInner`,
  `Papers.«arxiv-2212.02121».ruledDetType1`, `Papers.«arxiv-2212.02121».ruledDetType2`,
  `Papers.«arxiv-2212.02121».ruledDetType3`

## Source correspondence

- `main.tex` (`arXiv:2212.02121`, Section 3):
  - `\label{eq2.7}`–`\label{eq2.12}`: `walkerGaussMap`, `walkerFirstFundForm`,
    `walkerSecondCovPartial`, `walkerSecondCovPartial_eq_alongCurve`,
    `walkerSecondFundForm`, `walkerShapeOp`, `walkerGaussCurv`, `walkerMeanCurv`.
  - `\label{eq3.1}`–`\label{eq3.5}`: `twoRuledMap`, `IsTwoRuledType1`, `ruledE`, `ruledF`.
  - `\label{thmGauss1}` (`\label{eq3.6}`–`\label{eq3.8}`): `ruledG1`–`ruledG4`, `ruledNormalVec`,
    `ruledNormFactor`, `ruledNormFactor_eq_sqrt_abs_det_firstFundForm`,
    `ruledNormFactor_ne_zero_of_det_ne_zero`, `walkerCross_twoRuledMap`,
    `walkerGaussMap_twoRuledMap`.
  - `\label{eq3.10}`, `\label{eq3.12}`, `\label{eq3.19}`: `ruledA`, `ruledB`, `ruledC`,
    `ruledEInner`, `ruledDetType1`, `walkerLaplaceBeltrami`.
  - `\label{eq4.1}`, `\label{eq4.6}`: `IsTwoRuledType2`, `ruledDetType2`.
  - `\label{eq5.1}`, `\label{eq5.6)}`: `IsTwoRuledType3`, `ruledDetType3`.

## Formalization notes

- In `\label{eq3.10}`, the paper writes `f(F_{34} - F_{43})` and `f(E_{34} - E_{43})` with a minus
  sign; by symmetry `g_{34} = g_{43} = f`, `ruledB` and `ruledC` use `+` (`f(F_{34} + F_{43})` and
  `f(E_{34} + E_{43})`) so that `b = g_f(φ_{u₁}, φ_{u₂})` and `c = g_f(φ_{u₁}, φ_{u₃})`.
- In `\label{eq3.8}`, `ruledNormFactor` uses `√|2 G₁ G₃ + 2 G₂ G₄ + 2 f G₃ G₄|` so that the unit
  normal is well-defined and unit-normed (`g_f(G_f, G_f) = ±1`) for both spacelike and timelike
  non-degenerate hypersurfaces.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2212_02121

section GeneralHypersurfaceInvariants

variable (f : ℝ → ℝ → ℝ) (φ : (Fin 3 → ℝ) → Fin 4 → ℝ)

/-- Unnormalized Walker normal vector `φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` at `u` (`\label{eq2.7}`). -/
def walkerUnnormNormal (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  walkerCross f (φ u) (PseudoEuclidean.coordPartial 0 φ u)
    (PseudoEuclidean.coordPartial 1 φ u) (PseudoEuclidean.coordPartial 2 φ u)

/-- Gauss map (unit normal vector field) `G_f = N / √|g_f(N, N)|` of a parametric hypersurface
`φ : (Fin 3 → ℝ) → Fin 4 → ℝ` in `(ℝ⁴, g_f)` (`\label{eq2.7}`). -/
def walkerGaussMap (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let N := walkerUnnormNormal f φ u
  (Real.sqrt |walkerBilin f (φ u) N N|)⁻¹ • N

/-- Definitional unfolding of `walkerGaussMap`. -/
theorem walkerGaussMap_def (u : Fin 3 → ℝ) :
    walkerGaussMap f φ u =
      (Real.sqrt |walkerBilin f (φ u) (walkerUnnormNormal f φ u)
        (walkerUnnormNormal f φ u)|)⁻¹ • walkerUnnormNormal f φ u := rfl

/-- First fundamental form matrix `[g_{ij}]` with `g_{ij} = g_f(φ_{u_i}, φ_{u_j})`
(`\label{eq2.8}`). -/
def walkerFirstFundForm (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    walkerBilin f (φ u) (PseudoEuclidean.coordPartial i φ u) (PseudoEuclidean.coordPartial j φ u)

/-- Entry evaluation of `walkerFirstFundForm`. -/
@[simp, grind =] theorem walkerFirstFundForm_apply (u : Fin 3 → ℝ) (i j : Fin 3) :
    walkerFirstFundForm f φ u i j =
      walkerBilin f (φ u) (PseudoEuclidean.coordPartial i φ u)
        (PseudoEuclidean.coordPartial j φ u) := rfl

/-- Symmetry of the first fundamental form matrix `walkerFirstFundForm`. -/
theorem isSymm_walkerFirstFundForm (u : Fin 3 → ℝ) : (walkerFirstFundForm f φ u).IsSymm := by
  ext i j; exact walkerBilin_comm f (φ u) _ _

/-- Covariant second partial derivative `φ_{u_i u_j} = ∂_i ∂_j φ + ∑_{p,q} Γ^k_{pq} ∂_i φ_p ∂_j φ_q`
along the Levi-Civita connection of `g_f` (`\label{eq2.9}`, line 314). -/
def walkerSecondCovPartial (i j : Fin 3) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ PseudoEuclidean.secondPartial i j φ u k +
    ∑ p : Fin 4, ∑ q : Fin 4,
      walkerChristoffel f (φ u) k p q *
        PseudoEuclidean.coordPartial i φ u p * PseudoEuclidean.coordPartial j φ u q

/-- Simplified component formula for `walkerSecondCovPartial` using `Γ¹₄₄ = f₄` and `Γ²₃₃ = f₃`. -/
theorem walkerSecondCovPartial_apply (i j : Fin 3) (u : Fin 3 → ℝ) (k : Fin 4) :
    walkerSecondCovPartial f φ i j u k =
      PseudoEuclidean.secondPartial i j φ u k +
        (if k = 0 then
          walkerF4 f (φ u) * PseudoEuclidean.coordPartial i φ u 3 *
            PseudoEuclidean.coordPartial j φ u 3
         else if k = 1 then
          walkerF3 f (φ u) * PseudoEuclidean.coordPartial i φ u 2 *
            PseudoEuclidean.coordPartial j φ u 2
         else 0) := by
  rw [walkerSecondCovPartial]; congr 1
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  fin_cases k <;> simp [walkerChristoffel_eq_zero_of_ne]

/-- Second fundamental form matrix `[h_{ij}]` with `h_{ij} = g_f(φ_{u_i u_j}, G_f)`
(`\label{eq2.9}`). -/
def walkerSecondFundForm (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ walkerBilin f (φ u) (walkerSecondCovPartial f φ i j u) (walkerGaussMap f φ u)

/-- Entry evaluation of `walkerSecondFundForm`. -/
@[simp, grind =] theorem walkerSecondFundForm_apply (u : Fin 3 → ℝ) (i j : Fin 3) :
    walkerSecondFundForm f φ u i j =
      walkerBilin f (φ u) (walkerSecondCovPartial f φ i j u) (walkerGaussMap f φ u) := rfl

/-- Shape operator matrix `S_f = [g^{ij}] · [h_{ij}]` (`\label{eq2.10}`). -/
def walkerShapeOp (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (walkerFirstFundForm f φ u)⁻¹ * walkerSecondFundForm f φ u

/-- Definitional unfolding of `walkerShapeOp`. -/
theorem walkerShapeOp_def (u : Fin 3 → ℝ) :
    walkerShapeOp f φ u = (walkerFirstFundForm f φ u)⁻¹ * walkerSecondFundForm f φ u := rfl

/-- Gaussian curvature `K_f = det[h_{ij}] / det[g_{ij}]` (`\label{eq2.11}`). -/
def walkerGaussCurv (u : Fin 3 → ℝ) : ℝ :=
  (walkerSecondFundForm f φ u).det / (walkerFirstFundForm f φ u).det

/-- Definitional unfolding of `walkerGaussCurv`. -/
theorem walkerGaussCurv_def (u : Fin 3 → ℝ) :
    walkerGaussCurv f φ u =
      (walkerSecondFundForm f φ u).det / (walkerFirstFundForm f φ u).det := rfl

/-- Mean curvature `H_f = (1 / 3) trace(S_f)` (`\label{eq2.12}`). -/
def walkerMeanCurv (u : Fin 3 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * (walkerShapeOp f φ u).trace

/-- Definitional unfolding of `walkerMeanCurv`. -/
theorem walkerMeanCurv_def (u : Fin 3 → ℝ) :
    walkerMeanCurv f φ u = (1 / 3 : ℝ) * (walkerShapeOp f φ u).trace := rfl

/-- Non-degeneracy of the induced metric `[g_{ij}]` at `u`: `det[g_{ij}](u) ≠ 0`. -/
def IsNonDegenerateWalkerAt (u : Fin 3 → ℝ) : Prop :=
  (walkerFirstFundForm f φ u).det ≠ 0

/-- Definitional unfolding of `IsNonDegenerateWalkerAt`. -/
theorem IsNonDegenerateWalkerAt_def (u : Fin 3 → ℝ) :
    IsNonDegenerateWalkerAt f φ u = ((walkerFirstFundForm f φ u).det ≠ 0) := rfl

/-- Flatness on a parameter domain `U`: non-degenerate with `K_f(u) = 0` for all `u ∈ U`. -/
def IsFlatWalkerHypersurfaceOn (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ U, IsNonDegenerateWalkerAt f φ u ∧ walkerGaussCurv f φ u = 0

/-- Minimality on a parameter domain `U`: non-degenerate with `H_f(u) = 0` for all `u ∈ U`. -/
def IsMinimalWalkerHypersurfaceOn (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ U, IsNonDegenerateWalkerAt f φ u ∧ walkerMeanCurv f φ u = 0

/-- Laplace-Beltrami operator `Δψ` of a scalar function `ψ : (Fin 3 → ℝ) → ℝ` with respect to
the induced Walker first fundamental form (`\label{eq3.19}`). -/
def walkerLaplaceBeltrami (ψ : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt |(walkerFirstFundForm f φ u).det|)⁻¹ *
    ∑ i : Fin 3, PseudoEuclidean.coordPartialScalar i
      (fun v ↦ Real.sqrt |(walkerFirstFundForm f φ v).det| *
        ∑ j : Fin 3, (walkerFirstFundForm f φ v)⁻¹ i j *
          PseudoEuclidean.coordPartialScalar j ψ v) u

/-- Definitional unfolding of `walkerLaplaceBeltrami`. -/
theorem walkerLaplaceBeltrami_def (ψ : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    walkerLaplaceBeltrami f φ ψ u =
      (Real.sqrt |(walkerFirstFundForm f φ u).det|)⁻¹ *
        ∑ i : Fin 3, PseudoEuclidean.coordPartialScalar i
          (fun v ↦ Real.sqrt |(walkerFirstFundForm f φ v).det| *
            ∑ j : Fin 3, (walkerFirstFundForm f φ v)⁻¹ i j *
              PseudoEuclidean.coordPartialScalar j ψ v) u := rfl

end GeneralHypersurfaceInvariants

section ManifoldConnectionBridge

/-- Identification of `walkerSecondCovPartial` with the Levi-Civita covariant derivative along a
coordinate curve `γ(t) ≈ φ(Function.update y i t)` applied to the coordinate tangent field
`V(t) ≈ ∂_j φ(Function.update y i t)`. -/
theorem walkerSecondCovPartial_eq_alongCurve
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U)
    (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3)
    (γ : ℝ → U)
    (hγ : (fun t ↦ (γ t : Fin 4 → ℝ)) =ᶠ[𝓝 (y i)] fun t ↦ φ (Function.update y i t))
    (V : Π t : ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (γ t))
    (hV : (fun t ↦ (V t : Fin 4 → ℝ)) =ᶠ[𝓝 (y i)]
      fun t ↦ PseudoEuclidean.coordPartial j φ (Function.update y i t)) :
    (walkerManifoldMetric U f hf).leviCivitaConnection.alongCurve γ V (y i) =
      walkerSecondCovPartial f φ i j y := by
  have hγ_val : (γ (y i) : Fin 4 → ℝ) = φ y := by
    simpa [Function.update_eq_self] using hγ.self_of_nhds
  have hV_val : (V (y i) : Fin 4 → ℝ) = PseudoEuclidean.coordPartial j φ y :=
    hV.self_of_nhds.trans (by dsimp only; rw [Function.update_eq_self])
  have hdγ : deriv (fun r ↦ (γ r : Fin 4 → ℝ)) (y i) = PseudoEuclidean.coordPartial i φ y := by
    rw [hγ.deriv_eq, ← PseudoEuclidean.coordPartial_def]
  have hdV : deriv (fun r ↦ (V r : Fin 4 → ℝ)) (y i) =
      PseudoEuclidean.secondPartial i j φ y := by
    rw [hV.deriv_eq, PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def]
  rw [PseudoRiemannian.alongCurve_walkerNondegenerateMetric U f hf γ V (y i),
    hdV, hdγ, hV_val, hγ_val]
  refine funext fun k ↦ ?_
  rw [walkerSecondCovPartial_apply]
  fin_cases k <;> simp <;> ring

end ManifoldConnectionBridge

section TwoRuledParametrization

/-- Parametrization `φ(u₁, u₂, u₃) = α(u₁) + u₂ β(u₁) + u₃ γ(u₁)` of a `2`-ruled hypersurface
in `ℝ⁴` (`\label{eq3.1}`, `\label{eq4.1}`, `\label{eq5.1}`). -/
def twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  α (u 0) + u 1 • β (u 0) + u 2 • γ (u 0)

/-- Definitional unfolding of `twoRuledMap`. -/
theorem twoRuledMap_def (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    twoRuledMap α β γ u = α (u 0) + u 1 • β (u 0) + u 2 • γ (u 0) := rfl

/-- Component formula (`\label{eq3.3}`) for `twoRuledMap`. -/
@[simp, grind =] theorem twoRuledMap_apply (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) (i : Fin 4) :
    twoRuledMap α β γ u i = α (u 0) i + u 1 * β (u 0) i + u 2 * γ (u 0) i := by
  simp [twoRuledMap_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- First coordinate partial derivative `φ_{u₁} = α' + u₂ β' + u₃ γ'` (proof of `\label{thmGauss1}`,
line 411). -/
theorem coordPartial_zero_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u =
      deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0) := by
  have hfun : (fun t ↦ twoRuledMap α β γ (Function.update u 0 t)) =
      fun t ↦ α t + u 1 • β t + u 2 • γ t := by
    ext t i; simp
  rw [PseudoEuclidean.coordPartial_def, hfun]
  have hd : HasDerivAt (fun t ↦ α t + u 1 • β t + u 2 • γ t)
      (deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)) (u 0) :=
    (hα.hasDerivAt.fun_add (hβ.hasDerivAt.const_smul (u 1))).fun_add
      (hγ.hasDerivAt.const_smul (u 2))
  exact hd.deriv

/-- Second coordinate partial derivative `φ_{u₂} = β` (line 413). -/
@[simp, grind =] theorem coordPartial_one_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) u = β (u 0) := by
  have hfun : (fun t ↦ twoRuledMap α β γ (Function.update u 1 t)) =
      fun t ↦ α (u 0) + t • β (u 0) + u 2 • γ (u 0) := by
    ext t i; simp
  rw [PseudoEuclidean.coordPartial_def, hfun]
  have hd : HasDerivAt (fun t ↦ α (u 0) + t • β (u 0) + u 2 • γ (u 0))
      (0 + (1 : ℝ) • β (u 0) + 0) (u 1) :=
    ((hasDerivAt_const (u 1) (α (u 0))).fun_add
      ((hasDerivAt_id' (u 1)).smul_const (β (u 0)))).fun_add
      (hasDerivAt_const (u 1) (u 2 • γ (u 0)))
  simpa using hd.deriv

/-- Third coordinate partial derivative `φ_{u₃} = γ` (line 414). -/
@[simp, grind =] theorem coordPartial_two_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) u = γ (u 0) := by
  have hfun : (fun t ↦ twoRuledMap α β γ (Function.update u 2 t)) =
      fun t ↦ α (u 0) + u 1 • β (u 0) + t • γ (u 0) := by
    ext t i; simp
  rw [PseudoEuclidean.coordPartial_def, hfun]
  have hd : HasDerivAt (fun t ↦ α (u 0) + u 1 • β (u 0) + t • γ (u 0))
      (0 + 0 + (1 : ℝ) • γ (u 0)) (u 2) :=
    ((hasDerivAt_const (u 2) (α (u 0))).fun_add
      (hasDerivAt_const (u 2) (u 1 • β (u 0)))).fun_add
      ((hasDerivAt_id' (u 2)).smul_const (γ (u 0)))
  simpa using hd.deriv

/-- Second partial derivative `∂_{u₁} ∂_{u₁} φ = α'' + u₂ β'' + u₃ γ''` under local `C²`
regularity at `u₁`. -/
theorem secondPartial_zero_zero_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 2 α (u 0)) (hβ : ContDiffAt ℝ 2 β (u 0))
    (hγ : ContDiffAt ℝ 2 γ (u 0)) :
    PseudoEuclidean.secondPartial 0 0 (twoRuledMap α β γ) u =
      deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0) := by
  have hevα : ∀ᶠ t in nhds (u 0), DifferentiableAt ℝ α t :=
    (hα.eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt (by decide)
  have hevβ : ∀ᶠ t in nhds (u 0), DifferentiableAt ℝ β t :=
    (hβ.eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt (by decide)
  have hevγ : ∀ᶠ t in nhds (u 0), DifferentiableAt ℝ γ t :=
    (hγ.eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt (by decide)
  have hev :
      (fun t ↦ PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) (Function.update u 0 t)) =ᶠ[
        nhds (u 0)]
      fun t ↦ (fun v ↦ deriv α (v 0) + v 1 • deriv β (v 0) + v 2 • deriv γ (v 0))
        (Function.update u 0 t) := by
    filter_upwards [hevα, hevβ, hevγ] with t htα htβ htγ
    have ht := coordPartial_zero_twoRuledMap (u := Function.update u 0 t)
      (by simpa using htα) (by simpa using htβ) (by simpa using htγ)
    simpa using ht
  have hdα : DifferentiableAt ℝ (deriv α) (u 0) :=
    ((hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hdβ : DifferentiableAt ℝ (deriv β) (u 0) :=
    ((hβ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hdγ : DifferentiableAt ℝ (deriv γ) (u 0) :=
    ((hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd : HasDerivAt (fun t ↦ deriv α t + u 1 • deriv β t + u 2 • deriv γ t)
      (deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0))
      (u 0) :=
    (hdα.hasDerivAt.fun_add (hdβ.hasDerivAt.const_smul (u 1))).fun_add
      (hdγ.hasDerivAt.const_smul (u 2))
  rw [PseudoEuclidean.secondPartial_def,
    PseudoEuclidean.coordPartial_congr_of_eventuallyEq
      (Ψ₂ := fun v ↦ deriv α (v 0) + v 1 • deriv β (v 0) + v 2 • deriv γ (v 0)) hev,
    PseudoEuclidean.coordPartial_def]
  simpa using hd.deriv

/-- Mixed second partial derivative `∂_{u₁} ∂_{u₂} φ = β'`. -/
theorem secondPartial_zero_one_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 0 1 (twoRuledMap α β γ) u = deriv β (u 0) := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) (Function.update u 0 t)) =
      fun t ↦ β t := by
    ext t i; simp [coordPartial_one_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun]

/-- Mixed second partial derivative `∂_{u₂} ∂_{u₁} φ = β'`. -/
theorem secondPartial_one_zero_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    PseudoEuclidean.secondPartial 1 0 (twoRuledMap α β γ) u = deriv β (u 0) := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) (Function.update u 1 t)) =
      fun t ↦ deriv α (u 0) + t • deriv β (u 0) + u 2 • deriv γ (u 0) := by
    ext t i
    have ht := coordPartial_zero_twoRuledMap (u := Function.update u 1 t)
      (by simpa using hα) (by simpa using hβ) (by simpa using hγ)
    simp [ht]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun]
  have hd : HasDerivAt (fun t ↦ deriv α (u 0) + t • deriv β (u 0) + u 2 • deriv γ (u 0))
      (0 + (1 : ℝ) • deriv β (u 0) + 0) (u 1) :=
    ((hasDerivAt_const (u 1) (deriv α (u 0))).fun_add
      ((hasDerivAt_id' (u 1)).smul_const (deriv β (u 0)))).fun_add
      (hasDerivAt_const (u 1) (u 2 • deriv γ (u 0)))
  simpa using hd.deriv

/-- Mixed second partial derivative `∂_{u₁} ∂_{u₃} φ = γ'`. -/
theorem secondPartial_zero_two_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 0 2 (twoRuledMap α β γ) u = deriv γ (u 0) := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) (Function.update u 0 t)) =
      fun t ↦ γ t := by
    ext t i; simp [coordPartial_two_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun]

/-- Mixed second partial derivative `∂_{u₃} ∂_{u₁} φ = γ'`. -/
theorem secondPartial_two_zero_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    PseudoEuclidean.secondPartial 2 0 (twoRuledMap α β γ) u = deriv γ (u 0) := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) (Function.update u 2 t)) =
      fun t ↦ deriv α (u 0) + u 1 • deriv β (u 0) + t • deriv γ (u 0) := by
    ext t i
    have ht := coordPartial_zero_twoRuledMap (u := Function.update u 2 t)
      (by simpa using hα) (by simpa using hβ) (by simpa using hγ)
    simp [ht]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun]
  have hd : HasDerivAt (fun t ↦ deriv α (u 0) + u 1 • deriv β (u 0) + t • deriv γ (u 0))
      (0 + 0 + (1 : ℝ) • deriv γ (u 0)) (u 2) :=
    ((hasDerivAt_const (u 2) (deriv α (u 0))).fun_add
      (hasDerivAt_const (u 2) (u 1 • deriv β (u 0)))).fun_add
      ((hasDerivAt_id' (u 2)).smul_const (deriv γ (u 0)))
  simpa using hd.deriv

@[simp] theorem secondPartial_one_one_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 1 1 (twoRuledMap α β γ) u = 0 := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) (Function.update u 1 t)) =
      fun _ ↦ β (u 0) := by
    ext t i; simp [coordPartial_one_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun, deriv_const]

@[simp] theorem secondPartial_one_two_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 1 2 (twoRuledMap α β γ) u = 0 := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) (Function.update u 1 t)) =
      fun _ ↦ γ (u 0) := by
    ext t i; simp [coordPartial_two_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun, deriv_const]

@[simp] theorem secondPartial_two_one_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 2 1 (twoRuledMap α β γ) u = 0 := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) (Function.update u 2 t)) =
      fun _ ↦ β (u 0) := by
    ext t i; simp [coordPartial_one_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun, deriv_const]

@[simp] theorem secondPartial_two_two_twoRuledMap (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    PseudoEuclidean.secondPartial 2 2 (twoRuledMap α β γ) u = 0 := by
  have hfun : (fun t ↦ PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) (Function.update u 2 t)) =
      fun _ ↦ γ (u 0) := by
    ext t i; simp [coordPartial_two_twoRuledMap]
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, hfun, deriv_const]

/-- A `2`-ruled hypersurface of **type-1** on `U`: locally `C³` curves `α, β, γ` along `U` with
director curves `β, γ` lying in the Walker de Sitter quadric `S³₁` (`g_f(β, β) = g_f(γ, γ) = 1`,
`\label{eq3.1}`). -/
def IsTwoRuledType1 (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)) : Prop :=
  (∀ u ∈ U, ContDiffAt ℝ 3 α (u 0)) ∧ (∀ u ∈ U, ContDiffAt ℝ 3 β (u 0)) ∧
    (∀ u ∈ U, ContDiffAt ℝ 3 γ (u 0)) ∧
    ∀ u ∈ U, β (u 0) ∈ walkerSitterSpace f (twoRuledMap α β γ u) ∧
      γ (u 0) ∈ walkerSitterSpace f (twoRuledMap α β γ u)

/-- A `2`-ruled hypersurface of **type-2** on `U`: locally `C³` curves `α, β, γ` along `U` with
director curves `β, γ` lying in the Walker hyperbolic quadric `H³₊(-1)`
(`g_f(β, β) = g_f(γ, γ) = -1`, `\label{eq4.1}`). -/
def IsTwoRuledType2 (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)) : Prop :=
  (∀ u ∈ U, ContDiffAt ℝ 3 α (u 0)) ∧ (∀ u ∈ U, ContDiffAt ℝ 3 β (u 0)) ∧
    (∀ u ∈ U, ContDiffAt ℝ 3 γ (u 0)) ∧
    ∀ u ∈ U, β (u 0) ∈ walkerHyperbolicSpace f (twoRuledMap α β γ u) ∧
      γ (u 0) ∈ walkerHyperbolicSpace f (twoRuledMap α β γ u)

/-- A `2`-ruled hypersurface of **type-3** on `U`: locally `C³` curves `α, β, γ` along `U` with
director curves `β, γ` lying in the Walker light cone `LC` (`g_f(β, β) = g_f(γ, γ) = 0`,
`\label{eq5.1}`). -/
def IsTwoRuledType3 (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)) : Prop :=
  (∀ u ∈ U, ContDiffAt ℝ 3 α (u 0)) ∧ (∀ u ∈ U, ContDiffAt ℝ 3 β (u 0)) ∧
    (∀ u ∈ U, ContDiffAt ℝ 3 γ (u 0)) ∧
    ∀ u ∈ U, β (u 0) ∈ walkerLightCone f (twoRuledMap α β γ u) ∧
      γ (u 0) ∈ walkerLightCone f (twoRuledMap α β γ u)

/-- Orthogonality of the director curves `β` and `γ` along `U`: `g_f(β(u₁), γ(u₁)) = 0`. -/
def IsOrthogonalDirectors (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ U, walkerBilin f (twoRuledMap α β γ u) (β (u 0)) (γ (u 0)) = 0

end TwoRuledParametrization

section AuxiliaryQuantitiesAndGaussMap

variable (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ)

/-- Auxiliary product `E_{ij} = γ_i (α'_j + u₂ β'_j + u₃ γ'_j)` (`\label{eq3.4}`). -/
def ruledE (i j : Fin 4) : ℝ :=
  γ (u 0) i * (deriv α (u 0) j + u 1 * deriv β (u 0) j + u 2 * deriv γ (u 0) j)

/-- Definitional unfolding of `ruledE`. -/
theorem ruledE_def (i j : Fin 4) :
    ruledE α β γ u i j =
      γ (u 0) i * (deriv α (u 0) j + u 1 * deriv β (u 0) j + u 2 * deriv γ (u 0) j) := rfl

/-- Auxiliary product `F_{ij} = β_i (α'_j + u₂ β'_j + u₃ γ'_j)` (`\label{eq3.5}`). -/
def ruledF (i j : Fin 4) : ℝ :=
  β (u 0) i * (deriv α (u 0) j + u 1 * deriv β (u 0) j + u 2 * deriv γ (u 0) j)

/-- Definitional unfolding of `ruledF`. -/
theorem ruledF_def (i j : Fin 4) :
    ruledF α β γ u i j =
      β (u 0) i * (deriv α (u 0) j + u 1 * deriv β (u 0) j + u 2 * deriv γ (u 0) j) := rfl

/-- First component `G₁(u₁, u₂, u₃)` of `φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` (`\label{eq3.7}`). -/
def ruledG1 : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let E := ruledE α β γ u
  let b := β (u 0)
  (-fu) * (b 0 * (E 3 2 - E 2 3) + b 2 * (E 0 3 - E 3 0) + b 3 * (E 2 0 - E 0 2)) +
    (b 0 * (E 1 3 - E 3 1) + b 1 * (E 3 0 - E 0 3) + b 3 * (E 0 1 - E 1 0))

/-- Definitional unfolding of `ruledG1`. -/
theorem ruledG1_def :
    ruledG1 f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let E := ruledE α β γ u
      let b := β (u 0)
      (-fu) * (b 0 * (E 3 2 - E 2 3) + b 2 * (E 0 3 - E 3 0) + b 3 * (E 2 0 - E 0 2)) +
        (b 0 * (E 1 3 - E 3 1) + b 1 * (E 3 0 - E 0 3) + b 3 * (E 0 1 - E 1 0)) := rfl

/-- Second component `G₂(u₁, u₂, u₃)` of `φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` (`\label{eq3.7}`). -/
def ruledG2 : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let E := ruledE α β γ u
  let b := β (u 0)
  (-fu) * (b 1 * (E 2 3 - E 3 2) + b 2 * (E 3 1 - E 1 3) + b 3 * (E 1 2 - E 2 1)) +
    (b 0 * (E 2 1 - E 1 2) + b 1 * (E 0 2 - E 2 0) + b 2 * (E 1 0 - E 0 1))

/-- Definitional unfolding of `ruledG2`. -/
theorem ruledG2_def :
    ruledG2 f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let E := ruledE α β γ u
      let b := β (u 0)
      (-fu) * (b 1 * (E 2 3 - E 3 2) + b 2 * (E 3 1 - E 1 3) + b 3 * (E 1 2 - E 2 1)) +
        (b 0 * (E 2 1 - E 1 2) + b 1 * (E 0 2 - E 2 0) + b 2 * (E 1 0 - E 0 1)) := rfl

/-- Third component `G₃(u₁, u₂, u₃)` of `φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` (`\label{eq3.7}`). -/
def ruledG3 : ℝ :=
  let E := ruledE α β γ u
  let b := β (u 0)
  b 1 * (E 2 3 - E 3 2) + b 2 * (E 3 1 - E 1 3) + b 3 * (E 1 2 - E 2 1)

/-- Definitional unfolding of `ruledG3`. -/
theorem ruledG3_def :
    ruledG3 α β γ u =
      let E := ruledE α β γ u
      let b := β (u 0)
      b 1 * (E 2 3 - E 3 2) + b 2 * (E 3 1 - E 1 3) + b 3 * (E 1 2 - E 2 1) := rfl

/-- Fourth component `G₄(u₁, u₂, u₃)` of `φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` (`\label{eq3.7}`). -/
def ruledG4 : ℝ :=
  let E := ruledE α β γ u
  let b := β (u 0)
  b 0 * (E 3 2 - E 2 3) + b 2 * (E 0 3 - E 3 0) + b 3 * (E 2 0 - E 0 2)

/-- Definitional unfolding of `ruledG4`. -/
theorem ruledG4_def :
    ruledG4 α β γ u =
      let E := ruledE α β γ u
      let b := β (u 0)
      b 0 * (E 3 2 - E 2 3) + b 2 * (E 0 3 - E 3 0) + b 3 * (E 2 0 - E 0 2) := rfl

/-- Unnormalized normal vector `(G₁, G₂, G₃, G₄)` of a `2`-ruled hypersurface. -/
def ruledNormalVec : Fin 4 → ℝ
  | 0 => ruledG1 f α β γ u
  | 1 => ruledG2 f α β γ u
  | 2 => ruledG3 α β γ u
  | 3 => ruledG4 α β γ u

/-- Definitional unfolding of `ruledNormalVec`. -/
theorem ruledNormalVec_def :
    ruledNormalVec f α β γ u = fun i : Fin 4 ↦ match i with
      | 0 => ruledG1 f α β γ u
      | 1 => ruledG2 f α β γ u
      | 2 => ruledG3 α β γ u
      | 3 => ruledG4 α β γ u := by
  ext i; fin_cases i <;> rfl

/-- Normalization factor `A = √|2 G₁ G₃ + 2 G₂ G₄ + 2 f G₃ G₄|` (`\label{eq3.8}`). -/
def ruledNormFactor : ℝ :=
  let G1 := ruledG1 f α β γ u
  let G2 := ruledG2 f α β γ u
  let G3 := ruledG3 α β γ u
  let G4 := ruledG4 α β γ u
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  Real.sqrt |2 * G1 * G3 + 2 * G2 * G4 + 2 * fu * G3 * G4|

/-- Definitional unfolding of `ruledNormFactor`. -/
theorem ruledNormFactor_def :
    ruledNormFactor f α β γ u =
      let G1 := ruledG1 f α β γ u
      let G2 := ruledG2 f α β γ u
      let G3 := ruledG3 α β γ u
      let G4 := ruledG4 α β γ u
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      Real.sqrt |2 * G1 * G3 + 2 * G2 * G4 + 2 * fu * G3 * G4| := rfl

/-- **Theorem 3.1 (`\label{thmGauss1}`, unnormalized cross product)**: for a `2`-ruled
hypersurface `φ(u₁, u₂, u₃) = α(u₁) + u₂ β(u₁) + u₃ γ(u₁)`, the ternary Walker cross product
`φ_{u₁} ×_f φ_{u₂} ×_f φ_{u₃}` equals `![G₁, G₂, G₃, G₄]` given by (`\label{eq3.7}`). -/
theorem walkerCross_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerUnnormNormal f (twoRuledMap α β γ) u = ruledNormalVec f α β γ u := by
  rw [walkerUnnormNormal, coordPartial_zero_twoRuledMap hα hβ hγ,
    coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap]
  ext i
  fin_cases i <;>
    (simp only [walkerCross_apply, walkerCrossCofactor_eq, ruledNormalVec, ruledG1, ruledG2,
       ruledG3, ruledG4, ruledE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- **Theorem 3.1 (`\label{thmGauss1}`, `\label{eq3.6}`–`\label{eq3.8}`)**: the Gauss map `G_f` of
a `2`-ruled hypersurface `φ(u₁, u₂, u₃) = α(u₁) + u₂ β(u₁) + u₃ γ(u₁)` is
`G_f = (G₁ ∂₁ + G₂ ∂₂ + G₃ ∂₃ + G₄ ∂₄) / A`. -/
theorem walkerGaussMap_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerGaussMap f (twoRuledMap α β γ) u =
      (ruledNormFactor f α β γ u)⁻¹ •
        (ruledG1 f α β γ u • coordBasisVec 0 + ruledG2 f α β γ u • coordBasisVec 1 +
          ruledG3 α β γ u • coordBasisVec 2 + ruledG4 α β γ u • coordBasisVec 3) := by
  rw [walkerGaussMap, walkerCross_twoRuledMap f hα hβ hγ]
  have hnorm : walkerBilin f (twoRuledMap α β γ u) (ruledNormalVec f α β γ u)
      (ruledNormalVec f α β γ u) =
      2 * ruledG1 f α β γ u * ruledG3 α β γ u + 2 * ruledG2 f α β γ u * ruledG4 α β γ u +
        2 * f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3) *
          ruledG3 α β γ u * ruledG4 α β γ u := by
    rw [walkerBilin_self]; simp only [ruledNormalVec_def]
  have hvec : ruledNormalVec f α β γ u =
      ruledG1 f α β γ u • coordBasisVec 0 + ruledG2 f α β γ u • coordBasisVec 1 +
        ruledG3 α β γ u • coordBasisVec 2 + ruledG4 α β γ u • coordBasisVec 3 := by
    ext i; fin_cases i <;> simp [ruledNormalVec_def, coordBasisVec_def]
  rw [hnorm, ← ruledNormFactor, hvec]

/-- Normalization factor `A` equals `√|det[g_{ij}]|` of the induced first fundamental form
(`\label{eq3.8}`). -/
theorem ruledNormFactor_eq_sqrt_abs_det_firstFundForm
    {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    ruledNormFactor f α β γ u =
      Real.sqrt |(walkerFirstFundForm f (twoRuledMap α β γ) u).det| := by
  have hgram := walkerBilin_walkerCross_self_eq_gramDet f (twoRuledMap α β γ u)
    (PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u)
    (PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) u)
    (PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) u)
  have hmat :
      (Matrix.of fun i j : Fin 3 ↦
        walkerBilin f (twoRuledMap α β γ u)
          (![PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u,
             PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) u,
             PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) u] i)
          (![PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u,
             PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) u,
             PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) u] j)) =
      walkerFirstFundForm f (twoRuledMap α β γ) u := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hcross :
      walkerCross f (twoRuledMap α β γ u)
        (PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u)
        (PseudoEuclidean.coordPartial 1 (twoRuledMap α β γ) u)
        (PseudoEuclidean.coordPartial 2 (twoRuledMap α β γ) u) =
      ruledNormalVec f α β γ u := by
    change walkerUnnormNormal f (twoRuledMap α β γ) u = ruledNormalVec f α β γ u
    exact walkerCross_twoRuledMap f hα hβ hγ
  have hbilin :
      walkerBilin f (twoRuledMap α β γ u) (ruledNormalVec f α β γ u)
          (ruledNormalVec f α β γ u) =
        2 * ruledG1 f α β γ u * ruledG3 α β γ u + 2 * ruledG2 f α β γ u * ruledG4 α β γ u +
          2 * f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3) *
            ruledG3 α β γ u * ruledG4 α β γ u := by
    rw [walkerBilin_self]; simp only [ruledNormalVec_def]
  rw [hcross, hbilin, hmat] at hgram
  rw [ruledNormFactor_def]
  dsimp only
  rw [hgram]

/-- Non-vanishing of `ruledNormFactor` at any point where the first fundamental form is
non-degenerate (`det[g_{ij}] ≠ 0`). -/
theorem ruledNormFactor_ne_zero_of_det_ne_zero
    {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0))
    (hdet : (walkerFirstFundForm f (twoRuledMap α β γ) u).det ≠ 0) :
    ruledNormFactor f α β γ u ≠ 0 := by
  rw [ruledNormFactor_eq_sqrt_abs_det_firstFundForm f hα hβ hγ]
  exact ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hdet))

/-- First fundamental form coefficient `a = g_f(φ_{u₁}, φ_{u₁})` (`\label{eq3.10}`). -/
def ruledA : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let v1 := fun i : Fin 4 ↦ deriv α (u 0) i + u 1 * deriv β (u 0) i + u 2 * deriv γ (u 0) i
  2 * fu * v1 2 * v1 3 + 2 * (v1 0 * v1 2 + v1 1 * v1 3)

/-- Definitional unfolding of `ruledA`. -/
theorem ruledA_def :
    ruledA f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let v1 := fun i : Fin 4 ↦ deriv α (u 0) i + u 1 * deriv β (u 0) i + u 2 * deriv γ (u 0) i
      2 * fu * v1 2 * v1 3 + 2 * (v1 0 * v1 2 + v1 1 * v1 3) := rfl

/-- First fundamental form coefficient `b = g_f(φ_{u₁}, φ_{u₂})` (`\label{eq3.10}`, with symmetric
`+` sign). -/
def ruledB : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let F := ruledF α β γ u
  fu * (F 2 3 + F 3 2) + (F 0 2 + F 2 0 + (F 1 3 + F 3 1))

/-- Definitional unfolding of `ruledB`. -/
theorem ruledB_def :
    ruledB f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let F := ruledF α β γ u
      fu * (F 2 3 + F 3 2) + (F 0 2 + F 2 0 + (F 1 3 + F 3 1)) := rfl

/-- First fundamental form coefficient `c = g_f(φ_{u₁}, φ_{u₃})` (`\label{eq3.10}`, with symmetric
`+` sign). -/
def ruledC : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let E := ruledE α β γ u
  fu * (E 2 3 + E 3 2) + (E 0 2 + E 2 0 + (E 1 3 + E 3 1))

/-- Definitional unfolding of `ruledC`. -/
theorem ruledC_def :
    ruledC f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let E := ruledE α β γ u
      fu * (E 2 3 + E 3 2) + (E 0 2 + E 2 0 + (E 1 3 + E 3 1)) := rfl

/-- First fundamental form coefficient `e = g_f(φ_{u₂}, φ_{u₃})` (`\label{eq3.10}`). -/
def ruledEInner : ℝ :=
  let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
  let b := β (u 0)
  let g := γ (u 0)
  fu * (b 2 * g 3 + b 3 * g 2) + (b 0 * g 2 + b 2 * g 0 + (b 1 * g 3 + b 3 * g 1))

/-- Definitional unfolding of `ruledEInner`. -/
theorem ruledEInner_def :
    ruledEInner f α β γ u =
      let fu := f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3)
      let b := β (u 0)
      let g := γ (u 0)
      fu * (b 2 * g 3 + b 3 * g 2) + (b 0 * g 2 + b 2 * g 0 + (b 1 * g 3 + b 3 * g 1)) := rfl

/-- Determinant `B = -b² + 2cbe - c² - ae² + a` of `[g_{ij}]` for type-1 (`\label{eq3.12}`). -/
def ruledDetType1 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u
  (-b ^ 2) + 2 * c * b * e - c ^ 2 - a * e ^ 2 + a

/-- Definitional unfolding of `ruledDetType1`. -/
theorem ruledDetType1_def :
    ruledDetType1 f α β γ u =
      let a := ruledA f α β γ u
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      let e := ruledEInner f α β γ u
      (-b ^ 2) + 2 * c * b * e - c ^ 2 - a * e ^ 2 + a := rfl

/-- Determinant `C = b² + 2cbe + c² - ae² + a` of `[g_{ij}]` for type-2 (`\label{eq4.6}`). -/
def ruledDetType2 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u
  b ^ 2 + 2 * c * b * e + c ^ 2 - a * e ^ 2 + a

/-- Definitional unfolding of `ruledDetType2`. -/
theorem ruledDetType2_def :
    ruledDetType2 f α β γ u =
      let a := ruledA f α β γ u
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      let e := ruledEInner f α β γ u
      b ^ 2 + 2 * c * b * e + c ^ 2 - a * e ^ 2 + a := rfl

/-- Determinant `D = 2bce - ae²` of `[g_{ij}]` for type-3 (`\label{eq5.6)}`). -/
def ruledDetType3 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u
  2 * b * c * e - a * e ^ 2

/-- Definitional unfolding of `ruledDetType3`. -/
theorem ruledDetType3_def :
    ruledDetType3 f α β γ u =
      let a := ruledA f α β γ u
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      let e := ruledEInner f α β γ u
      2 * b * c * e - a * e ^ 2 := rfl

end AuxiliaryQuantitiesAndGaussMap

end Papers.arxiv_2212_02121
