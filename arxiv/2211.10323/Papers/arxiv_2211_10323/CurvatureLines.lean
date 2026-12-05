module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Papers.arxiv_2211_10323.MobiusInversion

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Minkowski Fundamental Forms, Curvature Lines, and Möbius Inversion Conformal Laws

This module formalizes Section 2.2 (surface invariants in Minkowski 3-space $\mathbb{R}^3_1$ and
their Izumiya–Tari extension across the locus of degeneracy), Theorem `\ref{teo:dp}` (preservation
of lines of principal curvature under Möbius inversion $i_M$), and Corollary `\ref{cor:dp}`
(preservation of the Lightlike Principal Locus `LPL` and locus of degeneracy `LD`) from
Marco Antônio do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space"
(`arXiv:2211.10323`).

1. **Minkowski surface invariants**: `minkE`, `minkF`, `minkG`, discriminant `minkMetricDisc`,
   causal predicates `IsLorentzianAt`, `IsRiemannianAt`, `IsDegenerateAt`, `locusOfDegeneracy`,
   normal `minkNormalCross` and `minkGaussMap`, second fundamental forms `minkL`, `minkM`, `minkN`,
   extended coefficients `extL`, `extM`, `extN`, principal curvature BDEs `principalCurvatureBDE`
   and `extPrincipalCurvatureBDE`, `lplDisc` / `lightlikePrincipalLocus`, `minkGaussCurvature`,
   `extParabolicFun`, and the Euclidean Gaussian curvature bridge
   `extParabolicFun_eq_mul_euclidGaussCurvature`.
2. **Conformal transformation formulas and invariance theorems**: `paramTangent_mobiusInv`,
   `minkE_mobiusInv` / `minkF_mobiusInv` / `minkG_mobiusInv`, `minkNormalCross_mobiusInv`,
   `extL_mobiusInv` / `extM_mobiusInv` / `extN_mobiusInv`, Theorem `\ref{teo:dp}`
   (`extPrincipalCurvatureBDE_mobiusInv`, `isPrincipalCurvatureLine_mobiusInv_iff`),
   Corollary `\ref{cor:dp}` (`mem_locusOfDegeneracy_mobiusInv_iff`,
   `mem_lightlikePrincipalLocus_mobiusInv_iff`), and `extParabolicFun_mobiusInv`.

## Main declarations

- `Papers.arxiv_2211_10323.minkE`, `Papers.arxiv_2211_10323.minkF`,
  `Papers.arxiv_2211_10323.minkG`, `Papers.arxiv_2211_10323.minkMetricDisc`,
  `Papers.arxiv_2211_10323.locusOfDegeneracy`,
  `Papers.arxiv_2211_10323.minkNormalCross`, `Papers.arxiv_2211_10323.minkGaussMap`,
  `Papers.arxiv_2211_10323.minkL`, `Papers.arxiv_2211_10323.minkM`,
  `Papers.arxiv_2211_10323.minkN`, `Papers.arxiv_2211_10323.principalCurvatureBDE`,
  `Papers.arxiv_2211_10323.extL`, `Papers.arxiv_2211_10323.extM`,
  `Papers.arxiv_2211_10323.extN`, `Papers.arxiv_2211_10323.extPrincipalCurvatureBDE`,
  `Papers.arxiv_2211_10323.lplDisc`, `Papers.arxiv_2211_10323.lightlikePrincipalLocus`,
  `Papers.arxiv_2211_10323.extParabolicFun`, `Papers.arxiv_2211_10323.minkGaussCurvature`,
  `Papers.arxiv_2211_10323.extParabolicFun_eq_mul_euclidGaussCurvature`
- `Papers.arxiv_2211_10323.paramTangent_mobiusInv`,
  `Papers.arxiv_2211_10323.minkE_mobiusInv`, `Papers.arxiv_2211_10323.minkF_mobiusInv`,
  `Papers.arxiv_2211_10323.minkG_mobiusInv`,
  `Papers.arxiv_2211_10323.minkNormalCross_mobiusInv`,
  `Papers.arxiv_2211_10323.extL_mobiusInv`, `Papers.arxiv_2211_10323.extM_mobiusInv`,
  `Papers.arxiv_2211_10323.extN_mobiusInv`,
  `Papers.arxiv_2211_10323.extPrincipalCurvatureBDE_mobiusInv`,
  `Papers.arxiv_2211_10323.isPrincipalCurvatureLine_mobiusInv_iff`,
  `Papers.arxiv_2211_10323.mem_locusOfDegeneracy_mobiusInv_iff`,
  `Papers.arxiv_2211_10323.mem_lightlikePrincipalLocus_mobiusInv_iff`,
  `Papers.arxiv_2211_10323.extParabolicFun_mobiusInv`

## Source correspondence

- `arXiv:2211.10323`, Section 2: `minkE`, `minkF`, `minkG`,
  `minkMetricDisc`, `locusOfDegeneracy`, `minkNormalCross`, `minkGaussMap`, `minkL`, `minkM`,
  `minkN`, `principalCurvatureBDE`, `extL`, `extM`, `extN`, `extPrincipalCurvatureBDE`,
  `lplDisc`, `lightlikePrincipalLocus`, `extParabolicFun`, `minkGaussCurvature`.
- `arXiv:2211.10323`, Section 3: `minkE_mobiusInv`, `minkF_mobiusInv`, `minkG_mobiusInv`,
  `extL_mobiusInv`, `extM_mobiusInv`, `extN_mobiusInv`, `extPrincipalCurvatureBDE_mobiusInv`,
  `isPrincipalCurvatureLine_mobiusInv_iff`.
- `arXiv:2211.10323`, Section 3: `minkMetricDisc_mobiusInv`,
  `lplDisc_mobiusInv`, `mem_locusOfDegeneracy_mobiusInv_iff`,
  `mem_lightlikePrincipalLocus_mobiusInv_iff`.

## Formalization notes

- No theorem-statement divergences. In the proof of Theorem `\ref{teo:dp}`
  (`M_bius_Inversion.tex:403`), the paper prints `(\bar{l} + \alpha E) / q^3` instead of
  `(-\bar{l} + \alpha E) / q^3` (with `q = \langle \varphi, \varphi \rangle` and
  `\alpha = -2 \langle N, \tilde{\varphi} \rangle`); the relative minus sign between `\bar{l}`
  and `\alpha E` arises because `det(lorentzRefl) = -1` reverses the Minkowski cross product
  orientation. The sign cancels identically in the principal BDE
  `extPrincipalCurvatureBDE_mobiusInv` and in the quadratic parabolic determinant
  `extParabolicFun_mobiusInv`.
-/

@[expose] public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Parameterized Surface Invariants in Minkowski 3-Space -/

section MinkowskiSurfaceInvariants

/-- Minkowski first fundamental form coefficient `E = minkowskiInner ∂₀φ ∂₀φ`. -/
noncomputable def minkE (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (paramTangent φ p 0) (paramTangent φ p 0)

/-- Definitional unfolding of `minkE`. -/
theorem minkE_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkE φ p = minkowskiInner (paramTangent φ p 0) (paramTangent φ p 0) := rfl

/-- Evaluation formula for `minkE`. -/
@[simp, grind =] theorem minkE_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkE φ p = minkowskiInner (paramTangent φ p 0) (paramTangent φ p 0) := rfl

/-- Minkowski first fundamental form coefficient `F = minkowskiInner ∂₀φ ∂₁φ`. -/
noncomputable def minkF (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (paramTangent φ p 0) (paramTangent φ p 1)

/-- Definitional unfolding of `minkF`. -/
theorem minkF_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkF φ p = minkowskiInner (paramTangent φ p 0) (paramTangent φ p 1) := rfl

/-- Evaluation formula for `minkF`. -/
@[simp, grind =] theorem minkF_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkF φ p = minkowskiInner (paramTangent φ p 0) (paramTangent φ p 1) := rfl

/-- Minkowski first fundamental form coefficient `G = minkowskiInner ∂₁φ ∂₁φ`. -/
noncomputable def minkG (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (paramTangent φ p 1) (paramTangent φ p 1)

/-- Definitional unfolding of `minkG`. -/
theorem minkG_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkG φ p = minkowskiInner (paramTangent φ p 1) (paramTangent φ p 1) := rfl

/-- Evaluation formula for `minkG`. -/
@[simp, grind =] theorem minkG_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkG φ p = minkowskiInner (paramTangent φ p 1) (paramTangent φ p 1) := rfl

/-- Discriminant `δ(p) = F^2 - E * G` of the Minkowski first fundamental form. -/
noncomputable def minkMetricDisc (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkF φ p ^ 2 - minkE φ p * minkG φ p

/-- Definitional unfolding of `minkMetricDisc`. -/
theorem minkMetricDisc_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkMetricDisc φ p = minkF φ p ^ 2 - minkE φ p * minkG φ p := rfl

/-- Evaluation formula for `minkMetricDisc`. -/
@[simp, grind =] theorem minkMetricDisc_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkMetricDisc φ p = minkF φ p ^ 2 - minkE φ p * minkG φ p := rfl

/-- The induced metric of `φ` at `p` is Lorentzian (`δ(p) > 0`). -/
def IsLorentzianAt (φ : ℝ² → ℝ³) (p : ℝ²) : Prop := 0 < minkMetricDisc φ p

/-- Definitional unfolding of `IsLorentzianAt`. -/
theorem isLorentzianAt_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    IsLorentzianAt φ p = (0 < minkMetricDisc φ p) := rfl

/-- Equivalence unfolding `IsLorentzianAt`. -/
@[simp, grind =] theorem isLorentzianAt_iff {φ : ℝ² → ℝ³} {p : ℝ²} :
    IsLorentzianAt φ p ↔ 0 < minkMetricDisc φ p := Iff.rfl

/-- The induced metric of `φ` at `p` is Riemannian (`δ(p) < 0`). -/
def IsRiemannianAt (φ : ℝ² → ℝ³) (p : ℝ²) : Prop := minkMetricDisc φ p < 0

/-- Definitional unfolding of `IsRiemannianAt`. -/
theorem isRiemannianAt_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    IsRiemannianAt φ p = (minkMetricDisc φ p < 0) := rfl

/-- Equivalence unfolding `IsRiemannianAt`. -/
@[simp, grind =] theorem isRiemannianAt_iff {φ : ℝ² → ℝ³} {p : ℝ²} :
    IsRiemannianAt φ p ↔ minkMetricDisc φ p < 0 := Iff.rfl

/-- The induced metric of `φ` at `p` is degenerate (`δ(p) = 0`). -/
def IsDegenerateAt (φ : ℝ² → ℝ³) (p : ℝ²) : Prop := minkMetricDisc φ p = 0

/-- Definitional unfolding of `IsDegenerateAt`. -/
theorem isDegenerateAt_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    IsDegenerateAt φ p = (minkMetricDisc φ p = 0) := rfl

/-- Equivalence unfolding `IsDegenerateAt`. -/
@[simp, grind =] theorem isDegenerateAt_iff {φ : ℝ² → ℝ³} {p : ℝ²} :
    IsDegenerateAt φ p ↔ minkMetricDisc φ p = 0 := Iff.rfl

/-- Locus of degeneracy `LD = {p | minkMetricDisc φ p = 0}` in parameter space. -/
def locusOfDegeneracy (φ : ℝ² → ℝ³) : Set ℝ² := {p | minkMetricDisc φ p = 0}

/-- Definitional unfolding of `locusOfDegeneracy`. -/
theorem locusOfDegeneracy_def (φ : ℝ² → ℝ³) :
    locusOfDegeneracy φ = {p | minkMetricDisc φ p = 0} := rfl

/-- Membership characterization for `locusOfDegeneracy`. -/
@[simp, grind =] theorem mem_locusOfDegeneracy_iff {φ : ℝ² → ℝ³} {p : ℝ²} :
    p ∈ locusOfDegeneracy φ ↔ minkMetricDisc φ p = 0 := Iff.rfl

/-- Unnormalized Minkowski normal vector `∂₀φ ×_M ∂₁φ`. -/
noncomputable def minkNormalCross (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  minkowskiCross (paramTangent φ p 0) (paramTangent φ p 1)

/-- Definitional unfolding of `minkNormalCross`. -/
theorem minkNormalCross_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkNormalCross φ p = minkowskiCross (paramTangent φ p 0) (paramTangent φ p 1) := rfl

/-- Evaluation formula for `minkNormalCross`. -/
@[simp, grind =] theorem minkNormalCross_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkNormalCross φ p = minkowskiCross (paramTangent φ p 0) (paramTangent φ p 1) := rfl

/-- Minkowski norm identity `minkowskiInner (minkNormalCross φ p) (minkNormalCross φ p) = δ(p)`. -/
theorem minkowskiInner_minkNormalCross_self (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkowskiInner (minkNormalCross φ p) (minkNormalCross φ p) = minkMetricDisc φ p := by
  rw [minkNormalCross_def, minkowskiInner_minkowskiCross_self, minkMetricDisc_def,
    minkE_def, minkF_def, minkG_def]

/-- Minkowski unit normal (Gauss map) `N_M = (‖∂₀φ ×_M ∂₁φ‖_M)⁻¹ • (∂₀φ ×_M ∂₁φ)`. -/
noncomputable def minkGaussMap (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  (minkowskiNorm (minkNormalCross φ p))⁻¹ • minkNormalCross φ p

/-- Definitional unfolding of `minkGaussMap`. -/
theorem minkGaussMap_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkGaussMap φ p = (minkowskiNorm (minkNormalCross φ p))⁻¹ • minkNormalCross φ p := rfl

/-- Evaluation formula for `minkGaussMap`. -/
@[simp, grind =] theorem minkGaussMap_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkGaussMap φ p = (minkowskiNorm (minkNormalCross φ p))⁻¹ • minkNormalCross φ p := rfl

/-- Minkowski Gauss map is timelike at Riemannian points. -/
theorem isTimelike_minkGaussMap_of_isRiemannianAt {φ : ℝ² → ℝ³} {p : ℝ²}
    (hp : IsRiemannianAt φ p) : IsTimelike (minkGaussMap φ p) := by
  have hdisc : minkMetricDisc φ p < 0 := isRiemannianAt_iff.mp hp
  have hself : minkowskiInner (minkNormalCross φ p) (minkNormalCross φ p) < 0 := by
    rwa [minkowskiInner_minkNormalCross_self]
  have hnorm_pos : 0 < minkowskiNorm (minkNormalCross φ p) := by
    rw [minkowskiNorm_def, PseudoEuclidean.signedNorm_pos_iff, ← minkowskiInner_def]
    exact hself.ne
  have hN_ne : minkNormalCross φ p ≠ 0 := fun h0 ↦ by
    rw [h0, minkowskiInner_zero_left] at hself; exact lt_irrefl 0 hself
  refine ⟨smul_ne_zero (inv_ne_zero hnorm_pos.ne') hN_ne, ?_⟩
  rw [minkGaussMap_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_minkNormalCross_self, ← mul_assoc]
  exact mul_neg_of_pos_of_neg
    (mul_pos (inv_pos.mpr hnorm_pos) (inv_pos.mpr hnorm_pos)) hdisc

/-- Minkowski Gauss map is spacelike at Lorentzian points. -/
theorem isSpacelike_minkGaussMap_of_isLorentzianAt {φ : ℝ² → ℝ³} {p : ℝ²}
    (hp : IsLorentzianAt φ p) : IsSpacelike (minkGaussMap φ p) := by
  have hdisc : 0 < minkMetricDisc φ p := isLorentzianAt_iff.mp hp
  have hself : 0 < minkowskiInner (minkNormalCross φ p) (minkNormalCross φ p) := by
    rwa [minkowskiInner_minkNormalCross_self]
  have hnorm_pos : 0 < minkowskiNorm (minkNormalCross φ p) := by
    rw [minkowskiNorm_def, PseudoEuclidean.signedNorm_pos_iff, ← minkowskiInner_def]
    exact hself.ne'
  have hN_ne : minkNormalCross φ p ≠ 0 := fun h0 ↦ by
    rw [h0, minkowskiInner_zero_left] at hself; exact lt_irrefl 0 hself
  refine ⟨smul_ne_zero (inv_ne_zero hnorm_pos.ne') hN_ne, ?_⟩
  rw [minkGaussMap_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_minkNormalCross_self, ← mul_assoc]
  exact mul_pos (mul_pos (inv_pos.mpr hnorm_pos) (inv_pos.mpr hnorm_pos)) hdisc

/-- Minkowski second fundamental form coefficient `l = minkowskiInner N_M ∂²₀₀φ`. -/
noncomputable def minkL (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 0)

/-- Definitional unfolding of `minkL`. -/
theorem minkL_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkL φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 0) := rfl

/-- Evaluation formula for `minkL`. -/
@[simp, grind =] theorem minkL_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkL φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 0) := rfl

/-- Minkowski second fundamental form coefficient `m = minkowskiInner N_M ∂²₀₁φ`. -/
noncomputable def minkM (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 1)

/-- Definitional unfolding of `minkM`. -/
theorem minkM_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkM φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 1) := rfl

/-- Evaluation formula for `minkM`. -/
@[simp, grind =] theorem minkM_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkM φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 0 1) := rfl

/-- Minkowski second fundamental form coefficient `n = minkowskiInner N_M ∂²₁₁φ`. -/
noncomputable def minkN (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 1 1)

/-- Definitional unfolding of `minkN`. -/
theorem minkN_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkN φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 1 1) := rfl

/-- Evaluation formula for `minkN`. -/
@[simp, grind =] theorem minkN_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkN φ p = minkowskiInner (minkGaussMap φ p) (paramSecondDeriv φ p 1 1) := rfl

/-- Extended second fundamental form coefficient `\bar{l} = minkowskiInner (∂₀φ ×_M ∂₁φ) ∂²₀₀φ`. -/
noncomputable def extL (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 0)

/-- Definitional unfolding of `extL`. -/
theorem extL_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    extL φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 0) := rfl

/-- Evaluation formula for `extL`. -/
@[simp, grind =] theorem extL_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    extL φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 0) := rfl

/-- Extended second fundamental form coefficient `\bar{m} = minkowskiInner (∂₀φ ×_M ∂₁φ) ∂²₀₁φ`. -/
noncomputable def extM (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 1)

/-- Definitional unfolding of `extM`. -/
theorem extM_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    extM φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 1) := rfl

/-- Evaluation formula for `extM`. -/
@[simp, grind =] theorem extM_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    extM φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 0 1) := rfl

/-- Extended second fundamental form coefficient `\bar{n} = minkowskiInner (∂₀φ ×_M ∂₁φ) ∂²₁₁φ`. -/
noncomputable def extN (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 1 1)

/-- Definitional unfolding of `extN`. -/
theorem extN_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    extN φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 1 1) := rfl

/-- Evaluation formula for `extN`. -/
@[simp, grind =] theorem extN_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    extN φ p = minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p 1 1) := rfl

/-- Scaling relation linking `extL` to `minkL`. -/
theorem extL_eq_minkowskiNorm_mul_minkL (φ : ℝ² → ℝ³) (p : ℝ²)
    (hp : p ∉ locusOfDegeneracy φ) :
    extL φ p = minkowskiNorm (minkNormalCross φ p) * minkL φ p := by
  have hnorm_ne : minkowskiNorm (minkNormalCross φ p) ≠ 0 := by
    rw [minkowskiNorm_def, ne_eq, ← sq_eq_zero_iff, PseudoEuclidean.sq_signedNorm,
      ← minkowskiInner_def, minkowskiInner_minkNormalCross_self, abs_eq_zero]
    exact hp
  rw [minkL_def, minkGaussMap_def, minkowskiInner_smul_left, ← extL_def, ← mul_assoc,
    mul_inv_cancel₀ hnorm_ne, one_mul]

/-- Scaling relation linking `extM` to `minkM`. -/
theorem extM_eq_minkowskiNorm_mul_minkM (φ : ℝ² → ℝ³) (p : ℝ²)
    (hp : p ∉ locusOfDegeneracy φ) :
    extM φ p = minkowskiNorm (minkNormalCross φ p) * minkM φ p := by
  have hnorm_ne : minkowskiNorm (minkNormalCross φ p) ≠ 0 := by
    rw [minkowskiNorm_def, ne_eq, ← sq_eq_zero_iff, PseudoEuclidean.sq_signedNorm,
      ← minkowskiInner_def, minkowskiInner_minkNormalCross_self, abs_eq_zero]
    exact hp
  rw [minkM_def, minkGaussMap_def, minkowskiInner_smul_left, ← extM_def, ← mul_assoc,
    mul_inv_cancel₀ hnorm_ne, one_mul]

/-- Scaling relation linking `extN` to `minkN`. -/
theorem extN_eq_minkowskiNorm_mul_minkN (φ : ℝ² → ℝ³) (p : ℝ²)
    (hp : p ∉ locusOfDegeneracy φ) :
    extN φ p = minkowskiNorm (minkNormalCross φ p) * minkN φ p := by
  have hnorm_ne : minkowskiNorm (minkNormalCross φ p) ≠ 0 := by
    rw [minkowskiNorm_def, ne_eq, ← sq_eq_zero_iff, PseudoEuclidean.sq_signedNorm,
      ← minkowskiInner_def, minkowskiInner_minkNormalCross_self, abs_eq_zero]
    exact hp
  rw [minkN_def, minkGaussMap_def, minkowskiInner_smul_left, ← extN_def, ← mul_assoc,
    mul_inv_cancel₀ hnorm_ne, one_mul]

/-- Binary differential equation for principal curvature lines off `locusOfDegeneracy`
(equation `\ref{eq:principalBDE}`):
`(F n - G m) w₁² + (E n - G l) w₀ w₁ + (E m - F l) w₀² = 0`. -/
noncomputable def principalCurvatureBDE (φ : ℝ² → ℝ³) (p w : ℝ²) : ℝ :=
  (minkF φ p * minkN φ p - minkG φ p * minkM φ p) * w 1 ^ 2 +
    (minkE φ p * minkN φ p - minkG φ p * minkL φ p) * w 0 * w 1 +
    (minkE φ p * minkM φ p - minkF φ p * minkL φ p) * w 0 ^ 2

/-- Definitional unfolding of `principalCurvatureBDE`. -/
theorem principalCurvatureBDE_def (φ : ℝ² → ℝ³) (p w : ℝ²) :
    principalCurvatureBDE φ p w =
      (minkF φ p * minkN φ p - minkG φ p * minkM φ p) * w 1 ^ 2 +
        (minkE φ p * minkN φ p - minkG φ p * minkL φ p) * w 0 * w 1 +
        (minkE φ p * minkM φ p - minkF φ p * minkL φ p) * w 0 ^ 2 := rfl

/-- Evaluation formula for `principalCurvatureBDE`. -/
@[simp, grind =] theorem principalCurvatureBDE_apply (φ : ℝ² → ℝ³) (p w : ℝ²) :
    principalCurvatureBDE φ p w =
      (minkF φ p * minkN φ p - minkG φ p * minkM φ p) * w 1 ^ 2 +
        (minkE φ p * minkN φ p - minkG φ p * minkL φ p) * w 0 * w 1 +
        (minkE φ p * minkM φ p - minkF φ p * minkL φ p) * w 0 ^ 2 := rfl

/-- Extended binary differential equation for principal curvature lines across `locusOfDegeneracy`
(equation `\ref{eq:principalLD}`, Izumiya–Tari):
`(G m̄ - F n̄) w₁² + (G l̄ - E n̄) w₀ w₁ + (F l̄ - E m̄) w₀² = 0`. -/
noncomputable def extPrincipalCurvatureBDE (φ : ℝ² → ℝ³) (p w : ℝ²) : ℝ :=
  (minkG φ p * extM φ p - minkF φ p * extN φ p) * w 1 ^ 2 +
    (minkG φ p * extL φ p - minkE φ p * extN φ p) * w 0 * w 1 +
    (minkF φ p * extL φ p - minkE φ p * extM φ p) * w 0 ^ 2

/-- Definitional unfolding of `extPrincipalCurvatureBDE`. -/
theorem extPrincipalCurvatureBDE_def (φ : ℝ² → ℝ³) (p w : ℝ²) :
    extPrincipalCurvatureBDE φ p w =
      (minkG φ p * extM φ p - minkF φ p * extN φ p) * w 1 ^ 2 +
        (minkG φ p * extL φ p - minkE φ p * extN φ p) * w 0 * w 1 +
        (minkF φ p * extL φ p - minkE φ p * extM φ p) * w 0 ^ 2 := rfl

/-- Evaluation formula for `extPrincipalCurvatureBDE`. -/
@[simp, grind =] theorem extPrincipalCurvatureBDE_apply (φ : ℝ² → ℝ³) (p w : ℝ²) :
    extPrincipalCurvatureBDE φ p w =
      (minkG φ p * extM φ p - minkF φ p * extN φ p) * w 1 ^ 2 +
        (minkG φ p * extL φ p - minkE φ p * extN φ p) * w 0 * w 1 +
        (minkF φ p * extL φ p - minkE φ p * extM φ p) * w 0 ^ 2 := rfl

/-- Relationship `extPrincipalCurvatureBDE φ p w = -‖∂₀φ ×_M ∂₁φ‖_M * principalCurvatureBDE φ p w`
off the locus of degeneracy. -/
theorem extPrincipalCurvatureBDE_eq_neg_norm_mul_principalCurvatureBDE
    (φ : ℝ² → ℝ³) (p w : ℝ²) (hp : p ∉ locusOfDegeneracy φ) :
    extPrincipalCurvatureBDE φ p w =
      -minkowskiNorm (minkNormalCross φ p) * principalCurvatureBDE φ p w := by
  rw [extPrincipalCurvatureBDE_def, principalCurvatureBDE_def,
    extL_eq_minkowskiNorm_mul_minkL φ p hp,
    extM_eq_minkowskiNorm_mul_minkM φ p hp,
    extN_eq_minkowskiNorm_mul_minkN φ p hp]
  ring

/-- Off `locusOfDegeneracy φ`, the extended BDE `\ref{eq:principalLD}` has the exact same
zero-locus as the nondegenerate principal curvature BDE `\ref{eq:principalBDE}`. -/
theorem extPrincipalCurvatureBDE_eq_zero_iff_principalCurvatureBDE
    (φ : ℝ² → ℝ³) (p w : ℝ²) (hp : p ∉ locusOfDegeneracy φ) :
    extPrincipalCurvatureBDE φ p w = 0 ↔ principalCurvatureBDE φ p w = 0 := by
  have hnorm_ne : minkowskiNorm (minkNormalCross φ p) ≠ 0 := by
    rw [minkowskiNorm_def, ne_eq, ← sq_eq_zero_iff, PseudoEuclidean.sq_signedNorm,
      ← minkowskiInner_def, minkowskiInner_minkNormalCross_self, abs_eq_zero]
    exact hp
  rw [extPrincipalCurvatureBDE_eq_neg_norm_mul_principalCurvatureBDE φ p w hp,
    mul_eq_zero, neg_eq_zero, or_iff_right hnorm_ne]

/-- Discriminant `\tilde{\delta}` of the extended principal curvature BDE `\ref{eq:principalLD}`:
`(E n̄ - G l̄)² - 4 (F n̄ - G m̄)(E m̄ - F l̄)`. -/
noncomputable def lplDisc (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (minkE φ p * extN φ p - minkG φ p * extL φ p) ^ 2 -
    4 * (minkF φ p * extN φ p - minkG φ p * extM φ p) *
      (minkE φ p * extM φ p - minkF φ p * extL φ p)

/-- Definitional unfolding of `lplDisc`. -/
theorem lplDisc_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    lplDisc φ p =
      (minkE φ p * extN φ p - minkG φ p * extL φ p) ^ 2 -
        4 * (minkF φ p * extN φ p - minkG φ p * extM φ p) *
          (minkE φ p * extM φ p - minkF φ p * extL φ p) := rfl

/-- Evaluation formula for `lplDisc`. -/
@[simp, grind =] theorem lplDisc_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    lplDisc φ p =
      (minkE φ p * extN φ p - minkG φ p * extL φ p) ^ 2 -
        4 * (minkF φ p * extN φ p - minkG φ p * extM φ p) *
          (minkE φ p * extM φ p - minkF φ p * extL φ p) := rfl

/-- Extended Lightlike Principal Locus `LPL = {p | lplDisc φ p = 0}`. -/
def lightlikePrincipalLocus (φ : ℝ² → ℝ³) : Set ℝ² := {p | lplDisc φ p = 0}

/-- Definitional unfolding of `lightlikePrincipalLocus`. -/
theorem lightlikePrincipalLocus_def (φ : ℝ² → ℝ³) :
    lightlikePrincipalLocus φ = {p | lplDisc φ p = 0} := rfl

/-- Membership characterization for `lightlikePrincipalLocus`. -/
@[simp, grind =] theorem mem_lightlikePrincipalLocus_iff {φ : ℝ² → ℝ³} {p : ℝ²} :
    p ∈ lightlikePrincipalLocus φ ↔ lplDisc φ p = 0 := Iff.rfl

/-- Extended parabolic function `\bar{K} = \bar{l}\bar{n} - \bar{m}^2`. -/
noncomputable def extParabolicFun (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  extL φ p * extN φ p - extM φ p ^ 2

/-- Definitional unfolding of `extParabolicFun`. -/
theorem extParabolicFun_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    extParabolicFun φ p = extL φ p * extN φ p - extM φ p ^ 2 := rfl

/-- Evaluation formula for `extParabolicFun`. -/
@[simp, grind =] theorem extParabolicFun_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    extParabolicFun φ p = extL φ p * extN φ p - extM φ p ^ 2 := rfl

/-- Minkowski Gaussian curvature `K = (l n - m^2) / (E G - F^2)`. -/
noncomputable def minkGaussCurvature (φ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (minkL φ p * minkN φ p - minkM φ p ^ 2) / (minkE φ p * minkG φ p - minkF φ p ^ 2)

/-- Definitional unfolding of `minkGaussCurvature`. -/
theorem minkGaussCurvature_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkGaussCurvature φ p =
      (minkL φ p * minkN φ p - minkM φ p ^ 2) / (minkE φ p * minkG φ p - minkF φ p ^ 2) := rfl

/-- Evaluation formula for `minkGaussCurvature`. -/
@[simp, grind =] theorem minkGaussCurvature_apply (φ : ℝ² → ℝ³) (p : ℝ²) :
    minkGaussCurvature φ p =
      (minkL φ p * minkN φ p - minkM φ p ^ 2) / (minkE φ p * minkG φ p - minkF φ p ^ 2) := rfl

/-- Off `locusOfDegeneracy φ`, `minkGaussCurvature φ p = 0 ↔ extParabolicFun φ p = 0`. -/
theorem minkGaussCurvature_eq_zero_iff_extParabolicFun {φ : ℝ² → ℝ³} {p : ℝ²}
    (hp : p ∉ locusOfDegeneracy φ) :
    minkGaussCurvature φ p = 0 ↔ extParabolicFun φ p = 0 := by
  have hdisc_ne : minkE φ p * minkG φ p - minkF φ p ^ 2 ≠ 0 := by
    intro h0
    apply hp
    rw [mem_locusOfDegeneracy_iff, minkMetricDisc_def]
    linarith
  have hnorm_sq_ne : minkowskiNorm (minkNormalCross φ p) ^ 2 ≠ 0 := by
    rw [sq_minkowskiNorm, minkowskiInner_minkNormalCross_self, abs_ne_zero]
    exact hp
  have hext : extParabolicFun φ p =
      minkowskiNorm (minkNormalCross φ p) ^ 2 * (minkL φ p * minkN φ p - minkM φ p ^ 2) := by
    rw [extParabolicFun_def, extL_eq_minkowskiNorm_mul_minkL φ p hp,
      extM_eq_minkowskiNorm_mul_minkM φ p hp, extN_eq_minkowskiNorm_mul_minkN φ p hp]
    ring
  rw [minkGaussCurvature_def, div_eq_zero_iff, or_iff_left hdisc_ne, hext, mul_eq_zero,
    or_iff_right hnorm_sq_ne]

/-- Bridge between `minkNormalCross` and Euclidean `normalCross`:
`minkowskiInner (minkNormalCross φ p) w = ⟪normalCross φ p, w⟫_ℝ`. -/
theorem minkowskiInner_minkNormalCross_eq_inner_normalCross
    (φ : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    minkowskiInner (minkNormalCross φ p) w = ⟪normalCross φ p, w⟫_ℝ := by
  rw [minkNormalCross_def, normalCross_def, minkowskiInner_minkowskiCross_eq_inner_crossProduct]

/-- Bridge relating extended Minkowski second fundamental form coefficients to Euclidean
`secondFundFormMat`: `extL φ p = ‖normalCross φ p‖ * secondFundFormMat φ p 0 0`, etc. -/
theorem ext_secondFundForm_eq_norm_mul_euclid (φ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p i j) =
      ‖normalCross φ p‖ * secondFundFormMat φ p i j := by
  rw [minkowskiInner_minkNormalCross_eq_inner_normalCross, secondFundFormMat_apply,
    unitNormal_def, real_inner_comm (paramSecondDeriv φ p i j), inner_smul_right]
  by_cases h0 : normalCross φ p = 0
  · simp [h0]
  · have hn : ‖normalCross φ p‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Bridge linking `extParabolicFun φ p` to the Euclidean Gaussian curvature `gaussCurvature φ p`:
`extParabolicFun φ p = ‖normalCross φ p‖ ^ 4 * gaussCurvature φ p` (valid at all `C²` points,
even across the Minkowski locus of degeneracy!). -/
theorem extParabolicFun_eq_mul_euclidGaussCurvature {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) :
    extParabolicFun φ p = ‖normalCross φ p‖ ^ 4 * gaussCurvature φ p := by
  by_cases hnc : normalCross φ p = 0
  · have hextL : extL φ p = 0 := by
      rw [extL_def, ext_secondFundForm_eq_norm_mul_euclid, hnc, norm_zero, zero_mul]
    have hextM : extM φ p = 0 := by
      rw [extM_def, ext_secondFundForm_eq_norm_mul_euclid, hnc, norm_zero, zero_mul]
    have hextN : extN φ p = 0 := by
      rw [extN_def, ext_secondFundForm_eq_norm_mul_euclid, hnc, norm_zero, zero_mul]
    rw [extParabolicFun_def, hextL, hextM, hextN, hnc, norm_zero, zero_pow (by norm_num),
      zero_mul]
    ring
  · have hdet : (firstFundForm φ p).det = ‖normalCross φ p‖ ^ 2 :=
      firstFundForm_det_eq_norm_sq_normalCross φ p
    have hK : gaussCurvature φ p = (secondFundFormMat φ p).det / (firstFundForm φ p).det :=
      gaussCurvature_eq_det_div hnc
    have hII10 : secondFundFormMat φ p 1 0 = secondFundFormMat φ p 0 1 :=
      (secondFundFormMat_isSymm hφ).apply 0 1
    have hL : extL φ p = ‖normalCross φ p‖ * secondFundFormMat φ p 0 0 :=
      ext_secondFundForm_eq_norm_mul_euclid φ p 0 0
    have hM : extM φ p = ‖normalCross φ p‖ * secondFundFormMat φ p 0 1 :=
      ext_secondFundForm_eq_norm_mul_euclid φ p 0 1
    have hN : extN φ p = ‖normalCross φ p‖ * secondFundFormMat φ p 1 1 :=
      ext_secondFundForm_eq_norm_mul_euclid φ p 1 1
    have hn : ‖normalCross φ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    rw [hK, hdet, extParabolicFun_def, hL, hM, hN, Matrix.det_fin_two, hII10]
    field_simp [hn]

/-- At any Euclidean regular `C²` point (`normalCross φ p ≠ 0`), vanishing of the Minkowski
extended parabolic function coincides with vanishing of the Euclidean Gaussian curvature. -/
theorem extParabolicFun_eq_zero_iff_gaussCurvature_eq_zero {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hnc : normalCross φ p ≠ 0) :
    extParabolicFun φ p = 0 ↔ gaussCurvature φ p = 0 := by
  rw [extParabolicFun_eq_mul_euclidGaussCurvature hφ, mul_eq_zero,
    pow_eq_zero_iff (by norm_num), norm_eq_zero, or_iff_right hnc]

end MinkowskiSurfaceInvariants

/-! ### 2. Conformal Transformation Laws under Möbius Inversion (`\ref{teo:dp}`, `\ref{cor:dp}`) -/

section ConformalTransformation

private lemma minkowskiCross_lorentzRefl_apply_det {c : ℝ³} (hc : c ∉ lightCone)
    (u v w : ℝ³) :
    minkowskiInner (minkowskiCross (lorentzRefl c u) (lorentzRefl c v)) w =
      minkowskiInner (-lorentzRefl c (minkowskiCross u v)) w := by
  have hinv_w : lorentzRefl c (lorentzRefl c w) = w := lorentzRefl_lorentzRefl hc w
  calc
    minkowskiInner (minkowskiCross (lorentzRefl c u) (lorentzRefl c v)) w
      = minkowskiInner (minkowskiCross (lorentzRefl c u) (lorentzRefl c v))
          (lorentzRefl c (lorentzRefl c w)) := by rw [hinv_w]
    _ = Matrix.det ![WithLp.ofLp (lorentzRefl c u), WithLp.ofLp (lorentzRefl c v),
          WithLp.ofLp (lorentzRefl c (lorentzRefl c w))] :=
        minkowskiInner_minkowskiCross _ _ _
    _ = LinearMap.det (lorentzRefl c).toLinearMap *
          Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp (lorentzRefl c w)] := by
        let R := (lorentzRefl c).toLinearMap
        let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        have hdet_eq : Matrix.det (LinearMap.toMatrix b b R) = LinearMap.det R :=
          LinearMap.det_toMatrix b R
        let A : Matrix (Fin 3) (Fin 3) ℝ :=
          ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp (lorentzRefl c w)]
        let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b R
        have hrepr : ∀ x : ℝ³,
            x 0 • EuclideanSpace.single (0 : Fin 3) 1 +
            x 1 • EuclideanSpace.single (1 : Fin 3) 1 +
            x 2 • EuclideanSpace.single (2 : Fin 3) 1 = x := fun x ↦ by
          ext k; fin_cases k <;> simp
        have hrow : ∀ x : ℝ³, ∀ j : Fin 3,
            (∑ k : Fin 3, x k * M j k) = (lorentzRefl c x) j := fun x j ↦ by
          have hlin := congrArg (fun z ↦ (lorentzRefl c z) j) (hrepr x)
          simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlin
          have hM : ∀ k : Fin 3,
              M j k = (lorentzRefl c (EuclideanSpace.single k 1)) j := fun k ↦ rfl
          rw [Fin.sum_univ_three, hM 0, hM 1, hM 2]
          exact hlin
        have hmul : A * Mᵀ =
            ![WithLp.ofLp (lorentzRefl c u), WithLp.ofLp (lorentzRefl c v),
              WithLp.ofLp (lorentzRefl c (lorentzRefl c w))] := by
          ext i j
          rw [Matrix.mul_apply]
          simp_rw [Matrix.transpose_apply]
          fin_cases i
          · exact hrow u j
          · exact hrow v j
          · exact hrow (lorentzRefl c w) j
        rw [← hmul, Matrix.det_mul, Matrix.det_transpose, hdet_eq, mul_comm]
    _ = -1 * minkowskiInner (minkowskiCross u v) (lorentzRefl c w) := by
        rw [det_lorentzRefl hc, minkowskiInner_minkowskiCross]
    _ = -minkowskiInner (lorentzRefl c (lorentzRefl c (minkowskiCross u v)))
          (lorentzRefl c w) := by
        rw [lorentzRefl_lorentzRefl hc, neg_one_mul]
    _ = -minkowskiInner (lorentzRefl c (minkowskiCross u v)) w := by
        rw [minkowskiInner_lorentzRefl hc]
    _ = minkowskiInner (-lorentzRefl c (minkowskiCross u v)) w :=
        (minkowskiInner_neg_left _ _).symm

/-- `lorentzRefl c` anti-commutes with the Minkowski cross product for `c ∉ lightCone`:
`minkowskiCross (lorentzRefl c u) (lorentzRefl c v) = -lorentzRefl c (minkowskiCross u v)`. -/
theorem minkowskiCross_lorentzRefl {c : ℝ³} (hc : c ∉ lightCone) (u v : ℝ³) :
    minkowskiCross (lorentzRefl c u) (lorentzRefl c v) = -lorentzRefl c (minkowskiCross u v) := by
  apply sub_eq_zero.mp
  refine nondegenerate_minkowskiBilin.1 _ fun w ↦ ?_
  rw [← minkowskiInner_eq_minkowskiBilin, minkowskiInner_sub_left,
    minkowskiCross_lorentzRefl_apply_det hc u v w, sub_self]

/-- Coordinate tangent vector transformation under `mobiusInv`:
`paramTangent (mobiusInv ∘ φ) p i = (⟨φ p, φ p⟩)⁻¹ • lorentzRefl (φ p) (∂ᵢφ)`. -/
theorem paramTangent_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) (i : Fin 2) :
    paramTangent (mobiusInv ∘ φ) p i =
      (minkowskiInner (φ p) (φ p))⁻¹ • lorentzRefl (φ p) (paramTangent φ p i) := by
  have hd := (hasFDerivAt_mobiusInv hp).comp p hφ.hasFDerivAt
  rw [paramTangent_def, hd.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, paramTangent_def]

/-- **Equation `\ref{eq:pff}` (E)**: `minkE (mobiusInv ∘ φ) p = minkE φ p / ⟨φ p, φ p⟩²`. -/
theorem minkE_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    minkE (mobiusInv ∘ φ) p = minkE φ p / minkowskiInner (φ p) (φ p) ^ 2 := by
  rw [minkE_def, paramTangent_mobiusInv hφ hp 0, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_lorentzRefl hp, ← minkE_def]
  ring

/-- **Equation `\ref{eq:pff}` (F)**: `minkF (mobiusInv ∘ φ) p = minkF φ p / ⟨φ p, φ p⟩²`. -/
theorem minkF_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    minkF (mobiusInv ∘ φ) p = minkF φ p / minkowskiInner (φ p) (φ p) ^ 2 := by
  rw [minkF_def, paramTangent_mobiusInv hφ hp 0, paramTangent_mobiusInv hφ hp 1,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_lorentzRefl hp,
    ← minkF_def]
  ring

/-- **Equation `\ref{eq:pff}` (G)**: `minkG (mobiusInv ∘ φ) p = minkG φ p / ⟨φ p, φ p⟩²`. -/
theorem minkG_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    minkG (mobiusInv ∘ φ) p = minkG φ p / minkowskiInner (φ p) (φ p) ^ 2 := by
  rw [minkG_def, paramTangent_mobiusInv hφ hp 1, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_lorentzRefl hp, ← minkG_def]
  ring

/-- Transformation of `minkNormalCross` under Möbius inversion:
`minkNormalCross (mobiusInv ∘ φ) p = -(⟨φ p, φ p⟩ ^ 2)⁻¹ • lorentzRefl (φ p) N`. -/
theorem minkNormalCross_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    minkNormalCross (mobiusInv ∘ φ) p =
      -(minkowskiInner (φ p) (φ p) ^ 2)⁻¹ • lorentzRefl (φ p) (minkNormalCross φ p) := by
  rw [minkNormalCross_def, paramTangent_mobiusInv hφ hp 0, paramTangent_mobiusInv hφ hp 1,
    minkowskiCross_smul_left, minkowskiCross_smul_right, minkowskiCross_lorentzRefl hp,
    ← minkNormalCross_def, smul_smul, smul_neg, neg_smul]
  congr 2
  ring

private lemma minkowskiInner_minkNormalCross_mobiusInv_paramTangent
    {φ : ℝ² → ℝ³} {p : ℝ²} (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone)
    (j : Fin 2) :
    minkowskiInner (minkNormalCross (mobiusInv ∘ φ) p) (paramTangent φ p j) =
      (2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p)) /
        minkowskiInner (φ p) (φ p) ^ 2) *
        minkowskiInner (φ p) (paramTangent φ p j) := by
  rw [minkNormalCross_mobiusInv hφ hp, minkowskiInner_smul_left, lorentzRefl_apply,
    minkowskiInner_sub_left, minkowskiInner_smul_left, minkNormalCross_def]
  have h0 : ∀ i : Fin 2,
      minkowskiInner (minkowskiCross (paramTangent φ p 0) (paramTangent φ p 1))
        (paramTangent φ p i) = 0 := fun i ↦ by
    fin_cases i
    · exact minkowskiInner_minkowskiCross_left _ _
    · exact minkowskiInner_minkowskiCross_right _ _
  rw [h0 j, zero_sub, mobiusInv_def, minkowskiInner_smul_right,
    minkowskiInner_comm (φ p) (minkowskiCross (paramTangent φ p 0) (paramTangent φ p 1))]
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  field_simp [hq]

private lemma paramSecondDeriv_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) (i j : Fin 2) :
    let q := minkowskiInner (φ p) (φ p)
    let uᵢ := paramTangent φ p i
    let uⱼ := paramTangent φ p j
    let uᵢⱼ := paramSecondDeriv φ p i j
    let Qᵢ := 2 * minkowskiInner (φ p) uᵢ
    let Qⱼ := 2 * minkowskiInner (φ p) uⱼ
    let Qᵢⱼ := 2 * minkowskiInner uᵢ uⱼ + 2 * minkowskiInner (φ p) uᵢⱼ
    paramSecondDeriv (mobiusInv ∘ φ) p i j =
      q⁻¹ • uᵢⱼ - (q ^ 2)⁻¹ • (Qᵢ • uⱼ + Qⱼ • uᵢ) +
        (2 * Qᵢ * Qⱼ / q ^ 3 - Qᵢⱼ / q ^ 2) • φ p := by
  intro q uᵢ uⱼ uᵢⱼ Qᵢ Qⱼ Qᵢⱼ
  have hp_ne : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  have hcont_Q : ContinuousAt (fun r ↦ minkowskiInner (φ r) (φ r)) p :=
    continuous_minkowskiInner_self.continuousAt.comp hφ.continuousAt
  have hQ_ev : ∀ᶠ r in 𝓝 p, minkowskiInner (φ r) (φ r) ≠ 0 :=
    hcont_Q.eventually_ne hp_ne
  have hφ_diff_ev : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ φ r :=
    (hφ.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
  let Q : ℝ² → ℝ := fun r ↦ minkowskiInner (φ r) (φ r)
  let vⱼ : ℝ² → ℝ³ := fun r ↦ paramTangent φ r j
  let R : ℝ² → ℝ := fun r ↦ 2 * minkowskiInner (φ r) (vⱼ r)
  have hQ_deriv : HasFDerivAt Q ((2 : ℝ) • (minkowskiBilinCLM (φ p)).comp (fderiv ℝ φ p)) p := by
    have h1 := hasFDerivAt_minkowskiInner (hφ.differentiableAt (by norm_num)).hasFDerivAt
      (hφ.differentiableAt (by norm_num)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, minkowskiBilinCLM_apply, smul_apply,
      smul_eq_mul]
    rw [minkowskiInner_comm]
    ring
  have hvⱼ_deriv : HasFDerivAt vⱼ (fderiv ℝ vⱼ p) p := by
    have h2 : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ φ r (EuclideanSpace.single j 1)) p := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) p := hφ.fderiv_right (m := 1) (by norm_num)
      exact hf1.clm_apply contDiffAt_const
    exact (h2.differentiableAt one_ne_zero).hasFDerivAt
  have hR_deriv : HasFDerivAt R
      ((2 : ℝ) • ((minkowskiBilinCLM (vⱼ p)).comp (fderiv ℝ φ p) +
        (minkowskiBilinCLM (φ p)).comp (fderiv ℝ vⱼ p))) p :=
    (hasFDerivAt_minkowskiInner (hφ.differentiableAt (by norm_num)).hasFDerivAt
      hvⱼ_deriv).const_mul 2
  have hQinv_deriv : HasFDerivAt (fun r ↦ (Q r)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (Q p)⁻¹ (Q p)⁻¹).comp
        ((2 : ℝ) • (minkowskiBilinCLM (φ p)).comp (fderiv ℝ φ p))) p :=
    (hasFDerivAt_inv' hp_ne).comp p hQ_deriv
  have hQsq_inv_deriv : HasFDerivAt (fun r ↦ (Q r ^ 2)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (Q p ^ 2)⁻¹ (Q p ^ 2)⁻¹).comp
        (((2 * Q p) • ((2 : ℝ) • (minkowskiBilinCLM (φ p)).comp (fderiv ℝ φ p))))) p := by
    have hpow : HasFDerivAt (fun r ↦ Q r ^ 2)
        ((2 * Q p) • ((2 : ℝ) • (minkowskiBilinCLM (φ p)).comp (fderiv ℝ φ p))) p := by
      simpa [two_mul, add_smul, smul_add] using hQ_deriv.pow 2
    exact (hasFDerivAt_inv' (pow_ne_zero 2 hp_ne)).comp p hpow
  have hev : (fun r ↦ paramTangent (mobiusInv ∘ φ) r j) =ᶠ[𝓝 p]
      fun r ↦ (Q r)⁻¹ • vⱼ r - (Q r ^ 2)⁻¹ • (R r • φ r) := by
    filter_upwards [hQ_ev, hφ_diff_ev] with r hr hφr
    rw [paramTangent_mobiusInv hφr hr j, lorentzRefl_apply, smul_sub]
    congr 1
    rw [div_eq_mul_inv, smul_smul, smul_smul]
    congr 1
    change (minkowskiInner (φ r) (φ r))⁻¹ *
        (2 * minkowskiInner (φ r) (paramTangent φ r j) * (minkowskiInner (φ r) (φ r))⁻¹) =
      (minkowskiInner (φ r) (φ r) ^ 2)⁻¹ * (2 * minkowskiInner (φ r) (paramTangent φ r j))
    field_simp [hr]
  have hterm1 := hQinv_deriv.smul hvⱼ_deriv
  have hterm2 := hQsq_inv_deriv.smul (hR_deriv.smul (hφ.differentiableAt (by norm_num)).hasFDerivAt)
  have hdiff := (hterm1.sub hterm2).congr_of_eventuallyEq hev
  rw [paramSecondDeriv_def, hdiff.fderiv]
  set eᵢ : ℝ² := EuclideanSpace.single i 1
  have hf_eᵢ : fderiv ℝ φ p eᵢ = uᵢ := rfl
  have hv_eᵢ : fderiv ℝ vⱼ p eᵢ = uᵢⱼ := rfl
  have hQ_eᵢ : (2 : ℝ) * minkowskiInner (φ p) uᵢ = Qᵢ := rfl
  have hR_p : R p = Qⱼ := rfl
  have hQ_p : Q p = q := rfl
  have hR_eᵢ : (2 : ℝ) * (minkowskiInner (vⱼ p) uᵢ + minkowskiInner (φ p) uᵢⱼ) = Qᵢⱼ := by
    change 2 * (minkowskiInner uⱼ uᵢ + minkowskiInner (φ p) uᵢⱼ) = _
    rw [minkowskiInner_comm uⱼ uᵢ]
    dsimp only [Qᵢⱼ]
    ring
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    minkowskiBilinCLM_apply, smul_eq_mul, hf_eᵢ, hv_eᵢ]
  change (Q p)⁻¹ • uᵢⱼ + -((Q p)⁻¹ * (2 * minkowskiInner (φ p) uᵢ) * (Q p)⁻¹) • vⱼ p -
      ((Q p ^ 2)⁻¹ • (R p • uᵢ +
          (2 * (minkowskiInner (vⱼ p) uᵢ + minkowskiInner (φ p) uᵢⱼ)) • φ p) +
        -((Q p ^ 2)⁻¹ * (2 * Q p * (2 * minkowskiInner (φ p) uᵢ)) * (Q p ^ 2)⁻¹) •
          (R • φ) p) = _
  have hvj_eq : vⱼ p = uⱼ := rfl
  have hRphi_eq : (R • φ) p = Qⱼ • φ p := rfl
  rw [hQ_p, hR_p, hvj_eq, hRphi_eq, hR_eᵢ, hQ_eᵢ]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hp_ne]
  ring

private lemma ext_secondFundForm_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) (i j : Fin 2) :
    minkowskiInner (minkNormalCross (mobiusInv ∘ φ) p)
        (paramSecondDeriv (mobiusInv ∘ φ) p i j) =
      (-minkowskiInner (minkNormalCross φ p) (paramSecondDeriv φ p i j) +
        (-2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))) *
          minkowskiInner (paramTangent φ p i) (paramTangent φ p j)) /
        minkowskiInner (φ p) (φ p) ^ 3 := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  have hsd := paramSecondDeriv_mobiusInv hφ hp i j
  dsimp only at hsd
  rw [hsd]
  set q := minkowskiInner (φ p) (φ p)
  set uᵢ := paramTangent φ p i
  set uⱼ := paramTangent φ p j
  set uᵢⱼ := paramSecondDeriv φ p i j
  set N_M := minkNormalCross (mobiusInv ∘ φ) p
  have hN_uᵢ : minkowskiInner N_M uᵢ =
      (2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p)) / q ^ 2) *
        minkowskiInner (φ p) uᵢ :=
    minkowskiInner_minkNormalCross_mobiusInv_paramTangent hφd hp i
  have hN_uⱼ : minkowskiInner N_M uⱼ =
      (2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p)) / q ^ 2) *
        minkowskiInner (φ p) uⱼ :=
    minkowskiInner_minkNormalCross_mobiusInv_paramTangent hφd hp j
  have hN_p : minkowskiInner N_M (φ p) =
      minkowskiInner (minkNormalCross φ p) (φ p) / q ^ 2 := by
    rw [show N_M = -(q ^ 2)⁻¹ • lorentzRefl (φ p) (minkNormalCross φ p) from
      minkNormalCross_mobiusInv hφd hp]
    rw [minkowskiInner_smul_left, lorentzRefl_apply, minkowskiInner_sub_left,
      minkowskiInner_smul_left, minkowskiInner_comm (φ p) (minkNormalCross φ p),
      show minkowskiInner (φ p) (φ p) = q from rfl]
    field_simp [hq]
    ring
  have hN_uᵢⱼ : minkowskiInner N_M uᵢⱼ =
      (-minkowskiInner (minkNormalCross φ p) uᵢⱼ +
        2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p)) *
          minkowskiInner (φ p) uᵢⱼ) / q ^ 2 := by
    rw [show N_M = -(q ^ 2)⁻¹ • lorentzRefl (φ p) (minkNormalCross φ p) from
      minkNormalCross_mobiusInv hφd hp]
    rw [minkowskiInner_smul_left, lorentzRefl_apply, minkowskiInner_sub_left,
      minkowskiInner_smul_left, mobiusInv_def, minkowskiInner_smul_right,
      minkowskiInner_comm (φ p) (minkNormalCross φ p),
      show minkowskiInner (φ p) (φ p) = q from rfl]
    field_simp [hq]
    ring
  have hN_mob : minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p)) =
      minkowskiInner (minkNormalCross φ p) (φ p) / q := by
    rw [mobiusInv_def, minkowskiInner_smul_right, div_eq_inv_mul]
  rw [minkowskiInner_add_right, minkowskiInner_sub_right, minkowskiInner_smul_right,
    minkowskiInner_smul_right, minkowskiInner_add_right, minkowskiInner_smul_right,
    minkowskiInner_smul_right, minkowskiInner_smul_right,
    hN_uᵢⱼ, hN_uᵢ, hN_uⱼ, hN_p, hN_mob]
  field_simp [hq]
  ring

/-- **Extended second fundamental form `\bar{l}_M` under `mobiusInv`**:
`extL (mobiusInv ∘ φ) p = (-extL φ p + α * minkE φ p) / ⟨φ p, φ p⟩³` with
`α = -2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))`. -/
theorem extL_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    extL (mobiusInv ∘ φ) p =
      (-extL φ p + (-2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))) * minkE φ p) /
        minkowskiInner (φ p) (φ p) ^ 3 := by
  simpa [extL_def, minkE_def] using ext_secondFundForm_mobiusInv hφ hp 0 0

/-- **Extended second fundamental form `\bar{m}_M` under `mobiusInv`**:
`extM (mobiusInv ∘ φ) p = (-extM φ p + α * minkF φ p) / ⟨φ p, φ p⟩³` with
`α = -2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))`. -/
theorem extM_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    extM (mobiusInv ∘ φ) p =
      (-extM φ p + (-2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))) * minkF φ p) /
        minkowskiInner (φ p) (φ p) ^ 3 := by
  simpa [extM_def, minkF_def] using ext_secondFundForm_mobiusInv hφ hp 0 1

/-- **Extended second fundamental form `\bar{n}_M` under `mobiusInv`**:
`extN (mobiusInv ∘ φ) p = (-extN φ p + α * minkG φ p) / ⟨φ p, φ p⟩³` with
`α = -2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))`. -/
theorem extN_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    extN (mobiusInv ∘ φ) p =
      (-extN φ p + (-2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))) * minkG φ p) /
        minkowskiInner (φ p) (φ p) ^ 3 := by
  simpa [extN_def, minkG_def] using ext_secondFundForm_mobiusInv hφ hp 1 1

/-- **Theorem `\ref{teo:dp}` (BDE conformal scaling)**: Under Möbius inversion `mobiusInv ∘ φ`,
the extended principal curvature BDE scales by `-(⟨φ p, φ p⟩⁻¹ ^ 5)`:
`extPrincipalCurvatureBDE (mobiusInv ∘ φ) p w = -q⁻¹ ^ 5 * extPrincipalCurvatureBDE φ p w`. -/
theorem extPrincipalCurvatureBDE_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) (w : ℝ²) :
    extPrincipalCurvatureBDE (mobiusInv ∘ φ) p w =
      -((minkowskiInner (φ p) (φ p))⁻¹ ^ 5) * extPrincipalCurvatureBDE φ p w := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  rw [extPrincipalCurvatureBDE_def, extPrincipalCurvatureBDE_def,
    minkE_mobiusInv hφd hp, minkF_mobiusInv hφd hp, minkG_mobiusInv hφd hp,
    extL_mobiusInv hφ hp, extM_mobiusInv hφ hp, extN_mobiusInv hφ hp]
  field_simp [hq]
  ring

/-- **Theorem `\ref{teo:dp}` (pointwise direction equivalence)**: A tangent direction `w` is a
principal direction of `mobiusInv ∘ φ` at `p` if and only if it is a principal direction of `φ`
at `p`. -/
theorem extPrincipalCurvatureBDE_mobiusInv_eq_zero_iff {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) (w : ℝ²) :
    extPrincipalCurvatureBDE (mobiusInv ∘ φ) p w = 0 ↔
      extPrincipalCurvatureBDE φ p w = 0 := by
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  have hc : -((minkowskiInner (φ p) (φ p))⁻¹ ^ 5) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 5 (inv_ne_zero hq))
  rw [extPrincipalCurvatureBDE_mobiusInv hφ hp w, mul_eq_zero, or_iff_right hc]

/-- **Theorem `\ref{teo:dp}` (curve-level principal curvature line preservation)**: For any curve
`γ : ℝ → ℝ²` with velocity `deriv γ t` at `t`, `t ↦ (mobiusInv ∘ φ) (γ t)` is a principal
curvature line of `mobiusInv ∘ φ` if and only if `t ↦ φ (γ t)` is a principal curvature line of
`φ`. -/
theorem isPrincipalCurvatureLine_mobiusInv_iff {φ : ℝ² → ℝ³} {γ : ℝ → ℝ²}
    (hφ : ∀ t, ContDiffAt ℝ 2 φ (γ t)) (hp : ∀ t, φ (γ t) ∉ lightCone) :
    (∀ t, extPrincipalCurvatureBDE (mobiusInv ∘ φ) (γ t) (deriv γ t) = 0) ↔
      (∀ t, extPrincipalCurvatureBDE φ (γ t) (deriv γ t) = 0) :=
  forall_congr' fun t ↦
    extPrincipalCurvatureBDE_mobiusInv_eq_zero_iff (hφ t) (hp t) (deriv γ t)

/-- **Corollary `\ref{cor:dp}` (metric discriminant)**:
`minkMetricDisc (mobiusInv ∘ φ) p = minkMetricDisc φ p / ⟨φ p, φ p⟩⁴`. -/
theorem minkMetricDisc_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    minkMetricDisc (mobiusInv ∘ φ) p =
      minkMetricDisc φ p / minkowskiInner (φ p) (φ p) ^ 4 := by
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  rw [minkMetricDisc_def, minkE_mobiusInv hφ hp, minkF_mobiusInv hφ hp,
    minkG_mobiusInv hφ hp, minkMetricDisc_def]
  field_simp [hq]

/-- **Corollary `\ref{cor:dp}` (locus of degeneracy preservation)**:
`p ∈ locusOfDegeneracy (mobiusInv ∘ φ) ↔ p ∈ locusOfDegeneracy φ`. -/
theorem mem_locusOfDegeneracy_mobiusInv_iff {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    p ∈ locusOfDegeneracy (mobiusInv ∘ φ) ↔ p ∈ locusOfDegeneracy φ := by
  have hq : minkowskiInner (φ p) (φ p) ^ 4 ≠ 0 := pow_ne_zero 4 hp
  rw [mem_locusOfDegeneracy_iff, minkMetricDisc_mobiusInv hφ hp, div_eq_zero_iff,
    or_iff_left hq, mem_locusOfDegeneracy_iff]

/-- **Corollary `\ref{cor:dp}` (LPL discriminant scaling)**:
`lplDisc (mobiusInv ∘ φ) p = lplDisc φ p / ⟨φ p, φ p⟩¹⁰`. -/
theorem lplDisc_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    lplDisc (mobiusInv ∘ φ) p = lplDisc φ p / minkowskiInner (φ p) (φ p) ^ 10 := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  rw [lplDisc_def, minkE_mobiusInv hφd hp, minkF_mobiusInv hφd hp, minkG_mobiusInv hφd hp,
    extL_mobiusInv hφ hp, extM_mobiusInv hφ hp, extN_mobiusInv hφ hp, lplDisc_def]
  field_simp [hq]
  ring

/-- **Corollary `\ref{cor:dp}` (Lightlike Principal Locus preservation)**:
`p ∈ lightlikePrincipalLocus (mobiusInv ∘ φ) ↔ p ∈ lightlikePrincipalLocus φ`. -/
theorem mem_lightlikePrincipalLocus_mobiusInv_iff {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    p ∈ lightlikePrincipalLocus (mobiusInv ∘ φ) ↔ p ∈ lightlikePrincipalLocus φ := by
  have hq : minkowskiInner (φ p) (φ p) ^ 10 ≠ 0 := pow_ne_zero 10 hp
  rw [mem_lightlikePrincipalLocus_iff, lplDisc_mobiusInv hφ hp, div_eq_zero_iff,
    or_iff_left hq, mem_lightlikePrincipalLocus_iff]

/-- Conformal transformation formula for `extParabolicFun` under Möbius inversion:
with `α = -2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))` and `q = ⟨φ p, φ p⟩`,
`extParabolicFun (mobiusInv ∘ φ) p = ((extL - α E)(extN - α G) - (extM - α F)²) / q⁶`. -/
theorem extParabolicFun_mobiusInv {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hp : φ p ∉ lightCone) :
    let α := -2 * minkowskiInner (minkNormalCross φ p) (mobiusInv (φ p))
    extParabolicFun (mobiusInv ∘ φ) p =
      ((extL φ p - α * minkE φ p) * (extN φ p - α * minkG φ p) -
        (extM φ p - α * minkF φ p) ^ 2) / minkowskiInner (φ p) (φ p) ^ 6 := by
  intro α
  have hq : minkowskiInner (φ p) (φ p) ≠ 0 := hp
  rw [extParabolicFun_def, extL_mobiusInv hφ hp, extM_mobiusInv hφ hp, extN_mobiusInv hφ hp]
  change (-extL φ p + α * minkE φ p) / minkowskiInner (φ p) (φ p) ^ 3 *
      ((-extN φ p + α * minkG φ p) / minkowskiInner (φ p) (φ p) ^ 3) -
    ((-extM φ p + α * minkF φ p) / minkowskiInner (φ p) (φ p) ^ 3) ^ 2 = _
  field_simp [hq]
  ring

/-- Euclidean regularity preservation under Möbius inversion: off the light cone,
`normalCross (mobiusInv ∘ φ) p ≠ 0 ↔ normalCross φ p ≠ 0`. -/
theorem normalCross_mobiusInv_ne_zero_iff {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : DifferentiableAt ℝ φ p) (hp : φ p ∉ lightCone) :
    normalCross (mobiusInv ∘ φ) p ≠ 0 ↔ normalCross φ p ≠ 0 := by
  have hmink_normCross : ∀ ψ : ℝ² → ℝ³,
      normalCross ψ p = 0 ↔ minkNormalCross ψ p = 0 := fun ψ ↦ by
    constructor <;> intro h
    · apply sub_eq_zero.mp
      refine nondegenerate_minkowskiBilin.1 _ fun w ↦ ?_
      rw [← minkowskiInner_eq_minkowskiBilin, minkowskiInner_sub_left,
        minkowskiInner_minkNormalCross_eq_inner_normalCross, h, inner_zero_left,
        minkowskiInner_zero_left, sub_self]
    · refine ext_inner_left ℝ fun w ↦ ?_
      rw [real_inner_comm, ← minkowskiInner_minkNormalCross_eq_inner_normalCross, h,
        minkowskiInner_zero_left, real_inner_comm, inner_zero_left]
  rw [ne_eq, ne_eq, hmink_normCross (mobiusInv ∘ φ), hmink_normCross φ,
    minkNormalCross_mobiusInv hφ hp, smul_eq_zero, neg_eq_zero,
    inv_eq_zero, pow_eq_zero_iff (by norm_num),
    show minkowskiInner (φ p) (φ p) = 0 ↔ φ p ∈ lightCone from Iff.rfl, or_iff_right hp]
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (lorentzRefl (φ p)) h
  rwa [lorentzRefl_lorentzRefl hp, map_zero] at h2

end ConformalTransformation

end Papers.arxiv_2211_10323
