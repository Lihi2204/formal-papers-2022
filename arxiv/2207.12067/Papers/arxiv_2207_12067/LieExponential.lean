module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v3),
   https://arxiv.org/abs/2207.12067v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
public import TauCeti.Geometry.Lie.Functor

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Lie.Exponential.Surjectivity
import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# Lie Exponential Parametrization and $\mathrm{SO}(2)$ Generator Identity (`arXiv:2207.12067v3`)

This module formalizes the Lie-theoretic exponential parametrization of group representations from
Section 2.2 and Appendix A of Hamza Keurti, Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, and
Bernhard Schölkopf, *"Homomorphism Autoencoder -- Learning Group Structured Representations from
Observed Transitions"* (`arXiv:2207.12067v3`):

1. **Operator exponential into $\mathrm{GL}(Z)$ (`expGL`)**: for a real Banach space $Z$, the
   Banach-algebra exponential $\exp : \mathfrak{gl}(Z) \to \mathrm{GL}(Z)$ maps bounded linear
   endomorphisms `Z →L[ℝ] Z` into the Lie group of units `(Z →L[ℝ] Z)ˣ`, satisfying identity,
   commuting-sum addition, negation-inversion, continuity, and real analyticity / smoothness.
2. **Exponential representation parametrization and logarithmic right-inverse factorization
   (`expRepParam`)**: parametrizing $\rho = \exp \circ \phi : G \to \mathrm{GL}(Z)$ via
   $\phi : G \to \mathfrak{gl}(Z)$ preserves continuity, $C^n$ manifold smoothness, and
   multiplicativity on commuting sums. Whenever a group exponential $\exp_G : \mathfrak{g} \to G$
   is surjective and intertwines a Lie algebra representation $R : \mathfrak{g} \to
   \mathfrak{gl}(Z)$ with $\rho : G \to \mathrm{GL}(Z)$, choosing a right inverse
   $\exp_G^{-1}$ yields $\rho = \exp \circ (R \circ \exp_G^{-1})$ (`expRepParam_of_surjective`),
   which holds automatically for smooth representations of compact connected finite-dimensional
   real Lie groups (`expRepParam_of_compact_connected`).
3. **Explicit $\mathrm{SO}(2)$ generator exponential and surjectivity**: for
   $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, $J^2 = -I_2$ and
   $\exp(\theta J) = \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta
   \end{pmatrix} \in \mathrm{SO}(2)$ (and for the negated generator $-J$,
   $\exp(\theta(-J)) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
   \end{pmatrix}$), and $\theta \mapsto \exp(\theta J)$ surjects onto $\mathrm{SO}(2)$.

## Main declarations

* `expGL`, `expGL_coe`, `expGL_zero`, `expGL_add_of_commute`, `expGL_neg`, `expGL_add_smul`,
  `expGL_nsmul`, `continuous_expGL`, `continuous_expGL_coe`, `contMDiff_expGL`,
  `contMDiff_expGL_coe`: operator exponential into $\mathrm{GL}(Z)$ and its algebraic,
  topological, and smooth manifold properties.
* `expRepParam`, `expRepParam_apply`, `expRepParam_coe`, `continuous_expRepParam`,
  `continuous_expRepParam_coe`, `contMDiff_expRepParam`, `contMDiff_expRepParam_coe`,
  `expRepParam_mul_of_commute`, `expRepMonoidHom`: exponential parametrization
  $\rho = \exp \circ \phi$.
* `expRepParam_comp_rightInverse`, `expRepParam_of_surjective`, `eq_of_comp_eq_expGL`,
  `expRepParam_of_range_surjective`, `expRepParam_of_compact_connected`: logarithmic
  right-inverse factorization $\rho = \exp \circ R \circ \exp_G^{-1}$.
* `so2Generator`, `so2RotMatrix`, `so2Generator_sq`, `so2Generator_transpose`,
  `so2Generator_mem_so`, `so2Generator_pow_two_mul`, `so2Generator_pow_two_mul_add_one`,
  `matrixExp_smul_so2Generator`, `matrixExp_smul_neg_so2Generator`,
  `matrixExp_smul_neg_so2Generator_eq`, `so2RotMatrix_mem_specialOrthogonalGroup`,
  `so2Rot`, `coe_so2Rot`, `so2RotMatrix_zero`, `so2RotMatrix_add`, `so2RotMatrix_neg`,
  `so2RotMatrix_transpose`, `so2RotMatrix_mul_transpose`, `so2RotMatrix_det`,
  `so2RotMatrix_surjective_specialOrthogonalGroup`, `so2Rot_surjective`,
  `matrixExp_smul_so2Generator_surjective`: explicit $\mathrm{SO}(2)$ Lie algebra generator
  exponential identity and surjectivity onto $\mathrm{SO}(2)$.

## Source correspondence

* Section 2.1, Eq. (1) (`main.tex` lines 324–330): `so2RotMatrix_neg`,
  `matrixExp_smul_neg_so2Generator`, `matrixExp_smul_neg_so2Generator_eq`.
* Section 2.2 (`main.tex` lines 335–347): `expGL`, `expRepParam`, `continuous_expRepParam_coe`,
  `contMDiff_expRepParam`, `expRepParam_mul_of_commute`.
* Appendix A (`supplement.tex` lines 72–143): `expRepParam_comp_rightInverse`,
  `expRepParam_of_surjective`, `eq_of_comp_eq_expGL`, `expRepParam_of_range_surjective`,
  `expRepParam_of_compact_connected`, `so2Generator`, `so2RotMatrix`, `so2Generator_sq`,
  `matrixExp_smul_so2Generator`, `so2RotMatrix_mem_specialOrthogonalGroup`,
  `so2RotMatrix_surjective_specialOrthogonalGroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Nat

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Operator Exponential into `GL(Z)` -/

section OperatorExp

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The operator exponential $\exp : \mathfrak{gl}(Z) \to \mathrm{GL}(Z)$ mapping bounded linear
operators on a real Banach space `Z` to invertible bounded linear operators `(Z →L[ℝ] Z)ˣ`. -/
noncomputable def expGL (A : Z →L[ℝ] Z) : (Z →L[ℝ] Z)ˣ :=
  TauCeti.expUnit A

/-- Coercing `expGL A` back to `Z →L[ℝ] Z` recovers the Banach-algebra exponential
`NormedSpace.exp A`. -/
@[simp]
theorem expGL_coe (A : Z →L[ℝ] Z) : (expGL A : Z →L[ℝ] Z) = NormedSpace.exp A :=
  TauCeti.expUnit_coe A

/-- The operator exponential of zero is the identity element of `GL(Z)`. -/
@[simp]
theorem expGL_zero : expGL (0 : Z →L[ℝ] Z) = 1 :=
  TauCeti.expUnit_zero

/-- For commuting operators `A` and `B`, `expGL (A + B) = expGL A * expGL B`. -/
theorem expGL_add_of_commute {A B : Z →L[ℝ] Z} (hAB : Commute A B) :
    expGL (A + B) = expGL A * expGL B :=
  TauCeti.expUnit_add_of_commute hAB

/-- The operator exponential of `-A` is the group inverse `(expGL A)⁻¹`. -/
@[simp]
theorem expGL_neg (A : Z →L[ℝ] Z) : expGL (-A) = (expGL A)⁻¹ :=
  TauCeti.expUnit_neg A

/-- Scaling along a line in `gl(Z)` gives a one-parameter subgroup in `GL(Z)`. -/
@[simp]
theorem expGL_add_smul (A : Z →L[ℝ] Z) (s t : ℝ) :
    expGL ((s + t) • A) = expGL (s • A) * expGL (t • A) :=
  TauCeti.expUnit_add_smul A s t

/-- Natural multiples in `gl(Z)` exponentiate to powers in `GL(Z)`. -/
theorem expGL_nsmul (k : ℕ) (A : Z →L[ℝ] Z) : expGL (k • A) = expGL A ^ k := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, expGL_coe, expGL_coe, NormedSpace.exp_nsmul]

/-- The map `expGL : (Z →L[ℝ] Z) → (Z →L[ℝ] Z)ˣ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expGL : Continuous (expGL : (Z →L[ℝ] Z) → (Z →L[ℝ] Z)ˣ) :=
  TauCeti.continuous_expUnit

/-- The underlying operator-valued exponential `A ↦ (expGL A : Z →L[ℝ] Z)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expGL_coe :
    Continuous (fun A : Z →L[ℝ] Z => (expGL A : Z →L[ℝ] Z)) := by
  simpa only [expGL_coe] using
    (NormedSpace.exp_continuous : Continuous (NormedSpace.exp : (Z →L[ℝ] Z) → Z →L[ℝ] Z))

/-- The operator exponential `expGL : (Z →L[ℝ] Z) → (Z →L[ℝ] Z)ˣ` is `C^n` smooth for every
regularity order `n : ℕ∞ω` (in particular, real analytic for `n = ω` and smooth for `n = ∞`). -/
theorem contMDiff_expGL {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Z →L[ℝ] Z) 𝓘(ℝ, Z →L[ℝ] Z) n
      (expGL : (Z →L[ℝ] Z) → (Z →L[ℝ] Z)ˣ) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hcomp : Units.val ∘ (expGL : (Z →L[ℝ] Z) → (Z →L[ℝ] Z)ˣ) = NormedSpace.exp := by
    funext A
    exact expGL_coe A
  rw [hcomp]
  have hcd : ContDiff ℝ ω (NormedSpace.exp : (Z →L[ℝ] Z) → Z →L[ℝ] Z) :=
    contDiff_iff_contDiffAt.mpr fun A =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt
  exact (hcd.of_le le_top).contMDiff

/-- The underlying operator-valued exponential `A ↦ (expGL A : Z →L[ℝ] Z)` is `C^n` smooth. -/
theorem contMDiff_expGL_coe {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Z →L[ℝ] Z) 𝓘(ℝ, Z →L[ℝ] Z) n
      (fun A : Z →L[ℝ] Z => (expGL A : Z →L[ℝ] Z)) :=
  Units.contMDiff_val.comp contMDiff_expGL

end OperatorExp

/-! ### Exponential Parametrization `ρ = exp ∘ ϕ` and Right-Inverse Factorization -/

section ExpRepParam

/-- Parametrization of a map $\rho = \exp \circ \phi : G \to \mathrm{GL}(Z)$ via a
Lie-algebra-valued map $\phi : G \to \mathfrak{gl}(Z)$. -/
noncomputable def expRepParam {G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (ϕ : G → Z →L[ℝ] Z) : G → (Z →L[ℝ] Z)ˣ :=
  fun g => expGL (ϕ g)

/-- Evaluation of `expRepParam ϕ` at `g` is `expGL (ϕ g)`. -/
@[simp]
theorem expRepParam_apply {G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (ϕ : G → Z →L[ℝ] Z) (g : G) :
    expRepParam ϕ g = expGL (ϕ g) :=
  rfl

/-- Underlying bounded linear operator of `expRepParam ϕ g`. -/
theorem expRepParam_coe {G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (ϕ : G → Z →L[ℝ] Z) (g : G) :
    (expRepParam ϕ g : Z →L[ℝ] Z) = NormedSpace.exp (ϕ g) :=
  expGL_coe (ϕ g)

/-- If `ϕ : G → Z →L[ℝ] Z` is continuous, then `expRepParam ϕ : G → (Z →L[ℝ] Z)ˣ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expRepParam {G Z : Type*} [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ϕ : G → Z →L[ℝ] Z} (hϕ : Continuous ϕ) :
    Continuous (expRepParam ϕ) :=
  continuous_expGL.comp hϕ

/-- If `ϕ : G → Z →L[ℝ] Z` is continuous, then the operator-valued map
`g ↦ (expRepParam ϕ g : Z →L[ℝ] Z)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expRepParam_coe {G Z : Type*} [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ϕ : G → Z →L[ℝ] Z} (hϕ : Continuous ϕ) :
    Continuous (fun g => (expRepParam ϕ g : Z →L[ℝ] Z)) :=
  continuous_expGL_coe.comp hϕ

/-- If `ϕ : G → Z →L[ℝ] Z` is `C^n` smooth, then `expRepParam ϕ : G → (Z →L[ℝ] Z)ˣ` is `C^n`
smooth. -/
theorem contMDiff_expRepParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {n : ℕ∞ω} {ϕ : G → Z →L[ℝ] Z} (hϕ : ContMDiff I 𝓘(ℝ, Z →L[ℝ] Z) n ϕ) :
    ContMDiff I 𝓘(ℝ, Z →L[ℝ] Z) n (expRepParam ϕ) :=
  contMDiff_expGL.comp hϕ

/-- If `ϕ : G → Z →L[ℝ] Z` is `C^n` smooth, then `g ↦ (expRepParam ϕ g : Z →L[ℝ] Z)` is `C^n`
smooth. -/
theorem contMDiff_expRepParam_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {n : ℕ∞ω} {ϕ : G → Z →L[ℝ] Z} (hϕ : ContMDiff I 𝓘(ℝ, Z →L[ℝ] Z) n ϕ) :
    ContMDiff I 𝓘(ℝ, Z →L[ℝ] Z) n (fun g => (expRepParam ϕ g : Z →L[ℝ] Z)) :=
  contMDiff_expGL_coe.comp hϕ

/-- When $\phi(g_1 g_2) = \phi(g_1) + \phi(g_2)$ and $\phi(g_1)$ commutes with $\phi(g_2)$,
`expRepParam ϕ` satisfies the multiplicative homomorphism relation
`expRepParam ϕ (g₁ * g₂) = expRepParam ϕ g₁ * expRepParam ϕ g₂`. -/
theorem expRepParam_mul_of_commute {G Z : Type*} [Mul G] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (ϕ : G → Z →L[ℝ] Z) {g₁ g₂ : G}
    (hadd : ϕ (g₁ * g₂) = ϕ g₁ + ϕ g₂) (hcomm : Commute (ϕ g₁) (ϕ g₂)) :
    expRepParam ϕ (g₁ * g₂) = expRepParam ϕ g₁ * expRepParam ϕ g₂ := by
  rw [expRepParam_apply, hadd, expGL_add_of_commute hcomm, expRepParam_apply, expRepParam_apply]

/-- When $\phi : G \to \mathfrak{gl}(Z)$ maps $1$ to $0$, maps products to sums, and has
pairwise commuting image, `expRepParam ϕ` is a bundled group representation
`G →* (Z →L[ℝ] Z)ˣ`. -/
noncomputable def expRepMonoidHom {G Z : Type*} [Monoid G] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (ϕ : G → Z →L[ℝ] Z)
    (hone : ϕ 1 = 0) (hadd : ∀ g₁ g₂, ϕ (g₁ * g₂) = ϕ g₁ + ϕ g₂)
    (hcomm : ∀ g₁ g₂, Commute (ϕ g₁) (ϕ g₂)) :
    G →* (Z →L[ℝ] Z)ˣ where
  toFun := expRepParam ϕ
  map_one' := by rw [expRepParam_apply, hone, expGL_zero]
  map_mul' g₁ g₂ := expRepParam_mul_of_commute ϕ (hadd g₁ g₂) (hcomm g₁ g₂)

/-- Explicit logarithmic right-inverse factorization (Appendix A): if `logG : G → 𝔤` is a right
inverse to `expG : 𝔤 → G` and `ρ ∘ expG = expGL ∘ R`, then `ϕ = R ∘ logG` satisfies
`expRepParam ϕ = ρ`. -/
theorem expRepParam_comp_rightInverse {G 𝔤 Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (expG : 𝔤 → G) (logG : G → 𝔤)
    (hlog : Function.RightInverse logG expG)
    (ρ : G → (Z →L[ℝ] Z)ˣ) (R : 𝔤 → Z →L[ℝ] Z)
    (hinter : ∀ A : 𝔤, ρ (expG A) = expGL (R A)) :
    expRepParam (R ∘ logG) = ρ := by
  funext g
  rw [expRepParam_apply, Function.comp_apply, ← hinter, hlog g]

/-- Surjective exponential factorization (Appendix A): whenever `expG : 𝔤 → G` is surjective and
intertwines `R : 𝔤 → Z →L[ℝ] Z` with `ρ : G → (Z →L[ℝ] Z)ˣ`, there exists `ϕ : G → Z →L[ℝ] Z`
such that `expRepParam ϕ = ρ`. -/
theorem expRepParam_of_surjective {G 𝔤 Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (expG : 𝔤 → G) (hexp : Function.Surjective expG)
    (ρ : G → (Z →L[ℝ] Z)ˣ) (R : 𝔤 → Z →L[ℝ] Z)
    (hinter : ∀ A : 𝔤, ρ (expG A) = expGL (R A)) :
    ∃ ϕ : G → Z →L[ℝ] Z, expRepParam ϕ = ρ :=
  ⟨R ∘ Function.surjInv hexp,
    expRepParam_comp_rightInverse expG (Function.surjInv hexp)
      (Function.rightInverse_surjInv hexp) ρ R hinter⟩

/-- Uniqueness of the lifted exponential map $\exp_G = \rho^{-1} \circ \exp \circ R$ when the
representation $\rho : G \to \mathrm{GL}(Z)$ is faithful (injective). -/
theorem eq_of_comp_eq_expGL {G 𝔤 Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (ρ : G → (Z →L[ℝ] Z)ˣ) (hρ : Function.Injective ρ)
    (R : 𝔤 → Z →L[ℝ] Z) {expG₁ expG₂ : 𝔤 → G}
    (h₁ : ∀ A : 𝔤, ρ (expG₁ A) = expGL (R A)) (h₂ : ∀ A : 𝔤, ρ (expG₂ A) = expGL (R A)) :
    expG₁ = expG₂ :=
  funext fun A => hρ ((h₁ A).trans (h₂ A).symm)

/-- Range-surjective exponential factorization (Appendix A): when every $\exp(R(A))$ lies in the
image of $\rho : G \to \mathrm{GL}(Z)$ and the lifted map $A \mapsto \rho^{-1}(\exp(R(A)))$ is
surjective onto $G$, there exists $\phi : G \to \mathfrak{gl}(Z)$ with `expRepParam ϕ = ρ`. -/
theorem expRepParam_of_range_surjective {G 𝔤 Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (ρ : G → (Z →L[ℝ] Z)ˣ)
    (R : 𝔤 → Z →L[ℝ] Z) (hmem : ∀ A : 𝔤, expGL (R A) ∈ Set.range ρ)
    (hexp : Function.Surjective (fun A : 𝔤 => Classical.choose (hmem A))) :
    ∃ ϕ : G → Z →L[ℝ] Z, expRepParam ϕ = ρ :=
  expRepParam_of_surjective (fun A => Classical.choose (hmem A)) hexp ρ R
    (fun A => Classical.choose_spec (hmem A))

/-- For any smooth representation `ρ` of a compact connected finite-dimensional real Lie group `G`
on a finite-dimensional real Banach space `Z`, surjectivity of the Lie-group exponential yields
a factorization `ρ = exp ∘ ϕ` via the differential `R = dρ_e` and a right inverse of `lieExp`. -/
theorem expRepParam_of_compact_connected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Z →L[ℝ] Z) ∞ G (Z →L[ℝ] Z)ˣ) :
    ∃ ϕ : G → Z →L[ℝ] Z, expRepParam ϕ = ρ := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let R : LeftInvariantDerivation I G → Z →L[ℝ] Z :=
    fun X => unitsLieAlgebraEquiv (lieMap ρ X)
  refine expRepParam_of_surjective (lieExp (I := I) (G := G))
    (TauCeti.Lie.lieExp_surjective_of_compact_connected (I := I) (G := G)) ρ R fun X => ?_
  rw [map_lieExp ρ X, lieExp_eq_expUnit]
  rfl

end ExpRepParam

/-! ### Explicit `SO(2)` Lie Algebra Generator Exponential Identity -/

section SO2

/-- The standard infinitesimal generator $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of
$\mathfrak{so}(2)$. -/
def so2Generator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- The standard 2D rotation matrix
$R(\theta) = \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$
in $\mathrm{SO}(2)$. -/
noncomputable def so2RotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

/-- The $\mathfrak{so}(2)$ generator satisfies $J^2 = -I_2$. -/
@[simp]
theorem so2Generator_sq : so2Generator ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2Generator, sq, Matrix.mul_apply]

/-- The $\mathfrak{so}(2)$ generator is skew-symmetric: $J^T = -J$. -/
@[simp]
theorem so2Generator_transpose : so2Generatorᵀ = -so2Generator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2Generator]

/-- The generator $J$ belongs to the Lie algebra $\mathfrak{so}(2)$. -/
theorem so2Generator_mem_so : so2Generator ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ so2Generator).mpr so2Generator_transpose

/-- Even powers of the $\mathfrak{so}(2)$ generator: $J^{2k} = (-1)^k I_2$. -/
@[simp]
theorem so2Generator_pow_two_mul (k : ℕ) :
    so2Generator ^ (2 * k) = (-1 : ℝ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_mul, so2Generator_sq, ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow,
    one_pow]

/-- Odd powers of the $\mathfrak{so}(2)$ generator: $J^{2k+1} = (-1)^k J$. -/
@[simp]
theorem so2Generator_pow_two_mul_add_one (k : ℕ) :
    so2Generator ^ (2 * k + 1) = (-1 : ℝ) ^ k • so2Generator := by
  rw [pow_succ, so2Generator_pow_two_mul, smul_mul_assoc, one_mul]

/-- Explicit matrix exponential identity for the $\mathfrak{so}(2)$ generator (Appendix A):
$\exp(\theta J) =
\begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$. -/
theorem matrixExp_smul_so2Generator (θ : ℝ) :
    NormedSpace.exp (θ • so2Generator) = so2RotMatrix θ := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have heven_term : ∀ k : ℕ,
      ((2 * k)!⁻¹ : ℚ) • (θ • so2Generator) ^ (2 * k) =
        ((-1 : ℝ) ^ k * θ ^ (2 * k) / ↑(2 * k)!) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    rw [smul_pow, so2Generator_pow_two_mul, ← smul_assoc, ← smul_assoc, Rat.smul_def]
    congr 1
    push_cast
    ring
  have hodd_term : ∀ k : ℕ,
      ((2 * k + 1)!⁻¹ : ℚ) • (θ • so2Generator) ^ (2 * k + 1) =
        ((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ↑(2 * k + 1)!) • so2Generator := by
    intro k
    rw [smul_pow, so2Generator_pow_two_mul_add_one, ← smul_assoc, ← smul_assoc, Rat.smul_def]
    congr 1
    push_cast
    ring
  have heven : HasSum
      (fun k : ℕ => ((2 * k)!⁻¹ : ℚ) • (θ • so2Generator) ^ (2 * k))
      (Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simpa only [heven_term] using (Real.hasSum_cos θ).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hodd : HasSum
      (fun k : ℕ => ((2 * k + 1)!⁻¹ : ℚ) • (θ • so2Generator) ^ (2 * k + 1))
      (Real.sin θ • so2Generator) := by
    simpa only [hodd_term] using (Real.hasSum_sin θ).smul_const so2Generator
  rw [(heven.even_add_odd hodd).tsum_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2Generator, so2RotMatrix]

/-- Negating the angle $\theta$ negates the off-diagonal entries of `so2RotMatrix θ`, matching the
convention in Eq. (1) of Section 2.1. -/
theorem so2RotMatrix_neg (θ : ℝ) :
    so2RotMatrix (-θ) = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  simp [so2RotMatrix, Real.cos_neg, Real.sin_neg]

/-- Exponential identity for the negated $\mathfrak{so}(2)$ generator:
$\exp(\theta (-J)) = R(-\theta)$. -/
theorem matrixExp_smul_neg_so2Generator_eq (θ : ℝ) :
    NormedSpace.exp (θ • (-so2Generator)) = so2RotMatrix (-θ) := by
  rw [smul_neg, ← neg_smul, matrixExp_smul_so2Generator]

/-- Explicit matrix exponential identity for the negated $\mathfrak{so}(2)$ generator matching
Eq. (1) of Section 2.1:
$\exp\left(\theta \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\right) =
\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. -/
theorem matrixExp_smul_neg_so2Generator (θ : ℝ) :
    NormedSpace.exp (θ • (-so2Generator)) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  rw [matrixExp_smul_neg_so2Generator_eq, so2RotMatrix_neg]

/-- Every 2D rotation matrix `so2RotMatrix θ` lies in `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem so2RotMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    so2RotMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [so2RotMatrix, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, (neg_neg _).symm, Real.cos_sq_add_sin_sq θ⟩

/-- The matrix exponential `NormedSpace.exp (θ • so2Generator)` lies in
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem matrixExp_smul_so2Generator_mem_specialOrthogonalGroup (θ : ℝ) :
    NormedSpace.exp (θ • so2Generator) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [matrixExp_smul_so2Generator]
  exact so2RotMatrix_mem_specialOrthogonalGroup θ

/-- The 2D rotation matrix `so2RotMatrix θ` bundled as an element of
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
noncomputable def so2Rot (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨so2RotMatrix θ, so2RotMatrix_mem_specialOrthogonalGroup θ⟩

/-- The underlying matrix of `so2Rot θ` is `so2RotMatrix θ`. -/
@[simp]
theorem coe_so2Rot (θ : ℝ) :
    (so2Rot θ : Matrix (Fin 2) (Fin 2) ℝ) = so2RotMatrix θ :=
  rfl

/-- At $\theta = 0$, `so2RotMatrix 0` is the $2 \times 2$ identity matrix. -/
@[simp]
theorem so2RotMatrix_zero : so2RotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2RotMatrix]

/-- Angle addition law for 2D rotation matrices:
`so2RotMatrix (θ₁ + θ₂) = so2RotMatrix θ₁ * so2RotMatrix θ₂`. -/
theorem so2RotMatrix_add (θ₁ θ₂ : ℝ) :
    so2RotMatrix (θ₁ + θ₂) = so2RotMatrix θ₁ * so2RotMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2RotMatrix, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Transpose of `so2RotMatrix θ` is `so2RotMatrix (-θ)`. -/
@[simp]
theorem so2RotMatrix_transpose (θ : ℝ) : (so2RotMatrix θ)ᵀ = so2RotMatrix (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2RotMatrix, Real.cos_neg, Real.sin_neg]

/-- Orthogonality identity `so2RotMatrix θ * (so2RotMatrix θ)ᵀ = 1`. -/
theorem so2RotMatrix_mul_transpose (θ : ℝ) : so2RotMatrix θ * (so2RotMatrix θ)ᵀ = 1 := by
  rw [so2RotMatrix_transpose, ← so2RotMatrix_add, add_neg_cancel, so2RotMatrix_zero]

/-- Determinant of `so2RotMatrix θ` is `1`. -/
@[simp]
theorem so2RotMatrix_det (θ : ℝ) : (so2RotMatrix θ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (so2RotMatrix_mem_specialOrthogonalGroup θ)).2

/-- Surjectivity of $\theta \mapsto R(\theta)$ onto $\mathrm{SO}(2)$: every $2 \times 2$ real
special orthogonal matrix is `so2RotMatrix θ` for some $\theta \in \mathbb{R}$. -/
theorem so2RotMatrix_surjective_specialOrthogonalGroup :
    ∀ M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∃ θ : ℝ, so2RotMatrix θ = M := by
  intro M hM
  obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hM
  let z : Circle := ⟨M 0 0 + M 0 1 * Complex.I,
    mem_sphere_zero_iff_norm.2 <| by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [← sq, hsq]⟩
  refine ⟨Complex.arg (z : ℂ), ?_⟩
  have hz : Circle.exp (Complex.arg (z : ℂ)) = z := Circle.exp_arg z
  have hcoe : (Circle.exp (Complex.arg (z : ℂ)) : ℂ) = (z : ℂ) := congrArg Subtype.val hz
  have hre : Real.cos (Complex.arg (z : ℂ)) = M 0 0 := by
    have h := congrArg Complex.re hcoe
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    simpa [z] using h
  have him : Real.sin (Complex.arg (z : ℂ)) = M 0 1 := by
    have h := congrArg Complex.im hcoe
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
    simpa [z] using h
  ext i j
  fin_cases i <;> fin_cases j
  · exact hre
  · exact him
  · simp [so2RotMatrix, him, h01]
  · simp [so2RotMatrix, hre, h00]

/-- Surjectivity of `so2Rot : ℝ → Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem so2Rot_surjective : Function.Surjective so2Rot := by
  rintro ⟨M, hM⟩
  obtain ⟨θ, rfl⟩ := so2RotMatrix_surjective_specialOrthogonalGroup M hM
  exact ⟨θ, rfl⟩

/-- Surjectivity of the $\mathfrak{so}(2)$ matrix exponential $\theta \mapsto \exp(\theta J)$ onto
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem matrixExp_smul_so2Generator_surjective :
    ∀ M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∃ θ : ℝ, NormedSpace.exp (θ • so2Generator) = M := by
  intro M hM
  obtain ⟨θ, rfl⟩ := so2RotMatrix_surjective_specialOrthogonalGroup M hM
  exact ⟨θ, matrixExp_smul_so2Generator θ⟩

end SO2

end Papers.arxiv_2207_12067
