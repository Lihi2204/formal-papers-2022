module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gherici Beldjilali, "On the existence of
   para-Kenmotsu manifolds", arXiv:2209.01102 (v1), https://arxiv.org/abs/2209.01102. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.ParaSasakian

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Preliminaries on Almost Para-Contact Riemannian and Para-Kenmotsu Manifolds

Formalizes Section 2 (`Preliminaries`, `main.tex:92-126`) of Gherici Beldjilali,
*On the existence of para-Kenmotsu manifolds* (`arXiv:2209.01102v1`), building directly on the
canonical smooth Riemannian almost paracontact carrier
`TauCeti.Manifold.AlmostParacontactMetricStructure`.

## Main declarations

- `Papers.arxiv_2209_01102.rank_φ_add_one`: rank identity `finrank ℝ (range (S.φ x)) + 1 =
  finrank ℝ E` (`rank φ = n - 1` in `(2.4)`).
- `Papers.arxiv_2209_01102.secondCovDerivEta`: the second covariant derivative
  `(∇_X ∇_Y η) Z = X((∇_Y η) Z) - (∇_Y η)(∇_X Z)` of the structure `1`-form `η`.
- `Papers.arxiv_2209_01102.paraKenmotsuRhs`: the `(0, 3)`-tensor field
  `T(X, Y) Z = (-g(X, Z) + η(X) η(Z)) η(Y) + (-g(X, Y) + η(X) η(Y)) η(Z)`.
- `IsParaKenmotsu`: Sinha and Sai Prasad's defining conditions `(2.6)` and `(2.7)` for a
  para-Kenmotsu (`P`-Kenmotsu) manifold.
- `Papers.arxiv_2209_01102.IsParaKenmotsu.covDeriv_ξ_eq_φ_φ`: equivalent form `∇_X ξ = φ² X`
  of `(2.6)`.

## Source correspondence

- `main.tex`:
  - `(2.1)`, `(2.2)`, `(2.3)`, `(2.4)`, `(2.5)` (`main.tex:93-114`):
    `TauCeti.Manifold.AlmostParacontactMetricStructure` and `rank_φ_add_one`.
  - `(2.6)` (`main.tex:117-119`) and `(2.7)` (`main.tex:120-123`): `IsParaKenmotsu`,
    `IsParaKenmotsu.covDeriv_ξ_eq_φ_φ`, `secondCovDerivEta`, `paraKenmotsuRhs`.

## Formalization notes

None in this module (see `Papers/arxiv_2209_01102/README.md` for the `dim M = 1` boundary case
of Section 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_01102

open Bundle CovariantDerivative Real TauCeti.Manifold VectorField
open scoped ContDiff Manifold

section PointwiseRhs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Rank identity for the `(1, 1)`-tensor field `φ` of an almost para-contact Riemannian
structure: `finrank ℝ (LinearMap.range (S.φ x)) + 1 = Module.finrank ℝ E` (i.e. `rank φ = n - 1`
when `dim M = n ≥ 1`). -/
theorem rank_φ_add_one [FiniteDimensional ℝ E] (S : AlmostParacontactMetricStructure I M) (x : M) :
    Module.finrank ℝ (LinearMap.range (S.φ x)) + 1 = Module.finrank ℝ E := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.φ x)
  rw [S.φ_def x, (S.toParacontact x).ker_φ,
    finrank_span_singleton (S.toParacontact x).ξ_ne_zero] at h
  exact h

/-- The `(0, 3)`-tensor field `T(X, Y) Z` on the right-hand side of the defining para-Kenmotsu
equation: `(-g(X, Z) + η(X) η(Z)) η(Y) + (-g(X, Y) + η(X) η(Y)) η(Z)`. -/
@[expose, nolint defsWithUnderscore]
def paraKenmotsuRhs (S : AlmostParacontactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (-inner ℝ (X x) (Z x) + S.η x (X x) * S.η x (Z x)) * S.η x (Y x) +
    (-inner ℝ (X x) (Y x) + S.η x (X x) * S.η x (Y x)) * S.η x (Z x)

/-- Unfolding lemma for `paraKenmotsuRhs`. -/
theorem paraKenmotsuRhs_def (S : AlmostParacontactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    paraKenmotsuRhs S X Y Z x =
      (-inner ℝ (X x) (Z x) + S.η x (X x) * S.η x (Z x)) * S.η x (Y x) +
        (-inner ℝ (X x) (Y x) + S.η x (X x) * S.η x (Y x)) * S.η x (Z x) := rfl

/-- `C^∞(M)`-linearity of `T(X, Y) Z` in the second argument `Y`: `T(X, f • Y) Z = f(x) T(X, Y) Z`.
-/
@[simp, grind =]
theorem paraKenmotsuRhs_smul_mid (S : AlmostParacontactMetricStructure I M)
    (f : M → ℝ) (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    paraKenmotsuRhs S X (f • Y) Z x = f x * paraKenmotsuRhs S X Y Z x := by
  simp only [paraKenmotsuRhs_def, Pi.smul_apply', map_smul, smul_eq_mul,
    real_inner_smul_right]
  ring

/-- Symmetry of `T(X, Y) Z` in the second and third arguments `Y` and `Z`:
`T(X, Y) Z = T(X, Z) Y`. -/
theorem paraKenmotsuRhs_comm_mid_right (S : AlmostParacontactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    paraKenmotsuRhs S X Y Z x = paraKenmotsuRhs S X Z Y x := by
  simp only [paraKenmotsuRhs_def]
  ring

/-- Evaluation of `T(X, Y) Z` at `Y = ξ`: `T(X, ξ) Z = -g(X, Z) + η(X) η(Z)`. -/
@[simp, grind =]
theorem paraKenmotsuRhs_ξ_mid (S : AlmostParacontactMetricStructure I M)
    (X Z : Π x : M, TangentSpace I x) (x : M) :
    paraKenmotsuRhs S X S.ξ Z x = -inner ℝ (X x) (Z x) + S.η x (X x) * S.η x (Z x) := by
  simp only [paraKenmotsuRhs_def, S.η_ξ, S.inner_ξ_right]
  ring

end PointwiseRhs

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The second covariant derivative `(∇_X ∇_Y η) Z = X((∇_Y η) Z) - (∇_Y η)(∇_X Z)` of the
contact `1`-form `η` with respect to the Levi-Civita connection `∇`. -/
@[expose, nolint defsWithUnderscore]
def secondCovDerivEta (S : AlmostParacontactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.covDerivEta Y Z y) x (X x) -
    S.covDerivEta Y (fun y ↦ leviCivitaConnection I M Z y (X y)) x

/-- Unfolding lemma for `secondCovDerivEta`. -/
theorem secondCovDerivEta_def (S : AlmostParacontactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    secondCovDerivEta S X Y Z x =
      mvfderiv I (fun y ↦ S.covDerivEta Y Z y) x (X x) -
        S.covDerivEta Y (fun y ↦ leviCivitaConnection I M Z y (X y)) x := rfl

/-- Smoothness of the scalar function `y ↦ (∇_Y η)(Z)_y` for smooth vector fields `Y, Z`. -/
theorem contMDiff_covDerivEta (S : AlmostParacontactMetricStructure I M)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.covDerivEta Y Z y) := by
  have hfun : (fun y ↦ S.covDerivEta Y Z y) =
      fun y ↦ inner ℝ (leviCivitaConnection I M S.ξ y (Y y)) (Z y) :=
    funext fun y ↦ S.covDerivEta_eq_inner_covDeriv_ξ Y hZ y
  rw [hfun]
  have hcov : CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) :=
    (leviCivitaConnection I M).contMDiff_apply hY S.contMDiff_ξ
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hcov hZ

/-- Sinha and Sai Prasad's (1995) para-Kenmotsu (`P`-Kenmotsu) condition on a smooth Riemannian
almost para-contact structure `(φ, ξ, η, g)`:
1. `2 dη = 0`,
2. `∇_X ξ = φ² X = X - η(X) ξ`, and
3. `(∇_X ∇_Y η) Z = (-g(X, Z) + η(X) η(Z)) η(Y) + (-g(X, Y) + η(X) η(Y)) η(Z)`
for all smooth vector fields `X, Y, Z`. -/
structure IsParaKenmotsu (S : AlmostParacontactMetricStructure I M) : Prop where
  /-- Closure of the structure `1`-form: `2 dη(X, Y) = 0`. -/
  twoDEta_eq_zero : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.twoDEta X Y x = 0
  /-- Covariant derivative of the characteristic vector field: `∇_X ξ = X - η(X) ξ`. -/
  covDeriv_ξ : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → ∀ x : M,
      leviCivitaConnection I M S.ξ x (X x) = X x - S.η x (X x) • S.ξ x
  /-- Second covariant derivative condition `(2.7)` for `η`. -/
  secondCovDerivEta_eq : ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      secondCovDerivEta S X Y Z x = paraKenmotsuRhs S X Y Z x

/-- Unpacked characterization of `IsParaKenmotsu`. -/
@[simp, grind =]
theorem isParaKenmotsu_iff (S : AlmostParacontactMetricStructure I M) :
    IsParaKenmotsu S ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.twoDEta X Y x = 0) ∧
      (∀ ⦃X : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → ∀ x : M,
          leviCivitaConnection I M S.ξ x (X x) = X x - S.η x (X x) • S.ξ x) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
          secondCovDerivEta S X Y Z x = paraKenmotsuRhs S X Y Z x) :=
  ⟨fun h ↦ ⟨h.twoDEta_eq_zero, h.covDeriv_ξ, h.secondCovDerivEta_eq⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalent form of `(2.6)`: `∇_X ξ = φ² X`. -/
theorem IsParaKenmotsu.covDeriv_ξ_eq_φ_φ {S : AlmostParacontactMetricStructure I M}
    (hpk : IsParaKenmotsu S) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) :
    leviCivitaConnection I M S.ξ x (X x) = S.φ x (S.φ x (X x)) := by
  rw [hpk.covDeriv_ξ hX x, S.φ_apply_φ]

end Connection

end Papers.arxiv_2209_01102
