module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.Plebanski
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deformed General Heavenly Equation, Spectral Eigenfunctions, and Reductions

This module formalizes the general heavenly equation, the deformed general heavenly equation with
two-variable spectral parameters $\lambda_i(x^i, u_i)$, its Lax pair, spectral eigenfunction
characterization, Lax pair reconstruction, Kruglikov–Morozov $Q$-reduction, Panasyuk–Szereszewski
Nijenhuis reduction, and an explicit counterexample to the printed $\lambda_i(x^1, \phi^i)$
spectral parameter evaluation from Wojciech Kryński, *Deformations of dispersionless Lax systems*
(`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.deformedHeavenlyResidual`,
  `Papers.arxiv_2212_11013.IsDeformedHeavenlySolutionOn`,
  `Papers.arxiv_2212_11013.generalHeavenlyResidual`,
  `Papers.arxiv_2212_11013.IsGeneralHeavenlySolutionOn`: deformed general heavenly and
  constant-parameter general heavenly PDE residuals and solution predicates.
* `Papers.arxiv_2212_11013.deformedHeavenlyLaxPair`,
  `Papers.arxiv_2212_11013.generalHeavenlyLaxPair`,
  `Papers.arxiv_2212_11013.deformedHeavenlyLaxOperator`,
  `Papers.arxiv_2212_11013.isLocalLaxOperator_deformedHeavenlyLaxOperator`: Lax pairs,
  bundle-level Lax operator, and germ-locality.
* `Papers.arxiv_2212_11013.isSpectralEigenfunction_coord_deformedHeavenly`,
  `Papers.arxiv_2212_11013.isSpectralEigenfunction_coordDeriv_zero_deformedHeavenly`,
  `Papers.arxiv_2212_11013.isSpectralEigenfunction_coordDeriv_one_deformedHeavenly`,
  `Papers.arxiv_2212_11013.fderiv_coordDeriv_two_deformedHeavenlyLaxPair`,
  `Papers.arxiv_2212_11013.fderiv_coordDeriv_three_deformedHeavenlyLaxPair`,
  `Papers.arxiv_2212_11013.eigenfunction_partials_iff_deformedHeavenly`,
  `Papers.arxiv_2212_11013.deformedHeavenlyLaxPair_unique_of_eigenfunctions`: spectral
  eigenfunction characterization and Lax pair reconstruction.
* `Papers.arxiv_2212_11013.differentiableAt_spectralEval`,
  `Papers.arxiv_2212_11013.coordDeriv_spectralEval_of_ne`,
  `Papers.arxiv_2212_11013.coordDeriv_laxTerm`,
  `Papers.arxiv_2212_11013.coordDeriv_resTerm`,
  `Papers.arxiv_2212_11013.differentiableAt_deformedHeavenlyLaxPair`: derivative and
  differentiability helpers for the deformed general heavenly Lax pair.
* `Papers.arxiv_2212_11013.kruglikovMorozovQ`,
  `Papers.arxiv_2212_11013.deformedHeavenlyResidual_kruglikovMorozov_eq_zero_iff`:
  Kruglikov–Morozov $Q$-equation reduction.
* `Papers.arxiv_2212_11013.panasyukSzereszewskiResidual`,
  `Papers.arxiv_2212_11013.IsPanasyukSzereszewskiSolutionOn`,
  `Papers.arxiv_2212_11013.panasyukSzereszewskiResidual_comp_diag`: Panasyuk–Szereszewski
  Nijenhuis specialization and point-transformation identity.
* `Papers.arxiv_2212_11013.printed_deformedHeavenly_eigen_counterexample`: explicit
  counterexample showing the printed spectral parameter $\lambda_i(x^1, \phi^i)$ fails where
  the repaired $\lambda_i(x^i, \phi^i)$ holds.

## Source correspondence

* `deformations.tex`, lines 304–353 (Section 3.3, general
  heavenly equation `\eqref{eq_heavenly}`, deformed general heavenly equation
  `\eqref{eq_generalL}`, deformed spectral eigenfunctions `\eqref{eq_eigen2}`, Kruglikov–Morozov
  $Q$-reduction, and Panasyuk–Szereszewski Nijenhuis specialization).

## Formalization notes

* Transcription note #4 (`deformations.tex`, line 337,
  `\eqref{eq_eigen2}`, and minor `x^1_4` typo at line 343): the printed spectral eigenfunction
  equations evaluate $\lambda_i$ at $(x^1, \phi^i)$ instead of $(x^i, \phi^i)$. Formalized by
  `printed_deformedHeavenly_eigen_counterexample`; see `Papers/arxiv_2212_11013/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Set
open scoped ContDiff Manifold Topology

/-! ### Deformed general heavenly equation, Lax pair, and spectral eigenfunctions -/

section DeformedHeavenly

/-- The PDE residual of the deformed general heavenly equation with two-variable spectral
functions `Λ i (x^i, u_i)`. -/
noncomputable def deformedHeavenlyResidual (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let l := fun i : Fin 4 ↦ Λ i (x i) (coordDeriv i u x)
  (l 0 - l 1) * (l 2 - l 3) * coordDeriv2 0 1 u x * coordDeriv2 2 3 u x +
    (l 1 - l 2) * (l 0 - l 3) * coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
    (l 2 - l 0) * (l 1 - l 3) * coordDeriv2 2 0 u x * coordDeriv2 1 3 u x

theorem deformedHeavenlyResidual_def (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ) :
    deformedHeavenlyResidual Λ u = fun x ↦
      let l := fun i : Fin 4 ↦ Λ i (x i) (coordDeriv i u x)
      (l 0 - l 1) * (l 2 - l 3) * coordDeriv2 0 1 u x * coordDeriv2 2 3 u x +
        (l 1 - l 2) * (l 0 - l 3) * coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
        (l 2 - l 0) * (l 1 - l 3) * coordDeriv2 2 0 u x * coordDeriv2 1 3 u x := by
  rfl

@[simp]
theorem deformedHeavenlyResidual_apply (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    deformedHeavenlyResidual Λ u x =
      (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 1 (x 1) (coordDeriv 1 u x)) *
          (Λ 2 (x 2) (coordDeriv 2 u x) - Λ 3 (x 3) (coordDeriv 3 u x)) *
          coordDeriv2 0 1 u x * coordDeriv2 2 3 u x +
        (Λ 1 (x 1) (coordDeriv 1 u x) - Λ 2 (x 2) (coordDeriv 2 u x)) *
          (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 3 (x 3) (coordDeriv 3 u x)) *
          coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
        (Λ 2 (x 2) (coordDeriv 2 u x) - Λ 0 (x 0) (coordDeriv 0 u x)) *
          (Λ 1 (x 1) (coordDeriv 1 u x) - Λ 3 (x 3) (coordDeriv 3 u x)) *
          coordDeriv2 2 0 u x * coordDeriv2 1 3 u x := by
  rfl

/-- Solution predicate on `U ⊆ (Fin 4 → ℝ)` for the deformed general heavenly equation. -/
def IsDeformedHeavenlySolutionOn (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, deformedHeavenlyResidual Λ u x = 0

theorem isDeformedHeavenlySolutionOn_def (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsDeformedHeavenlySolutionOn Λ U u ↔ ∀ x ∈ U, deformedHeavenlyResidual Λ u x = 0 := by
  rfl

@[simp]
theorem isDeformedHeavenlySolutionOn_iff (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsDeformedHeavenlySolutionOn Λ U u ↔ ∀ x ∈ U, deformedHeavenlyResidual Λ u x = 0 := by
  rfl

/-- Constant-parameter specialization giving the general heavenly PDE residual. -/
noncomputable def generalHeavenlyResidual (lamConst : Fin 4 → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deformedHeavenlyResidual (fun i _ _ ↦ lamConst i) u x

theorem generalHeavenlyResidual_def (lamConst : Fin 4 → ℝ) (u : (Fin 4 → ℝ) → ℝ) :
    generalHeavenlyResidual lamConst u =
      deformedHeavenlyResidual (fun i _ _ ↦ lamConst i) u := by
  rfl

@[simp]
theorem generalHeavenlyResidual_apply (lamConst : Fin 4 → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    generalHeavenlyResidual lamConst u x =
      (lamConst 0 - lamConst 1) * (lamConst 2 - lamConst 3) *
          coordDeriv2 0 1 u x * coordDeriv2 2 3 u x +
        (lamConst 1 - lamConst 2) * (lamConst 0 - lamConst 3) *
          coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
        (lamConst 2 - lamConst 0) * (lamConst 1 - lamConst 3) *
          coordDeriv2 2 0 u x * coordDeriv2 1 3 u x := by
  rfl

/-- Solution predicate on `U ⊆ (Fin 4 → ℝ)` for the constant-parameter general heavenly
equation. -/
def IsGeneralHeavenlySolutionOn (lamConst : Fin 4 → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) : Prop :=
  IsDeformedHeavenlySolutionOn (fun i _ _ ↦ lamConst i) U u

theorem isGeneralHeavenlySolutionOn_def (lamConst : Fin 4 → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsGeneralHeavenlySolutionOn lamConst U u ↔
      IsDeformedHeavenlySolutionOn (fun i _ _ ↦ lamConst i) U u := by
  rfl

@[simp]
theorem isGeneralHeavenlySolutionOn_iff (lamConst : Fin 4 → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsGeneralHeavenlySolutionOn lamConst U u ↔
      ∀ x ∈ U, generalHeavenlyResidual lamConst u x = 0 := by
  rfl

/-- The Lax pair `L̃_0, L̃_1` on `(Fin 4 → ℝ) × ℝ` for the deformed general heavenly equation. -/
noncomputable def deformedHeavenlyLaxPair (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  let l := fun i : Fin 4 ↦ Λ i (b.1 i) (coordDeriv i u b.1)
  if a = 0 then
    (((b.2 - l 0) * (l 1 - l 2) * coordDeriv2 1 2 u b.1) • stdBasisVec 0 +
      ((b.2 - l 1) * (l 2 - l 0) * coordDeriv2 0 2 u b.1) • stdBasisVec 1 +
      ((b.2 - l 2) * (l 0 - l 1) * coordDeriv2 0 1 u b.1) • stdBasisVec 2, 0)
  else
    (((b.2 - l 0) * (l 1 - l 3) * coordDeriv2 1 3 u b.1) • stdBasisVec 0 +
      ((b.2 - l 1) * (l 3 - l 0) * coordDeriv2 0 3 u b.1) • stdBasisVec 1 +
      ((b.2 - l 3) * (l 0 - l 1) * coordDeriv2 0 1 u b.1) • stdBasisVec 3, 0)

theorem deformedHeavenlyLaxPair_def (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) :
    deformedHeavenlyLaxPair Λ u a b =
      let l := fun i : Fin 4 ↦ Λ i (b.1 i) (coordDeriv i u b.1)
      if a = 0 then
        (((b.2 - l 0) * (l 1 - l 2) * coordDeriv2 1 2 u b.1) • stdBasisVec 0 +
          ((b.2 - l 1) * (l 2 - l 0) * coordDeriv2 0 2 u b.1) • stdBasisVec 1 +
          ((b.2 - l 2) * (l 0 - l 1) * coordDeriv2 0 1 u b.1) • stdBasisVec 2, 0)
      else
        (((b.2 - l 0) * (l 1 - l 3) * coordDeriv2 1 3 u b.1) • stdBasisVec 0 +
          ((b.2 - l 1) * (l 3 - l 0) * coordDeriv2 0 3 u b.1) • stdBasisVec 1 +
          ((b.2 - l 3) * (l 0 - l 1) * coordDeriv2 0 1 u b.1) • stdBasisVec 3, 0) := by
  rfl

@[simp]
theorem deformedHeavenlyLaxPair_zero_apply (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (lam : ℝ) :
    deformedHeavenlyLaxPair Λ u 0 (x, lam) =
      (((lam - Λ 0 (x 0) (coordDeriv 0 u x)) *
            (Λ 1 (x 1) (coordDeriv 1 u x) - Λ 2 (x 2) (coordDeriv 2 u x)) *
            coordDeriv2 1 2 u x) • stdBasisVec 0 +
          ((lam - Λ 1 (x 1) (coordDeriv 1 u x)) *
            (Λ 2 (x 2) (coordDeriv 2 u x) - Λ 0 (x 0) (coordDeriv 0 u x)) *
            coordDeriv2 0 2 u x) • stdBasisVec 1 +
          ((lam - Λ 2 (x 2) (coordDeriv 2 u x)) *
            (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 1 (x 1) (coordDeriv 1 u x)) *
            coordDeriv2 0 1 u x) • stdBasisVec 2, 0) := by
  rfl

@[simp]
theorem deformedHeavenlyLaxPair_one_apply (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (lam : ℝ) :
    deformedHeavenlyLaxPair Λ u 1 (x, lam) =
      (((lam - Λ 0 (x 0) (coordDeriv 0 u x)) *
            (Λ 1 (x 1) (coordDeriv 1 u x) - Λ 3 (x 3) (coordDeriv 3 u x)) *
            coordDeriv2 1 3 u x) • stdBasisVec 0 +
          ((lam - Λ 1 (x 1) (coordDeriv 1 u x)) *
            (Λ 3 (x 3) (coordDeriv 3 u x) - Λ 0 (x 0) (coordDeriv 0 u x)) *
            coordDeriv2 0 3 u x) • stdBasisVec 1 +
          ((lam - Λ 3 (x 3) (coordDeriv 3 u x)) *
            (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 1 (x 1) (coordDeriv 1 u x)) *
            coordDeriv2 0 1 u x) • stdBasisVec 3, 0) := by
  rfl

@[simp]
theorem deformedHeavenlyLaxPair_snd (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) :
    (deformedHeavenlyLaxPair Λ u a b).2 = 0 := by
  fin_cases a <;> rfl

/-- Constant-parameter Lax pair for the general heavenly equation. -/
noncomputable def generalHeavenlyLaxPair (lamConst : Fin 4 → ℝ) (u : (Fin 4 → ℝ) → ℝ) :
    Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ) :=
  deformedHeavenlyLaxPair (fun i _ _ ↦ lamConst i) u

theorem generalHeavenlyLaxPair_def (lamConst : Fin 4 → ℝ) (u : (Fin 4 → ℝ) → ℝ) :
    generalHeavenlyLaxPair lamConst u =
      deformedHeavenlyLaxPair (fun i _ _ ↦ lamConst i) u := by
  rfl

@[simp]
theorem generalHeavenlyLaxPair_apply (lamConst : Fin 4 → ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) :
    generalHeavenlyLaxPair lamConst u a b =
      deformedHeavenlyLaxPair (fun i _ _ ↦ lamConst i) u a b := by
  rfl

/-- Bundle-level Lax operator on `(Fin 4 → ℝ) × ℝ` for the deformed general heavenly equation. -/
noncomputable def deformedHeavenlyLaxOperator (Λ : Fin 4 → ℝ → ℝ → ℝ) (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b)
    (b : (Fin 4 → ℝ) × ℝ) : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b :=
  deformedHeavenlyLaxPair Λ (fun y ↦ s (y, b.2)) a b

theorem deformedHeavenlyLaxOperator_def (Λ : Fin 4 → ℝ → ℝ → ℝ) (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b) :
    deformedHeavenlyLaxOperator Λ a s =
      fun b ↦ deformedHeavenlyLaxPair Λ (fun y ↦ s (y, b.2)) a b := by
  rfl

@[simp]
theorem deformedHeavenlyLaxOperator_apply (Λ : Fin 4 → ℝ → ℝ → ℝ) (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b)
    (b : (Fin 4 → ℝ) × ℝ) :
    deformedHeavenlyLaxOperator Λ a s b =
      deformedHeavenlyLaxPair Λ (fun y ↦ s (y, b.2)) a b := by
  rfl

theorem deformedHeavenlyLaxOperator_pullbackBundleSection (Λ : Fin 4 → ℝ → ℝ → ℝ) (a : Fin 2)
    (u : (Fin 4 → ℝ) → ℝ) (b : (Fin 4 → ℝ) × ℝ) :
    deformedHeavenlyLaxOperator Λ a (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u) b =
      deformedHeavenlyLaxPair Λ u a b := by
  have heq : (fun y : Fin 4 → ℝ ↦
      (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u (y, b.2) : ℝ)) = u := by
    ext y; exact pullbackBundleSection_apply Prod.fst u (y, b.2)
  exact congr_arg (fun f ↦ deformedHeavenlyLaxPair Λ f a b) heq

/-- Both generators of the deformed general heavenly Lax pair are germ-local operators on
`(Fin 4 → ℝ) × ℝ`. -/
theorem isLocalLaxOperator_deformedHeavenlyLaxOperator (Λ : Fin 4 → ℝ → ℝ → ℝ) (a : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (deformedHeavenlyLaxOperator Λ a) := by
  rw [isLocalLaxOperator_def]
  intro s₁ s₂ ⟨x, lam⟩ hs
  let g₁ : (Fin 4 → ℝ) → ℝ := fun y ↦ s₁ (y, lam)
  let g₂ : (Fin 4 → ℝ) → ℝ := fun y ↦ s₂ (y, lam)
  have hslice : g₁ =ᶠ[𝓝 x] g₂ :=
    (continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun y : Fin 4 → ℝ ↦ (y, lam)) x).eventually hs
  have hc1 : ∀ i : Fin 4, coordDeriv i g₁ x = coordDeriv i g₂ x :=
    fun i ↦ coordDeriv_congr_nhds i hslice
  have hc2 : ∀ i j : Fin 4, coordDeriv2 i j g₁ x = coordDeriv2 i j g₂ x :=
    fun i j ↦ coordDeriv2_congr_nhds i j hslice
  change deformedHeavenlyLaxPair Λ g₁ a (x, lam) = deformedHeavenlyLaxPair Λ g₂ a (x, lam)
  fin_cases a
  · simp only [Fin.zero_eta, deformedHeavenlyLaxPair_zero_apply, hc1, hc2]
  · simp only [Fin.mk_one, deformedHeavenlyLaxPair_one_apply, hc1, hc2]

/-- Every coordinate function `x ↦ x i` (`i : Fin 4`) satisfies the spectral eigenfunction system
for `deformedHeavenlyLaxPair Λ u` at spectral function `x ↦ Λ i (x i) (coordDeriv i u x)`. -/
theorem isSpectralEigenfunction_coord_deformedHeavenly (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) (i : Fin 4) :
    IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
      (fun x ↦ Λ i (x i) (coordDeriv i u x)) U (fun x ↦ x i) := by
  rw [isSpectralEigenfunction_iff]
  intro x _ a
  rw [fderiv_coord_apply]
  fin_cases i <;> fin_cases a <;> simp [stdBasisVec_def]

/-- The first partial derivative `coordDeriv 0 u` satisfies the spectral eigenfunction system at
`i = 0` automatically. -/
theorem isSpectralEigenfunction_coordDeriv_zero_deformedHeavenly (Λ : Fin 4 → ℝ → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
      (fun x ↦ Λ 0 (x 0) (coordDeriv 0 u x)) U (coordDeriv 0 u) := by
  rw [isSpectralEigenfunction_iff]
  intro x _ a
  rw [fderiv_coordDeriv_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [stdBasisVec_def] <;> ring

/-- For any `C^2` function `u` on an open set `U`, the second partial derivative `coordDeriv 1 u`
satisfies the spectral eigenfunction system at `i = 1` automatically. -/
theorem isSpectralEigenfunction_coordDeriv_one_deformedHeavenly (Λ : Fin 4 → ℝ → ℝ → ℝ)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
      (fun x ↦ Λ 1 (x 1) (coordDeriv 1 u x)) U (coordDeriv 1 u) := by
  rw [isSpectralEigenfunction_iff]
  intro x hx a
  have hs10 : coordDeriv2 1 0 u x = coordDeriv2 0 1 u x :=
    coordDeriv2_comm 1 0 (hu.contDiffAt (hU.mem_nhds hx)) le_rfl
  rw [fderiv_coordDeriv_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [stdBasisVec_def, hs10] <;> ring

/-- At `λ = Λ 2 (x 2) (coordDeriv 2 u x)`, the first deformed Lax operator `L̃_0` annihilates
`coordDeriv 2 u` identically, while `L̃_1` acting on `coordDeriv 2 u` equals
`deformedHeavenlyResidual Λ u x`. -/
theorem fderiv_coordDeriv_two_deformedHeavenlyLaxPair (Λ : Fin 4 → ℝ → ℝ → ℝ)
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (coordDeriv 2 u) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 2 (x 2) (coordDeriv 2 u x))).1 = 0 ∧
      fderiv ℝ (coordDeriv 2 u) x
        (deformedHeavenlyLaxPair Λ u 1 (x, Λ 2 (x 2) (coordDeriv 2 u x))).1 =
        deformedHeavenlyResidual Λ u x := by
  have hs20 : coordDeriv2 2 0 u x = coordDeriv2 0 2 u x := coordDeriv2_comm 2 0 hu le_rfl
  have hs21 : coordDeriv2 2 1 u x = coordDeriv2 1 2 u x := coordDeriv2_comm 2 1 hu le_rfl
  constructor <;> rw [fderiv_coordDeriv_apply, Fin.sum_univ_four] <;>
    simp [stdBasisVec_def, hs20, hs21] <;> ring

/-- At `λ = Λ 3 (x 3) (coordDeriv 3 u x)`, the second deformed Lax operator `L̃_1` annihilates
`coordDeriv 3 u` identically, while `L̃_0` acting on `coordDeriv 3 u` equals
`-deformedHeavenlyResidual Λ u x`. -/
theorem fderiv_coordDeriv_three_deformedHeavenlyLaxPair (Λ : Fin 4 → ℝ → ℝ → ℝ)
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (coordDeriv 3 u) x
        (deformedHeavenlyLaxPair Λ u 1 (x, Λ 3 (x 3) (coordDeriv 3 u x))).1 = 0 ∧
      fderiv ℝ (coordDeriv 3 u) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 3 (x 3) (coordDeriv 3 u x))).1 =
        -deformedHeavenlyResidual Λ u x := by
  have hs30 : coordDeriv2 3 0 u x = coordDeriv2 0 3 u x := coordDeriv2_comm 3 0 hu le_rfl
  have hs31 : coordDeriv2 3 1 u x = coordDeriv2 1 3 u x := coordDeriv2_comm 3 1 hu le_rfl
  have hs32 : coordDeriv2 3 2 u x = coordDeriv2 2 3 u x := coordDeriv2_comm 3 2 hu le_rfl
  have hs20 : coordDeriv2 2 0 u x = coordDeriv2 0 2 u x := coordDeriv2_comm 2 0 hu le_rfl
  constructor <;> rw [fderiv_coordDeriv_apply, Fin.sum_univ_four] <;>
    simp [stdBasisVec_def, hs30, hs31, hs32, hs20] <;> ring

/-- For a `C^2` function `u` on an open set `U`, all four partial derivatives `coordDeriv i u`
(`i : Fin 4`) satisfy the deformed spectral eigenfunction system if and only if `u` solves the
deformed general heavenly equation on `U`. -/
theorem eigenfunction_partials_iff_deformedHeavenly (Λ : Fin 4 → ℝ → ℝ → ℝ)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    (∀ i : Fin 4, IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
      (fun x ↦ Λ i (x i) (coordDeriv i u x)) U (coordDeriv i u)) ↔
      IsDeformedHeavenlySolutionOn Λ U u := by
  constructor
  · intro heig x hx
    have h2 := (isSpectralEigenfunction_iff _ _ _ _).mp (heig 2) x hx 1
    rwa [(fderiv_coordDeriv_two_deformedHeavenlyLaxPair Λ (hu.contDiffAt (hU.mem_nhds hx))).2]
      at h2
  · intro hsol i
    fin_cases i
    · exact isSpectralEigenfunction_coordDeriv_zero_deformedHeavenly Λ U u
    · exact isSpectralEigenfunction_coordDeriv_one_deformedHeavenly Λ hU hu
    · rw [isSpectralEigenfunction_iff]
      intro x hx a
      have h2 := fderiv_coordDeriv_two_deformedHeavenlyLaxPair Λ (hu.contDiffAt (hU.mem_nhds hx))
      fin_cases a
      · exact h2.1
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [h2.2, hsol x hx]
    · rw [isSpectralEigenfunction_iff]
      intro x hx a
      have h3 :=
        fderiv_coordDeriv_three_deformedHeavenlyLaxPair Λ (hu.contDiffAt (hU.mem_nhds hx))
      fin_cases a
      · simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [h3.2, hsol x hx, neg_zero]
      · exact h3.1

/-- Lax pair reconstruction theorem: any affine-linear-in-`λ` spatial Lax pair `(M₀, M₁)` with
normalized `∂_3` and `∂_4` coefficients (`l_0 ≠ l_1`, `u_{01} ≠ 0`) that annihilates `x ↦ x i`
and `coordDeriv i u` at `λ = l_i` for `i = 0, 1, 2, 3` coincides with
`deformedHeavenlyLaxPair Λ u` and forces `deformedHeavenlyResidual Λ u x = 0`. -/
theorem deformedHeavenlyLaxPair_unique_of_eigenfunctions (Λ : Fin 4 → ℝ → ℝ → ℝ)
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : ContDiffAt ℝ 2 u x)
    {M₀ M₁ : ℝ → Fin 4 → ℝ}
    (hM₀_aff : ∃ α β : Fin 4 → ℝ, ∀ lam : ℝ, M₀ lam = fun j ↦ α j * lam + β j)
    (hM₁_aff : ∃ γ δ : Fin 4 → ℝ, ∀ lam : ℝ, M₁ lam = fun j ↦ γ j * lam + δ j)
    (hM₀_3 : ∀ lam : ℝ, M₀ lam 3 = 0)
    (hM₁_2 : ∀ lam : ℝ, M₁ lam 2 = 0)
    (hM₀_2 : ∀ lam : ℝ, M₀ lam 2 =
      (lam - Λ 2 (x 2) (coordDeriv 2 u x)) *
        (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 1 (x 1) (coordDeriv 1 u x)) *
        coordDeriv2 0 1 u x)
    (hM₁_3 : ∀ lam : ℝ, M₁ lam 3 =
      (lam - Λ 3 (x 3) (coordDeriv 3 u x)) *
        (Λ 0 (x 0) (coordDeriv 0 u x) - Λ 1 (x 1) (coordDeriv 1 u x)) *
        coordDeriv2 0 1 u x)
    (hl01 : Λ 0 (x 0) (coordDeriv 0 u x) ≠ Λ 1 (x 1) (coordDeriv 1 u x))
    (hu01 : coordDeriv2 0 1 u x ≠ 0)
    (heig_x : ∀ i : Fin 4,
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ y i) x (M₀ (Λ i (x i) (coordDeriv i u x))) = 0 ∧
        fderiv ℝ (fun y : Fin 4 → ℝ ↦ y i) x (M₁ (Λ i (x i) (coordDeriv i u x))) = 0)
    (heig_u : ∀ i : Fin 4,
      fderiv ℝ (coordDeriv i u) x (M₀ (Λ i (x i) (coordDeriv i u x))) = 0 ∧
        fderiv ℝ (coordDeriv i u) x (M₁ (Λ i (x i) (coordDeriv i u x))) = 0) :
    (∀ lam : ℝ, M₀ lam = (deformedHeavenlyLaxPair Λ u 0 (x, lam)).1) ∧
      (∀ lam : ℝ, M₁ lam = (deformedHeavenlyLaxPair Λ u 1 (x, lam)).1) ∧
      deformedHeavenlyResidual Λ u x = 0 := by
  let l : Fin 4 → ℝ := fun i ↦ Λ i (x i) (coordDeriv i u x)
  have hnz01 : (l 0 - l 1) * coordDeriv2 0 1 u x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hl01) hu01
  have hnz10 : (l 1 - l 0) * coordDeriv2 0 1 u x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hl01.symm) hu01
  have hs10 : coordDeriv2 1 0 u x = coordDeriv2 0 1 u x := coordDeriv2_comm 1 0 hu le_rfl
  obtain ⟨α, β, hαβ'⟩ := hM₀_aff
  obtain ⟨γ, δ, hγδ'⟩ := hM₁_aff
  have hαβ : ∀ lam j, M₀ lam j = α j * lam + β j := fun lam j ↦ congr_fun (hαβ' lam) j
  have hγδ : ∀ lam j, M₁ lam j = γ j * lam + δ j := fun lam j ↦ congr_fun (hγδ' lam) j
  have hM₀_0_root : M₀ (l 0) 0 = 0 := by simpa [fderiv_coord_apply] using (heig_x 0).1
  have hM₀_1_root : M₀ (l 1) 1 = 0 := by simpa [fderiv_coord_apply] using (heig_x 1).1
  have hM₁_0_root : M₁ (l 0) 0 = 0 := by simpa [fderiv_coord_apply] using (heig_x 0).2
  have hM₁_1_root : M₁ (l 1) 1 = 0 := by simpa [fderiv_coord_apply] using (heig_x 1).2
  have hβ0 : β 0 = -α 0 * l 0 := by linarith [hαβ (l 0) 0, hM₀_0_root]
  have hβ1 : β 1 = -α 1 * l 1 := by linarith [hαβ (l 1) 1, hM₀_1_root]
  have hδ0 : δ 0 = -γ 0 * l 0 := by linarith [hγδ (l 0) 0, hM₁_0_root]
  have hδ1 : δ 1 = -γ 1 * l 1 := by linarith [hγδ (l 1) 1, hM₁_1_root]
  have hα1 : α 1 = (l 2 - l 0) * coordDeriv2 0 2 u x := by
    have he := (heig_u 0).1
    rw [fderiv_coordDeriv_apply, Fin.sum_univ_four, hM₀_0_root, hαβ, hβ1, hM₀_2, hM₀_3] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp [l] at he ⊢; linarith)).resolve_left hnz01)
  have hα0 : α 0 = (l 1 - l 2) * coordDeriv2 1 2 u x := by
    have he := (heig_u 1).1
    rw [fderiv_coordDeriv_apply, Fin.sum_univ_four, hM₀_1_root, hαβ, hβ0, hM₀_2, hM₀_3, hs10]
      at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp [l] at he ⊢; linarith)).resolve_left hnz10)
  have hγ1 : γ 1 = (l 3 - l 0) * coordDeriv2 0 3 u x := by
    have he := (heig_u 0).2
    rw [fderiv_coordDeriv_apply, Fin.sum_univ_four, hM₁_0_root, hγδ, hδ1, hM₁_2, hM₁_3] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp [l] at he ⊢; linarith)).resolve_left hnz01)
  have hγ0 : γ 0 = (l 1 - l 3) * coordDeriv2 1 3 u x := by
    have he := (heig_u 1).2
    rw [fderiv_coordDeriv_apply, Fin.sum_univ_four, hM₁_1_root, hγδ, hδ0, hM₁_2, hM₁_3, hs10]
      at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp [l] at he ⊢; linarith)).resolve_left hnz10)
  have hM₀_eq : ∀ lam : ℝ, M₀ lam = (deformedHeavenlyLaxPair Λ u 0 (x, lam)).1 := by
    intro lam; ext j; fin_cases j
    · simp only [Fin.zero_eta]; rw [hαβ, hβ0, hα0]; simp [l, stdBasisVec_def]; ring
    · simp only [Fin.mk_one]; rw [hαβ, hβ1, hα1]; simp [l, stdBasisVec_def]; ring
    · simp only [Fin.reduceFinMk]; rw [hM₀_2 lam]; simp [stdBasisVec_def]
    · simp only [Fin.reduceFinMk]; rw [hM₀_3 lam]; simp [stdBasisVec_def]
  have hM₁_eq : ∀ lam : ℝ, M₁ lam = (deformedHeavenlyLaxPair Λ u 1 (x, lam)).1 := by
    intro lam; ext j; fin_cases j
    · simp only [Fin.zero_eta]; rw [hγδ, hδ0, hγ0]; simp [l, stdBasisVec_def]; ring
    · simp only [Fin.mk_one]; rw [hγδ, hδ1, hγ1]; simp [l, stdBasisVec_def]; ring
    · simp only [Fin.reduceFinMk]; rw [hM₁_2 lam]; simp [stdBasisVec_def]
    · simp only [Fin.reduceFinMk]; rw [hM₁_3 lam]; simp [stdBasisVec_def]
  have hres : deformedHeavenlyResidual Λ u x = 0 := by
    have he2 := (heig_u 2).2
    rwa [hM₁_eq, (fderiv_coordDeriv_two_deformedHeavenlyLaxPair Λ hu).2] at he2
  exact ⟨hM₀_eq, hM₁_eq, hres⟩

/-- Differentiability at `x` of the composed spectral evaluation
`y ↦ Λ i (y i) (coordDeriv i u y)` when `Λ i` is differentiable at `(x i, coordDeriv i u x)`
and `u` is `C^2` at `x`. -/
theorem differentiableAt_spectralEval {Λ : Fin 4 → ℝ → ℝ → ℝ}
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (i : Fin 4)
    (hΛ : DifferentiableAt ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x))
    (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Λ i (y i) (coordDeriv i u y)) x := by
  change DifferentiableAt ℝ
    (Function.uncurry (Λ i) ∘ fun y : Fin 4 → ℝ ↦ (y i, coordDeriv i u y)) x
  exact hΛ.comp x ((coordProj i).differentiableAt.prodMk (differentiableAt_coordDeriv i hu))

/-- Partial derivative along `k ≠ i` of `y ↦ Λ i (y i) (coordDeriv i u y)` at `x`, via the chain
rule through the second argument `coordDeriv i u`. -/
theorem coordDeriv_spectralEval_of_ne {Λ : Fin 4 → ℝ → ℝ → ℝ}
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {k i : Fin 4} (hk : k ≠ i)
    (hΛ : DifferentiableAt ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x))
    (hu : ContDiffAt ℝ 2 u x) :
    coordDeriv k (fun y : Fin 4 → ℝ ↦ Λ i (y i) (coordDeriv i u y)) x =
      fderiv ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x) (0, 1) *
        coordDeriv2 i k u x := by
  have hγ : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (y i, coordDeriv i u y))
      ((coordProj i).prod (fderiv ℝ (coordDeriv i u) x)) x :=
    (coordProj i).hasFDerivAt.prodMk (differentiableAt_coordDeriv i hu).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Λ i (y i) (coordDeriv i u y))
      ((fderiv ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x)).comp
        ((coordProj i).prod (fderiv ℝ (coordDeriv i u) x))) x := by
    simpa [Function.comp_def, Function.uncurry] using hΛ.hasFDerivAt.comp x hγ
  rw [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  have hp0 : (coordProj i) (stdBasisVec k) = 0 := stdBasisVec_apply_ne hk.symm
  have hp1 : fderiv ℝ (coordDeriv i u) x (stdBasisVec k) = coordDeriv2 i k u x := by
    rw [coordDeriv2_def, coordDeriv_def]
  rw [hp0, hp1]
  have hsmul : ((0 : ℝ), coordDeriv2 i k u x) = coordDeriv2 i k u x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsmul, map_smul, smul_eq_mul]; ring

/-- Leibniz expansion of `coordDeriv k` on a Lax-coefficient product `(lam - f) * (g - h) * w`. -/
theorem coordDeriv_laxTerm (k : Fin 4) (lam : ℝ)
    {f g h w : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (hw : DifferentiableAt ℝ w x) :
    coordDeriv k (fun y ↦ (lam - f y) * (g y - h y) * w y) x =
      (-coordDeriv k f x) * (g x - h x) * w x +
        (lam - f x) * (coordDeriv k g x - coordDeriv k h x) * w x +
        (lam - f x) * (g x - h x) * coordDeriv k w x := by
  have h1 := (differentiableAt_const lam).fun_sub hf
  have h2 := hg.fun_sub hh
  rw [coordDeriv_mul k (h1.fun_mul h2) hw, coordDeriv_mul k h1 h2,
    coordDeriv_sub k (differentiableAt_const lam) hf, coordDeriv_const, coordDeriv_sub k hg hh]
  ring

/-- Leibniz expansion of `coordDeriv k` on a residual product
`(f₁ - f₂) * (g₁ - g₂) * w₁ * w₂`. -/
theorem coordDeriv_resTerm (k : Fin 4)
    {f₁ f₂ g₁ g₂ w₁ w₂ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x)
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) :
    coordDeriv k (fun y ↦ (f₁ y - f₂ y) * (g₁ y - g₂ y) * w₁ y * w₂ y) x =
      (coordDeriv k f₁ x - coordDeriv k f₂ x) * (g₁ x - g₂ x) * w₁ x * w₂ x +
        (f₁ x - f₂ x) * (coordDeriv k g₁ x - coordDeriv k g₂ x) * w₁ x * w₂ x +
        (f₁ x - f₂ x) * (g₁ x - g₂ x) * coordDeriv k w₁ x * w₂ x +
        (f₁ x - f₂ x) * (g₁ x - g₂ x) * w₁ x * coordDeriv k w₂ x := by
  have h1 := hf₁.fun_sub hf₂
  have h2 := hg₁.fun_sub hg₂
  rw [coordDeriv_mul k ((h1.fun_mul h2).fun_mul hw₁) hw₂, coordDeriv_mul k (h1.fun_mul h2) hw₁,
    coordDeriv_mul k h1 h2, coordDeriv_sub k hf₁ hf₂, coordDeriv_sub k hg₁ hg₂]
  ring

/-- Differentiability of the deformed general heavenly Lax generator
`deformedHeavenlyLaxPair Λ u a` at `(x, lam)` when `u` is `C^3` at `x` and each `Λ i` is
differentiable at `(x i, coordDeriv i u x)`. -/
theorem differentiableAt_deformedHeavenlyLaxPair {Λ : Fin 4 → ℝ → ℝ → ℝ}
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 3 u x)
    (hΛ : ∀ i : Fin 4, DifferentiableAt ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x))
    (a : Fin 2) (lam : ℝ) :
    DifferentiableAt ℝ (deformedHeavenlyLaxPair Λ u a) (x, lam) := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hl : ∀ i : Fin 4, DifferentiableAt ℝ
      (fun b : (Fin 4 → ℝ) × ℝ ↦ Λ i (b.1 i) (coordDeriv i u b.1)) (x, lam) :=
    fun i ↦ DifferentiableAt.comp (x, lam) (differentiableAt_spectralEval i (hΛ i) hu2)
      differentiableAt_fst
  have hd2 : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦ coordDeriv2 i j u b.1) (x, lam) :=
    fun i j ↦ DifferentiableAt.comp (x, lam) (differentiableAt_coordDeriv2 i j hu)
      differentiableAt_fst
  have hterm : ∀ (i j k p q : Fin 4) (v : Fin 4 → ℝ),
      DifferentiableAt ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦
        ((b.2 - Λ i (b.1 i) (coordDeriv i u b.1)) *
          (Λ j (b.1 j) (coordDeriv j u b.1) - Λ k (b.1 k) (coordDeriv k u b.1)) *
          coordDeriv2 p q u b.1) • v) (x, lam) :=
    fun i j k p q v ↦
      (((differentiableAt_snd.fun_sub (hl i)).fun_mul ((hl j).fun_sub (hl k))).fun_mul
        (hd2 p q)).smul_const v
  fin_cases a
  · exact (((hterm 0 1 2 1 2 _).add (hterm 1 2 0 0 2 _)).add (hterm 2 0 1 0 1 _)).prodMk
      (differentiableAt_const (0 : ℝ))
  · exact (((hterm 0 1 3 1 3 _).add (hterm 1 3 0 0 3 _)).add (hterm 3 0 1 0 1 _)).prodMk
      (differentiableAt_const (0 : ℝ))

end DeformedHeavenly

/-! ### Kruglikov–Morozov and Panasyuk–Szereszewski reductions and spectral-index note -/

section Specializations

/-- The Kruglikov–Morozov rational spectral factor
`Q(x^4, u_4) = ((λ_1 - λ_3)(λ_2 - λ_4(x^4, u_4))) / ((λ_2 - λ_3)(λ_1 - λ_4(x^4, u_4)))`
arising when `λ_1, λ_2, λ_3` are constant and only `λ_4` depends on `(x^4, u_4)`. -/
noncomputable def kruglikovMorozovQ (lam₁ lam₂ lam₃ : ℝ) (lam₄ : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  (lam₁ - lam₃) * (lam₂ - lam₄ t p) / ((lam₂ - lam₃) * (lam₁ - lam₄ t p))

theorem kruglikovMorozovQ_def (lam₁ lam₂ lam₃ : ℝ) (lam₄ : ℝ → ℝ → ℝ) :
    kruglikovMorozovQ lam₁ lam₂ lam₃ lam₄ =
      fun t p ↦ (lam₁ - lam₃) * (lam₂ - lam₄ t p) / ((lam₂ - lam₃) * (lam₁ - lam₄ t p)) := by
  rfl

@[simp]
theorem kruglikovMorozovQ_apply (lam₁ lam₂ lam₃ : ℝ) (lam₄ : ℝ → ℝ → ℝ) (t p : ℝ) :
    kruglikovMorozovQ lam₁ lam₂ lam₃ lam₄ t p =
      (lam₁ - lam₃) * (lam₂ - lam₄ t p) / ((lam₂ - lam₃) * (lam₁ - lam₄ t p)) := by
  rfl

/-- Reduction of `deformedHeavenlyResidual` to the Kruglikov–Morozov `Q`-equation when
`λ_2 ≠ λ_3` and `λ_1 ≠ λ_4(x^4, u_4)`. -/
theorem deformedHeavenlyResidual_kruglikovMorozov_eq_zero_iff
    {lam₁ lam₂ lam₃ : ℝ} {lam₄ : ℝ → ℝ → ℝ} {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h23 : lam₂ ≠ lam₃) (h14 : lam₁ ≠ lam₄ (x 3) (coordDeriv 3 u x)) :
    deformedHeavenlyResidual ![fun _ _ ↦ lam₁, fun _ _ ↦ lam₂, fun _ _ ↦ lam₃, lam₄] u x = 0 ↔
      (1 - kruglikovMorozovQ lam₁ lam₂ lam₃ lam₄ (x 3) (coordDeriv 3 u x)) *
          coordDeriv2 0 1 u x * coordDeriv2 2 3 u x -
        coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
        kruglikovMorozovQ lam₁ lam₂ lam₃ lam₄ (x 3) (coordDeriv 3 u x) *
          coordDeriv2 2 0 u x * coordDeriv2 1 3 u x = 0 := by
  have hden23 : lam₂ - lam₃ ≠ 0 := sub_ne_zero.mpr h23
  have hden14 : lam₁ - lam₄ (x 3) (coordDeriv 3 u x) ≠ 0 := sub_ne_zero.mpr h14
  simp only [deformedHeavenlyResidual_apply, kruglikovMorozovQ_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h; field_simp [hden23, hden14]; linarith
  · intro h; field_simp [hden23, hden14] at h; linarith

/-- The Panasyuk–Szereszewski Nijenhuis specialization `λ_i = μ_i(x^i)` (independent of `u_i`)
of `deformedHeavenlyResidual`. -/
noncomputable def panasyukSzereszewskiResidual (μ : Fin 4 → ℝ → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deformedHeavenlyResidual (fun i t _ ↦ μ i t) u x

theorem panasyukSzereszewskiResidual_def (μ : Fin 4 → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ) :
    panasyukSzereszewskiResidual μ u = deformedHeavenlyResidual (fun i t _ ↦ μ i t) u := by
  rfl

@[simp]
theorem panasyukSzereszewskiResidual_apply (μ : Fin 4 → ℝ → ℝ)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    panasyukSzereszewskiResidual μ u x =
      (μ 0 (x 0) - μ 1 (x 1)) * (μ 2 (x 2) - μ 3 (x 3)) *
          coordDeriv2 0 1 u x * coordDeriv2 2 3 u x +
        (μ 1 (x 1) - μ 2 (x 2)) * (μ 0 (x 0) - μ 3 (x 3)) *
          coordDeriv2 1 2 u x * coordDeriv2 0 3 u x +
        (μ 2 (x 2) - μ 0 (x 0)) * (μ 1 (x 1) - μ 3 (x 3)) *
          coordDeriv2 2 0 u x * coordDeriv2 1 3 u x := by
  rfl

/-- Solution predicate on `U ⊆ (Fin 4 → ℝ)` for the Panasyuk–Szereszewski equation. -/
def IsPanasyukSzereszewskiSolutionOn (μ : Fin 4 → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) : Prop :=
  IsDeformedHeavenlySolutionOn (fun i t _ ↦ μ i t) U u

theorem isPanasyukSzereszewskiSolutionOn_def (μ : Fin 4 → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsPanasyukSzereszewskiSolutionOn μ U u ↔
      IsDeformedHeavenlySolutionOn (fun i t _ ↦ μ i t) U u := by
  rfl

@[simp]
theorem isPanasyukSzereszewskiSolutionOn_iff (μ : Fin 4 → ℝ → ℝ)
    (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsPanasyukSzereszewskiSolutionOn μ U u ↔
      ∀ x ∈ U, panasyukSzereszewskiResidual μ u x = 0 := by
  rfl

/-- Nijenhuis point-transformation identity for the Panasyuk–Szereszewski equation: pulling
back `v` along `y ↦ (μ 0 (y 0), ..., μ 3 (y 3))` multiplies `panasyukSzereszewskiResidual` by
`μ 0' * μ 1' * μ 2' * μ 3'`, reducing `μ` to the identity coordinates `λ_i = x^i`. -/
theorem panasyukSzereszewskiResidual_comp_diag {μ : Fin 4 → ℝ → ℝ} {v : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hv : ContDiffAt ℝ 2 v (fun m ↦ μ m (x m)))
    (hμ : ∀ m : Fin 4, ContDiffAt ℝ 2 (μ m) (x m)) :
    panasyukSzereszewskiResidual μ (fun y ↦ v (fun m ↦ μ m (y m))) x =
      deriv (μ 0) (x 0) * deriv (μ 1) (x 1) * deriv (μ 2) (x 2) * deriv (μ 3) (x 3) *
        panasyukSzereszewskiResidual (fun _ t ↦ t) v (fun m ↦ μ m (x m)) := by
  let Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y m ↦ μ m (y m)
  have hΦ_cd : ContDiffAt ℝ 2 Φ x :=
    contDiffAt_pi.mpr fun m ↦ (hμ m).comp x (coordProj m).contDiff.contDiffAt
  have hΦ_fd : ∀ y : Fin 4 → ℝ, (∀ m, DifferentiableAt ℝ (μ m) (y m)) →
      HasFDerivAt Φ (ContinuousLinearMap.pi fun m ↦ deriv (μ m) (y m) • coordProj m) y :=
    fun y hy ↦ hasFDerivAt_pi.mpr fun m ↦
      (hy m).hasDerivAt.comp_hasFDerivAt y (coordProj m).hasFDerivAt
  have hcd1 : ∀ (w : (Fin 4 → ℝ) → ℝ) (a : Fin 4) (y : Fin 4 → ℝ), DifferentiableAt ℝ w (Φ y) →
      (∀ m, DifferentiableAt ℝ (μ m) (y m)) →
      coordDeriv a (w ∘ Φ) y = deriv (μ a) (y a) * coordDeriv a w (Φ y) := fun w a y hwy hμy ↦ by
    rw [coordDeriv_of_hasFDerivAt a (hwy.hasFDerivAt.comp y (hΦ_fd y hμy))]
    have hvec :
        (ContinuousLinearMap.pi fun m ↦ deriv (μ m) (y m) • coordProj m) (stdBasisVec a) =
          deriv (μ a) (y a) • stdBasisVec a := by
      ext m
      simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hma : m = a
      · subst hma; simp
      · simp [stdBasisVec_apply_ne hma]
    rw [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, coordDeriv_def]
  have hv_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v (Φ y) :=
    hΦ_cd.continuousAt.eventually (hv.eventually (by simp))
  have hμ_ev : ∀ m, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (μ m) (y m) := fun m ↦
    (coordProj m).continuous.continuousAt.eventually ((hμ m).eventually (by simp))
  have hμ_diff : ∀ m, DifferentiableAt ℝ (μ m) (x m) :=
    fun m ↦ (hμ m).differentiableAt two_ne_zero
  have hcd2 : ∀ a b : Fin 4, a ≠ b →
      coordDeriv2 a b (v ∘ Φ) x =
        deriv (μ a) (x a) * deriv (μ b) (x b) * coordDeriv2 a b v (Φ x) := fun a b hab ↦ by
    have hev : coordDeriv a (v ∘ Φ) =ᶠ[𝓝 x] fun y ↦ deriv (μ a) (y a) * coordDeriv a v (Φ y) := by
      filter_upwards [hv_ev, Filter.eventually_all.mpr hμ_ev] with y hvy hμy using
        hcd1 v a y (hvy.differentiableAt two_ne_zero)
          (fun m ↦ (hμy m).differentiableAt two_ne_zero)
    have hdμa : DifferentiableAt ℝ (deriv (μ a)) (x a) := by
      have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ fderiv ℝ (μ a) t (1 : ℝ)) (x a) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x a)
          ((hμ a).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      simpa only [fderiv_apply_one_eq_deriv] using h1.differentiableAt one_ne_zero
    have hdva : DifferentiableAt ℝ (coordDeriv a v) (Φ x) := differentiableAt_coordDeriv a hv
    have hΦ_diff : DifferentiableAt ℝ (fun y ↦ coordDeriv a v (Φ y)) x :=
      hdva.comp x (hΦ_fd x hμ_diff).differentiableAt
    rw [coordDeriv2_def, coordDeriv_congr_nhds b hev,
      coordDeriv_mul b (differentiableAt_comp_coord a hdμa) hΦ_diff,
      coordDeriv_comp_coord b a hdμa, ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
      zero_mul, zero_add]
    change deriv (μ a) (x a) * coordDeriv b ((coordDeriv a v) ∘ Φ) x = _
    rw [hcd1 (coordDeriv a v) b x hdva hμ_diff, ← coordDeriv2_def]; ring
  change panasyukSzereszewskiResidual μ (v ∘ Φ) x = _
  rw [panasyukSzereszewskiResidual_apply, panasyukSzereszewskiResidual_apply,
    hcd2 0 1 (by decide), hcd2 2 3 (by decide), hcd2 1 2 (by decide),
    hcd2 0 3 (by decide), hcd2 2 0 (by decide), hcd2 1 3 (by decide)]
  dsimp only [Φ]
  ring

/-- Counterexample to the printed spectral evaluation `λ_i(x^1, φ^i)` (using `x^1` in place of
`x^i` in both spectral eigenfunction equations): for `Λ = (-1, x^2, 1, 2)`,
`u(x) = x^1 x^2 + x^1 x^3 + x^2 x^3`, and `x = (0, 1, 0, 0)`, `u` is a smooth global solution of
the deformed general heavenly equation satisfying the repaired `λ_i(x^i, u_i)` spectral
eigenfunction system for all `i : Fin 4`, whereas at `i = 1` the printed `λ_1(x^1, ·)` system
fails for both `φ^1 = u_1` (yielding `2 ≠ 0`) and `φ^1 = x^2` (yielding `-2 ≠ 0`). -/
theorem printed_deformedHeavenly_eigen_counterexample :
    let Λ : Fin 4 → ℝ → ℝ → ℝ := ![fun _ _ ↦ -1, fun t _ ↦ t, fun _ _ ↦ 1, fun _ _ ↦ 2]
    let u : (Fin 4 → ℝ) → ℝ := fun y ↦ y 0 * y 1 + y 0 * y 2 + y 1 * y 2
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    ContDiff ℝ ∞ u ∧
      (∀ i : Fin 4, ContDiff ℝ ∞ (Function.uncurry (Λ i))) ∧
      IsDeformedHeavenlySolutionOn Λ Set.univ u ∧
      (∀ i : Fin 4, IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
        (fun y ↦ Λ i (y i) (coordDeriv i u y)) Set.univ (coordDeriv i u)) ∧
      ¬ IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
          (fun y ↦ Λ 1 (y 0) (coordDeriv 1 u y)) Set.univ (coordDeriv 1 u) ∧
      fderiv ℝ (coordDeriv 1 u) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 1 (x 0) (coordDeriv 1 u x))).1 = 2 ∧
      ¬ IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
          (fun y ↦ Λ 1 (y 0) (y 1)) Set.univ (fun y ↦ y 1) ∧
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 1 (x 0) (x 1))).1 = -2 := by
  intro Λ u x
  have hu : ContDiff ℝ ∞ u := by dsimp [u]; fun_prop
  have hΛ : ∀ i : Fin 4, ContDiff ℝ ∞ (Function.uncurry (Λ i)) := fun i ↦ by
    fin_cases i <;> { dsimp [Λ, Function.uncurry]; fun_prop }
  have hd : ∀ i : Fin 4, Differentiable ℝ (fun y : Fin 4 → ℝ ↦ y i) := fun i ↦
    (coordProj i).differentiable
  have hdu : ∀ k : Fin 4, coordDeriv k u =
      fun y ↦ stdBasisVec k 0 * y 1 + y 0 * stdBasisVec k 1 +
        (stdBasisVec k 0 * y 2 + y 0 * stdBasisVec k 2) +
        (stdBasisVec k 1 * y 2 + y 1 * stdBasisVec k 2) := fun k ↦ by
    ext y
    have h01 := (hd 0 y).fun_mul (hd 1 y)
    have h02 := (hd 0 y).fun_mul (hd 2 y)
    have h12 := (hd 1 y).fun_mul (hd 2 y)
    rw [coordDeriv_add k (h01.fun_add h02) h12, coordDeriv_add k h01 h02,
      coordDeriv_mul k (hd 0 y) (hd 1 y), coordDeriv_mul k (hd 0 y) (hd 2 y),
      coordDeriv_mul k (hd 1 y) (hd 2 y)]
    simp only [coordDeriv_id_apply]
  have hu0 : coordDeriv 0 u = fun y ↦ y 1 + y 2 := by ext y; simp [hdu 0, stdBasisVec_def]
  have hu1 : coordDeriv 1 u = fun y ↦ y 0 + y 2 := by ext y; simp [hdu 1, stdBasisVec_def]
  have hu2 : coordDeriv 2 u = fun y ↦ y 0 + y 1 := by ext y; simp [hdu 2, stdBasisVec_def]
  have hu2_val : ∀ (k i j : Fin 4) (y : Fin 4 → ℝ),
      coordDeriv k (fun z : Fin 4 → ℝ ↦ z i + z j) y = stdBasisVec k i + stdBasisVec k j :=
    fun k i j y ↦ by
      rw [coordDeriv_add k (hd i y) (hd j y), coordDeriv_id_apply, coordDeriv_id_apply]
  have hu01 : ∀ y, coordDeriv2 0 1 u y = 1 := fun y ↦ by
    rw [coordDeriv2_def, hu0, hu2_val]; simp [stdBasisVec_def]
  have hu02 : ∀ y, coordDeriv2 0 2 u y = 1 := fun y ↦ by
    rw [coordDeriv2_def, hu0, hu2_val]; simp [stdBasisVec_def]
  have hu12 : ∀ y, coordDeriv2 1 2 u y = 1 := fun y ↦ by
    rw [coordDeriv2_def, hu1, hu2_val]; simp [stdBasisVec_def]
  have hu03 : ∀ y, coordDeriv2 0 3 u y = 0 := fun y ↦ by
    rw [coordDeriv2_def, hu0, hu2_val]; simp [stdBasisVec_def]
  have hu13 : ∀ y, coordDeriv2 1 3 u y = 0 := fun y ↦ by
    rw [coordDeriv2_def, hu1, hu2_val]; simp [stdBasisVec_def]
  have hu23 : ∀ y, coordDeriv2 2 3 u y = 0 := fun y ↦ by
    rw [coordDeriv2_def, hu2, hu2_val]; simp [stdBasisVec_def]
  have hsol : IsDeformedHeavenlySolutionOn Λ Set.univ u := by
    intro y _; rw [deformedHeavenlyResidual_apply, hu23 y, hu03 y, hu13 y]; ring
  have heig : ∀ i : Fin 4, IsSpectralEigenfunction (deformedHeavenlyLaxPair Λ u)
      (fun y ↦ Λ i (y i) (coordDeriv i u y)) Set.univ (coordDeriv i u) :=
    (eigenfunction_partials_iff_deformedHeavenly Λ isOpen_univ
      (hu.contDiffOn.of_le (by simp))).mpr hsol
  have hv_u1 :
      fderiv ℝ (coordDeriv 1 u) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 1 (x 0) (coordDeriv 1 u x))).1 = 2 := by
    rw [fderiv_coordDeriv_apply, Fin.sum_univ_four]
    have h10 : coordDeriv2 1 0 u x = 1 := by
      rw [coordDeriv2_def, hu1, hu2_val]; simp [stdBasisVec_def]
    have h11 : coordDeriv2 1 1 u x = 0 := by
      rw [coordDeriv2_def, hu1, hu2_val]; simp [stdBasisVec_def]
    simp [Λ, x, h10, h11, hu12 x, hu13 x, hu02 x, hu01 x, stdBasisVec_def]
    norm_num
  have hv_x1 :
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1) x
        (deformedHeavenlyLaxPair Λ u 0 (x, Λ 1 (x 0) (x 1))).1 = -2 := by
    rw [fderiv_coord_apply]
    simp [Λ, x, hu12 x, hu02 x, hu01 x, stdBasisVec_def]
    norm_num
  refine ⟨hu, hΛ, hsol, heig, ?_, hv_u1, ?_, hv_x1⟩
  · intro h
    have h0 := (isSpectralEigenfunction_iff _ _ _ _).mp h x (Set.mem_univ x) 0
    rw [hv_u1] at h0
    norm_num at h0
  · intro h
    have h0 := (isSpectralEigenfunction_iff _ _ _ _).mp h x (Set.mem_univ x) 0
    rw [hv_x1] at h0
    norm_num at h0

end Specializations

end Papers.arxiv_2212_11013
