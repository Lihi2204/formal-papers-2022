module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04442.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Constants and the Total Divergence Theorem for Scalar Field Theories

Formalizes one-parameter families of perturbed fields, the fundamental variational identity,
nonlocal constants on compact smooth-boundary domains (via the outward Gauss-Green divergence
theorem) and on 1D intervals (recovering the Gorni-Zampieri nonlocal constant of motion), the
total divergence condition, and the derivation of locally conserved currents.

## Main declarations

* `Papers.arxiv_2208_04442.IsPerturbedFieldAt`, `Papers.arxiv_2208_04442.IsPerturbedFieldOn`
* `Papers.arxiv_2208_04442.variationDeriv`, `Papers.arxiv_2208_04442.lagrangianVariationDeriv`
* `Papers.arxiv_2208_04442.spacetimeShiftFamily`, `Papers.arxiv_2208_04442.internalShiftFamily`
* `Papers.arxiv_2208_04442.lagrangianVariationDeriv_eq_divVec_add_eulerLagrange`
* `Papers.arxiv_2208_04442.nonlocalConstant`,
  `Papers.arxiv_2208_04442.nonlocalConstant_eq_zero`
* `Papers.arxiv_2208_04442.nonlocalConstant1D`,
  `Papers.arxiv_2208_04442.nonlocalConstant1D_const`
* `Papers.arxiv_2208_04442.SatisfiesTotalDivAt`, `Papers.arxiv_2208_04442.SatisfiesTotalDivOn`
* `Papers.arxiv_2208_04442.noetherNonlocalCurrent`
* `Papers.arxiv_2208_04442.isConservedCurrentOn_of_totalDiv`

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`):
  - Definition `\ref{defin:family}` (`IsPerturbedFieldAt`, `IsPerturbedFieldOn`)
  - Theorem `\ref{teo:nonloconst}`, equations `\eqref{eq:nonloconst}`, `\eqref{eq:manip}`,
    `\eqref{eq:nonlocGZ}` (`lagrangianVariationDeriv_eq_divVec_add_eulerLagrange`,
    `nonlocalConstant_eq_zero`, `nonlocalConstant1D_const`)
  - Definition `\ref{def:totdiv}`, equation `\eqref{eq:totdiv}` (`SatisfiesTotalDivAt`,
    `SatisfiesTotalDivOn`)
  - Theorem `\ref{teo:NNN}`, equation `\eqref{eq:jtotdiv}` (`noetherNonlocalCurrent`,
    `isConservedCurrentOn_of_totalDiv`, `surfaceIntegral_noetherNonlocalCurrent_eq_zero`)

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2208_04442

/-! ### One-Parameter Families of Perturbed Fields -/

section PerturbedFields

variable {D : ℕ}

/-- Pointwise smoothness and base-field matching for a one-parameter family of perturbed fields
`(ε, x) ↦ Φ ε x` associated to `φ` near `x`. -/
def IsPerturbedFieldAt (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x) ∧ ∀ᶠ y in 𝓝 x, Φ 0 y = φ y

theorem isPerturbedFieldAt_def (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    IsPerturbedFieldAt φ Φ x =
      (ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x) ∧ ∀ᶠ y in 𝓝 x, Φ 0 y = φ y) := by
  rw [IsPerturbedFieldAt]

@[simp]
theorem isPerturbedFieldAt_iff (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    IsPerturbedFieldAt φ Φ x ↔
      ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x) ∧ ∀ᶠ y in 𝓝 x, Φ 0 y = φ y := by
  rw [isPerturbedFieldAt_def]

/-- A one-parameter family of perturbed fields `(ε, x) ↦ Φ ε x` associated to `φ` on a spacetime
region `W`: smooth of order `C²` in `(ε, x)` around `{0} × W` with `Φ 0 x = φ x` on `W`. -/
def IsPerturbedFieldOn (W : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (∀ x ∈ W, ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) ∧ ∀ x ∈ W, Φ 0 x = φ x

theorem isPerturbedFieldOn_def (W : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsPerturbedFieldOn W φ Φ =
      ((∀ x ∈ W, ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) ∧ ∀ x ∈ W, Φ 0 x = φ x) := by
  rw [IsPerturbedFieldOn]

@[simp]
theorem isPerturbedFieldOn_iff (W : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsPerturbedFieldOn W φ Φ ↔
      (∀ x ∈ W, ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) ∧ ∀ x ∈ W, Φ 0 x = φ x := by
  rw [isPerturbedFieldOn_def]

theorem IsPerturbedFieldOn.at {W : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hW : IsOpen W) (hΦ : IsPerturbedFieldOn W φ Φ) {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ W) : IsPerturbedFieldAt φ Φ x := by
  rw [isPerturbedFieldOn_iff] at hΦ
  rw [isPerturbedFieldAt_iff]
  refine ⟨hΦ.1 x hx, ?_⟩
  filter_upwards [hW.mem_nhds hx] with y hy
  exact hΦ.2 y hy

theorem IsPerturbedFieldAt.eval_zero {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hΦ : IsPerturbedFieldAt φ Φ x) : Φ 0 x = φ x :=
  (isPerturbedFieldAt_iff _ _ _ |>.mp hΦ).2.self_of_nhds

theorem IsPerturbedFieldAt.contDiffAt_field {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hΦ : IsPerturbedFieldAt φ Φ x) : ContDiffAt ℝ 2 φ x := by
  rcases (isPerturbedFieldAt_iff _ _ _).mp hΦ with ⟨hcd, heq⟩
  have h0 : ContDiffAt ℝ 2 (Φ 0) x := by
    have hinj : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact hcd.comp x hinj
  exact h0.congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)

/-- Infinitesimal field variation `(∂Φ/∂ε)|_{ε=0}(x)`. -/
def variationDeriv (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  deriv (fun ε ↦ Φ ε x) 0

theorem variationDeriv_def (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    variationDeriv Φ x = deriv (fun ε ↦ Φ ε x) 0 := by
  rw [variationDeriv]

/-- Infinitesimal Lagrangian variation `(∂/∂ε) L(x, Φ ε x, ∂(Φ ε)(x))|_{ε=0}`. -/
def lagrangianVariationDeriv (L : Lagrangian D)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  deriv (fun ε ↦ lagrangianEval L (Φ ε) x) 0

theorem lagrangianVariationDeriv_def (L : Lagrangian D)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    lagrangianVariationDeriv L Φ x = deriv (fun ε ↦ lagrangianEval L (Φ ε) x) 0 := by
  rw [lagrangianVariationDeriv]

private theorem hasDerivAt_pair_left {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (ε, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) t := by
  have h := ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using h

theorem variationDeriv_eq_fderiv {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (0, x)) :
    variationDeriv Φ x = fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0) := by
  have hcomp : HasDerivAt (fun ε ↦ Φ ε x) (fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0)) 0 := by
    simpa [Function.comp_def] using
      hΦ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pair_left x 0)
  rw [variationDeriv_def, hcomp.deriv]

theorem contDiffAt_variationDeriv {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) :
    ContDiffAt ℝ 1 (variationDeriv Φ) x := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry Φ) (0, x) := hΦ.of_le (by norm_num)
  have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have heq : variationDeriv Φ =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (Function.uncurry Φ) (0, y) (1, 0) := by
    filter_upwards [hcont.preimage_mem_nhds (h1.eventually (by simp))] with y hy
    change ContDiffAt ℝ 1 (Function.uncurry Φ) (0, y) at hy
    exact variationDeriv_eq_fderiv (hy.differentiableAt (by simp))
  have hfd : ContDiffAt ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦
      fderiv ℝ (Function.uncurry Φ) z (1, 0)) (0, x) :=
    (hΦ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hinj : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hfd.comp x hinj).congr_of_eventuallyEq heq

theorem differentiableAt_variationDeriv {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) :
    DifferentiableAt ℝ (variationDeriv Φ) x :=
  (contDiffAt_variationDeriv hΦ).differentiableAt (by simp)

/-- Commutation of the parameter derivative `∂/∂ε|_{ε=0}` with the spacetime partial derivative
`∂_μ` for a `C²` perturbed family `(ε, x) ↦ Φ ε x`. -/
theorem hasDerivAt_partialCoord_perturbed {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x)) :
    HasDerivAt (fun ε ↦ partialCoord μ (Φ ε) x) (partialCoord μ (variationDeriv Φ) x) 0 := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry Φ) (0, x) := hΦ.of_le (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry Φ)) (0, x) :=
    (hΦ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hsym := hΦ.isSymmSndFDerivAt (by simp)
  have hslice_eq : (fun ε : ℝ ↦ partialCoord μ (Φ ε) x) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ fderiv ℝ (Function.uncurry Φ) (ε, x) (0, EuclideanSpace.single μ 1) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (ε, x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds (h1.eventually (by simp))] with ε hε
    change ContDiffAt ℝ 1 (Function.uncurry Φ) (ε, x) at hε
    have hdiff : DifferentiableAt ℝ (Function.uncurry Φ) (ε, x) :=
      hε.differentiableAt (by simp)
    have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ (ε, y))
        ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))) x :=
      (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (Φ ε)
        ((fderiv ℝ (Function.uncurry Φ) (ε, x)).comp
          ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))))) x :=
      hdiff.hasFDerivAt.comp x hinj
    rw [partialCoord_def, hcomp.fderiv]
    rfl
  have hvar_eq : variationDeriv Φ =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (Function.uncurry Φ) (0, y) (1, 0) := by
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds (h1.eventually (by simp))] with y hy
    change ContDiffAt ℝ 1 (Function.uncurry Φ) (0, y) at hy
    exact variationDeriv_eq_fderiv (hy.differentiableAt (by simp))
  have hLHS : HasDerivAt
      (fun ε : ℝ ↦ fderiv ℝ (Function.uncurry Φ) (ε, x) (0, EuclideanSpace.single μ 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (0, x) (1, 0)
        (0, EuclideanSpace.single μ 1)) 0 := by
    have hfd_comp : HasDerivAt (fun ε : ℝ ↦ fderiv ℝ (Function.uncurry Φ) (ε, x))
        (fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (0, x) (1, 0)) 0 := by
      simpa [Function.comp_def] using
        hfd_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pair_left x 0)
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), EuclideanSpace.single μ (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd_comp
  have hRHS : partialCoord μ (variationDeriv Φ) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (0, x) (0, EuclideanSpace.single μ 1) (1, 0) := by
    rw [partialCoord_congr_eventuallyEq μ hvar_eq]
    have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y))
        ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))) x :=
      (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have hfd_comp := hfd_diff.hasFDerivAt.comp x hinj
    have happ : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin D) ↦ fderiv ℝ (Function.uncurry Φ) (0, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D)))).comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (0, x)).comp
            ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))))) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D)))).hasFDerivAt.comp x hfd_comp
    rw [partialCoord_def, happ.fderiv]
    rfl
  rw [hRHS, hsym.eq ((0 : ℝ), EuclideanSpace.single μ (1 : ℝ)) ((1 : ℝ), 0)]
  exact hLHS.congr_of_eventuallyEq hslice_eq

/-- Spacetime-shift perturbed field family `Φ ε x = φ (x + ε • f x)`. -/
def spacetimeShiftFamily (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  φ (x + ε • f x)

theorem spacetimeShiftFamily_def (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeShiftFamily φ f ε x = φ (x + ε • f x) := by
  rw [spacetimeShiftFamily]

theorem isPerturbedFieldAt_spacetimeShiftFamily {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) :
    IsPerturbedFieldAt φ (spacetimeShiftFamily φ f) x := by
  rw [isPerturbedFieldAt_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun y ↦ by simp [spacetimeShiftFamily_def]⟩
  have harg : ContDiffAt ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦ z.2 + z.1 • f z.2) (0, x) :=
    contDiffAt_snd.add (contDiffAt_fst.smul (hf.comp (0, x) contDiffAt_snd))
  have hφ0 : ContDiffAt ℝ 2 φ (x + (0 : ℝ) • f x) := by
    simpa only [zero_smul, add_zero] using hφ
  have heq : Function.uncurry (spacetimeShiftFamily φ f) =
      φ ∘ fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦ z.2 + z.1 • f z.2 := by
    funext ⟨ε, y⟩; exact spacetimeShiftFamily_def φ f ε y
  rw [heq]
  exact hφ0.comp (0, x) harg

theorem variationDeriv_spacetimeShiftFamily {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hφ : DifferentiableAt ℝ φ x) :
    variationDeriv (spacetimeShiftFamily φ f) x = ∑ μ : Fin D, f x μ * partialCoord μ φ x := by
  have harg : HasDerivAt (fun ε : ℝ ↦ x + ε • f x) (f x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (f x))
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • f x) := by
    simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ spacetimeShiftFamily φ f ε x) (fderiv ℝ φ x (f x)) 0 := by
    have heq : (fun ε : ℝ ↦ spacetimeShiftFamily φ f ε x) = φ ∘ fun ε ↦ x + ε • f x := by
      funext ε; exact spacetimeShiftFamily_def φ f ε x
    rw [heq]
    exact hφ0.comp_hasDerivAt (0 : ℝ) harg
  rw [variationDeriv_def, hcomp.deriv, fderiv_apply_eq_sum_partialCoord]
  simp [smul_eq_mul]

/-- Internal-shift perturbed field family `Φ ε x = φ x + ε * g x`. -/
def internalShiftFamily (φ g : EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  φ x + ε * g x

theorem internalShiftFamily_def (φ g : EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    internalShiftFamily φ g ε x = φ x + ε * g x := by
  rw [internalShiftFamily]

theorem isPerturbedFieldAt_internalShiftFamily {φ g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 g x) :
    IsPerturbedFieldAt φ (internalShiftFamily φ g) x := by
  rw [isPerturbedFieldAt_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun y ↦ by simp [internalShiftFamily_def]⟩
  have heq : Function.uncurry (internalShiftFamily φ g) =
      fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦ φ z.2 + z.1 * g z.2 := by
    funext ⟨ε, y⟩; exact internalShiftFamily_def φ g ε y
  rw [heq]
  exact (hφ.comp (0, x) contDiffAt_snd).add (contDiffAt_fst.mul (hg.comp (0, x) contDiffAt_snd))

theorem variationDeriv_internalShiftFamily (φ g : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    variationDeriv (internalShiftFamily φ g) x = g x := by
  have hd : HasDerivAt (fun ε : ℝ ↦ internalShiftFamily φ g ε x) (g x) 0 := by
    have heq : (fun ε : ℝ ↦ internalShiftFamily φ g ε x) = fun ε ↦ φ x + ε * g x := by
      funext ε; exact internalShiftFamily_def φ g ε x
    rw [heq]
    simpa using (hasDerivAt_const (0 : ℝ) (φ x)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (g x))
  rw [variationDeriv_def, hd.deriv]

end PerturbedFields

/-! ### Fundamental Variational Identity and Nonlocal Constants -/

section NonlocalConstantTheorem

variable {D : ℕ}

/-- Chain-rule expansion of the Lagrangian variation `(∂/∂ε) L(x, Φ ε, ∂(Φ ε))|_{ε=0}`. -/
theorem lagrangianVariationDeriv_eq_chain {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hL : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldAt φ Φ x) :
    lagrangianVariationDeriv L Φ x =
      lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * variationDeriv Φ x +
        ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
          partialCoord μ (variationDeriv Φ) x := by
  rcases (isPerturbedFieldAt_iff _ _ _).mp hΦ with ⟨hcd, heq0⟩
  have hφ0 : Φ 0 x = φ x := heq0.self_of_nhds
  have hgrad0 : spacetimeGrad (Φ 0) x = spacetimeGrad φ x :=
    spacetimeGrad_congr_eventuallyEq heq0
  have hx : HasDerivAt (fun _ : ℝ ↦ x) (0 : EuclideanSpace ℝ (Fin D)) 0 :=
    hasDerivAt_const (0 : ℝ) x
  have hu : HasDerivAt (fun ε : ℝ ↦ Φ ε x) (variationDeriv Φ x) 0 := by
    have hdiff : DifferentiableAt ℝ (Function.uncurry Φ) (0, x) := hcd.differentiableAt (by simp)
    have hcomp : HasDerivAt (fun ε ↦ Φ ε x) (fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0)) 0 := by
      simpa [Function.comp_def] using
        hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pair_left x 0)
    rwa [← variationDeriv_eq_fderiv hdiff] at hcomp
  have hp : HasDerivAt (fun ε : ℝ ↦ spacetimeGrad (Φ ε) x)
      (spacetimeGrad (variationDeriv Φ) x) 0 := by
    have hpi : HasDerivAt (fun ε : ℝ ↦ fun μ : Fin D ↦ partialCoord μ (Φ ε) x)
        (fun μ : Fin D ↦ partialCoord μ (variationDeriv Φ) x) 0 := by
      have hfpi := hasFDerivAt_pi.mpr fun μ ↦ (hasDerivAt_partialCoord_perturbed μ hcd).hasFDerivAt
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using hfpi.hasDerivAt
    have h1 := (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) hpi
    have hfn : (fun ε : ℝ ↦ spacetimeGrad (Φ ε) x) =
        ((EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv) ∘
          fun ε : ℝ ↦ fun μ : Fin D ↦ partialCoord μ (Φ ε) x := by
      funext ε; exact spacetimeGrad_def (Φ ε) x
    rw [hfn, spacetimeGrad_def]
    exact h1
  have hL0 : DifferentiableAt ℝ L (x, Φ 0 x, spacetimeGrad (Φ 0) x) := by
    rwa [hφ0, hgrad0]
  have hcomp := hasDerivAt_lagrangian_comp hL0 hx hu hp
  have hcomp' : HasDerivAt (fun ε ↦ lagrangianEval L (Φ ε) x)
      (lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * variationDeriv Φ x +
        ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
          partialCoord μ (variationDeriv Φ) x) 0 := by
    have hfn : (fun ε ↦ lagrangianEval L (Φ ε) x) =
        fun ε ↦ L (x, Φ ε x, spacetimeGrad (Φ ε) x) := by
      funext ε; exact lagrangianEval_def L (Φ ε) x
    rw [hfn]
    simpa [hφ0, hgrad0, spacetimeGrad_apply] using hcomp
  rw [lagrangianVariationDeriv_def, hcomp'.deriv]

/-- **Fundamental Variational Identity**:
`(∂/∂ε) L(x, Φ ε, ∂(Φ ε))|_{ε=0} = div((∂Φ/∂ε|_{ε=0}) • (δL/δ(∂φ))) + EL(L, φ) * (∂Φ/∂ε|_{ε=0})`. -/
theorem lagrangianVariationDeriv_eq_divVec_add_eulerLagrange {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldAt φ Φ x) :
    lagrangianVariationDeriv L Φ x =
      TauCeti.PDE.divVec (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) x +
        eulerLagrangeOp L φ x * variationDeriv Φ x := by
  have hφ : ContDiffAt ℝ 2 φ x := hΦ.contDiffAt_field
  have hcd : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x) :=
    ((isPerturbedFieldAt_iff _ _ _).mp hΦ).1
  have hvar : DifferentiableAt ℝ (variationDeriv Φ) x := differentiableAt_variationDeriv hcd
  have hmom : DifferentiableAt ℝ (momentumDensity L φ) x := differentiableAt_momentumDensity hL hφ
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) x :=
    hvar.smul hmom
  have hdiv_prod : TauCeti.PDE.divVec (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) x =
      (∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
        partialCoord μ (variationDeriv Φ) x) +
      TauCeti.PDE.divVec (momentumDensity L φ) x * variationDeriv Φ x := by
    rw [divVec_eq_sum_partialCoord hprod_diff, divVec_eq_sum_partialCoord hmom, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcomp_mom : DifferentiableAt ℝ (fun y ↦ momentumDensity L φ y μ) x :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.comp x hmom
    have heq : (fun y ↦ (variationDeriv Φ y • momentumDensity L φ y) μ) =
        fun y ↦ variationDeriv Φ y * momentumDensity L φ y μ := by
      funext y; simp [PiLp.smul_apply, smul_eq_mul]
    rw [heq, partialCoord_mul μ hvar hcomp_mom, momentumDensity_apply]
    ring
  rw [lagrangianVariationDeriv_eq_chain (hL.differentiableAt (by simp)) hΦ, hdiv_prod,
    eulerLagrangeOp_def]
  ring

/-- On-shell pointwise divergence identity: along a solution of the Euler-Lagrange equation,
`(∂/∂ε) L(x, Φ ε, ∂(Φ ε))|_{ε=0} = div((∂Φ/∂ε|_{ε=0}) • (δL/δ(∂φ)))`. -/
theorem lagrangianVariationDeriv_eq_divVec_of_eulerLagrange {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldAt φ Φ x) (hsol : eulerLagrangeOp L φ x = 0) :
    lagrangianVariationDeriv L Φ x =
      TauCeti.PDE.divVec (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) x := by
  rw [lagrangianVariationDeriv_eq_divVec_add_eulerLagrange hL hΦ, hsol, zero_mul, add_zero]

/-- Covariant nonlocal constant expression on a domain `Ω`:
`∮_{∂Ω} n_μ (δL/δ(∂_μ φ)) (∂Φ/∂ε|_{ε=0}) dS - ∫_Ω (∂L_ε/∂ε|_{ε=0}) d^D x`. -/
def nonlocalConstant (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  (∫ x, ⟪variationDeriv Φ x • momentumDensity L φ x,
      TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
    ∫ x in Ω, lagrangianVariationDeriv L Φ x

theorem nonlocalConstant_def (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    nonlocalConstant L Ω φ Φ =
      (∫ x, ⟪variationDeriv Φ x • momentumDensity L φ x,
          TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) -
        ∫ x in Ω, lagrangianVariationDeriv L Φ x := by
  rw [nonlocalConstant]

/-- **Nonlocal Constant Theorem on Compact Smooth-Boundary Domains**: for `D ≥ 2`, any compact
smooth-boundary domain `Ω ⊆ W ⊆ ℝ^D`, any solution `φ` of the Euler-Lagrange equation on `Ω`, and
any perturbed field family `Φ` associated to `φ` on the open neighborhood `W`, the covariant
nonlocal constant vanishes identically (and in particular is constant). -/
theorem nonlocalConstant_eq_zero (hD : 2 ≤ D)
    {Ω W : Set (EuclideanSpace ℝ (Fin D))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W)
    {L : Lagrangian D} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ∀ x ∈ W, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldOn W φ Φ)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    nonlocalConstant L Ω φ Φ = 0 := by
  let F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ variationDeriv Φ y • momentumDensity L φ y
  have hF_cd : ContDiffOn ℝ 1 F W := by
    intro x hx
    have hΦx : IsPerturbedFieldAt φ Φ x := hΦ.at hW hx
    have hvar : ContDiffAt ℝ 1 (variationDeriv Φ) x :=
      contDiffAt_variationDeriv ((isPerturbedFieldAt_iff _ _ _).mp hΦx).1
    have hmom : ContDiffAt ℝ 1 (momentumDensity L φ) x :=
      contDiffAt_momentumDensity (hL x hx) hΦx.contDiffAt_field
    exact (hvar.smul hmom).contDiffWithinAt
  have hgg := TauCeti.PDE.gaussGreen_outward hD hΩ hW hsub hF_cd
  have hvol : ∫ x in Ω, lagrangianVariationDeriv L Φ x = ∫ x in Ω, TauCeti.PDE.divVec F x := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    exact lagrangianVariationDeriv_eq_divVec_of_eulerLagrange
      (hL x (hsub hx)) (hΦ.at hW (hsub hx)) ((isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx)
  rw [nonlocalConstant_def, hvol, hgg, sub_self]

/-- One-dimensional Gorni-Zampieri nonlocal constant for `D = 1`:
`(∂L/∂φ')(t) (∂Φ/∂ε|_{ε=0})(t) - ∫_{t₀}^t (∂L_ε/∂ε|_{ε=0})(s) ds`. -/
def nonlocalConstant1D (L : Lagrangian 1)
    (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (t₀ t : ℝ) : ℝ :=
  momentumDensity L φ (EuclideanSpace.single 0 t) 0 *
      variationDeriv Φ (EuclideanSpace.single 0 t) -
    ∫ s in t₀..t, lagrangianVariationDeriv L Φ (EuclideanSpace.single 0 s)

theorem nonlocalConstant1D_def (L : Lagrangian 1)
    (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (t₀ t : ℝ) :
    nonlocalConstant1D L φ Φ t₀ t =
      momentumDensity L φ (EuclideanSpace.single 0 t) 0 *
          variationDeriv Φ (EuclideanSpace.single 0 t) -
        ∫ s in t₀..t, lagrangianVariationDeriv L Φ (EuclideanSpace.single 0 s) := by
  rw [nonlocalConstant1D]

/-- **1D Gorni-Zampieri Nonlocal Constant Theorem**: along a solution of the 1D Euler-Lagrange
equation on an open neighborhood `W` containing the segment `[t₀, t]`, `nonlocalConstant1D` is
independent of `t` and equals its value at `t₀`. -/
theorem nonlocalConstant1D_const {W : Set (EuclideanSpace ℝ (Fin 1))} (hW : IsOpen W)
    {L : Lagrangian 1} {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} {t₀ t : ℝ}
    (hseg : ∀ s ∈ uIcc t₀ t, EuclideanSpace.single (0 : Fin 1) s ∈ W)
    (hL : ∀ x ∈ W, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldOn W φ Φ)
    (hsol : IsEulerLagrangeSolOn L W φ) :
    nonlocalConstant1D L φ Φ t₀ t =
      momentumDensity L φ (EuclideanSpace.single 0 t₀) 0 *
        variationDeriv Φ (EuclideanSpace.single 0 t₀) := by
  have hsol' := (isEulerLagrangeSolOn_iff _ _ _).mp hsol
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he_apply : ∀ s : ℝ, e s = EuclideanSpace.single (0 : Fin 1) s := fun s ↦ by
    ext i
    fin_cases i
    simp [e]
  have he_cont : Continuous e := continuous_id.smul continuous_const
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ variationDeriv Φ y • momentumDensity L φ y
  let g : ℝ → ℝ := fun s ↦ F (e s) 0
  have hF_cd : ∀ x ∈ W, ContDiffAt ℝ 1 F x := fun x hx ↦ by
    have hΦx : IsPerturbedFieldAt φ Φ x := hΦ.at hW hx
    exact (contDiffAt_variationDeriv ((isPerturbedFieldAt_iff _ _ _).mp hΦx).1).smul
      (contDiffAt_momentumDensity (hL x hx) hΦx.contDiffAt_field)
  have hg_deriv : ∀ s ∈ uIcc t₀ t, HasDerivAt g (lagrangianVariationDeriv L Φ (e s)) s := by
    intro s hs
    have hxs : e s ∈ W := by rw [he_apply]; exact hseg s hs
    have hF_diff : DifferentiableAt ℝ F (e s) := (hF_cd (e s) hxs).differentiableAt (by simp)
    have hF0_diff : DifferentiableAt ℝ (fun y ↦ F y 0) (e s) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.comp
        (e s) hF_diff
    have he_deriv : HasDerivAt e (EuclideanSpace.single (0 : Fin 1) 1) s := by
      simpa [e] using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hcomp : HasDerivAt g (partialCoord (0 : Fin 1) (fun y ↦ F y 0) (e s)) s := by
      have hc := hF0_diff.hasFDerivAt.comp_hasDerivAt s he_deriv
      simpa [g, Function.comp_def, partialCoord_def] using hc
    have hdiv : partialCoord (0 : Fin 1) (fun y ↦ F y 0) (e s) = TauCeti.PDE.divVec F (e s) := by
      rw [divVec_eq_sum_partialCoord hF_diff, Fin.sum_univ_one]
    have hvar := lagrangianVariationDeriv_eq_divVec_of_eulerLagrange
      (hL (e s) hxs) (hΦ.at hW hxs) (hsol' (e s) hxs)
    rwa [hdiv, ← hvar] at hcomp
  have hcont_deriv : ContinuousOn (fun s ↦ lagrangianVariationDeriv L Φ (e s)) (uIcc t₀ t) := by
    have hcongr : EqOn (fun s ↦ lagrangianVariationDeriv L Φ (e s))
        (fun s ↦ partialCoord (0 : Fin 1) (fun y ↦ F y 0) (e s)) (uIcc t₀ t) := by
      intro s hs
      have hxs : e s ∈ W := by rw [he_apply]; exact hseg s hs
      have hF_diff : DifferentiableAt ℝ F (e s) := (hF_cd (e s) hxs).differentiableAt (by simp)
      dsimp only
      rw [lagrangianVariationDeriv_eq_divVec_of_eulerLagrange (hL (e s) hxs) (hΦ.at hW hxs)
        (hsol' (e s) hxs), divVec_eq_sum_partialCoord hF_diff, Fin.sum_univ_one]
    refine ContinuousOn.congr ?_ hcongr
    intro s hs
    have hxs : e s ∈ W := by rw [he_apply]; exact hseg s hs
    have hF0_cd : ContDiffAt ℝ 1 (fun y ↦ F y 0) (e s) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffAt.comp
        (e s) (hF_cd (e s) hxs)
    have hpc : ContinuousAt (partialCoord (0 : Fin 1) (fun y ↦ F y 0)) (e s) :=
      (contDiffAt_partialCoord (n := 0) hF0_cd (0 : Fin 1)).continuousAt
    exact (hpc.comp he_cont.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun s ↦ lagrangianVariationDeriv L Φ (e s)) volume t₀ t :=
    hcont_deriv.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have hge : ∀ s : ℝ, g s =
      momentumDensity L φ (EuclideanSpace.single 0 s) 0 *
        variationDeriv Φ (EuclideanSpace.single 0 s) := fun s ↦ by
    simp [g, F, he_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [nonlocalConstant1D_def]
  have hint_eq : (∫ s in t₀..t, lagrangianVariationDeriv L Φ (EuclideanSpace.single 0 s)) =
      ∫ s in t₀..t, lagrangianVariationDeriv L Φ (e s) :=
    intervalIntegral.integral_congr fun s _ ↦
      congrArg (lagrangianVariationDeriv L Φ) (he_apply s).symm
  rw [hint_eq, hftc, hge t, hge t₀]
  ring

end NonlocalConstantTheorem

/-! ### Total Divergence Condition and Conserved Currents -/

section TotalDivergence

variable {D : ℕ}

/-- Pointwise total divergence condition:
`(∂/∂ε) L(x, Φ ε, ∂(Φ ε))|_{ε=0} = div(ψ)(x)`. -/
def SatisfiesTotalDivAt (L : Lagrangian D)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : Prop :=
  lagrangianVariationDeriv L Φ x = TauCeti.PDE.divVec ψ x

theorem satisfiesTotalDivAt_def (L : Lagrangian D)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    SatisfiesTotalDivAt L Φ ψ x = (lagrangianVariationDeriv L Φ x = TauCeti.PDE.divVec ψ x) := by
  rw [SatisfiesTotalDivAt]

@[simp]
theorem satisfiesTotalDivAt_iff (L : Lagrangian D)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    SatisfiesTotalDivAt L Φ ψ x ↔ lagrangianVariationDeriv L Φ x = TauCeti.PDE.divVec ψ x := by
  rw [satisfiesTotalDivAt_def]

/-- Total divergence condition on a spacetime region `Ω`: the variation of `L` along `Φ` equals
`div(ψ)` at every `x ∈ Ω`. -/
def SatisfiesTotalDivOn (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ x ∈ Ω, SatisfiesTotalDivAt L Φ ψ x

theorem satisfiesTotalDivOn_def (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    SatisfiesTotalDivOn L Ω Φ ψ = ∀ x ∈ Ω, SatisfiesTotalDivAt L Φ ψ x := by
  rw [SatisfiesTotalDivOn]

@[simp]
theorem satisfiesTotalDivOn_iff (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    SatisfiesTotalDivOn L Ω Φ ψ ↔ ∀ x ∈ Ω, SatisfiesTotalDivAt L Φ ψ x := by
  rw [satisfiesTotalDivOn_def]

/-- Conserved current associated to a perturbed field `Φ` and divergence potential `ψ`:
`j^μ(x) = (δL/δ(∂_μ φ))(x) (∂Φ/∂ε|_{ε=0})(x) - ψ^μ(x)`. -/
def noetherNonlocalCurrent (L : Lagrangian D)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  variationDeriv Φ x • momentumDensity L φ x - ψ x

theorem noetherNonlocalCurrent_def (L : Lagrangian D)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    noetherNonlocalCurrent L φ Φ ψ x = variationDeriv Φ x • momentumDensity L φ x - ψ x := by
  rw [noetherNonlocalCurrent]

@[simp]
theorem noetherNonlocalCurrent_apply (L : Lagrangian D)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    noetherNonlocalCurrent L φ Φ ψ x μ =
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Φ x - ψ x μ := by
  rw [noetherNonlocalCurrent_def]
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Pointwise conservation of `noetherNonlocalCurrent` from the Euler-Lagrange equation and the
total divergence condition. -/
theorem divVec_noetherNonlocalCurrent_eq_zero {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldAt φ Φ x)
    (hψ : DifferentiableAt ℝ ψ x)
    (hsol : eulerLagrangeOp L φ x = 0)
    (htot : SatisfiesTotalDivAt L Φ ψ x) :
    TauCeti.PDE.divVec (noetherNonlocalCurrent L φ Φ ψ) x = 0 := by
  have hcd : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x) :=
    ((isPerturbedFieldAt_iff _ _ _).mp hΦ).1
  have hprod : DifferentiableAt ℝ (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) x :=
    (differentiableAt_variationDeriv hcd).smul
      (differentiableAt_momentumDensity hL hΦ.contDiffAt_field)
  have hfun : noetherNonlocalCurrent L φ Φ ψ =
      fun y ↦ (variationDeriv Φ y • momentumDensity L φ y) + (-ψ y) := by
    funext y; rw [noetherNonlocalCurrent_def, sub_eq_add_neg]
  rw [hfun, TauCeti.PDE.divVec_add hprod hψ.fun_neg]
  have hneg : TauCeti.PDE.divVec (fun y ↦ -ψ y) x = -TauCeti.PDE.divVec ψ x := by
    rw [divVec_eq_sum_partialCoord hψ.fun_neg, divVec_eq_sum_partialCoord hψ,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact partialCoord_neg μ (fun y ↦ ψ y μ) x
  rw [hneg, ← lagrangianVariationDeriv_eq_divVec_of_eulerLagrange hL hΦ hsol,
    (satisfiesTotalDivAt_iff _ _ _ _).mp htot, add_neg_cancel]

/-- **Conserved Currents from Total Divergence**: if `φ` solves the Euler-Lagrange equation on `Ω`
and `Φ` satisfies the total divergence condition with `ψ` on `Ω`, then
`j^μ = (δL/δ(∂_μ φ))(∂Φ/∂ε|_{ε=0}) - ψ^μ` is a conserved current on `Ω`. -/
theorem isConservedCurrentOn_of_totalDiv {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x)
    (hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ)
    (htot : SatisfiesTotalDivOn L Ω Φ ψ) :
    IsConservedCurrentOn Ω (noetherNonlocalCurrent L φ Φ ψ) := by
  rw [isConservedCurrentOn_iff]
  intro x hx
  exact divVec_noetherNonlocalCurrent_eq_zero (hL x hx) (hΦ x hx) (hψ x hx)
    ((isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx)
    ((satisfiesTotalDivOn_iff _ _ _ _).mp htot x hx)

/-- Integral surface-flux conservation on a compact smooth-boundary domain `Ω`:
`∮_{∂Ω} n_μ j^μ dS = 0`. -/
theorem surfaceIntegral_noetherNonlocalCurrent_eq_zero (hD : 2 ≤ D)
    {Ω W : Set (EuclideanSpace ℝ (Fin D))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W)
    {L : Lagrangian D} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hL : ∀ x ∈ W, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : IsPerturbedFieldOn W φ Φ)
    (hψ : ContDiffOn ℝ 1 ψ W)
    (hsol : IsEulerLagrangeSolOn L Ω φ)
    (htot : SatisfiesTotalDivOn L Ω Φ ψ) :
    ∫ x, ⟪noetherNonlocalCurrent L φ Φ ψ x,
      TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω = 0 := by
  have hj_cd : ContDiffOn ℝ 1 (noetherNonlocalCurrent L φ Φ ψ) W := by
    intro x hx
    have hΦx : IsPerturbedFieldAt φ Φ x := hΦ.at hW hx
    have hvar : ContDiffAt ℝ 1 (variationDeriv Φ) x :=
      contDiffAt_variationDeriv ((isPerturbedFieldAt_iff _ _ _).mp hΦx).1
    have hmom : ContDiffAt ℝ 1 (momentumDensity L φ) x :=
      contDiffAt_momentumDensity (hL x hx) hΦx.contDiffAt_field
    have hsub_fn : noetherNonlocalCurrent L φ Φ ψ =
        fun y ↦ variationDeriv Φ y • momentumDensity L φ y - ψ y := by
      funext y; exact noetherNonlocalCurrent_def L φ Φ ψ y
    rw [hsub_fn]
    exact ((hvar.smul hmom).sub (hψ.contDiffAt (hW.mem_nhds hx))).contDiffWithinAt
  have hgg := TauCeti.PDE.gaussGreen_outward hD hΩ hW hsub hj_cd
  rw [← hgg]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  exact divVec_noetherNonlocalCurrent_eq_zero (hL x (hsub hx)) (hΦ.at hW (hsub hx))
    ((hψ.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt (by simp))
    ((isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx)
    ((satisfiesTotalDivOn_iff _ _ _ _).mp htot x hx)

end TotalDivergence

end Papers.arxiv_2208_04442
