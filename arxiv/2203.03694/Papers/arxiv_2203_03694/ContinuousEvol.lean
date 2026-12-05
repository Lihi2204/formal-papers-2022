module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Time Half-Line Propagators, Solutions, and Multiscale Splittings

Half-line propagator, differential/integral/mild solution predicates, variation-of-constants
equivalence, continuous multiscale projection splittings, and standing integral assumptions for
the continuous-time multiscale linearization theory (Section 3, `\label{CT}`) of Lucas Backes and
Davor Dragičević, *Multiscale linearization of nonautonomous systems* (`arXiv:2203.03694`).

## Main declarations

- `Papers.«arxiv-2203.03694».halfLineLinearEvol`: canonical two-sided linear evolution propagator
  $T(t, s)$ on $[0, \infty)$ associated to a continuous family $A : [0, \infty) \to \mathcal{B}(X)$,
  constructed from `Dynamics.linearODEEvol` via continuous extension `t ↦ A (max 0 t)`.
- `Papers.«arxiv-2203.03694».IsHalfLineLinearSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineForcedSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineForcedIntegralSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineForcedMildSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineNonlinearSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineNonlinearIntegralSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineNonlinearEvol`: half-line classical, integral, and mild
  solution predicates together with the nonlinear evolution family specification for `\eqref{sde}`
  and variation-of-constants equivalences.
- `Papers.«arxiv-2203.03694».IsContinuousMultiscale`,
  `Papers.«arxiv-2203.03694».IsContinuousMultiscale.isIdempotentElem`,
  `Papers.«arxiv-2203.03694».IsContinuousMultiscale.sup_range_eq_top`,
  `Papers.«arxiv-2203.03694».IsContinuousMultiscale.iSupIndep_range`: continuous-time measurable
  multiscale projection family and derived internal direct-sum range decomposition.
- `Papers.«arxiv-2203.03694».HasContinuousStandingAssumptions`: standing Green-integral bounds
  `\eqref{c1}`–`\eqref{c4}` with explicit Bochner `IntegrableOn` guards.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{CT}`, lines 571–608):

- `\label{lde}` (lines 576–580): `Papers.«arxiv-2203.03694».halfLineLinearEvol`,
  `Papers.«arxiv-2203.03694».IsHalfLineLinearSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineLinearSol.eq_evol`.
- `\label{sde}` (lines 573–581): `Papers.«arxiv-2203.03694».IsHalfLineNonlinearSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineNonlinearIntegralSol`,
  `Papers.«arxiv-2203.03694».IsHalfLineNonlinearEvol`.
- Multiscale projections (lines 583–588):
  `Papers.«arxiv-2203.03694».IsContinuousMultiscale`.
- `\label{c1}`, `\label{c2}`, `\label{c3}`, `\label{c4}` (lines 589–607):
  `Papers.«arxiv-2203.03694».HasContinuousStandingAssumptions`.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2203_03694

/-! ### Half-line linear ODE propagator -/

section LinearEvol

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuous extension of a half-line operator family `A : ℝ → X →L[ℝ] X` from `[0, ∞)` to `ℝ`
by clamping negative times to `0`. -/
def halfLineClampGen (A : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  A (max 0 t)

/-- Unfolding identity for `halfLineClampGen`. -/
lemma halfLineClampGen_def (A : ℝ → X →L[ℝ] X) (t : ℝ) :
    halfLineClampGen A t = A (max 0 t) := by rfl

/-- Evaluation of `halfLineClampGen A t` for `0 ≤ t`. -/
lemma halfLineClampGen_of_nonneg (A : ℝ → X →L[ℝ] X) {t : ℝ} (ht : 0 ≤ t) :
    halfLineClampGen A t = A t := by
  rw [halfLineClampGen_def, max_eq_right ht]

/-- Continuity of `halfLineClampGen A` on `ℝ` from continuity of `A` on `[0, ∞)`. -/
lemma continuous_halfLineClampGen {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    Continuous (halfLineClampGen A) :=
  hA.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t

/-- Canonical linear evolution propagator `T(t, s)` on `[0, ∞)` associated to `x' = A(t) x`,
defined via `Dynamics.linearODEEvol` of the clamped generator `t ↦ A (max 0 t)`. -/
noncomputable def halfLineLinearEvol (A : ℝ → X →L[ℝ] X) (t s : ℝ) : X →L[ℝ] X :=
  Dynamics.linearODEEvol (halfLineClampGen A) t s

/-- Unfolding identity for `halfLineLinearEvol`. -/
lemma halfLineLinearEvol_def (A : ℝ → X →L[ℝ] X) (t s : ℝ) :
    halfLineLinearEvol A t s = Dynamics.linearODEEvol (halfLineClampGen A) t s := by rfl

/-- Pointwise evaluation identity for `halfLineLinearEvol`. -/
@[simp, grind =]
lemma halfLineLinearEvol_apply (A : ℝ → X →L[ℝ] X) (t s : ℝ) (x : X) :
    halfLineLinearEvol A t s x = Dynamics.linearODEEvol (halfLineClampGen A) t s x := by rfl

variable [CompleteSpace X]

/-- `halfLineLinearEvol A` is a linear ODE propagator for `halfLineClampGen A`. -/
theorem isLinearODEEvol_halfLineLinearEvol {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsLinearODEEvol (halfLineClampGen A) (halfLineLinearEvol A) :=
  Dynamics.isLinearODEEvol_linearODEEvol (continuous_halfLineClampGen hA)

/-- `halfLineLinearEvol A` is a whole-line evolution family. -/
theorem isWholeLineEvolutionFamily_halfLineLinearEvol {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsWholeLineEvolutionFamily (halfLineLinearEvol A) :=
  (isLinearODEEvol_halfLineLinearEvol hA).isWholeLineEvolutionFamily
    (continuous_halfLineClampGen hA)

/-- `halfLineLinearEvol A` is a half-line evolution family on `[0, ∞)`. -/
theorem isHalfLineEvolutionFamily_halfLineLinearEvol {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsHalfLineEvolutionFamily (halfLineLinearEvol A) := by
  have hw := isWholeLineEvolutionFamily_halfLineLinearEvol hA
  exact ⟨fun t _ ↦ hw.diag (mem_univ t),
    fun t _ s _ r _ hrs hst ↦ hw.comp (mem_univ t) (mem_univ s) (mem_univ r) hrs hst,
    fun s _ v ↦ by
      have hc := hw.continuousOn (mem_univ s) v
      rw [univ_inter] at hc
      exact hc.mono inter_subset_right⟩

/-- Diagonal identity `halfLineLinearEvol A t t = id`. -/
lemma halfLineLinearEvol_self {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t : ℝ) :
    halfLineLinearEvol A t t = ContinuousLinearMap.id ℝ X :=
  (isLinearODEEvol_halfLineLinearEvol hA).diag t

/-- Cocycle law `T(t, s) ∘ T(s, r) = T(t, r)` for all `t, s, r : ℝ`. -/
lemma halfLineLinearEvol_comp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) :
    (halfLineLinearEvol A t s).comp (halfLineLinearEvol A s r) = halfLineLinearEvol A t r :=
  (isLinearODEEvol_halfLineLinearEvol hA).comp (continuous_halfLineClampGen hA) t s r

/-- Pointwise cocycle law `T(t, s) (T(s, r) x) = T(t, r) x` for all `t, s, r : ℝ`. -/
lemma halfLineLinearEvol_comp_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (t s r : ℝ) (x : X) :
    halfLineLinearEvol A t s (halfLineLinearEvol A s r x) = halfLineLinearEvol A t r x :=
  (isLinearODEEvol_halfLineLinearEvol hA).comp_apply (continuous_halfLineClampGen hA) t s r x

/-- Pointwise invertibility `T(t, s) (T(s, t) x) = x` for all `t, s : ℝ`. -/
lemma halfLineLinearEvol_comp_symm_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (t s : ℝ) (x : X) :
    halfLineLinearEvol A t s (halfLineLinearEvol A s t x) = x :=
  (isLinearODEEvol_halfLineLinearEvol hA).comp_symm_apply (continuous_halfLineClampGen hA) t s x

/-- Joint norm-continuity of `(t, s) ↦ halfLineLinearEvol A t s` on `ℝ × ℝ`. -/
theorem continuous_halfLineLinearEvol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    Continuous (fun p : ℝ × ℝ ↦ halfLineLinearEvol A p.1 p.2) := by
  have hcont := continuous_halfLineClampGen hA
  have hL : Continuous (fun t : ℝ ↦ TauCeti.dysonSeriesLeft (halfLineClampGen A) t) :=
    TauCeti.continuous_dysonSeriesLeft hcont
  have hR : Continuous (fun s : ℝ ↦ TauCeti.dysonSeries (-halfLineClampGen A) s) :=
    TauCeti.continuous_dysonSeries hcont.neg
  have hpair : Continuous (fun p : ℝ × ℝ ↦
      (TauCeti.dysonSeriesLeft (halfLineClampGen A) p.1,
        TauCeti.dysonSeries (-halfLineClampGen A) p.2)) :=
    (hL.comp continuous_fst).prodMk (hR.comp continuous_snd)
  exact (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp hpair

/-- First-variable derivative `∂_t T(t, s) = A(t) ∘ T(t, s)` for `0 ≤ t`. -/
lemma hasDerivAt_halfLineLinearEvol_fst {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun τ ↦ halfLineLinearEvol A τ s) ((A t).comp (halfLineLinearEvol A t s)) t := by
  simpa only [halfLineClampGen_of_nonneg A ht] using
    (isLinearODEEvol_halfLineLinearEvol hA).hasDerivAt_fst t s

/-- Second-variable derivative `∂_s T(t, s) = -(T(t, s) ∘ A(s))` for `0 ≤ s`. -/
lemma hasDerivAt_halfLineLinearEvol_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun σ ↦ halfLineLinearEvol A t σ) (-((halfLineLinearEvol A t s).comp (A s))) s := by
  simpa only [halfLineClampGen_of_nonneg A hs] using
    (isLinearODEEvol_halfLineLinearEvol hA).hasDerivAt_snd (continuous_halfLineClampGen hA) t s

end LinearEvol

/-! ### Solution predicates and variation-of-constants equivalence -/

section Solutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical solution of the homogeneous half-line linear differential equation `x' = A(t) x`
on `[0, ∞)`. -/
def IsHalfLineLinearSol (A : ℝ → X →L[ℝ] X) (x : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 0) t

/-- Unfolding identity for `IsHalfLineLinearSol`. -/
lemma isHalfLineLinearSol_def (A : ℝ → X →L[ℝ] X) (x : ℝ → X) :
    IsHalfLineLinearSol A x ↔ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 0) t := by rfl

/-- Simp/grind characterization of `IsHalfLineLinearSol`. -/
@[simp, grind =]
lemma isHalfLineLinearSol_iff {A : ℝ → X →L[ℝ] X} {x : ℝ → X} :
    IsHalfLineLinearSol A x ↔ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 0) t := by rfl

/-- Classical solution of the inhomogeneous half-line linear differential equation
`x' = A(t) x + g(t)` on `[0, ∞)`. -/
def IsHalfLineForcedSol (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t) + g t) (Ici 0) t

/-- Unfolding identity for `IsHalfLineForcedSol`. -/
lemma isHalfLineForcedSol_def (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) :
    IsHalfLineForcedSol A g x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t) + g t) (Ici 0) t := by rfl

/-- Simp/grind characterization of `IsHalfLineForcedSol`. -/
@[simp, grind =]
lemma isHalfLineForcedSol_iff {A : ℝ → X →L[ℝ] X} {g x : ℝ → X} :
    IsHalfLineForcedSol A g x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t) + g t) (Ici 0) t := by rfl

/-- Carathéodory / integral solution of `x' = A(t) x + g(t)` on `[0, ∞)`: `x` is continuous on
`[0, ∞)` and `x(t) = x(s) + ∫ r in s..t, (A(r) x(r) + g(r))` for all `t, s ≥ 0`. -/
def IsHalfLineForcedIntegralSol (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      IntervalIntegrable g volume s t ∧ x t = x s + ∫ r in s..t, (A r (x r) + g r)

/-- Unfolding identity for `IsHalfLineForcedIntegralSol`. -/
lemma isHalfLineForcedIntegralSol_def (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) :
    IsHalfLineForcedIntegralSol A g x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
          IntervalIntegrable g volume s t ∧ x t = x s + ∫ r in s..t, (A r (x r) + g r) := by rfl

/-- Simp/grind characterization of `IsHalfLineForcedIntegralSol`. -/
@[simp, grind =]
lemma isHalfLineForcedIntegralSol_iff {A : ℝ → X →L[ℝ] X} {g x : ℝ → X} :
    IsHalfLineForcedIntegralSol A g x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
          IntervalIntegrable g volume s t ∧ x t = x s + ∫ r in s..t, (A r (x r) + g r) := by rfl

/-- Mild variation-of-constants solution of `x' = A(t) x + g(t)` on `[0, ∞)`: `x` is continuous
on `[0, ∞)` and `x(t) = T(t, s) x(s) + ∫ r in s..t, T(t, r) g(r)` for all `t, s ≥ 0`. -/
def IsHalfLineForcedMildSol (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (g r)) volume s t ∧
        x t = halfLineLinearEvol A t s (x s) +
          ∫ r in s..t, halfLineLinearEvol A t r (g r)

/-- Unfolding identity for `IsHalfLineForcedMildSol`. -/
lemma isHalfLineForcedMildSol_def (A : ℝ → X →L[ℝ] X) (g x : ℝ → X) :
    IsHalfLineForcedMildSol A g x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
          IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (g r)) volume s t ∧
            x t = halfLineLinearEvol A t s (x s) +
              ∫ r in s..t, halfLineLinearEvol A t r (g r) := by rfl

/-- Simp/grind characterization of `IsHalfLineForcedMildSol`. -/
@[simp, grind =]
lemma isHalfLineForcedMildSol_iff {A : ℝ → X →L[ℝ] X} {g x : ℝ → X} :
    IsHalfLineForcedMildSol A g x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
          IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (g r)) volume s t ∧
            x t = halfLineLinearEvol A t s (x s) +
              ∫ r in s..t, halfLineLinearEvol A t r (g r) := by rfl

/-- Classical solution of the semilinear half-line equation `x' = A(t) x + f(t, x)` on
`[0, ∞)`. -/
def IsHalfLineNonlinearSol (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) : Prop :=
  IsHalfLineForcedSol A (fun t ↦ f t (x t)) x

/-- Unfolding identity for `IsHalfLineNonlinearSol`. -/
lemma isHalfLineNonlinearSol_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) :
    IsHalfLineNonlinearSol A f x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 0) t := by rfl

/-- Simp/grind characterization of `IsHalfLineNonlinearSol`. -/
@[simp, grind =]
lemma isHalfLineNonlinearSol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {x : ℝ → X} :
    IsHalfLineNonlinearSol A f x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 0) t := by rfl

/-- Integral solution of the semilinear half-line equation `x' = A(t) x + f(t, x)` on
`[0, ∞)`. -/
def IsHalfLineNonlinearIntegralSol (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) : Prop :=
  IsHalfLineForcedIntegralSol A (fun t ↦ f t (x t)) x

/-- Unfolding identity for `IsHalfLineNonlinearIntegralSol`. -/
lemma isHalfLineNonlinearIntegralSol_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) :
    IsHalfLineNonlinearIntegralSol A f x ↔
      IsHalfLineForcedIntegralSol A (fun t ↦ f t (x t)) x := by rfl

/-- Simp/grind characterization of `IsHalfLineNonlinearIntegralSol`. -/
@[simp, grind =]
lemma isHalfLineNonlinearIntegralSol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {x : ℝ → X} :
    IsHalfLineNonlinearIntegralSol A f x ↔
      IsHalfLineForcedIntegralSol A (fun t ↦ f t (x t)) x := by rfl

/-- Global nonlinear evolution family `U : ℝ → ℝ → X → X` on `[0, ∞)` corresponding to the
semilinear equation `x' = A(t) x + f(t, x)`: diagonal identity, cocycle law, continuity of
`(t, x) ↦ U(s, t) x` for each fixed `s ≥ 0`, every trajectory `t ↦ U(t, s) v` solves `\eqref{sde}`,
and every classical solution `y` of `\eqref{sde}` satisfies `y(t) = U(t, s) y(s)`. -/
def IsHalfLineNonlinearEvol (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (U : ℝ → ℝ → X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ x : X, U t t x = x) ∧
    (∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → ∀ x : X, U t s (U s r x) = U t r x) ∧
    (∀ s : ℝ, 0 ≤ s → ContinuousOn (fun p : ℝ × X ↦ U s p.1 p.2) (Ici 0 ×ˢ univ)) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ v : X, IsHalfLineNonlinearSol A f (fun t ↦ U t s v)) ∧
    (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y t = U t s (y s))

/-- Unfolding identity for `IsHalfLineNonlinearEvol`. -/
lemma isHalfLineNonlinearEvol_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (U : ℝ → ℝ → X → X) :
    IsHalfLineNonlinearEvol A f U ↔
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, U t t x = x) ∧
        (∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → ∀ x : X, U t s (U s r x) = U t r x) ∧
        (∀ s : ℝ, 0 ≤ s → ContinuousOn (fun p : ℝ × X ↦ U s p.1 p.2) (Ici 0 ×ˢ univ)) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ v : X, IsHalfLineNonlinearSol A f (fun t ↦ U t s v)) ∧
        (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
          ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y t = U t s (y s)) := by rfl

/-- Simp/grind characterization of `IsHalfLineNonlinearEvol`. -/
@[simp, grind =]
lemma isHalfLineNonlinearEvol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {U : ℝ → ℝ → X → X} :
    IsHalfLineNonlinearEvol A f U ↔
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, U t t x = x) ∧
        (∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → ∀ x : X, U t s (U s r x) = U t r x) ∧
        (∀ s : ℝ, 0 ≤ s → ContinuousOn (fun p : ℝ × X ↦ U s p.1 p.2) (Ici 0 ×ˢ univ)) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ v : X, IsHalfLineNonlinearSol A f (fun t ↦ U t s v)) ∧
        (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
          ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y t = U t s (y s)) := by rfl

private lemma aestronglyMeasurable_clm_apply_of_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    {μ : Measure α} {B : α → X →L[ℝ] X} {v : α → X}
    (hB : Continuous B) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun r ↦ B r (v r)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp_aestronglyMeasurable
    (hB.aestronglyMeasurable.prodMk hv)

private lemma intervalIntegrable_clm_comp {B : ℝ → X →L[ℝ] X} {u : ℝ → X}
    (hB : Continuous B) {a b : ℝ} (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun r ↦ B r (u r)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hB.continuousOn (s := uIcc a b)
  have hmeas : AEStronglyMeasurable (fun r ↦ B r (u r)) (volume.restrict (uIoc a b)) :=
    aestronglyMeasurable_clm_apply_of_continuous hB hu.aestronglyMeasurable_restrict_uIoc
  refine (hu.norm.const_mul M).mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  exact ((B r).le_opNorm (u r)).trans
    (mul_le_mul_of_nonneg_right (hM r (uIoc_subset_uIcc hr)) (norm_nonneg _))

variable [CompleteSpace X]

/-- Any classical solution `x` of `x' = A(t) x` on `[0, ∞)` satisfies
`x(t) = T(t, s) x(s)` for all `t, s ≥ 0`. -/
theorem IsHalfLineLinearSol.eq_evol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {x : ℝ → X} (hx : IsHalfLineLinearSol A x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    x t = halfLineLinearEvol A t s (x s) := by
  let z : ℝ → X := fun r ↦ halfLineLinearEvol A 0 r (x r)
  have hz_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt z 0 (Ici 0) r := by
    intro r hr
    have hT := (hasDerivAt_halfLineLinearEvol_snd hA 0 hr).hasDerivWithinAt (s := Ici 0)
    have hx' := hx r hr
    simpa [z, ContinuousLinearMap.comp_apply, neg_add_cancel] using hT.clm_apply hx'
  have hz_diff : DifferentiableOn ℝ z (Ici 0) :=
    fun r hr ↦ (hz_deriv r hr).differentiableWithinAt
  have hz_fderiv : ∀ r ∈ Ici (0 : ℝ), fderivWithin ℝ z (Ici 0) r = 0 := by
    intro r hr
    have hfd := (hz_deriv r hr).hasFDerivWithinAt
    rw [hfd.fderivWithin (uniqueDiffOn_Ici (0 : ℝ) r hr)]
    ext
    simp
  have hz_eq : z t = z s := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    hz_diff hz_fderiv ht hs
  have happlied := congrArg (halfLineLinearEvol A t 0) hz_eq
  simpa only [z, halfLineLinearEvol_comp_apply hA t 0 t,
    halfLineLinearEvol_self hA, ContinuousLinearMap.id_apply,
    halfLineLinearEvol_comp_apply hA t 0 s] using happlied

/-- For every `s : ℝ` and `v : X`, `t ↦ T(t, s) v` is a classical solution of `x' = A(t) x`
on `[0, ∞)`. -/
theorem isHalfLineLinearSol_evol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    (s : ℝ) (v : X) :
    IsHalfLineLinearSol A (fun t ↦ halfLineLinearEvol A t s v) := by
  intro t ht
  have h := (hasDerivAt_halfLineLinearEvol_fst hA ht s).clm_apply (hasDerivAt_const t v)
  simpa only [map_zero, add_zero, ContinuousLinearMap.comp_apply] using h.hasDerivWithinAt

/-- Every classical forced solution `x' = A(t) x + g(t)` with locally interval-integrable forcing
is a mild variation-of-constants solution on `[0, ∞)`. -/
theorem IsHalfLineForcedSol.isHalfLineForcedMildSol {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {g x : ℝ → X}
    (hg_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hx : IsHalfLineForcedSol A g x) :
    IsHalfLineForcedMildSol A g x := by
  have hx_cont : ContinuousOn x (Ici 0) :=
    fun t ht ↦ (hx t ht).continuousWithinAt
  have hcomp_int : ∀ t a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (g r)) volume a b := by
    intro t a b ha hb
    have hB : Continuous (fun r ↦ halfLineLinearEvol A t r) :=
      (continuous_halfLineLinearEvol hA).comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegrable_clm_comp hB (hg_int a ha)).symm.trans
      (intervalIntegrable_clm_comp hB (hg_int b hb))
  refine ⟨hx_cont, fun t s ht hs ↦ ⟨hcomp_int t s t hs ht, ?_⟩⟩
  let z : ℝ → X := fun r ↦ halfLineLinearEvol A t r (x r)
  have hz_cont : ContinuousOn z (uIcc s t) := by
    have hB : ContinuousOn (fun r ↦ halfLineLinearEvol A t r) (uIcc s t) :=
      ((continuous_halfLineLinearEvol hA).comp (continuous_const.prodMk continuous_id)).continuousOn
    exact hB.clm_apply (hx_cont.mono (by
      intro r hr
      exact (le_min hs ht).trans hr.1))
  have hz_deriv : ∀ r ∈ Ioo (min s t) (max s t),
      HasDerivWithinAt z (halfLineLinearEvol A t r (g r)) (Ioi r) r := by
    intro r hr
    have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1.le
    have hrpos : 0 < r := (le_min hs ht).trans_lt hr.1
    have hT := (hasDerivAt_halfLineLinearEvol_snd hA t hr0).hasDerivWithinAt (s := Ioi r)
    have hx' : HasDerivAt x (A r (x r) + g r) r :=
      (hx r hr0).hasDerivAt (Ici_mem_nhds hrpos)
    have hsum := hT.clm_apply (hx'.hasDerivWithinAt (s := Ioi r))
    have heq : (-((halfLineLinearEvol A t r).comp (A r))) (x r) +
        halfLineLinearEvol A t r (A r (x r) + g r) = halfLineLinearEvol A t r (g r) := by
      simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply, map_add]
      abel
    rw [heq] at hsum
    exact hsum
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right hz_cont hz_deriv
    (hcomp_int t s t hs ht)
  dsimp only [z] at hint_eq
  rw [halfLineLinearEvol_self hA t] at hint_eq
  simp only [ContinuousLinearMap.id_apply] at hint_eq
  rw [hint_eq]
  abel

/-- Every mild variation-of-constants solution `x` of `x' = A(t) x + g(t)` on `[0, ∞)` is a
Carathéodory / integral solution of `x' = A(t) x + g(t)` on `[0, ∞)`. -/
theorem IsHalfLineForcedMildSol.isHalfLineForcedIntegralSol {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {g x : ℝ → X}
    (hx : IsHalfLineForcedMildSol A g x) :
    IsHalfLineForcedIntegralSol A g x := by
  have hg0 : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t := by
    intro t ht
    have hmild := (hx.2 t 0 ht le_rfl).1
    have hB : Continuous (fun r ↦ halfLineLinearEvol A r t) :=
      (continuous_halfLineLinearEvol hA).comp (continuous_id.prodMk continuous_const)
    simpa only [halfLineLinearEvol_comp_symm_apply hA] using
      intervalIntegrable_clm_comp hB hmild
  have hg_int : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → IntervalIntegrable g volume s t :=
    fun s t hs ht ↦ (hg0 s hs).symm.trans (hg0 t ht)
  have hAx_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u ↦ A u (x u)) volume 0 t := by
    intro t ht
    have hAx_cont : ContinuousOn (fun u ↦ A u (x u)) (uIcc 0 t) :=
      (hA.mono (fun u hu ↦ (uIcc_of_le ht ▸ hu).1)).clm_apply
        (hx.1.mono (fun u hu ↦ (uIcc_of_le ht ▸ hu).1))
    exact hAx_cont.intervalIntegrable
  have hfull_int : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun u ↦ A u (x u) + g u) volume 0 t :=
    fun t ht ↦ (hAx_int t ht).add (hg0 t ht)
  have h0 : ∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ r in (0 : ℝ)..t, (A r (x r) + g r) := by
    intro t ht
    have hbase : ∀ u : ℝ, 0 ≤ u →
        x u = halfLineLinearEvol A u 0 (x 0) +
          ∫ r in (0 : ℝ)..u, halfLineLinearEvol A u r (g r) :=
      fun u hu ↦ (hx.2 u 0 hu le_rfl).2
    have hfirst : ∫ u in (0 : ℝ)..t, halfLineClampGen A u (halfLineLinearEvol A u 0 (x 0)) =
        halfLineLinearEvol A t 0 (x 0) - x 0 := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ halfLineLinearEvol A τ 0 (x 0))
            (halfLineClampGen A u (halfLineLinearEvol A u 0 (x 0))) u := by
        intro u hu
        have hu0 : 0 ≤ u := (uIcc_of_le ht ▸ hu).1
        simpa only [halfLineClampGen_of_nonneg A hu0, ContinuousLinearMap.comp_apply,
          map_zero, add_zero] using
          (hasDerivAt_halfLineLinearEvol_fst hA hu0 0).clm_apply (hasDerivAt_const u (x 0))
      have hint_c : Continuous (fun u ↦ halfLineClampGen A u (halfLineLinearEvol A u 0 (x 0))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
          ((continuous_halfLineClampGen hA).prodMk
            (((continuous_halfLineLinearEvol hA).comp
              (continuous_id.prodMk continuous_const)).clm_apply continuous_const))
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint_c.intervalIntegrable 0 t)
      simpa only [halfLineLinearEvol_self hA, ContinuousLinearMap.id_apply] using hsub
    have hfirst' : ∫ u in (0 : ℝ)..t, A u (halfLineLinearEvol A u 0 (x 0)) =
        halfLineLinearEvol A t 0 (x 0) - x 0 := by
      refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans hfirst
      rw [uIcc_of_le ht] at hu
      rw [halfLineClampGen_of_nonneg A hu.1]
    let μ : Measure ℝ := volume.restrict (Ioc 0 t)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let K : ℝ × ℝ → X →L[ℝ] X := fun p ↦
      if p.2 ≤ p.1 then (halfLineClampGen A p.1).comp (halfLineLinearEvol A p.1 p.2) else 0
    have hK_cont : Continuous (fun p : ℝ × ℝ ↦
        (halfLineClampGen A p.1).comp (halfLineLinearEvol A p.1 p.2)) :=
      (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
        (((continuous_halfLineClampGen hA).comp continuous_fst).prodMk
          (continuous_halfLineLinearEvol hA))
    have hK_meas : StronglyMeasurable K :=
      hK_cont.stronglyMeasurable.ite (measurableSet_le measurable_snd measurable_fst)
        stronglyMeasurable_const
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hK_cont.continuousOn (s := Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t)
    have hK_bd : ∀ u ∈ Ioc (0 : ℝ) t, ∀ r ∈ Ioc (0 : ℝ) t, ‖K (u, r)‖ ≤ M := by
      intro u hu r hr
      dsimp only [K]
      split_ifs
      · exact hM (u, r) ⟨⟨hu.1.le, hu.2⟩, ⟨hr.1.le, hr.2⟩⟩
      · rw [norm_zero]
        exact (norm_nonneg _).trans (hM (t, t) ⟨⟨ht, le_rfl⟩, ⟨ht, le_rfl⟩⟩)
    have hg_meas : Integrable g μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hg0 t ht)
    let F : ℝ → ℝ → X := fun u r ↦ K (u, r) (g r)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp_aestronglyMeasurable
        (hK_meas.aestronglyMeasurable.prodMk
          (hg_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ M * ‖g p.2‖) (μ.prod μ) :=
        (hg_meas.norm.const_mul M).comp_snd μ
      refine hdom.mono' hF_meas ?_
      have hae_u : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc (0 : ℝ) t :=
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
          (ae_restrict_mem measurableSet_Ioc)
      have hae_r : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioc (0 : ℝ) t :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_u, hae_r] with p hu hr
      exact ((K p).le_opNorm (g p.2)).trans
        (mul_le_mul_of_nonneg_right (hK_bd p.1 hu p.2 hr) (norm_nonneg _))
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hLHS : (∫ u, ∫ r, F u r ∂μ ∂μ) =
        ∫ u in (0 : ℝ)..t, A u (∫ r in (0 : ℝ)..u, halfLineLinearEvol A u r (g r)) := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hu.1.le
      have hint_u : IntervalIntegrable (fun r ↦ halfLineLinearEvol A u r (g r)) volume 0 u :=
        (hx.2 u 0 hu0 le_rfl).1
      rw [← (A u).intervalIntegral_comp_comm hint_u, intervalIntegral.integral_of_le hu0]
      change (∫ r in Ioc 0 t, K (u, r) (g r)) = ∫ r in Ioc 0 u, A u (halfLineLinearEvol A u r (g r))
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases hrt : r ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem hrt]
        by_cases hru : r ≤ u
        · have hmem : r ∈ Ioc (0 : ℝ) u := ⟨hrt.1, hru⟩
          rw [indicator_of_mem hmem]
          simp [K, hru, halfLineClampGen_of_nonneg A hu0]
        · have hnot : r ∉ Ioc (0 : ℝ) u := fun h ↦ hru h.2
          rw [indicator_of_notMem hnot]
          simp [K, hru]
      · rw [indicator_of_notMem hrt, indicator_of_notMem]
        intro h
        exact hrt ⟨h.1, h.2.trans hu.2⟩
    have hRHS : (∫ r, ∫ u, F u r ∂μ ∂μ) =
        (∫ r in (0 : ℝ)..t, halfLineLinearEvol A t r (g r)) - ∫ r in (0 : ℝ)..t, g r := by
      rw [← intervalIntegral.integral_sub (hx.2 t 0 ht le_rfl).1 (hg0 t ht),
        intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrt : r ≤ t := hr.2
      have hr0 : 0 ≤ r := hr.1.le
      have hderiv : ∀ u ∈ uIcc r t,
          HasDerivAt (fun τ ↦ halfLineLinearEvol A τ r (g r))
            (halfLineClampGen A u (halfLineLinearEvol A u r (g r))) u := by
        intro u hu
        have hu0 : 0 ≤ u := hr0.trans (uIcc_of_le hrt ▸ hu).1
        simpa only [halfLineClampGen_of_nonneg A hu0, ContinuousLinearMap.comp_apply,
          map_zero, add_zero] using
          (hasDerivAt_halfLineLinearEvol_fst hA hu0 r).clm_apply (hasDerivAt_const u (g r))
      have hint_c : Continuous (fun u ↦ halfLineClampGen A u (halfLineLinearEvol A u r (g r))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
          ((continuous_halfLineClampGen hA).prodMk
            (((continuous_halfLineLinearEvol hA).comp
              (continuous_id.prodMk continuous_const)).clm_apply continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint_c.intervalIntegrable r t)
      have hftc' : ∫ u in r..t, A u (halfLineLinearEvol A u r (g r)) =
          halfLineLinearEvol A t r (g r) - g r := by
        refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans (by
          simpa only [halfLineLinearEvol_self hA, ContinuousLinearMap.id_apply] using hftc)
        rw [uIcc_of_le hrt] at hu
        rw [halfLineClampGen_of_nonneg A (hr0.trans hu.1)]
      rw [← hftc', intervalIntegral.integral_of_le hrt]
      change (∫ u in Ioc 0 t, K (u, r) (g r)) = ∫ u in Ioc r t, A u (halfLineLinearEvol A u r (g r))
      have hIoc_sub : Ioc r t ⊆ Ioc 0 t := fun u hu ↦ ⟨hr.1.trans hu.1, hu.2⟩
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with u hu_ne
      by_cases hut : u ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem hut]
        by_cases hru : r < u
        · have hmem : u ∈ Ioc r t := ⟨hru, hut.2⟩
          rw [indicator_of_mem hmem]
          have hu0 : 0 ≤ u := hut.1.le
          simp [K, hru.le, halfLineClampGen_of_nonneg A hu0]
        · have hnot : u ∉ Ioc r t := fun h ↦ hru h.1
          rw [indicator_of_notMem hnot]
          have hnot_le : ¬ r ≤ u := fun h ↦ hru (lt_of_le_of_ne h (Ne.symm hu_ne))
          simp [K, hnot_le]
      · rw [indicator_of_notMem hut, indicator_of_notMem (fun h ↦ hut (hIoc_sub h))]
    have hA1_int :
        IntervalIntegrable (fun u ↦ A u (halfLineLinearEvol A u 0 (x 0))) volume 0 t := by
      have hc : Continuous (fun u ↦ halfLineClampGen A u (halfLineLinearEvol A u 0 (x 0))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
          ((continuous_halfLineClampGen hA).prodMk
            (((continuous_halfLineLinearEvol hA).comp
              (continuous_id.prodMk continuous_const)).clm_apply continuous_const))
      refine (hc.intervalIntegrable 0 t).congr fun u hu ↦ ?_
      have hu0 : 0 ≤ u := (uIcc_of_le ht ▸ uIoc_subset_uIcc hu).1
      rw [halfLineClampGen_of_nonneg A hu0]
    have hA2_int : IntervalIntegrable
        (fun u ↦ A u (∫ r in (0 : ℝ)..u, halfLineLinearEvol A u r (g r))) volume 0 t := by
      refine ((hAx_int t ht).sub hA1_int).congr fun u hu ↦ ?_
      have hu0 : 0 ≤ u := (uIcc_of_le ht ▸ uIoc_subset_uIcc hu).1
      rw [hbase u hu0, map_add, add_sub_cancel_left]
    have hAx_eq : ∫ u in (0 : ℝ)..t, A u (x u) =
        (∫ u in (0 : ℝ)..t, A u (halfLineLinearEvol A u 0 (x 0))) +
          ∫ u in (0 : ℝ)..t, A u (∫ r in (0 : ℝ)..u, halfLineLinearEvol A u r (g r)) := by
      rw [← intervalIntegral.integral_add hA1_int hA2_int]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu0 : 0 ≤ u := (uIcc_of_le ht ▸ hu).1
      rw [hbase u hu0, map_add]
    have hA2_eq : ∫ u in (0 : ℝ)..t, A u (∫ r in (0 : ℝ)..u, halfLineLinearEvol A u r (g r)) =
        (∫ r in (0 : ℝ)..t, halfLineLinearEvol A t r (g r)) - ∫ r in (0 : ℝ)..t, g r :=
      hLHS.symm.trans (hswap.trans hRHS)
    rw [intervalIntegral.integral_add (hAx_int t ht) (hg0 t ht), hAx_eq, hfirst', hA2_eq,
      hbase t ht]
    abel
  refine ⟨hx.1, fun t s ht hs ↦ ⟨hg_int s t hs ht, ?_⟩⟩
  rw [← intervalIntegral.integral_interval_sub_left (hfull_int t ht) (hfull_int s hs)]
  have ht0 := h0 t ht
  have hs0 := h0 s hs
  rw [ht0, hs0]
  abel

/-- Every integral solution `x` of `x' = A(t) x + g(t)` on `[0, ∞)` is differentiable a.e. on
`[0, ∞)` with derivative `A(t) x(t) + g(t)`. -/
theorem IsHalfLineForcedIntegralSol.ae_hasDerivAt {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {g x : ℝ → X}
    (hx : IsHalfLineForcedIntegralSol A g x) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (A t (x t) + g t) t := by
  let F : ℝ → X := fun r ↦ A r (x r) + g r
  have hF_int : ∀ N : ℕ, IntervalIntegrable F volume 0 (N + 1 : ℝ) := by
    intro N
    have hN0 : (0 : ℝ) ≤ (N + 1 : ℝ) := by positivity
    have hAx : ContinuousOn (fun u ↦ A u (x u)) (uIcc 0 (N + 1 : ℝ)) :=
      (hA.mono (fun u hu ↦ (uIcc_of_le hN0 ▸ hu).1)).clm_apply
        (hx.1.mono (fun u hu ↦ (uIcc_of_le hN0 ▸ hu).1))
    exact hAx.intervalIntegrable.add (hx.2 (N + 1 : ℝ) 0 hN0 le_rfl).1
  have hae_all : ∀ᵐ t, ∀ N : ℕ, t ∈ uIcc (0 : ℝ) (N + 1 : ℝ) →
      ∀ c ∈ uIcc (0 : ℝ) (N + 1 : ℝ), HasDerivAt (fun τ ↦ ∫ r in c..τ, F r) (F t) t :=
    ae_all_iff.mpr fun N ↦ (hF_int N).ae_hasDerivAt_integral
  have hae_ne0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hae_all, hae_ne0] with t ht_deriv ht_ne ht_mem
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem (Ne.symm ht_ne)
  let N : ℕ := Nat.floor t
  have hlt : t < (N + 1 : ℝ) := Nat.lt_floor_add_one t
  have ht_uIcc : t ∈ uIcc (0 : ℝ) (N + 1 : ℝ) := by
    rw [uIcc_of_le (by positivity)]
    exact ⟨ht_pos.le, hlt.le⟩
  have h0_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) (N + 1 : ℝ) := by
    rw [uIcc_of_le (by positivity)]
    exact ⟨le_rfl, by positivity⟩
  have hderiv_int : HasDerivAt (fun τ ↦ x 0 + ∫ r in (0 : ℝ)..τ, F r) (F t) t :=
    (ht_deriv N ht_uIcc 0 h0_uIcc).const_add (x 0)
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_pos hlt] with u hu
  exact (hx.2 u 0 hu.1.le le_rfl).2

/-- If `A` and `g` are continuous on `[0, ∞)`, every Carathéodory / integral solution of
`x' = A(t) x + g(t)` on `[0, ∞)` is a classical solution everywhere on `[0, ∞)`. -/
theorem IsHalfLineForcedIntegralSol.isHalfLineForcedSol_of_continuousOn
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {g x : ℝ → X} (hg : ContinuousOn g (Ici 0))
    (hx : IsHalfLineForcedIntegralSol A g x) :
    IsHalfLineForcedSol A g x := by
  let F : ℝ → X := fun r ↦ A r (x r) + g r
  have hF_cont : ContinuousOn F (Ici 0) := (hA.clm_apply hx.1).add hg
  intro t ht
  have hF_int : IntervalIntegrable F volume 0 t :=
    (hF_cont.mono (fun r hr ↦ (uIcc_of_le ht ▸ hr).1)).intervalIntegrable
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hmeas : StronglyMeasurableAtFilter F (nhdsWithin (0 : ℝ) (Ioi 0)) volume :=
      (hF_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
    have hcont0 : ContinuousWithinAt F (Ioi 0) 0 :=
      (hF_cont 0 le_rfl).mono Ioi_subset_Ici_self
    have hderiv0 : HasDerivWithinAt (fun u ↦ x 0 + ∫ r in (0 : ℝ)..u, F r) (F 0) (Ici 0) 0 :=
      (intervalIntegral.integral_hasDerivWithinAt_right hF_int hmeas hcont0).const_add (x 0)
    refine hderiv0.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hx.2 u 0 hu le_rfl).2
    · exact (hx.2 0 0 le_rfl le_rfl).2
  · have hmeas : StronglyMeasurableAtFilter F (nhds t) volume :=
      (hF_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
    have hcontt : ContinuousAt F t := (hF_cont t ht).continuousAt (Ici_mem_nhds ht_pos)
    have hderivt : HasDerivAt (fun u ↦ x 0 + ∫ r in (0 : ℝ)..u, F r) (F t) t :=
      (intervalIntegral.integral_hasDerivAt_right hF_int hmeas hcontt).const_add (x 0)
    refine hderivt.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hx.2 u 0 hu le_rfl).2
    · exact (hx.2 t 0 ht le_rfl).2

/-- Every mild solution `x` of `x' = A(t) x + g(t)` on `[0, ∞)` is differentiable a.e. on
`[0, ∞)` with derivative `A(t) x(t) + g(t)`. -/
theorem IsHalfLineForcedMildSol.ae_hasDerivAt {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {g x : ℝ → X}
    (hx : IsHalfLineForcedMildSol A g x) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (A t (x t) + g t) t :=
  (hx.isHalfLineForcedIntegralSol hA).ae_hasDerivAt hA

/-- If `A` and `g` are continuous on `[0, ∞)`, every mild solution of `x' = A(t) x + g(t)` on
`[0, ∞)` is a classical solution everywhere on `[0, ∞)`. -/
theorem IsHalfLineForcedMildSol.isHalfLineForcedSol_of_continuousOn
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {g x : ℝ → X} (hg : ContinuousOn g (Ici 0))
    (hx : IsHalfLineForcedMildSol A g x) :
    IsHalfLineForcedSol A g x :=
  (hx.isHalfLineForcedIntegralSol hA).isHalfLineForcedSol_of_continuousOn hA hg

/-- If `A` and `f` are continuous, every classical solution of `x' = A(t) x + f(t, x)` on `[0, ∞)`
is an integral solution of `x' = A(t) x + f(t, x)` on `[0, ∞)`. -/
theorem IsHalfLineNonlinearSol.isHalfLineNonlinearIntegralSol
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {x : ℝ → X} (hx : IsHalfLineNonlinearSol A f x) :
    IsHalfLineNonlinearIntegralSol A f x := by
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hg_cont : ContinuousOn (fun r ↦ f r (x r)) (Ici 0) :=
    hf.comp (continuousOn_id.prodMk hx_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
  have hg_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun r ↦ f r (x r)) volume 0 t :=
    fun t ht ↦ (hg_cont.mono (fun r hr ↦ (uIcc_of_le ht ▸ hr).1)).intervalIntegrable
  exact (hx.isHalfLineForcedMildSol hA hg_int).isHalfLineForcedIntegralSol hA

/-- If `A` and `f` are continuous, every integral solution of `x' = A(t) x + f(t, x)` on `[0, ∞)`
is a classical solution of `x' = A(t) x + f(t, x)` on `[0, ∞)`. -/
theorem IsHalfLineNonlinearIntegralSol.isHalfLineNonlinearSol
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {x : ℝ → X} (hx : IsHalfLineNonlinearIntegralSol A f x) :
    IsHalfLineNonlinearSol A f x :=
  have hg_cont : ContinuousOn (fun r ↦ f r (x r)) (Ici 0) :=
    hf.comp (continuousOn_id.prodMk hx.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
  hx.isHalfLineForcedSol_of_continuousOn hA hg_cont

end Solutions

/-! ### Continuous multiscale projections and standing assumptions -/

section ContinuousMultiscale

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous-time multiscale decomposition indexed by pairwise disjoint finite sets `Ks`,
`Ku`, `Kc` consists of continuous linear operators `P k t : X →L[ℝ] X` summing to the identity at
every `t ≥ 0`, satisfying pairwise orthogonality `(P k t).comp (P l t) = 0` for distinct indices
`k ≠ l` in `Ks ∪ Ku ∪ Kc`, and such that each `t ↦ P k t` is Bochner-measurable on `[0, ∞)`. -/
def IsContinuousMultiscale {ι : Type*} (Ks Ku Kc : Finset ι)
    (P : ι → ℝ → X →L[ℝ] X) : Prop :=
  Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
  (∀ t : ℝ, 0 ≤ t → (∑ k ∈ Ks, P k t) + (∑ k ∈ Ku, P k t) + (∑ k ∈ Kc, P k t) =
    ContinuousLinearMap.id ℝ X) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
    k ≠ l → (P k t).comp (P l t) = 0) ∧
  (∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc →
    AEStronglyMeasurable (P k) (volume.restrict (Ici 0)))

/-- Unfolding equivalence for `IsContinuousMultiscale`. -/
lemma isContinuousMultiscale_def {ι : Type*} (Ks Ku Kc : Finset ι)
    (P : ι → ℝ → X →L[ℝ] X) :
    IsContinuousMultiscale Ks Ku Kc P ↔
      Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
      (∀ t : ℝ, 0 ≤ t → (∑ k ∈ Ks, P k t) + (∑ k ∈ Ku, P k t) + (∑ k ∈ Kc, P k t) =
        ContinuousLinearMap.id ℝ X) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
        k ≠ l → (P k t).comp (P l t) = 0) ∧
      (∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc →
        AEStronglyMeasurable (P k) (volume.restrict (Ici 0))) := by rfl

/-- Simp/grind characterization of `IsContinuousMultiscale`. -/
@[simp, grind =]
lemma isContinuousMultiscale_iff {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℝ → X →L[ℝ] X} :
    IsContinuousMultiscale Ks Ku Kc P ↔
      Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
      (∀ t : ℝ, 0 ≤ t → (∑ k ∈ Ks, P k t) + (∑ k ∈ Ku, P k t) + (∑ k ∈ Kc, P k t) =
        ContinuousLinearMap.id ℝ X) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
        k ≠ l → (P k t).comp (P l t) = 0) ∧
      (∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc →
        AEStronglyMeasurable (P k) (volume.restrict (Ici 0))) := by rfl

/-- Every operator `P k t` (`0 ≤ t`, `k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc`) in a continuous multiscale family
is idempotent. -/
theorem IsContinuousMultiscale.isIdempotentElem {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℝ → X →L[ℝ] X} (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc) {t : ℝ} (ht : 0 ≤ t) :
    IsIdempotentElem (P k t) := by
  classical
  rcases hmulti with ⟨hdsu, hdsc, hduc, hsum, horth, _⟩
  let K : Finset ι := Ks ∪ Ku ∪ Kc
  have hdisj_su_c : Disjoint (Ks ∪ Ku) Kc := Finset.disjoint_union_left.mpr ⟨hdsc, hduc⟩
  have hKsum : ∑ l ∈ K, P l t = ContinuousLinearMap.id ℝ X := by
    rw [Finset.sum_union hdisj_su_c, Finset.sum_union hdsu]
    exact hsum t ht
  have hkK : k ∈ K := by
    simp only [K, Finset.mem_union]
    tauto
  have hmem : ∀ l ∈ K, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc := by
    intro l hl
    simp only [K, Finset.mem_union] at hl
    tauto
  ext x
  have hKx : ∑ l ∈ K, P l t x = x := by
    simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hKsum x
  change P k t (P k t x) = P k t x
  calc
    P k t (P k t x) = ∑ l ∈ K, P k t (P l t x) := by
      symm
      refine Finset.sum_eq_single k (fun l hl hlk ↦ ?_) (fun hk' ↦ absurd hkK hk')
      simpa using DFunLike.congr_fun (horth t ht k hk l (hmem l hl) hlk.symm) x
    _ = P k t (∑ l ∈ K, P l t x) := (map_sum (P k t) _ _).symm
    _ = P k t x := by rw [hKx]

/-- Pointwise idempotence `P k t (P k t x) = P k t x` for `0 ≤ t` and `k ∈ Ks ∪ Ku ∪ Kc`. -/
theorem IsContinuousMultiscale.proj_idem_apply {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℝ → X →L[ℝ] X} (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    P k t (P k t x) = P k t x :=
  DFunLike.congr_fun (hmulti.isIdempotentElem hk ht) x

/-- The ranges `X_k(t) = P^k(t)(X)` across `Ks`, `Ku`, and `Kc` span `X` at every `t ≥ 0`. -/
theorem IsContinuousMultiscale.sup_range_eq_top {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℝ → X →L[ℝ] X} (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {t : ℝ} (ht : 0 ≤ t) :
    (⨆ k ∈ Ks, LinearMap.range (P k t : X →ₗ[ℝ] X)) ⊔
      (⨆ k ∈ Ku, LinearMap.range (P k t : X →ₗ[ℝ] X)) ⊔
      (⨆ k ∈ Kc, LinearMap.range (P k t : X →ₗ[ℝ] X)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : ((∑ k ∈ Ks, P k t) + (∑ k ∈ Ku, P k t) + (∑ k ∈ Kc, P k t)) x = x := by
    rw [hmulti.2.2.2.1 t ht, ContinuousLinearMap.id_apply]
  rw [← hx]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply]
  have hmem_finset : ∀ (S : Finset ι),
      (∑ k ∈ S, P k t x) ∈ ⨆ k ∈ S, LinearMap.range (P k t : X →ₗ[ℝ] X) := by
    intro S
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    exact (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ LinearMap.range (P k t : X →ₗ[ℝ] X)) k hk)
      ⟨x, rfl⟩
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (hmem_finset Ks) (hmem_finset Ku))
    (hmem_finset Kc)

/-- The ranges `X_k(t) = P^k(t)(X)` indexed by `{k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc}` are
independent submodules at every `t ≥ 0`. -/
theorem IsContinuousMultiscale.iSupIndep_range {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℝ → X →L[ℝ] X} (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {t : ℝ} (ht : 0 ≤ t) :
    iSupIndep (fun k : {k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc} ↦
      LinearMap.range (P k.1 t : X →ₗ[ℝ] X)) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hsup
  rcases hx with ⟨y, rfl⟩
  have hidem : P i.1 t (P i.1 t y) = P i.1 t y := hmulti.proj_idem_apply i.2 ht y
  have hle_ker : (⨆ (j : {k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc}) (_ : j ≠ i),
      LinearMap.range (P j.1 t : X →ₗ[ℝ] X)) ≤ LinearMap.ker (P i.1 t : X →ₗ[ℝ] X) := by
    refine iSup₂_le fun j hji ↦ ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    have hval_ne : i.1 ≠ j.1 := fun hEq ↦ hji (Subtype.ext hEq.symm)
    have hzero := DFunLike.congr_fun (hmulti.2.2.2.2.1 t ht i.1 i.2 j.1 j.2 hval_ne) z
    simpa using hzero
  have hker : P i.1 t (P i.1 t y) = 0 := hle_ker hsup
  exact hidem.symm.trans hker

/-- Standing Green-integral assumptions `\eqref{c1}`–`\eqref{c4}` for continuous-time multiscale
linearization: positivity `lam k > 0`, nonnegativity and measurability of `μ k, ν k` on `[0, ∞)`,
uniform boundedness of the `ν`-weighted Green integrals and `lam k`-bounds on the `μ`-weighted
Green integrals along `Ks` and `Ku`, with explicit `IntervalIntegrable` / `IntegrableOn`
guards. -/
def HasContinuousStandingAssumptions {ι : Type*} (A : ℝ → X →L[ℝ] X)
    (Ks Ku : Finset ι) (P : ι → ℝ → X →L[ℝ] X) (lam : ι → ℝ) (μ ν : ι → ℝ → ℝ) : Prop :=
  (∀ k, k ∈ Ks ∨ k ∈ Ku →
    0 < lam k ∧
    AEStronglyMeasurable (μ k) (volume.restrict (Ici 0)) ∧
    AEStronglyMeasurable (ν k) (volume.restrict (Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ μ k t) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ ν k t)) ∧
  (∀ k ∈ Ks,
    (∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) volume 0 t) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
    (∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) volume 0 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k)) ∧
  (∀ k ∈ Ku,
    (∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) (Ioi t) volume) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
    (∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) (Ioi t) volume) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k))

/-- Unfolding equivalence for `HasContinuousStandingAssumptions`. -/
lemma hasContinuousStandingAssumptions_def {ι : Type*} (A : ℝ → X →L[ℝ] X)
    (Ks Ku : Finset ι) (P : ι → ℝ → X →L[ℝ] X) (lam : ι → ℝ) (μ ν : ι → ℝ → ℝ) :
    HasContinuousStandingAssumptions A Ks Ku P lam μ ν ↔
      (∀ k, k ∈ Ks ∨ k ∈ Ku →
        0 < lam k ∧
        AEStronglyMeasurable (μ k) (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable (ν k) (volume.restrict (Ici 0)) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ μ k t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ ν k t)) ∧
      (∀ k ∈ Ks,
        (∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) volume 0 t) ∧
        (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
        (∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k)) ∧
      (∀ k ∈ Ku,
        (∀ t : ℝ, 0 ≤ t →
          IntegrableOn
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) (Ioi t) volume) ∧
        (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
        (∀ t : ℝ, 0 ≤ t →
          IntegrableOn
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) (Ioi t) volume) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k)) := by rfl

/-- Simp/grind characterization of `HasContinuousStandingAssumptions`. -/
@[simp, grind =]
lemma hasContinuousStandingAssumptions_iff {ι : Type*} {A : ℝ → X →L[ℝ] X}
    {Ks Ku : Finset ι} {P : ι → ℝ → X →L[ℝ] X} {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ} :
    HasContinuousStandingAssumptions A Ks Ku P lam μ ν ↔
      (∀ k, k ∈ Ks ∨ k ∈ Ku →
        0 < lam k ∧
        AEStronglyMeasurable (μ k) (volume.restrict (Ici 0)) ∧
        AEStronglyMeasurable (ν k) (volume.restrict (Ici 0)) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ μ k t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ ν k t)) ∧
      (∀ k ∈ Ks,
        (∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) volume 0 t) ∧
        (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
        (∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k)) ∧
      (∀ k ∈ Ku,
        (∀ t : ℝ, 0 ≤ t →
          IntegrableOn
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) (Ioi t) volume) ∧
        (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s) ≤ C) ∧
        (∀ t : ℝ, 0 ≤ t →
          IntegrableOn
            (fun s ↦ ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) (Ioi t) volume) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) ≤ lam k)) := by rfl

end ContinuousMultiscale

end Papers.arxiv_2203_03694
