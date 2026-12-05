module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1), https://arxiv.org/abs/2212.08828,
   DOI: https://doi.org/10.1007/s40818-025-00228-w. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Extremal Hypersurface Equation: Core Definitions and Gaussian Witness

This module defines the radial time-like extremal hypersurface Cauchy problem in $(1+3)$-dimensional
Minkowski space-time (equations `(1.4)`--`(1.6)`), the weighted radial Sobolev norms of
Definition 1.2, strong solutions of Definition 1.1, the Section 2 energy functionals, and the smooth
radial Gaussian initial datum $(\alpha e^{-r^2}, 0)$ with exact norm evaluation.

## Main declarations

- `R2`, `e0`, `radialProfile`, `radialProfile1`: canonical radial representation on
  `EuclideanSpace ℝ (Fin 2)` using `Function.IsRadial`.
- `radialDelta`, `IsRadialExtremalEq`, `IsQuasilinearRadialEq`, `IsClassicalRadialSolution`:
  the divergence-form PDE `(1.4)`, quasilinear wave form `(1.5)`, and Cauchy problem `(1.6)`.
- `h2RadNormSq`, `h1RadNormSq`, `MemH2Rad`, `MemH1Rad`, `initialDataNormSq`: Definition 1.2.
- `IsStrongSolution`: Definition 1.1.
- `energyE1`, `energyE1Hat`, `energyE2`, `energyE2Hat`, `spacetimeM`: Section 2 energies.
- `gaussianInitial`, `gaussianProfile`, `initialDataNormSq_gaussian`: smooth radial Gaussian datum
  with exact norm squared `2 * α ^ 2`.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

/-- Two-dimensional Euclidean spatial domain `ℝ²`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- First standard unit vector `e₀ = (1, 0) ∈ ℝ²`. -/
noncomputable def e0 : R2 := EuclideanSpace.single 0 1

@[simp]
lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

/-- Radial profile `r ↦ f (r • e₀)` of a function `f : ℝ² → ℝ`. -/
noncomputable def radialProfile1 (f : R2 → ℝ) (r : ℝ) : ℝ := f (r • e0)

/-- Space-time radial profile `(t, r) ↦ φ t (r • e₀)` of `φ : ℝ → ℝ² → ℝ`. -/
noncomputable def radialProfile (φ : ℝ → R2 → ℝ) (t r : ℝ) : ℝ := φ t (r • e0)

lemma radialProfile1_def (f : R2 → ℝ) (r : ℝ) :
    radialProfile1 f r = f (r • e0) := by rfl

lemma radialProfile_def (φ : ℝ → R2 → ℝ) (t r : ℝ) :
    radialProfile φ t r = φ t (r • e0) := by rfl

lemma radialProfile1_neg {f : R2 → ℝ} (hf : Function.IsRadial f) (r : ℝ) :
    radialProfile1 f (-r) = radialProfile1 f r := by
  apply hf
  simp [norm_smul, norm_e0]

lemma radialProfile_neg {φ : ℝ → R2 → ℝ} {t : ℝ} (hφ : Function.IsRadial (φ t)) (r : ℝ) :
    radialProfile φ t (-r) = radialProfile φ t r :=
  radialProfile1_neg hφ r

lemma radialProfile1_norm {f : R2 → ℝ} (hf : Function.IsRadial f) (x : R2) :
    radialProfile1 f ‖x‖ = f x := by
  apply hf
  simp [norm_smul, norm_e0]

lemma radialProfile1_deriv_zero {f : R2 → ℝ} (hf : Function.IsRadial f)
    (hd : DifferentiableAt ℝ (radialProfile1 f) 0) :
    deriv (radialProfile1 f) 0 = 0 := by
  have h1 : HasDerivAt (radialProfile1 f) (deriv (radialProfile1 f) 0) 0 := hd.hasDerivAt
  have h1' : HasDerivAt (radialProfile1 f) (deriv (radialProfile1 f) 0) (-0 : ℝ) := by
    simpa using h1
  have h2 : HasDerivAt (fun r ↦ radialProfile1 f (-r))
      (-deriv (radialProfile1 f) 0) 0 := by
    convert h1'.comp 0 (hasDerivAt_neg (0 : ℝ)) using 1
    · rfl
    · ring
  have heq : (fun r ↦ radialProfile1 f (-r)) = radialProfile1 f :=
    funext (radialProfile1_neg hf)
  rw [heq] at h2
  have huniq := h1.unique h2
  linarith

/-- Time derivative of a radial profile `u : ℝ → ℝ → ℝ` within `[0, T]`. -/
noncomputable def dtW (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  derivWithin (fun s ↦ u s r) (Icc 0 T) t

/-- Radial derivative of a profile `u : ℝ → ℝ → ℝ`. -/
noncomputable def dr (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun ρ ↦ u t ρ) r

/-- Second time derivative of a radial profile `u` within `[0, T]`. -/
noncomputable def dttW (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  derivWithin (fun s ↦ dtW T u s r) (Icc 0 T) t

/-- Mixed time-radial derivative of a radial profile `u` within `[0, T]`. -/
noncomputable def dtrW (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun ρ ↦ dtW T u t ρ) r

/-- Second radial derivative of a radial profile `u`. -/
noncomputable def drr (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun ρ ↦ dr u t ρ) r

lemma dtW_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    dtW T u t r = derivWithin (fun s ↦ u s r) (Icc 0 T) t := by rfl

lemma dr_def (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    dr u t r = deriv (fun ρ ↦ u t ρ) r := by rfl

lemma dttW_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    dttW T u t r = derivWithin (fun s ↦ dtW T u s r) (Icc 0 T) t := by rfl

lemma dtrW_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    dtrW T u t r = deriv (fun ρ ↦ dtW T u t ρ) r := by rfl

lemma drr_def (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    drr u t r = deriv (fun ρ ↦ dr u t ρ) r := by rfl

/-- The time-like Lorentz factor `Δ = 1 + φ_r² - φ_t²` (`main.tex:106`). -/
noncomputable def radialDelta (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2

lemma radialDelta_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialDelta T u t r = 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by rfl

/-- Time-like condition `Δ = 1 + φ_r² - φ_t² > 0` on `[0, T] × [0, ∞)` (`main.tex:92, 106`). -/
def IsTimelike (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ r ≥ 0, 0 < radialDelta T u t r

lemma isTimelike_iff (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsTimelike T u ↔ ∀ t ∈ Icc 0 T, ∀ r ≥ 0, 0 < radialDelta T u t r := by rfl

/-- Divergence form `(1.4)` of the radial extremal hypersurface equation (`main.tex:101-103`):
`(r φ_t / Δ^(1/2))_t - (r φ_r / Δ^(1/2))_r = 0` on `[0, T] × (0, ∞)`. -/
def IsRadialExtremalEq (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ r > 0,
    derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
      deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r = 0

/-- Quasilinear wave form `(1.5)` of the radial extremal hypersurface equation (`main.tex:113`):
`r(1 - φ_t²) φ_rr = r φ_tt (1 + φ_r²) - 2 r φ_t φ_r φ_tr - φ_r Δ`. -/
def IsQuasilinearRadialEq (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ r > 0,
    r * (1 - (dtW T u t r) ^ 2) * drr u t r =
      r * dttW T u t r * (1 + (dr u t r) ^ 2) -
        2 * r * dtW T u t r * dr u t r * dtrW T u t r -
        dr u t r * radialDelta T u t r

/-- Classical `C²` radial time-like solution of the Cauchy problem `(1.6)` on `[0, T] × ℝ²`
(`main.tex:142-153`). -/
structure IsClassicalRadialSolution (φ₀ φ₁ : R2 → ℝ) (T : ℝ) (φ : ℝ → R2 → ℝ) : Prop where
  /-- Positive time horizon `T > 0`. -/
  hT : 0 < T
  /-- Radial symmetry for every `t ∈ [0, T]`. -/
  radial : ∀ t ∈ Icc 0 T, Function.IsRadial (φ t)
  /-- `C²` regularity on `[0, T] × ℝ²`. -/
  contDiff : ContDiffOn ℝ 2 (Function.uncurry φ) (Icc 0 T ×ˢ (univ : Set R2))
  /-- Time-like condition `Δ = 1 + φ_r² - φ_t² > 0` on `[0, T] × [0, ∞)`. -/
  timelike : IsTimelike T (radialProfile φ)
  /-- Divergence-form extremal hypersurface PDE `(1.4)` on `[0, T] × (0, ∞)`. -/
  pde : IsRadialExtremalEq T (radialProfile φ)
  /-- Initial displacement `φ(0, x) = φ₀(x)`. -/
  init_pos : ∀ x : R2, φ 0 x = φ₀ x
  /-- Initial velocity `∂_t φ(0, r) = φ₁(r • e₀)` for all `r ≥ 0`. -/
  init_vel : ∀ r ≥ 0, dtW T (radialProfile φ) 0 r = radialProfile1 φ₁ r

/-- `C²` regularity of the radial profile `u(t, r) = φ(t, r • e₀)` on `[0, T] × ℝ`. -/
lemma contDiffOn_radialProfile {φ : ℝ → R2 → ℝ} {T : ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Icc 0 T ×ˢ (univ : Set R2))) :
    ContDiffOn ℝ 2 (Function.uncurry (radialProfile φ)) (Icc 0 T ×ˢ (univ : Set ℝ)) := by
  have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 • e0)) :=
    contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have heq : Function.uncurry (radialProfile φ) =
      Function.uncurry φ ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 • e0)) := rfl
  rw [heq]
  exact hφ.comp hmap.contDiffOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩)

/-- At `r = 0`, the radial derivative of any `C²` radial function vanishes for every
`t ∈ [0, T]`. -/
lemma dr_radialProfile_zero {φ : ℝ → R2 → ℝ} {T : ℝ}
    (hrad : ∀ t ∈ Icc 0 T, Function.IsRadial (φ t))
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Icc 0 T ×ˢ (univ : Set R2)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dr (radialProfile φ) t 0 = 0 := by
  have hu := contDiffOn_radialProfile hφ
  have h1 : ContDiffOn ℝ 2 (fun r ↦ radialProfile φ t r) univ := by
    have hconst : ContDiffOn ℝ 2 (fun r : ℝ ↦ (t, r)) univ :=
      contDiffOn_const.prodMk contDiffOn_id
    exact hu.comp hconst (fun r _ ↦ ⟨ht, mem_univ _⟩)
  have hdiff : DifferentiableAt ℝ (radialProfile φ t) 0 := by
    have h1' : ContDiff ℝ 2 (radialProfile φ t) := contDiffOn_univ.mp h1
    exact h1'.differentiable (by decide) 0
  exact radialProfile1_deriv_zero (hrad t ht) hdiff

/-- First and second partial derivatives (with symmetry of mixed partials) of any `C²` profile
on `[0, T] × ℝ`. -/
theorem radialProfile_partials {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ))) :
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ u s r) (dtW T u t r) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ u t ρ) (dr u t r) r) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ dtW T u t ρ) (dtrW T u t r) r) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ dr u t ρ) (drr u t r) r) := by
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have huniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) := huniq_t.prod uniqueDiffOn_univ
  have hdt : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ u s r) (dtW T u t r) (Icc 0 T) t := by
    intro t ht r
    have h1 : ContDiffOn ℝ 2 (fun s ↦ u s r) (Icc 0 T) :=
      hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact (h1.differentiableOn (by decide) t ht).hasDerivWithinAt
  have hdr : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ u t ρ) (dr u t r) r := by
    intro t ht r
    have h1 : ContDiff ℝ 2 (fun ρ ↦ u t ρ) :=
      contDiffOn_univ.mp (hu.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun ρ _ ↦ ⟨ht, mem_univ _⟩))
    exact (h1.differentiable (by decide) r).hasDerivAt
  have hdt_eq : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      dtW T u t r = fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) (t, r) (1, 0) := by
    intro t ht r
    have hdf := (hu.differentiableOn (by decide) (t, r) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have hmap : HasDerivWithinAt (fun s ↦ (s, r)) (1, 0) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) r)
    have hcomp := hdf.comp_hasDerivWithinAt t hmap
      (fun s (hs : s ∈ Icc 0 T) ↦ (⟨hs, mem_univ r⟩ : (s, r) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))
    exact hcomp.derivWithin (huniq_t t ht)
  have hdr_eq : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      dr u t r = fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) (t, r) (0, 1) := by
    intro t ht r
    have hdf := (hu.differentiableOn (by decide) (t, r) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have hmap : HasDerivAt (fun ρ ↦ (t, ρ)) (0, 1) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    have hcomp := hdf.comp_hasDerivWithinAt r (hmap.hasDerivWithinAt (s := univ))
      (fun ρ _ ↦ (⟨ht, mem_univ ρ⟩ : (t, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))
    exact (hasDerivWithinAt_univ.mp hcomp).deriv
  have hfderiv_c1 : ContDiffOn ℝ 1
      (fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ)) (Icc 0 T ×ˢ univ) :=
    hu.fderivWithin huniq (m := 1) (by decide)
  have hdt_c1 : ContDiffOn ℝ 1 (Function.uncurry (dtW T u)) (Icc 0 T ×ˢ univ) := by
    refine (hfderiv_c1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    intro p hp
    exact hdt_eq p.1 hp.1 p.2
  have hdr_c1 : ContDiffOn ℝ 1 (Function.uncurry (dr u)) (Icc 0 T ×ˢ univ) := by
    refine (hfderiv_c1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    intro p hp
    exact hdr_eq p.1 hp.1 p.2
  have hdtt : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t := by
    intro t ht r
    have h1 : ContDiffOn ℝ 1 (fun s ↦ dtW T u s r) (Icc 0 T) :=
      hdt_c1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact (h1.differentiableOn (by decide) t ht).hasDerivWithinAt
  have hdtr_r : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ dtW T u t ρ) (dtrW T u t r) r := by
    intro t ht r
    have h1 : ContDiff ℝ 1 (fun ρ ↦ dtW T u t ρ) :=
      contDiffOn_univ.mp (hdt_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun ρ _ ↦ ⟨ht, mem_univ _⟩))
    exact (h1.differentiable (by decide) r).hasDerivAt
  have hdrr : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun ρ ↦ dr u t ρ) (drr u t r) r := by
    intro t ht r
    have h1 : ContDiff ℝ 1 (fun ρ ↦ dr u t ρ) :=
      contDiffOn_univ.mp (hdr_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun ρ _ ↦ ⟨ht, mem_univ _⟩))
    exact (h1.differentiable (by decide) r).hasDerivAt
  have hsymm : ∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t := by
    intro t ht r
    have h1 : ContDiffOn ℝ 1 (fun s ↦ dr u s r) (Icc 0 T) :=
      hdr_c1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have hderiv_s : HasDerivWithinAt (fun s ↦ dr u s r)
        (derivWithin (fun s ↦ dr u s r) (Icc 0 T) t) (Icc 0 T) t :=
      (h1.differentiableOn (by decide) t ht).hasDerivWithinAt
    have hcont_lhs : ContinuousOn (fun s ↦ derivWithin (fun s' ↦ dr u s' r) (Icc 0 T) s)
        (Icc 0 T) := by
      have hfd := (hdr_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn
      have hmap : ContinuousOn (fun s ↦ (s, r)) (Icc 0 T) :=
        continuousOn_id.prodMk continuousOn_const
      refine ((hfd.comp hmap (fun s hs ↦ ⟨hs, mem_univ _⟩)).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
      intro s hs
      have hdf := (hdr_c1.differentiableOn (by decide) (s, r) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      have hm : HasDerivWithinAt (fun s' ↦ (s', r)) (1, 0) (Icc 0 T) s :=
        (hasDerivWithinAt_id s (Icc 0 T)).prodMk (hasDerivWithinAt_const s (Icc 0 T) r)
      exact (hdf.comp_hasDerivWithinAt s hm
        (fun s' (hs' : s' ∈ Icc 0 T) ↦
          (⟨hs', mem_univ r⟩ : (s', r) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))).derivWithin (huniq_t s hs)
    have hcont_rhs : ContinuousOn (fun s ↦ dtrW T u s r) (Icc 0 T) := by
      have hfd := (hdt_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn
      have hmap : ContinuousOn (fun s ↦ (s, r)) (Icc 0 T) :=
        continuousOn_id.prodMk continuousOn_const
      refine ((hfd.comp hmap (fun s hs ↦ ⟨hs, mem_univ _⟩)).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
      intro s hs
      have hdf := (hdt_c1.differentiableOn (by decide) (s, r) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      have hm : HasDerivAt (fun ρ ↦ (s, ρ)) (0, 1) r :=
        (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
      exact (hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt r
        (hm.hasDerivWithinAt (s := univ))
        (fun ρ _ ↦ (⟨hs, mem_univ ρ⟩ : (s, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))).deriv
    have heq_open : EqOn (fun s ↦ derivWithin (fun s' ↦ dr u s' r) (Icc 0 T) s)
        (fun s ↦ dtrW T u s r) (Ioo 0 T) := by
      intro s hs
      have hnhds : Icc 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, r) :=
        prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
      have hc2 : ContDiffAt ℝ 2 (Function.uncurry u) (s, r) := hu.contDiffAt hnhds
      have h2 := hc2.isSymmSndFDerivAt (by simp)
      have hsym := h2.eq (1, 0) (0, 1)
      have h_lhs : derivWithin (fun s' ↦ dr u s' r) (Icc 0 T) s =
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r) (1, 0) (0, 1) := by
        have hloc : (fun p : ℝ × ℝ ↦ dr u p.1 p.2) =ᶠ[𝓝 (s, r)]
            (fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) := by
          have hmem : Ioo 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, r) :=
            prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) univ_mem
          filter_upwards [hmem] with p hp
          rw [hdr_eq p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2]
          rw [fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) univ_mem)]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (s, r) :=
          (hc2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
        have hfd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ dr u p.1 p.2)
            ((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r)).flip (0, 1)) (s, r) := by
          have h0 := (hdiff_fd.hasFDerivAt.clm_apply
            (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (s, r))).congr_of_eventuallyEq hloc
          simpa using h0
        have hm : HasDerivAt (fun s' ↦ (s', r)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s r)
        have hc := hfd1.comp_hasDerivAt s hm
        have hc' : HasDerivAt (fun s' ↦ dr u s' r)
            (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r)).flip (0, 1)) (1, 0)) s := hc
        rw [hc'.hasDerivWithinAt.derivWithin (huniq_t s ⟨hs.1.le, hs.2.le⟩)]
        rfl
      have h_rhs : dtrW T u s r =
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r) (0, 1) (1, 0) := by
        have hloc : (fun p : ℝ × ℝ ↦ dtW T u p.1 p.2) =ᶠ[𝓝 (s, r)]
            (fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) := by
          have hmem : Ioo 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, r) :=
            prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) univ_mem
          filter_upwards [hmem] with p hp
          rw [hdt_eq p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2]
          rw [fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) univ_mem)]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (s, r) :=
          (hc2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
        have hfd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ dtW T u p.1 p.2)
            ((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r)).flip (1, 0)) (s, r) := by
          have h0 := (hdiff_fd.hasFDerivAt.clm_apply
            (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (s, r))).congr_of_eventuallyEq hloc
          simpa using h0
        have hm : HasDerivAt (fun ρ ↦ (s, ρ)) (0, 1) r :=
          (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
        have hc := hfd1.comp_hasDerivAt r hm
        have hc' : HasDerivAt (fun ρ ↦ dtW T u s ρ)
            (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, r)).flip (1, 0)) (0, 1)) r := hc
        exact hc'.deriv
      dsimp only
      rw [h_lhs, h_rhs, hsym]
    have hcl : Icc 0 T ⊆ closure (Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
    have heq_all : EqOn (fun s ↦ derivWithin (fun s' ↦ dr u s' r) (Icc 0 T) s)
        (fun s ↦ dtrW T u s r) (Icc 0 T) :=
      heq_open.of_subset_closure hcont_lhs hcont_rhs Ioo_subset_Icc_self hcl
    have heq_t : derivWithin (fun s' ↦ dr u s' r) (Icc 0 T) t = dtrW T u t r := heq_all ht
    rw [heq_t] at hderiv_s
    exact hderiv_s
  exact ⟨hdt, hdr, hdtt, hsymm, hdtr_r, hdrr⟩

/-- Continuity of the first and second partial derivatives of any `C²` profile on `[0, T] × ℝ`. -/
theorem radialProfile_cont_partials {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ))) :
    ContinuousOn (Function.uncurry (dtW T u)) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (Function.uncurry (dr u)) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (Function.uncurry (dttW T u)) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (Function.uncurry (dtrW T u)) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (Function.uncurry (drr u)) (Icc 0 T ×ˢ (univ : Set ℝ)) := by
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have huniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) := huniq_t.prod uniqueDiffOn_univ
  have hfderiv_c1 : ContDiffOn ℝ 1
      (fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ)) (Icc 0 T ×ˢ univ) :=
    hu.fderivWithin huniq (m := 1) (by decide)
  have hdt_eq : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      Function.uncurry (dtW T u) p =
        fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) p (1, 0) := by
    intro p hp
    have hdf := (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivWithinAt (fun s ↦ (s, p.2)) (1, 0) (Icc 0 T) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc 0 T)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 T) p.2)
    exact (hdf.comp_hasDerivWithinAt p.1 hm
      (fun s (hs : s ∈ Icc 0 T) ↦
        (⟨hs, mem_univ p.2⟩ : (s, p.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))).derivWithin
      (huniq_t p.1 hp.1)
  have hdr_eq : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      Function.uncurry (dr u) p =
        fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) p (0, 1) := by
    intro p hp
    have hdf := (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivAt (fun ρ ↦ (p.1, ρ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt p.2
      (hm.hasDerivWithinAt (s := univ))
      (fun ρ _ ↦ (⟨hp.1, mem_univ ρ⟩ : (p.1, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))).deriv
  have hdt_c1 : ContDiffOn ℝ 1 (Function.uncurry (dtW T u)) (Icc 0 T ×ˢ univ) :=
    (hfderiv_c1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr hdt_eq
  have hdr_c1 : ContDiffOn ℝ 1 (Function.uncurry (dr u)) (Icc 0 T ×ˢ univ) :=
    (hfderiv_c1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr hdr_eq
  have hdtt_cont : ContinuousOn (Function.uncurry (dttW T u)) (Icc 0 T ×ˢ univ) := by
    refine ((hdt_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn.clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    intro p hp
    have hdf := (hdt_c1.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivWithinAt (fun s ↦ (s, p.2)) (1, 0) (Icc 0 T) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc 0 T)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 T) p.2)
    exact (hdf.comp_hasDerivWithinAt p.1 hm
      (fun s (hs : s ∈ Icc 0 T) ↦
        (⟨hs, mem_univ p.2⟩ : (s, p.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))).derivWithin
      (huniq_t p.1 hp.1)
  have hdtr_cont : ContinuousOn (Function.uncurry (dtrW T u)) (Icc 0 T ×ˢ univ) := by
    refine ((hdt_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn.clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    intro p hp
    have hdf := (hdt_c1.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivAt (fun ρ ↦ (p.1, ρ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt p.2
      (hm.hasDerivWithinAt (s := univ))
      (fun ρ _ ↦ (⟨hp.1, mem_univ ρ⟩ : (p.1, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))).deriv
  have hdrr_cont : ContinuousOn (Function.uncurry (drr u)) (Icc 0 T ×ˢ univ) := by
    refine ((hdr_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn.clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    intro p hp
    have hdf := (hdr_c1.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivAt (fun ρ ↦ (p.1, ρ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt p.2
      (hm.hasDerivWithinAt (s := univ))
      (fun ρ _ ↦ (⟨hp.1, mem_univ ρ⟩ : (p.1, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))).deriv
  exact ⟨hdt_c1.continuousOn, hdr_c1.continuousOn, hdtt_cont, hdtr_cont, hdrr_cont⟩

/-- Equivalence between the divergence form `(1.4)` and quasilinear wave form `(1.5)` of the radial
extremal hypersurface equation (`main.tex:101-114`) for any `C²` time-like radial profile. -/
theorem isRadialExtremalEq_iff_isQuasilinearRadialEq {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) :
    IsRadialExtremalEq T u ↔ IsQuasilinearRadialEq T u := by
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hcalc : ∀ t ∈ Icc 0 T, ∀ r > 0,
      derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
        deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      (r * dttW T u t r * (1 + (dr u t r) ^ 2) - 2 * r * dtW T u t r * dr u t r * dtrW T u t r -
        dr u t r * radialDelta T u t r - r * (1 - (dtW T u t r) ^ 2) * drr u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) := by
    intro t ht r hr
    have hΔ : 0 < radialDelta T u t r := htl t ht r hr.le
    have hsq : Real.sqrt (radialDelta T u t r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
    have hΔt : HasDerivWithinAt (fun s ↦ radialDelta T u s r)
        (2 * dr u t r * dtrW T u t r - 2 * dtW T u t r * dttW T u t r) (Icc 0 T) t := by
      have h1 : HasDerivWithinAt (fun s ↦ (dr u s r) ^ 2) (2 * dr u t r * dtrW T u t r)
          (Icc 0 T) t := by
        convert (hdr_t t ht r).pow 2 using 1
        ring
      have h2 : HasDerivWithinAt (fun s ↦ (dtW T u s r) ^ 2) (2 * dtW T u t r * dttW T u t r)
          (Icc 0 T) t := by
        convert (hdtt t ht r).pow 2 using 1
        ring
      have h3 := ((hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add h1).sub h2
      convert h3 using 1
      · ext s; rfl
      · ring
    have hΔr : HasDerivAt (fun ρ ↦ radialDelta T u t ρ)
        (2 * dr u t r * drr u t r - 2 * dtW T u t r * dtrW T u t r) r := by
      have h1 : HasDerivAt (fun ρ ↦ (dr u t ρ) ^ 2) (2 * dr u t r * drr u t r) r := by
        convert (hdrr t ht r).pow 2 using 1
        ring
      have h2 : HasDerivAt (fun ρ ↦ (dtW T u t ρ) ^ 2) (2 * dtW T u t r * dtrW T u t r) r := by
        convert (hdtr t ht r).pow 2 using 1
        ring
      have h3 := ((hasDerivAt_const r (1 : ℝ)).add h1).sub h2
      convert h3 using 1
      · ext ρ; rfl
      · ring
    have hsq_t : HasDerivWithinAt (fun s ↦ Real.sqrt (radialDelta T u s r))
        ((2 * dr u t r * dtrW T u t r - 2 * dtW T u t r * dttW T u t r) /
          (2 * Real.sqrt (radialDelta T u t r))) (Icc 0 T) t :=
      hΔt.sqrt hΔ.ne'
    have hsq_r : HasDerivAt (fun ρ ↦ Real.sqrt (radialDelta T u t ρ))
        ((2 * dr u t r * drr u t r - 2 * dtW T u t r * dtrW T u t r) /
          (2 * Real.sqrt (radialDelta T u t r))) r :=
      hΔr.sqrt hΔ.ne'
    have hnum_t : HasDerivWithinAt (fun s ↦ r * dtW T u s r) (r * dttW T u t r) (Icc 0 T) t :=
      (hdtt t ht r).const_mul r
    have hnum_r : HasDerivAt (fun ρ ↦ ρ * dr u t ρ) (dr u t r + r * drr u t r) r := by
      convert (hasDerivAt_id r).mul (hdrr t ht r) using 1
      · ext ρ; rfl
      · simp
    have hdiv_t : derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r))
        (Icc 0 T) t =
        (r * dttW T u t r * Real.sqrt (radialDelta T u t r) -
          r * dtW T u t r *
            ((2 * dr u t r * dtrW T u t r - 2 * dtW T u t r * dttW T u t r) /
              (2 * Real.sqrt (radialDelta T u t r)))) /
          Real.sqrt (radialDelta T u t r) ^ 2 :=
      (hnum_t.div hsq_t hsq).derivWithin (huniq_t t ht)
    have hdiv_r : deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
        ((dr u t r + r * drr u t r) * Real.sqrt (radialDelta T u t r) -
          r * dr u t r *
            ((2 * dr u t r * drr u t r - 2 * dtW T u t r * dtrW T u t r) /
              (2 * Real.sqrt (radialDelta T u t r)))) /
          Real.sqrt (radialDelta T u t r) ^ 2 :=
      (hnum_r.div hsq_r hsq).deriv
    rw [hdiv_t, hdiv_r]
    have hsq2 : Real.sqrt (radialDelta T u t r) ^ 2 = radialDelta T u t r :=
      Real.sq_sqrt hΔ.le
    have hΔne : radialDelta T u t r ≠ 0 := hΔ.ne'
    field_simp [hsq, hΔne]
    rw [hsq2]
    rw [show radialDelta T u t r = 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 from rfl]
    ring
  constructor
  · intro hpde t ht r hr
    have h0 := hpde t ht r hr
    rw [hcalc t ht r hr] at h0
    have hden : radialDelta T u t r * Real.sqrt (radialDelta T u t r) ≠ 0 :=
      mul_ne_zero (htl t ht r hr.le).ne' (Real.sqrt_pos.mpr (htl t ht r hr.le)).ne'
    have hnum := (div_eq_zero_iff.mp h0).resolve_right hden
    linarith
  · intro hq t ht r hr
    rw [hcalc t ht r hr]
    have h1 := hq t ht r hr
    rw [show r * dttW T u t r * (1 + dr u t r ^ 2) - 2 * r * dtW T u t r * dr u t r * dtrW T u t r -
      dr u t r * radialDelta T u t r - r * (1 - dtW T u t r ^ 2) * drr u t r = 0 by linarith]
    exact zero_div _

/-! ### Definition 1.2: Weighted Radial Sobolev Norms -/

/-- Squared `H²_rad(ℝ²)` norm `∫₀^∞ (r g''(r)² + g'(r)² / r) dr` (`main.tex:162`). -/
noncomputable def h2RadNormSq (g : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (r * (deriv (deriv g) r) ^ 2 + (deriv g r) ^ 2 / r)

/-- Squared `H¹_rad(ℝ²)` norm `∫₀^∞ (r g'(r)² + g(r)² / r) dr` (`main.tex:162`). -/
noncomputable def h1RadNormSq (g : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (r * (deriv g r) ^ 2 + (g r) ^ 2 / r)

/-- Integrability predicate guarding the `H²_rad(ℝ²)` norm integral (`main.tex:162`). -/
def MemH2Rad (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun r : ℝ ↦ r * (deriv (deriv g) r) ^ 2 + (deriv g r) ^ 2 / r) (Ioi 0)

/-- Integrability predicate guarding the `H¹_rad(ℝ²)` norm integral (`main.tex:162`). -/
def MemH1Rad (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun r : ℝ ↦ r * (deriv g r) ^ 2 + (g r) ^ 2 / r) (Ioi 0)

/-- Squared norm `‖(φ₀, φ₁)‖²_{H²_rad(ℝ²) × H¹_rad(ℝ²)}` of Definition 1.2 (`main.tex:162`). -/
noncomputable def initialDataNormSq (φ₀ φ₁ : R2 → ℝ) : ℝ :=
  h2RadNormSq (radialProfile1 φ₀) + h1RadNormSq (radialProfile1 φ₁)

lemma h2RadNormSq_def (g : ℝ → ℝ) :
    h2RadNormSq g = ∫ r in Ioi (0 : ℝ), (r * (deriv (deriv g) r) ^ 2 + (deriv g r) ^ 2 / r) := by
  rfl

lemma h1RadNormSq_def (g : ℝ → ℝ) :
    h1RadNormSq g = ∫ r in Ioi (0 : ℝ), (r * (deriv g r) ^ 2 + (g r) ^ 2 / r) := by rfl

lemma memH2Rad_iff (g : ℝ → ℝ) :
    MemH2Rad g ↔
      IntegrableOn (fun r : ℝ ↦ r * (deriv (deriv g) r) ^ 2 + (deriv g r) ^ 2 / r) (Ioi 0) := by
  rfl

lemma memH1Rad_iff (g : ℝ → ℝ) :
    MemH1Rad g ↔
      IntegrableOn (fun r : ℝ ↦ r * (deriv g r) ^ 2 + (g r) ^ 2 / r) (Ioi 0) := by rfl

lemma initialDataNormSq_def (φ₀ φ₁ : R2 → ℝ) :
    initialDataNormSq φ₀ φ₁ =
      h2RadNormSq (radialProfile1 φ₀) + h1RadNormSq (radialProfile1 φ₁) := by rfl

lemma h2RadNormSq_nonneg (g : ℝ → ℝ) : 0 ≤ h2RadNormSq g := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  have hr' : 0 ≤ r := le_of_lt hr
  positivity

lemma h1RadNormSq_nonneg (g : ℝ → ℝ) : 0 ≤ h1RadNormSq g := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  have hr' : 0 ≤ r := le_of_lt hr
  positivity

lemma initialDataNormSq_nonneg (φ₀ φ₁ : R2 → ℝ) : 0 ≤ initialDataNormSq φ₀ φ₁ :=
  add_nonneg (h2RadNormSq_nonneg _) (h1RadNormSq_nonneg _)

/-! ### Definition 1.1: Strong Solutions -/

/-- Strong solution of `(1.6)` on `[0, T]` with initial data `(φ₀, φ₁) ∈ H²_rad(ℝ²) × H¹_rad(ℝ²)`
(Definition 1.1, `main.tex:155-158`): weak-* limit in
`L^∞([0, T], H²_rad(ℝ²)) ∩ W^{1,∞}([0, T], H¹_rad(ℝ²))` of smooth radial solutions `φ^{(n)}`
whose smooth radial initial data converge strongly in `H²_rad(ℝ²) × H¹_rad(ℝ²)` (Definition 1.2). -/
structure IsStrongSolution (φ₀ φ₁ : R2 → ℝ) (T : ℝ) (φ : ℝ → R2 → ℝ) : Prop where
  /-- Positive time horizon `T > 0`. -/
  hT : 0 < T
  /-- Approximating sequence of smooth radial initial data and solutions `φ^{(n)}`. -/
  approx :
    ∃ (φ₀n φ₁n : ℕ → R2 → ℝ) (φn : ℕ → ℝ → R2 → ℝ) (M : ℝ),
      (∀ n, IsClassicalRadialSolution (φ₀n n) (φ₁n n) T (φn n)) ∧
      (∀ n, ContDiffOn ℝ ⊤ (Function.uncurry (φn n)) (Icc 0 T ×ˢ (univ : Set R2))) ∧
      (∀ n, MemH2Rad (radialProfile1 (φ₀n n)) ∧ MemH1Rad (radialProfile1 (φ₁n n))) ∧
      Tendsto (fun n ↦ initialDataNormSq
        (fun x ↦ φ₀n n x - φ₀ x) (fun x ↦ φ₁n n x - φ₁ x)) atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        MemH2Rad (radialProfile (φn n) t) ∧
        MemH1Rad (dtW T (radialProfile (φn n)) t) ∧
        h2RadNormSq (radialProfile (φn n) t) +
          h1RadNormSq (dtW T (radialProfile (φn n)) t) ≤ M) ∧
      (∀ ψ₂ ψ₁ : ℝ → ℝ → ℝ,
        IntegrableOn (fun p : ℝ × ℝ ↦
          (p.2 * (ψ₂ p.1 p.2) ^ 2 + (ψ₁ p.1 p.2) ^ 2 / p.2)) (Icc 0 T ×ˢ Ioi 0) →
        Tendsto (fun n ↦
          ∫ p in Icc 0 T ×ˢ Ioi (0 : ℝ),
            (p.2 * drr (radialProfile (φn n)) p.1 p.2 * ψ₂ p.1 p.2 +
              dtW T (radialProfile (φn n)) p.1 p.2 * ψ₁ p.1 p.2 / p.2))
          atTop
          (𝓝 (∫ p in Icc 0 T ×ˢ Ioi (0 : ℝ),
            (p.2 * drr (radialProfile φ) p.1 p.2 * ψ₂ p.1 p.2 +
              dtW T (radialProfile φ) p.1 p.2 * ψ₁ p.1 p.2 / p.2))))

/-! ### Section 2 Energy Functionals (`E₁, Ê₁, E₂, Ê₂, M`; `main.tex:203-217, 254-256`) -/

/-- Weighted lower-order energy `E₁(t) = ∫ (φ_t² + φ_r²)/r dr` (`main.tex:204`). -/
noncomputable def energyE1 (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ((dtW T u t r) ^ 2 + (dr u t r) ^ 2) / r

/-- Modified energy `Ê₁(t) = ∫ (1/2) (φ_r² + φ_t²)/(r Δ^(1/2)) dr` (`main.tex:208`). -/
noncomputable def energyE1Hat (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    (1 / 2 : ℝ) * (((dr u t r) ^ 2 + (dtW T u t r) ^ 2) /
      (r * Real.sqrt (radialDelta T u t r)))

/-- Second-order energy `E₂(t) = ∫ (φ_tt² + φ_tr² + φ_rr²) r dr` (`main.tex:212`). -/
noncomputable def energyE2 (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    ((dttW T u t r) ^ 2 + (dtrW T u t r) ^ 2 + (drr u t r) ^ 2) * r

/-- Modified second-order energy `Ê₂(t)` (`main.tex:216`). -/
noncomputable def energyE2Hat (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    (1 / 2 : ℝ) *
      (((dtrW T u t r) ^ 2 * (1 - (dtW T u t r) ^ 2) +
        (dttW T u t r) ^ 2 * (1 + (dr u t r) ^ 2)) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r))) * r

/-- Space-time Morawetz-type integral `M(t) = ∫₀^t ∫ (φ_t² + φ_r²)/r² dr ds` (`main.tex:255`). -/
noncomputable def spacetimeM (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ),
    ((dtW T u p.1 p.2) ^ 2 + (dr u p.1 p.2) ^ 2) / p.2 ^ 2

lemma energyE1_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    energyE1 T u t = ∫ r in Ioi (0 : ℝ), ((dtW T u t r) ^ 2 + (dr u t r) ^ 2) / r := by rfl

lemma energyE1Hat_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    energyE1Hat T u t =
      ∫ r in Ioi (0 : ℝ),
        (1 / 2 : ℝ) * (((dr u t r) ^ 2 + (dtW T u t r) ^ 2) /
          (r * Real.sqrt (radialDelta T u t r))) := by rfl

lemma energyE2_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    energyE2 T u t =
      ∫ r in Ioi (0 : ℝ),
        ((dttW T u t r) ^ 2 + (dtrW T u t r) ^ 2 + (drr u t r) ^ 2) * r := by rfl

lemma spacetimeM_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spacetimeM T u t =
      ∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ),
        ((dtW T u p.1 p.2) ^ 2 + (dr u p.1 p.2) ^ 2) / p.2 ^ 2 := by rfl

/-! ### Smooth Radial Gaussian Initial Datum Witness -/

/-- Smooth radial Gaussian initial displacement `φ₀(x) = α exp(-‖x‖²)` on `ℝ²`. -/
noncomputable def gaussianInitial (α : ℝ) (x : R2) : ℝ := α * Real.exp (-‖x‖ ^ 2)

/-- Radial profile `r ↦ α exp(-r²)` of `gaussianInitial α`. -/
noncomputable def gaussianProfile (α r : ℝ) : ℝ := α * Real.exp (-r ^ 2)

lemma gaussianInitial_def (α : ℝ) (x : R2) :
    gaussianInitial α x = α * Real.exp (-‖x‖ ^ 2) := by rfl

lemma gaussianProfile_def (α r : ℝ) :
    gaussianProfile α r = α * Real.exp (-r ^ 2) := by rfl

lemma isRadial_gaussianInitial (α : ℝ) : Function.IsRadial (gaussianInitial α) := by
  intro x y hxy
  simp [gaussianInitial, hxy]

@[simp]
lemma radialProfile1_gaussianInitial (α : ℝ) :
    radialProfile1 (gaussianInitial α) = gaussianProfile α := by
  ext r
  simp [radialProfile1, gaussianInitial, gaussianProfile, norm_smul, norm_e0, sq_abs]

lemma contDiff_gaussianInitial (α : ℝ) : ContDiff ℝ ⊤ (gaussianInitial α) := by
  have hnormsq : ContDiff ℝ ⊤ (fun x : R2 ↦ ‖x‖ ^ 2) := by
    have h : (fun x : R2 ↦ ‖x‖ ^ 2) = fun x ↦ @inner ℝ R2 _ x x := by
      ext x
      exact (real_inner_self_eq_norm_sq x).symm
    rw [h]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  exact contDiff_const.mul (hnormsq.neg.exp)

lemma hasDerivAt_gaussianProfile (α r : ℝ) :
    HasDerivAt (gaussianProfile α) (-2 * α * r * Real.exp (-r ^ 2)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * r) r := by
    convert (hasDerivAt_pow 2 r).neg using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ α * Real.exp (-y ^ 2))
      (α * (Real.exp (-r ^ 2) * (-2 * r))) r := (h1.exp).const_mul α
  change HasDerivAt (fun y : ℝ ↦ α * Real.exp (-y ^ 2)) (-2 * α * r * Real.exp (-r ^ 2)) r
  convert h2 using 1
  ring

lemma deriv_gaussianProfile (α r : ℝ) :
    deriv (gaussianProfile α) r = -2 * α * r * Real.exp (-r ^ 2) :=
  (hasDerivAt_gaussianProfile α r).deriv

lemma hasDerivAt_deriv_gaussianProfile (α r : ℝ) :
    HasDerivAt (deriv (gaussianProfile α))
      (α * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2)) r := by
  have heq : deriv (gaussianProfile α) = fun s ↦ -2 * α * s * Real.exp (-s ^ 2) :=
    funext (deriv_gaussianProfile α)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ -2 * α * s) (-2 * α) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * α)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-r ^ 2) * (-2 * r)) r := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * r) r := by
      convert (hasDerivAt_pow 2 r).neg using 1
      ring
    exact hneg.exp
  convert h1.mul h2 using 1
  ring

lemma deriv_deriv_gaussianProfile (α r : ℝ) :
    deriv (deriv (gaussianProfile α)) r = α * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2) :=
  (hasDerivAt_deriv_gaussianProfile α r).deriv

lemma tendsto_poly_exp_neg_two_sq :
    Tendsto (fun r : ℝ ↦ -2 * (2 * r ^ 4 + 1) * Real.exp (-2 * r ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsq : Tendsto (fun r : ℝ ↦ 2 * r ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
  have hcomb : Tendsto (fun u : ℝ ↦ -u ^ 2 * Real.exp (-u) - 2 * Real.exp (-u)) atTop (𝓝 0) := by
    have ha := h1.neg
    have hb := h2.const_mul 2
    simpa using ha.sub hb
  have hcomp := hcomb.comp hsq
  refine hcomp.congr (fun r ↦ ?_)
  simp only [Function.comp_apply]
  rw [show -(2 * r ^ 2) = -2 * r ^ 2 by ring]
  ring

private lemma hasDerivAt_gaussian_antideriv (α : ℝ) {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ -2 * α ^ 2 * (2 * s ^ 4 + 1) * Real.exp (-2 * s ^ 2))
      (r * (deriv (deriv (gaussianProfile α)) r) ^ 2 +
        (deriv (gaussianProfile α) r) ^ 2 / r) r := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ -2 * α ^ 2 * (2 * s ^ 4 + 1))
      (-16 * α ^ 2 * r ^ 3) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 4 + 1) (8 * r ^ 3) r := by
      have h4 := ((hasDerivAt_pow 4 r).const_mul 2).add_const (1 : ℝ)
      convert h4 using 1
      ring
    convert hp.const_mul (-2 * α ^ 2) using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s ^ 2))
      (Real.exp (-2 * r ^ 2) * (-4 * r)) r := by
    have ha : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 2) (-4 * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (-2 : ℝ) using 1
      ring
    exact ha.exp
  have hmul : HasDerivAt (fun s : ℝ ↦ -2 * α ^ 2 * (2 * s ^ 4 + 1) * Real.exp (-2 * s ^ 2))
      (-16 * α ^ 2 * r ^ 3 * Real.exp (-2 * r ^ 2) +
        -2 * α ^ 2 * (2 * r ^ 4 + 1) * (Real.exp (-2 * r ^ 2) * (-4 * r))) r :=
    hpoly.mul hexp
  convert hmul using 1
  rw [deriv_gaussianProfile, deriv_deriv_gaussianProfile]
  have hexp2 : Real.exp (-r ^ 2) ^ 2 = Real.exp (-2 * r ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hrne : r ≠ 0 := hr.ne'
  have h1 : r * (α * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2)) ^ 2 +
      (-2 * α * r * Real.exp (-r ^ 2)) ^ 2 / r =
      r * α ^ 2 * ((4 * r ^ 2 - 2) ^ 2 + 4) * Real.exp (-r ^ 2) ^ 2 := by
    field_simp [hrne]
    ring
  rw [h1, hexp2]
  ring

/-- The radial Gaussian profile belongs to `H²_rad(ℝ²)` (Definition 1.2). -/
theorem memH2Rad_gaussianProfile (α : ℝ) : MemH2Rad (gaussianProfile α) := by
  let F : ℝ → ℝ := fun r ↦ -2 * α ^ 2 * (2 * r ^ 4 + 1) * Real.exp (-2 * r ^ 2)
  let f : ℝ → ℝ := fun r ↦ r * (deriv (deriv (gaussianProfile α)) r) ^ 2 +
    (deriv (gaussianProfile α) r) ^ 2 / r
  have hf_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r := by
    intro r hr
    have hr' : 0 ≤ r := le_of_lt hr
    dsimp [f]
    positivity
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h := tendsto_poly_exp_neg_two_sq.const_mul (α ^ 2)
    simpa [F, mul_assoc, mul_left_comm, mul_comm] using h
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := (by fun_prop : Continuous F).continuousWithinAt
  exact integrableOn_Ioi_deriv_of_nonneg hF_cont
    (fun r hr ↦ hasDerivAt_gaussian_antideriv α hr) hf_nonneg hF_tendsto

/-- Exact evaluation of the `H²_rad(ℝ²)` norm squared of `gaussianProfile α`: `2 α²`. -/
theorem h2RadNormSq_gaussianProfile (α : ℝ) :
    h2RadNormSq (gaussianProfile α) = 2 * α ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ -2 * α ^ 2 * (2 * r ^ 4 + 1) * Real.exp (-2 * r ^ 2)
  let f : ℝ → ℝ := fun r ↦ r * (deriv (deriv (gaussianProfile α)) r) ^ 2 +
    (deriv (gaussianProfile α) r) ^ 2 / r
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h := tendsto_poly_exp_neg_two_sq.const_mul (α ^ 2)
    simpa [F, mul_assoc, mul_left_comm, mul_comm] using h
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := (by fun_prop : Continuous F).continuousWithinAt
  have hint : IntegrableOn f (Ioi 0) := memH2Rad_gaussianProfile α
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont
    (fun r hr ↦ hasDerivAt_gaussian_antideriv α hr) hint hF_tendsto
  rw [h2RadNormSq_def]
  change ∫ r in Ioi (0 : ℝ), f r = 2 * α ^ 2
  rw [hval]
  simp [F]

@[simp]
lemma memH1Rad_zero : MemH1Rad (0 : ℝ → ℝ) := by
  rw [memH1Rad_iff]
  have h : (fun r : ℝ ↦ r * deriv (0 : ℝ → ℝ) r ^ 2 + (0 : ℝ → ℝ) r ^ 2 / r) = 0 := by
    ext r
    simp
  rw [h]
  exact integrableOn_zero

@[simp]
lemma h1RadNormSq_zero : h1RadNormSq (0 : ℝ → ℝ) = 0 := by
  rw [h1RadNormSq_def]
  have h : (fun r : ℝ ↦ r * deriv (0 : ℝ → ℝ) r ^ 2 + (0 : ℝ → ℝ) r ^ 2 / r) = 0 := by
    ext r
    simp
  rw [h]
  simp

/-- Exact evaluation of Definition 1.2's norm squared on `(gaussianInitial α, 0)`: `2 α²`. -/
theorem initialDataNormSq_gaussian (α : ℝ) :
    initialDataNormSq (gaussianInitial α) 0 = 2 * α ^ 2 := by
  rw [initialDataNormSq_def, radialProfile1_gaussianInitial, h2RadNormSq_gaussianProfile]
  have h0 : radialProfile1 (0 : R2 → ℝ) = 0 := rfl
  rw [h0, h1RadNormSq_zero, add_zero]

end Papers.arxiv_2212_08828

end
