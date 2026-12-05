module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2203_11663.PolarLaplacian
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Weak Solutions and Counterexamples for the Planar Alt-Phillips Equation

This module formalizes the weak-solution analysis from Sections 1 and 9 of Serena Dipierro, Aram
Karakhanyan, and Enrico Valdinoci,
*Classification of global solutions of a free boundary problem in the plane* (`arXiv:2203.11663`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `namespace Papers.arxiv_2203_11663`)

* `IsWeakAltPhillipsSolOn`, `IsDistributionalAltPhillipsSolOn`,
  `IsWeakAltPhillipsSolOn.locallyIntegrableOn`,
  `IsWeakAltPhillipsSolOn.locallyIntegrableOn_rhs`,
  `IsWeakAltPhillipsSolOn.isDistributionalAltPhillipsSolOn`,
  `IsWeakAltPhillipsSolOn.congr_ae`,
  `isWeakAltPhillipsSolOn_iff_isDistributionalAltPhillipsSolOn`: weak and distributional
  formulations of `Δ u = γ u^{γ - 1} χ_{u > 0}` on open subsets of `ℝ²`.
* `weakHalfPlaneSol`, `weakHalfPlaneSol_eq`, `contDiff_weakHalfPlaneSol`,
  `locallyIntegrableOn_weakHalfPlaneSol_rhs`, `isWeakAltPhillipsSolOn_weakHalfPlaneSol`,
  `isDistributionalAltPhillipsSolOn_weakHalfPlaneSol`: the flat half-plane weak solution
  `((2 - γ)^2 (x₂)_+^2 / 2)^{1/(2 - γ)}` for `γ ∈ (0, 2)` (Section 1, Eq. ).
* Shared Fubini, rectangle integration-by-parts, and product bump-function helpers
  (`truncated_weakIntegral_eq_neg_boundary`, `exists_rect_subset_opens`, `prodBump`,
  `integral_eq_setIntegral_pos_coord`, `tendsto_truncated_setIntegral`) reused in
  `ImplicitConeNonWeak.lean` for Section 9.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient NNReal Topology

/-! ### Weak and Distributional Alt-Phillips Solution Predicates -/

/-- A function `u : ℝ² → ℝ` is a weak solution of `Δ u = γ u^{γ - 1} χ_{u > 0}` on an open set
`Ω` when `u` has an `L¹_loc(Ω)` weak gradient `g` (`TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦
innerSL ℝ (g x))`, which also enforces `u ∈ L¹_loc(Ω)`), `γ u^{γ - 1} χ_{u > 0}` is locally
integrable on `Ω`, and the integrated weak identity
`∫ (⟪g, ∇ φ⟫ + γ u^{γ - 1} χ_{u > 0} φ) = 0` holds for all test functions `φ : 𝓓(Ω, ℝ)`. -/
def IsWeakAltPhillipsSolOn (γ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
      LocallyIntegrableOn (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume ∧
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ +
          (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0

/-- Characterization of `IsWeakAltPhillipsSolOn`. -/
theorem isWeakAltPhillipsSolOn_iff {γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    IsWeakAltPhillipsSolOn γ u Ω ↔
      ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
          LocallyIntegrableOn (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume ∧
          ∀ φ : 𝓓(Ω, ℝ),
            ∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ +
              (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
                (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  rfl

/-- A function `u : ℝ² → ℝ` is a distributional solution of `Δ u = γ u^{γ - 1} χ_{u > 0}` on an
open set `Ω` when `u` and `γ u^{γ - 1} χ_{u > 0}` are locally integrable on `Ω` and
`∫ Δ φ · u = ∫ γ u^{γ - 1} χ_{u > 0} φ` for all test functions `φ : 𝓓(Ω, ℝ)`. -/
def IsDistributionalAltPhillipsSolOn (γ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    LocallyIntegrableOn (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
        ∫ x, (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x

/-- Characterization of `IsDistributionalAltPhillipsSolOn`. -/
theorem isDistributionalAltPhillipsSolOn_iff {γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    IsDistributionalAltPhillipsSolOn γ u Ω ↔
      LocallyIntegrableOn u Ω volume ∧
        LocallyIntegrableOn (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
            ∫ x, (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  rfl

private noncomputable def basisVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

private lemma basisVec_zero : basisVec 0 = vec2 1 0 :=
  vec2_ext (by simp [basisVec, EuclideanSpace.basisFun_apply])
    (by simp [basisVec, EuclideanSpace.basisFun_apply])

private lemma basisVec_one : basisVec 1 = vec2 0 1 :=
  vec2_ext (by simp [basisVec, EuclideanSpace.basisFun_apply])
    (by simp [basisVec, EuclideanSpace.basisFun_apply])

private lemma inner_gradient_eq_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) :
    ⟪∇ f x, basisVec i⟫_ℝ = fderiv ℝ f x (basisVec i) := by
  rw [← InnerProductSpace.toDual_apply_apply, gradient, LinearIsometryEquiv.apply_symm_apply]

/-- Expansion of `⟪∇ f x, ∇ g x⟫_ℝ` in the standard planar basis. -/
lemma inner_gradient_eq_sum (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪∇ f x, ∇ g x⟫_ℝ =
      fderiv ℝ f x (vec2 1 0) * fderiv ℝ g x (vec2 1 0) +
        fderiv ℝ f x (vec2 0 1) * fderiv ℝ g x (vec2 0 1) := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (∇ f x) (∇ g x)
  rw [Fin.sum_univ_two] at h
  change ⟪∇ f x, basisVec 0⟫_ℝ * ⟪basisVec 0, ∇ g x⟫_ℝ +
      ⟪∇ f x, basisVec 1⟫_ℝ * ⟪basisVec 1, ∇ g x⟫_ℝ = ⟪∇ f x, ∇ g x⟫_ℝ at h
  rw [← h, real_inner_comm (∇ g x) (basisVec 0), real_inner_comm (∇ g x) (basisVec 1),
    inner_gradient_eq_fderiv 0, inner_gradient_eq_fderiv 1,
    inner_gradient_eq_fderiv 0, inner_gradient_eq_fderiv 1, basisVec_zero, basisVec_one]

private lemma integrable_inner_test {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hg : LocallyIntegrableOn g Ω volume)
    (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) volume := by
  have heq : (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 2, ⟪g x, basisVec i⟫_ℝ * ⟪basisVec i,
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    ext x; exact ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (g x) _).symm
  rw [heq]
  have hterm : ∀ i : Fin 2, Integrable (fun x ↦
      ⟪g x, basisVec i⟫_ℝ * ⟪basisVec i, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) volume := by
    intro i
    have hcomp : LocallyIntegrableOn (fun x ↦ ⟪g x, basisVec i⟫_ℝ) Ω volume := by
      have hli := (innerSL ℝ (basisVec i)).locallyIntegrableOn_comp hg
      simpa [Function.comp_def, real_inner_comm] using hli
    have hi : Integrable (fun x ↦ ((TestFunction.lineDerivCLM ℝ (basisVec i) φ :
        𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) x * ⟪g x, basisVec i⟫_ℝ) volume := by
      simpa only [smul_eq_mul] using TestFunction.integrable_smul
        (TestFunction.lineDerivCLM ℝ (basisVec i) φ : 𝓓(Ω, ℝ)) hcomp
    refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) (f := φ) le_top,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, mul_comm]
    congr 1; rw [real_inner_comm, inner_gradient_eq_fderiv]
  simp_rw [Fin.sum_univ_two]
  exact (hterm 0).add (hterm 1)

/-- Integrability of `⟪∇ u, ∇ φ⟫` against Lebesgue measure for `∇ u ∈ L¹_loc(Ω)` and
`φ : 𝓓(Ω, ℝ)`. -/
lemma integrable_inner_gradient_test {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hgradu : LocallyIntegrableOn (fun x ↦ ∇ u x) Ω volume)
    (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) volume :=
  integrable_inner_test hgradu φ

/-- Every weak Alt-Phillips solution on `Ω` is locally integrable on `Ω`. -/
theorem IsWeakAltPhillipsSolOn.locallyIntegrableOn {γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : IsWeakAltPhillipsSolOn γ u Ω) :
    LocallyIntegrableOn u Ω volume := by
  rcases h with ⟨_, hweak, _, _⟩
  exact hweak.locallyIntegrableOn

/-- Every weak Alt-Phillips solution on `Ω` has locally integrable right-hand side
`γ u^{γ - 1} χ_{u > 0}` on `Ω`. -/
theorem IsWeakAltPhillipsSolOn.locallyIntegrableOn_rhs {γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : IsWeakAltPhillipsSolOn γ u Ω) :
    LocallyIntegrableOn (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume := by
  rcases h with ⟨_, _, hrhs, _⟩
  exact hrhs

/-- Every weak Alt-Phillips solution on `Ω` is a distributional Alt-Phillips solution on `Ω`. -/
theorem IsWeakAltPhillipsSolOn.isDistributionalAltPhillipsSolOn {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h : IsWeakAltPhillipsSolOn γ u Ω) :
    IsDistributionalAltPhillipsSolOn γ u Ω := by
  rcases h with ⟨g, hweak, hrhs, heq⟩
  refine ⟨hweak.locallyIntegrableOn, hrhs, fun φ ↦ ?_⟩
  have h1 : Integrable (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) volume :=
    integrable_inner_test hweak.locallyIntegrableOn_gradient φ
  have h2 : Integrable (fun x ↦
      (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
    simpa only [smul_eq_mul, mul_comm] using TestFunction.integrable_smul φ hrhs
  have hibp : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
      -∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    simpa only [smul_eq_mul, real_inner_comm] using
      hweak.integral_laplacian_smul_eq_neg_integral_inner φ
  have hw := heq φ
  rw [integral_add h1 h2] at hw
  linarith

/-- Weak Alt-Phillips solutions are invariant under almost-everywhere equality on `Ω`. -/
theorem IsWeakAltPhillipsSolOn.congr_ae {γ : ℝ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (huv : u =ᵐ[volume.restrict Ω] v) (hu : IsWeakAltPhillipsSolOn γ u Ω) :
    IsWeakAltPhillipsSolOn γ v Ω := by
  rcases hu with ⟨g, hweak, hrhs, heq⟩
  refine ⟨g, hweak.congr_ae huv,
    hrhs.congr (by filter_upwards [huv] with x hx; rw [hx]), fun φ ↦ ?_⟩
  refine (integral_congr_ae ?_).trans (heq φ)
  filter_upwards [ae_imp_of_ae_restrict huv] with x hx
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [hx hxΩ]
  · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      fun hm ↦ hxΩ (φ.tsupport_subset hm)
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- Equivalence between weak and distributional Alt-Phillips solutions on `Ω` whenever `u` has an
`L¹_loc(Ω)` weak gradient (`∃ g, TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))`). -/
theorem isWeakAltPhillipsSolOn_iff_isDistributionalAltPhillipsSolOn
    {γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hweak : ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    IsWeakAltPhillipsSolOn γ u Ω ↔ IsDistributionalAltPhillipsSolOn γ u Ω := by
  refine ⟨fun h ↦ h.isDistributionalAltPhillipsSolOn, fun hd ↦ ?_⟩
  rcases hweak with ⟨g, hg⟩
  rcases hd with ⟨_, hrhs, hdist⟩
  refine ⟨g, hg, hrhs, fun φ ↦ ?_⟩
  have h1 : Integrable (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) volume :=
    integrable_inner_test hg.locallyIntegrableOn_gradient φ
  have h2 : Integrable (fun x ↦
      (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
    simpa only [smul_eq_mul, mul_comm] using TestFunction.integrable_smul φ hrhs
  have hibp : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
      -∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    simpa only [smul_eq_mul, real_inner_comm] using
      hg.integral_laplacian_smul_eq_neg_integral_inner φ
  have hφ := hdist φ
  rw [integral_add h1 h2]
  linarith

/-! ### Shared Fubini, Integration-by-Parts, and Product Bump Helpers -/

private noncomputable def prodMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)

private lemma prodMeasEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prodMeasEquiv x = (x 0, x 1) := rfl

private lemma prodMeasEquiv_symm_apply (p : ℝ × ℝ) :
    prodMeasEquiv.symm p = vec2 p.1 p.2 :=
  vec2_ext (by simp [prodMeasEquiv]) (by simp [prodMeasEquiv])

private lemma measurePreserving_prodMeasEquiv :
    MeasurePreserving prodMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- Every horizontal line `{x : ℝ² | x 1 = c}` has two-dimensional Lebesgue measure zero. -/
lemma volume_coord_eq_zero (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 1 = c} = 0 := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 1 = c} =
      prodMeasEquiv ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) := by
    ext x; simp [prodMeasEquiv_apply]
  rw [hpre, measurePreserving_prodMeasEquiv.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Product integrability on a coordinate rectangle `{x | x 0 ∈ s ∧ x 1 ∈ t}` for
separable functions `f₁ (x 0) * f₂ (x 1)`. -/
lemma integrableOn_box_of_mul {f₁ f₂ : ℝ → ℝ} {s t : Set ℝ}
    (hf₁ : IntegrableOn f₁ s volume) (hf₂ : IntegrableOn f₂ t volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₁ (x 0) * f₂ (x 1))
      {x | x 0 ∈ s ∧ x 1 ∈ t} volume := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t} =
      prodMeasEquiv ⁻¹' (s ×ˢ t) := by ext x; simp [prodMeasEquiv_apply]
  have hp : IntegrableOn (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) (s ×ˢ t) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf₁.integrable.mul_prod hf₂.integrable
  rw [hpre]
  exact (measurePreserving_prodMeasEquiv.integrableOn_comp_preimage
    prodMeasEquiv.measurableEmbedding).mpr hp

/-- Change of variables from `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ` for integrals over
coordinate rectangles. -/
lemma setIntegral_box_eq_prod {f : EuclideanSpace ℝ (Fin 2) → ℝ} (s t : Set ℝ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t}, f x =
      ∫ p in s ×ˢ t, f (vec2 p.1 p.2) := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t} =
      prodMeasEquiv ⁻¹' (s ×ˢ t) := by ext x; simp [prodMeasEquiv_apply]
  rw [hpre, ← measurePreserving_prodMeasEquiv.setIntegral_preimage_emb
    prodMeasEquiv.measurableEmbedding (fun p : ℝ × ℝ ↦ f (vec2 p.1 p.2)) (s ×ˢ t)]
  simp only [prodMeasEquiv_apply, vec2_eta]

private lemma hasDerivAt_vec2_fst (x₁ x₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ vec2 s x₂) (vec2 1 0) x₁ := by
  have heq : (fun s : ℝ ↦ vec2 s x₂) = fun s ↦ s • vec2 1 0 + vec2 0 x₂ := by
    ext s i; fin_cases i <;> simp
  rw [heq]; simpa using ((hasDerivAt_id x₁).smul_const (vec2 1 0)).add_const (vec2 0 x₂)

private lemma hasDerivAt_vec2_snd (x₁ x₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ vec2 x₁ t) (vec2 0 1) x₂ := by
  have heq : (fun t : ℝ ↦ vec2 x₁ t) = fun t ↦ vec2 x₁ 0 + t • vec2 0 1 := by
    ext t i; fin_cases i <;> simp
  rw [heq]; simpa using ((hasDerivAt_id x₂).smul_const (vec2 0 1)).const_add (vec2 x₁ 0)

private lemma continuousAt_snd_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin 2)) :
    ContinuousAt (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y v) x :=
  (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).fderiv_right
    (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const

/-- Green's integration-by-parts identity on a coordinate rectangle `[x₁₀, x₁₁] × [ε, y₁]`
when the boundary terms vanish on the left, right, and top edges. -/
lemma rect_ibp_laplacian {x₁₀ x₁₁ ε y₁ : ℝ} (hx₁ : x₁₀ ≤ x₁₁) (hε : ε ≤ y₁)
    {v w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ∀ x₁ ∈ Icc x₁₀ x₁₁, ∀ x₂ ∈ Icc ε y₁, ContDiffAt ℝ 2 v (vec2 x₁ x₂))
    (hw : ∀ x₁ ∈ Icc x₁₀ x₁₁, ∀ x₂ ∈ Icc ε y₁, ContDiffAt ℝ 2 w (vec2 x₁ x₂))
    (hleft : ∀ x₂ ∈ Icc ε y₁, fderiv ℝ v (vec2 x₁₀ x₂) (vec2 1 0) * w (vec2 x₁₀ x₂) = 0)
    (hright : ∀ x₂ ∈ Icc ε y₁, fderiv ℝ v (vec2 x₁₁ x₂) (vec2 1 0) * w (vec2 x₁₁ x₂) = 0)
    (htop : ∀ x₁ ∈ Icc x₁₀ x₁₁, fderiv ℝ v (vec2 x₁ y₁) (vec2 0 1) * w (vec2 x₁ y₁) = 0) :
    ∫ p : ℝ × ℝ in Icc x₁₀ x₁₁ ×ˢ Icc ε y₁,
        ⟪∇ v (vec2 p.1 p.2), ∇ w (vec2 p.1 p.2)⟫_ℝ + Δ v (vec2 p.1 p.2) * w (vec2 p.1 p.2) =
      -∫ x₁ in x₁₀..x₁₁, fderiv ℝ v (vec2 x₁ ε) (vec2 0 1) * w (vec2 x₁ ε) := by
  let term (e : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
    fderiv ℝ v (vec2 p.1 p.2) e * fderiv ℝ w (vec2 p.1 p.2) e +
      fderiv ℝ (fun y ↦ fderiv ℝ v y e) (vec2 p.1 p.2) e * w (vec2 p.1 p.2)
  have hterm_cont : ∀ e, ContinuousOn (term e) (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁) := by
    intro e p hp
    have hvp := hv p.1 hp.1 p.2 hp.2
    have hwp := hw p.1 hp.1 p.2 hp.2
    have hv1 := (hvp.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ ↦ e) _)
    have hw1 := (hwp.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ ↦ e) _)
    have hv2 := continuousAt_snd_fderiv hvp e
    have hw0 := hwp.continuousAt
    have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ v z e * fderiv ℝ w z e +
          fderiv ℝ (fun y ↦ fderiv ℝ v y e) z e * w z) (vec2 p.1 p.2) :=
      (hv1.mul hw1).add (hv2.mul hw0)
    exact (ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ vec2 p.1 p.2) hc
      continuous_vec2.continuousAt).continuousWithinAt
  have hint0 : IntegrableOn (term (vec2 1 0)) (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁) volume :=
    (hterm_cont _).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint1 : IntegrableOn (term (vec2 0 1)) (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁) volume :=
    (hterm_cont _).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have heq : EqOn (fun p : ℝ × ℝ ↦
        ⟪∇ v (vec2 p.1 p.2), ∇ w (vec2 p.1 p.2)⟫_ℝ + Δ v (vec2 p.1 p.2) * w (vec2 p.1 p.2))
      (fun p ↦ term (vec2 1 0) p + term (vec2 0 1) p) (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁) := by
    intro p hp
    have hvp := hv p.1 hp.1 p.2 hp.2
    have hΔ := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hvp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    rw [Fin.sum_univ_two] at hΔ
    change Δ v (vec2 p.1 p.2) =
        fderiv ℝ (fun y ↦ fderiv ℝ v y (basisVec 0)) (vec2 p.1 p.2) (basisVec 0) +
          fderiv ℝ (fun y ↦ fderiv ℝ v y (basisVec 1)) (vec2 p.1 p.2) (basisVec 1) at hΔ
    rw [basisVec_zero, basisVec_one] at hΔ
    dsimp only; rw [inner_gradient_eq_sum, hΔ]; dsimp only [term]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq,
    MeasureTheory.integral_add hint0.integrable hint1.integrable]
  have hzero : ∫ p in Icc x₁₀ x₁₁ ×ˢ Icc ε y₁, term (vec2 1 0) p = 0 := by
    have hint0' : IntegrableOn (term (vec2 1 0)) (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁)
        (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod ℝ ℝ]
    have hint0'' : IntegrableOn (fun p : ℝ × ℝ ↦ term (vec2 1 0) p.swap)
        (Icc ε y₁ ×ˢ Icc x₁₀ x₁₁) (volume.prod volume) := hint0'.swap
    rw [Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap, setIntegral_prod _ hint0'']
    refine setIntegral_eq_zero_of_forall_eq_zero fun x₂ hx₂ ↦ ?_
    dsimp only [Function.comp_def, Prod.swap]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₁]
    let g₁ : ℝ → ℝ := fun x₁ ↦ fderiv ℝ v (vec2 x₁ x₂) (vec2 1 0) * w (vec2 x₁ x₂)
    have hg₁_cont : ContinuousOn g₁ (Icc x₁₀ x₁₁) := fun x₁ hx₁' ↦ by
      have hv1 : ContinuousAt (fun z ↦ fderiv ℝ v z (vec2 1 0)) (vec2 x₁ x₂) :=
        ((hv x₁ hx₁' x₂ hx₂).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
          continuousAt_const
      have hw0 : ContinuousAt w (vec2 x₁ x₂) := (hw x₁ hx₁' x₂ hx₂).continuousAt
      have hc : ContinuousAt g₁ x₁ :=
        ContinuousAt.comp (f := fun s ↦ vec2 s x₂) (hv1.mul hw0)
          (hasDerivAt_vec2_fst x₁ x₂).continuousAt
      exact hc.continuousWithinAt
    have hg₁_deriv : ∀ x₁ ∈ Ioo x₁₀ x₁₁, HasDerivAt g₁ (term (vec2 1 0) (x₁, x₂)) x₁ := by
      intro x₁ hx₁'
      have hvp := hv x₁ ⟨hx₁'.1.le, hx₁'.2.le⟩ x₂ hx₂
      have hwp := hw x₁ ⟨hx₁'.1.le, hx₁'.2.le⟩ x₂ hx₂
      have hv1 := ((hvp.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := vec2 1 0))).differentiableAt one_ne_zero |>.hasFDerivAt
        |>.comp_hasDerivAt x₁ (hasDerivAt_vec2_fst x₁ x₂)
      have hw1 := (hwp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x₁
        (hasDerivAt_vec2_fst x₁ x₂)
      exact (hv1.fun_mul hw1).congr_deriv (by dsimp only [term, Function.comp_def]; ring)
    have hint_g₁ : IntervalIntegrable (fun x₁ ↦ term (vec2 1 0) (x₁, x₂)) volume x₁₀ x₁₁ :=
      ((hterm_cont (vec2 1 0)).comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx₁' ↦ ⟨hx₁', hx₂⟩).intervalIntegrable_of_Icc hx₁
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₁ hg₁_cont hg₁_deriv hint_g₁]
    dsimp only [g₁]; rw [hright x₂ hx₂, hleft x₂ hx₂, sub_self]
  have hbot : ∫ p in Icc x₁₀ x₁₁ ×ˢ Icc ε y₁, term (vec2 0 1) p =
      -∫ x₁ in x₁₀..x₁₁, fderiv ℝ v (vec2 x₁ ε) (vec2 0 1) * w (vec2 x₁ ε) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod _ hint1]
    have hinner : EqOn (fun x₁ ↦ ∫ x₂ in Icc ε y₁, term (vec2 0 1) (x₁, x₂))
        (fun x₁ ↦ -(fderiv ℝ v (vec2 x₁ ε) (vec2 0 1) * w (vec2 x₁ ε))) (Icc x₁₀ x₁₁) := by
      intro x₁ hx₁'
      dsimp only
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε]
      let g₂ : ℝ → ℝ := fun x₂ ↦ fderiv ℝ v (vec2 x₁ x₂) (vec2 0 1) * w (vec2 x₁ x₂)
      have hg₂_cont : ContinuousOn g₂ (Icc ε y₁) := fun x₂ hx₂' ↦ by
        have hv1 : ContinuousAt (fun z ↦ fderiv ℝ v z (vec2 0 1)) (vec2 x₁ x₂) :=
          ((hv x₁ hx₁' x₂ hx₂').fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
            continuousAt_const
        have hw0 : ContinuousAt w (vec2 x₁ x₂) := (hw x₁ hx₁' x₂ hx₂').continuousAt
        have hc : ContinuousAt g₂ x₂ :=
          (hv1.mul hw0).comp (hasDerivAt_vec2_snd x₁ x₂).continuousAt
        exact hc.continuousWithinAt
      have hg₂_deriv : ∀ x₂ ∈ Ioo ε y₁, HasDerivAt g₂ (term (vec2 0 1) (x₁, x₂)) x₂ := by
        intro x₂ hx₂'
        have hvp := hv x₁ hx₁' x₂ ⟨hx₂'.1.le, hx₂'.2.le⟩
        have hwp := hw x₁ hx₁' x₂ ⟨hx₂'.1.le, hx₂'.2.le⟩
        have hv1 := ((hvp.fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := vec2 0 1))).differentiableAt one_ne_zero |>.hasFDerivAt
          |>.comp_hasDerivAt x₂ (hasDerivAt_vec2_snd x₁ x₂)
        have hw1 := (hwp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x₂
          (hasDerivAt_vec2_snd x₁ x₂)
        exact (hv1.fun_mul hw1).congr_deriv (by dsimp only [term, Function.comp_def]; ring)
      have hint_g₂ : IntervalIntegrable (fun x₂ ↦ term (vec2 0 1) (x₁, x₂)) volume ε y₁ :=
        ((hterm_cont (vec2 0 1)).comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hx₂' ↦ ⟨hx₁', hx₂'⟩).intervalIntegrable_of_Icc hε
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε hg₂_cont hg₂_deriv hint_g₂]
      dsimp only [g₂]; rw [htop x₁ hx₁', zero_sub]
    rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx₁, intervalIntegral.integral_neg]
  rw [hzero, zero_add, hbot]

/-- Truncated weak Alt-Phillips integral over `{x | ε < x 1}` expressed as the negative
boundary integral along `x₂ = ε`. -/
lemma truncated_weakIntegral_eq_neg_boundary {x₁₀ x₁₁ ε y₁ γ : ℝ} (hx₁ : x₁₀ < x₁₁)
    (hε : ε < y₁) {u : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Ω, ℝ))
    (hcd : ∀ x₁ ∈ Icc x₁₀ x₁₁, ∀ x₂ ∈ Icc ε y₁, ContDiffAt ℝ 2 u (vec2 x₁ x₂))
    (hu_pos : ∀ x₁ ∈ Icc x₁₀ x₁₁, ∀ x₂ ∈ Icc ε y₁, 0 < u (vec2 x₁ x₂))
    (hpde : ∀ x₁ ∈ Icc x₁₀ x₁₁, ∀ x₂ ∈ Icc ε y₁,
      Δ u (vec2 x₁ x₂) = γ * u (vec2 x₁ x₂) ^ (γ - 1))
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      {x | x 0 ∈ Ioo x₁₀ x₁₁ ∧ x 1 < y₁}) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1},
        ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ +
          (if 0 < u x then γ * u x ^ (γ - 1) else 0) *
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      -∫ x₁ in x₁₀..x₁₁,
        fderiv ℝ u (vec2 x₁ ε) (vec2 0 1) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ +
      (if 0 < u x then γ * u x ^ (γ - 1) else 0) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc x₁₀ x₁₁ ∧ x 1 ∈ Icc ε y₁}
  let B' : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc x₁₀ x₁₁ ∧ x 1 ∈ Ioc ε y₁}
  have hvan : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | ε < x 1} \ B', F x = 0 := by
    intro x ⟨hxε, hxB⟩
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
      have hs := hsupp hm
      exact hxB ⟨⟨hs.1.1.le, hs.1.2.le⟩, hxε, hs.2.le⟩
    have hφ0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ hnot
    simp [F, hφ0, gradient, hfd0]
  have hB'_sub : B' ⊆ {x | ε < x 1} := fun _ h ↦ h.2.1
  have hm_half : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ε < x 1} :=
    measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hB'_ae : (B' : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] B := by
    symm; refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x ⟨hx, hnx⟩ ↦ ?_) (volume_coord_eq_zero ε)
      change x 1 = ε; by_contra hne
      exact hnx ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm hne), hx.2.2⟩
    · exact measure_mono_null (fun x ⟨hx, hnx⟩ ↦ (hnx ⟨hx.1, hx.2.1.le, hx.2.2⟩).elim)
        measure_empty
  have hbox_eq : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, F x =
      ∫ p in Icc x₁₀ x₁₁ ×ˢ Icc ε y₁, F (vec2 p.1 p.2) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm_half hB'_sub hvan,
      setIntegral_congr_set hB'_ae]
    exact setIntegral_box_eq_prod _ _
  rw [hbox_eq]
  have hF_eq : EqOn (fun p : ℝ × ℝ ↦ F (vec2 p.1 p.2))
      (fun p : ℝ × ℝ ↦ ⟪∇ u (vec2 p.1 p.2),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2)⟫_ℝ +
        Δ u (vec2 p.1 p.2) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2))
      (Icc x₁₀ x₁₁ ×ˢ Icc ε y₁) := by
    intro p hp
    dsimp only [F]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu_pos p.1 hp.1 p.2 hp.2) h,
      hpde p.1 hp.1 p.2 hp.2]
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hF_eq]
  refine rect_ibp_laplacian hx₁.le hε.le hcd
    (fun _ _ _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt)
    (fun x₂ _ ↦ ?_) (fun x₂ _ ↦ ?_) (fun x₁ _ ↦ ?_)
  · have hn : vec2 x₁₀ x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
      have h0 := (hsupp hm).1; simp at h0
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  · have hn : vec2 x₁₁ x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
      have h0 := (hsupp hm).1; simp at h0
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  · have hn : vec2 x₁ y₁ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
      have h1 := (hsupp hm).2; simp at h1
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

/-- Existence of a small coordinate rectangle `[1 - δ, 1 + δ] × [-δ, δ] ⊆ Ω` with `0 < δ < δ₀`
whenever `vec2 1 0 ∈ Ω`. -/
lemma exists_rect_subset_opens {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : vec2 1 0 ∈ Ω) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioo 0 δ₀, ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen (vec2 1 0) hΩ
  let δ := min (δ₀ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hr)
  refine ⟨δ, ⟨hδ, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩, fun x hx0 hx1 ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← vec2_eta x, vec2_sub]
  have hsq : ‖vec2 (x 0 - 1) (x 1 - 0)‖ ^ 2 < r ^ 2 := by
    rw [norm_vec2_sq, sub_zero]
    have h0 : (x 0 - 1) ^ 2 ≤ δ ^ 2 := by
      have ha : |x 0 - 1| ≤ δ := abs_le.mpr ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
      rw [← sq_abs (x 0 - 1)]; nlinarith [abs_nonneg (x 0 - 1)]
    have h1 : x 1 ^ 2 ≤ δ ^ 2 := by
      have ha : |x 1| ≤ δ := abs_le.mpr ⟨hx1.1, hx1.2⟩
      rw [← sq_abs (x 1)]; nlinarith [abs_nonneg (x 1)]
    have hδr : δ ≤ r / 2 := min_le_right _ _
    nlinarith [sq_nonneg δ]
  nlinarith [norm_nonneg (vec2 (x 0 - 1) (x 1 - 0))]

/-- Horizontal one-dimensional bump factor centered at `1`. -/
noncomputable def bumpFst (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (1 : ℝ) :=
  ⟨δ / 4, δ / 2, by positivity, by linarith⟩

/-- Vertical one-dimensional bump factor centered at `0`. -/
noncomputable def bumpSnd (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 4, δ / 2, by positivity, by linarith⟩

/-- Product bump test function `φ ∈ 𝓓(Ω, ℝ)` supported inside `[1 - δ, 1 + δ] × [-δ, δ]`. -/
noncomputable def prodBump (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω) : 𝓓(Ω, ℝ) :=
  let b₁ := bumpFst δ hδ
  let b₂ := bumpSnd δ hδ
  let fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b₁ (x 0) * b₂ (x 1)
  have hcd : ContDiff ℝ ∞ fn :=
    (b₁.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).mul
      (b₂.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
  have hsub_closed : Function.support fn ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ closedBall 1 (δ / 2) ∧ x 1 ∈ closedBall 0 (δ / 2)} :=
    fun x hx ↦ by
      have h1 : b₁ (x 0) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : b₂ (x 1) ≠ 0 := right_ne_zero_of_mul hx
      rw [← Function.mem_support, b₁.support_eq] at h1
      rw [← Function.mem_support, b₂.support_eq] at h2
      exact ⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ closedBall (1 : ℝ) (δ / 2) ∧ x 1 ∈ closedBall (0 : ℝ) (δ / 2)} :=
    (isClosed_closedBall.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_closedBall.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hts : tsupport fn ⊆ {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ closedBall (1 : ℝ) (δ / 2) ∧ x 1 ∈ closedBall (0 : ℝ) (δ / 2)} :=
    closure_minimal hsub_closed hclosed
  have hcpct_box : IsCompact {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (1 - δ) (1 + δ) ∧ x 1 ∈ Icc (-δ) δ} := by
    have himg : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) '' (Icc (1 - δ) (1 + δ) ×ˢ Icc (-δ) δ) =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 - δ) (1 + δ) ∧ x 1 ∈ Icc (-δ) δ} := by
      ext x; refine ⟨?_, fun hx ↦ ⟨(x 0, x 1), hx, vec2_eta x⟩⟩
      rintro ⟨p, hp, rfl⟩; exact ⟨by simpa using hp.1, by simpa using hp.2⟩
    rw [← himg]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_vec2
  have hbox_sub : {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ closedBall (1 : ℝ) (δ / 2) ∧ x 1 ∈ closedBall (0 : ℝ) (δ / 2)} ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 - δ) (1 + δ) ∧ x 1 ∈ Icc (-δ) δ} :=
    fun x ⟨hx0, hx1⟩ ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_le] at hx0 hx1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  ⟨fn, hcd, HasCompactSupport.of_support_subset_isCompact hcpct_box (hsub_closed.trans hbox_sub),
    fun x hx ↦ hsub x (hbox_sub (hts hx)).1 (hbox_sub (hts hx)).2⟩

/-- Pointwise evaluation of `prodBump`. -/
lemma prodBump_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x, x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (prodBump Ω δ hδ hsub : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      (bumpFst δ hδ) (x 0) * (bumpSnd δ hδ) (x 1) := by rfl

/-- Nonnegativity of `prodBump`. -/
lemma prodBump_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x, x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (prodBump Ω δ hδ hsub : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
  mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)

/-- `prodBump` equals `1` at `vec2 1 0`. -/
lemma prodBump_e1 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x, x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω) :
    (prodBump Ω δ hδ hsub : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 1 0) = 1 := by
  rw [prodBump_apply, vec2_apply_zero, vec2_apply_one,
    ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_self (bumpFst δ hδ).rIn_pos.le),
    ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_self (bumpSnd δ hδ).rIn_pos.le), mul_one]

/-- Support containment for `prodBump`. -/
lemma tsupport_prodBump_subset (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x, x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω) :
    tsupport (prodBump Ω δ hδ hsub : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      {x | x 0 ∈ Ioo (1 - δ) (1 + δ) ∧ x 1 ∈ Ioo (-δ) δ} := by
  let b₁ := bumpFst δ hδ
  let b₂ := bumpSnd δ hδ
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ closedBall (1 : ℝ) (δ / 2) ∧ x 1 ∈ closedBall (0 : ℝ) (δ / 2)} :=
    (isClosed_closedBall.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_closedBall.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  refine (closure_minimal (fun x hx ↦ ?_) hclosed).trans (fun x ⟨hx0, hx1⟩ ↦ ?_)
  · have h1 : b₁ (x 0) ≠ 0 := left_ne_zero_of_mul hx
    have h2 : b₂ (x 1) ≠ 0 := right_ne_zero_of_mul hx
    rw [← Function.mem_support, b₁.support_eq] at h1
    rw [← Function.mem_support, b₂.support_eq] at h2
    exact ⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩
  · rw [mem_closedBall, Real.dist_eq, abs_le] at hx0 hx1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Restriction of `prodBump` to horizontal slices `x₂ ∈ [0, δ / 4]`. -/
lemma prodBump_slice_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (hδ : 0 < δ)
    (hsub : ∀ x, x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω)
    {x₁ x₂ : ℝ} (hx₂ : x₂ ∈ Icc 0 (δ / 4)) :
    (prodBump Ω δ hδ hsub : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ x₂) =
      (bumpFst δ hδ) x₁ := by
  have hmem : x₂ ∈ closedBall (0 : ℝ) (δ / 4) := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx₂.1]
    exact hx₂.2
  rw [prodBump_apply, vec2_apply_zero, vec2_apply_one,
    (bumpSnd δ hδ).one_of_mem_closedBall hmem, mul_one]

/-- Positivity of the 1D integral of the horizontal bump factor on `[1 - δ, 1 + δ]`. -/
lemma integral_bumpFst_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ x₁ in (1 - δ)..(1 + δ), (bumpFst δ hδ) x₁ := by
  let b₁ := bumpFst δ hδ
  exact intervalIntegral.integral_pos (by linarith) b₁.continuous.continuousOn
    (fun _ _ ↦ b₁.nonneg) ⟨1, ⟨by linarith, by linarith⟩,
      by rw [b₁.one_of_mem_closedBall (mem_closedBall_self b₁.rIn_pos.le)]; norm_num⟩

/-! ### Section 1 Eq. : Flat Half-Plane Weak Solution -/

/-- Explicit flat half-plane weak solution of `Δ u = γ u^{γ - 1} χ_{u > 0}` from Section 1
Eq. : `u(x) = ((2 - γ)^2 (x₂)_+^2 / 2)^{1 / (2 - γ)}`. -/
noncomputable def weakHalfPlaneSol (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((2 - γ) ^ 2 * max 0 (x 1) ^ 2 / 2) ^ (1 / (2 - γ))

/-- Pointwise evaluation of `weakHalfPlaneSol`. -/
theorem weakHalfPlaneSol_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    weakHalfPlaneSol γ x = ((2 - γ) ^ 2 * max 0 (x 1) ^ 2 / 2) ^ (1 / (2 - γ)) := by
  rfl

/-- Nonnegativity of `weakHalfPlaneSol γ x`. -/
theorem weakHalfPlaneSol_nonneg (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ weakHalfPlaneSol γ x :=
  Real.rpow_nonneg (by positivity) _

/-- Equivalence between `weakHalfPlaneSol γ` and `(2^{a/2} / a^a) (x₂)_+^a` for `γ ∈ (0, 2)`
with `a = 2 / (2 - γ)`. -/
theorem weakHalfPlaneSol_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (x : EuclideanSpace ℝ (Fin 2)) :
    let a := 2 / (2 - γ)
    weakHalfPlaneSol γ x = (2 ^ (a / 2) / a ^ a) * max 0 (x 1) ^ a := by
  intro a
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ.2
  have ha : 0 < a := by positivity
  have hm : 0 ≤ max 0 (x 1) := le_max_left _ _
  have hbase : (2 - γ) ^ 2 * max 0 (x 1) ^ 2 / 2 = (2 / a ^ 2) * max 0 (x 1) ^ 2 := by
    have : 2 - γ = 2 / a := by dsimp [a]; field_simp [h2γ.ne']
    rw [this]; ring
  have hexp : 1 / (2 - γ) = a / 2 := by dsimp [a]; ring
  rw [weakHalfPlaneSol_apply, hbase, hexp, Real.mul_rpow (by positivity) (sq_nonneg _),
    Real.div_rpow zero_le_two (sq_nonneg a), ← Real.rpow_natCast a 2,
    ← Real.rpow_mul ha.le, ← Real.rpow_natCast (max 0 (x 1)) 2, ← Real.rpow_mul hm,
    show ((2 : ℕ) : ℝ) * (a / 2) = a by push_cast; ring]

private lemma hasDerivAt_max_zero_rpow {a : ℝ} (ha : 1 < a) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ a) (a * max 0 t ^ (a - 1)) t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ max 0 s ^ a) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left hs.le, Real.zero_rpow ha0.ne']
    rw [max_eq_left ht.le, Real.zero_rpow (sub_pos.mpr ha).ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (sub_pos.mpr ha).ne', mul_zero]
    have hleft : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ a) 0 (Iic 0) 0 := by
      have hev : (fun s : ℝ ↦ max 0 s ^ a) =ᶠ[𝓝[≤] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
        rw [max_eq_left hs, Real.zero_rpow ha0.ne']
      exact (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr_of_eventuallyEq hev
        (by rw [max_self, Real.zero_rpow ha0.ne'])
    have hright : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ a) 0 (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope,
        show (Ici (0 : ℝ) \ {0}) = Ioi 0 by ext; simp [lt_iff_le_and_ne]]
      have h0 : Tendsto (fun s : ℝ ↦ s ^ (a - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr ha).ne'] using
          (Real.continuousAt_rpow_const 0 (a - 1) (Or.inr (sub_pos.mpr ha).le)).tendsto.mono_left
            nhdsWithin_le_nhds
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hsp : 0 < s)
      rw [slope_def_field, max_self, Real.zero_rpow ha0.ne', sub_zero, sub_zero,
        max_eq_right hsp.le, ← Real.rpow_sub_one hsp.ne']
    simpa using hleft.union hright
  · have hev : (fun s : ℝ ↦ max 0 s ^ a) =ᶠ[𝓝 t] fun s ↦ s ^ a := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; rw [max_eq_right hs.le]
    rw [max_eq_right ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

/-- Global `C¹` regularity of `weakHalfPlaneSol γ` on `ℝ²` for `γ ∈ (0, 2)`. -/
theorem contDiff_weakHalfPlaneSol {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ContDiff ℝ 1 (weakHalfPlaneSol γ) := by
  let a := 2 / (2 - γ)
  have ha : 1 < a := (one_lt_div (sub_pos.mpr hγ.2)).mpr (by linarith [hγ.1])
  have hcd1 : ContDiff ℝ 1 (fun t : ℝ ↦ max 0 t ^ a) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_max_zero_rpow ha t).differentiableAt, ?_⟩
    have hdrv : deriv (fun t : ℝ ↦ max 0 t ^ a) = fun t ↦ a * max 0 t ^ (a - 1) :=
      funext fun t ↦ (hasDerivAt_max_zero_rpow ha t).deriv
    rw [hdrv]
    exact continuous_const.mul
      ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (sub_pos.mpr ha).le)
  have heq : weakHalfPlaneSol γ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 ^ (a / 2) / a ^ a) * max 0 (x 1) ^ a :=
    funext (weakHalfPlaneSol_eq hγ)
  rw [heq]
  exact contDiff_const.mul (hcd1.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.of_le le_top))

private lemma weakHalfPlaneSol_rhs_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (x : EuclideanSpace ℝ (Fin 2)) :
    let a := 2 / (2 - γ)
    (if 0 < weakHalfPlaneSol γ x then γ * weakHalfPlaneSol γ x ^ (γ - 1) else 0) =
      if 0 < x 1 then (2 ^ (a / 2) / a ^ a) * a * (a - 1) * x 1 ^ (a - 2) else 0 := by
  intro a
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ.2
  have ha : 1 < a := (one_lt_div h2γ).mpr (by linarith [hγ.1])
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hC : 0 < (2 : ℝ) ^ (a / 2) / a ^ a := by positivity
  rw [weakHalfPlaneSol_eq hγ]
  by_cases hx : 0 < x 1
  · have hpos := mul_pos hC (Real.rpow_pos_of_pos hx a)
    rw [max_eq_right hx.le, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Real.mul_rpow hC.le (Real.rpow_nonneg hx.le a), ← Real.rpow_mul hx.le]
    have hexp : a * (γ - 1) = a - 2 := by dsimp [a]; field_simp [h2γ.ne']; ring
    have hγeq : γ = 2 * (a - 1) / a := by dsimp [a]; field_simp [h2γ.ne']; ring
    have hCpow : ((2 : ℝ) ^ (a / 2) / a ^ a) ^ (γ - 1) =
        2 ^ ((a - 2) / 2) / a ^ (a - 2) := by
      rw [Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha0.le _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha0.le,
        show a / 2 * (γ - 1) = (a - 2) / 2 by linarith [hexp], hexp]
    have h2s : (2 : ℝ) ^ (a / 2) = 2 ^ ((a - 2) / 2) * 2 := by
      conv_rhs => rhs; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have has : a ^ a = a ^ (a - 2) * a ^ 2 := by
      conv_rhs => rhs; rw [← Real.rpow_natCast a 2]
      rw [← Real.rpow_add ha0]; congr 1; push_cast; ring
    rw [hexp, hCpow, hγeq, h2s, has]; field_simp [ha0.ne']
  · push Not at hx
    rw [max_eq_left hx, Real.zero_rpow ha0.ne', mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
      ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt]

/-- Local integrability of `γ u^{γ - 1} χ_{u > 0}` on every open set `Ω` for `weakHalfPlaneSol γ`
with `γ ∈ (0, 2)`. -/
theorem locallyIntegrableOn_weakHalfPlaneSol_rhs {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    LocallyIntegrableOn (fun x ↦
      if 0 < weakHalfPlaneSol γ x then γ * weakHalfPlaneSol γ x ^ (γ - 1) else 0) Ω volume := by
  let a := 2 / (2 - γ)
  let c := (2 ^ (a / 2) / a ^ a) * a * (a - 1)
  have ha1 : -1 < a - 2 := by
    have : a - 2 + 1 = γ / (2 - γ) := by dsimp [a]; field_simp [(sub_pos.mpr hγ.2).ne']; ring
    linarith [div_pos hγ.1 (sub_pos.mpr hγ.2)]
  have hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      if 0 < weakHalfPlaneSol γ x then γ * weakHalfPlaneSol γ x ^ (γ - 1) else 0) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let R' := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK_sub : K ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-R') R' ∧ x 1 ∈ Icc (-R') R'} :=
      fun x hx ↦ by
        have hxR := mem_closedBall_zero_iff.mp (hR hx)
        have hle : ∀ i : Fin 2, |x i| ≤ R' := fun i ↦
          ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)).trans
            (hxR.trans (le_max_left _ _))
        exact ⟨abs_le.mp (hle 0), abs_le.mp (hle 1)⟩
    have hf2 : IntegrableOn (fun t : ℝ ↦ if 0 < t then c * t ^ (a - 2) else 0)
        (Icc (-R') R') volume := by
      rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hR'.le) hR'.le, integrableOn_union]
      refine ⟨(integrableOn_zero (μ := volume) (s := Icc (-R') 0)).congr_fun
        (fun t ht ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.not_gt).symm)
        measurableSet_Icc, ?_⟩
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      have hII : IntegrableOn (fun t : ℝ ↦ c * t ^ (a - 2)) (Ioc 0 R') volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR'.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' ha1 (a := 0) (b := R')).const_mul c)
      exact hII.congr_fun
        (fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h).symm) measurableSet_Ioc
    refine ((integrableOn_box_of_mul
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) hf2).mono
      hK_sub le_rfl).congr_fun (fun x _ ↦ ?_) hK.measurableSet
    dsimp only
    rw [one_mul, ← weakHalfPlaneSol_rhs_eq hγ x]
  exact hloc.locallyIntegrableOn Ω

/-- Reduction of a full-plane integral to the upper half-plane `{x | 0 < x 1}` when `F`
vanishes on `{x | x 1 < 0}`. -/
lemma integral_eq_setIntegral_pos_coord {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hneg : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 < 0 → F x = 0) :
    ∫ x, F x = ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, F x := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 1} :=
    measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  rw [← integral_indicator hm]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x 1 ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using volume_coord_eq_zero 0
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [hlt.not_gt, hneg x hlt]
  · simp [hgt]

/-- Convergence of truncated upper-half-plane integrals `∫_{x₂ > ε} F` to `∫_{x₂ > 0} F` as
`ε ↘ 0` for any `F ∈ L¹(ℝ²)`. -/
lemma tendsto_truncated_setIntegral {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : Integrable F volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, F x)
      (𝓝[>] 0) (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, F x)) := by
  have hm : ∀ ε : ℝ, MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ε < x 1} := fun ε ↦
    measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Filter.Eventually.of_forall fun ε ↦ hF.aestronglyMeasurable.indicator (hm ε))
    (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun x ↦
      norm_indicator_le_norm_self _ _) hF.norm ?_
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x 1 ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using volume_coord_eq_zero 0
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Set.indicator_of_notMem (s := {y | (0 : ℝ) < y 1}) (a := x) (by simpa using hlt.not_gt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    symm; rw [Set.indicator_of_notMem]; simpa using (lt_trans hlt hε).not_gt
  · rw [Set.indicator_of_mem (s := {y | (0 : ℝ) < y 1}) (a := x) (by simpa using hgt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hgt] with ε hε
    symm; rw [Set.indicator_of_mem]; simpa using hε.2

/-- `weakHalfPlaneSol γ` is a weak solution of `Δ u = γ u^{γ - 1} χ_{u > 0}` on every open
set `Ω` for `γ ∈ (0, 2)` (Section 1 Eq. ). -/
theorem isWeakAltPhillipsSolOn_weakHalfPlaneSol {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    IsWeakAltPhillipsSolOn γ (weakHalfPlaneSol γ) Ω := by
  let u := weakHalfPlaneSol γ
  let a := 2 / (2 - γ)
  let c := (2 : ℝ) ^ (a / 2) / a ^ a
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ.2
  have ha : 1 < a := (one_lt_div h2γ).mpr (by linarith [hγ.1])
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hu_cd : ContDiff ℝ 1 u := contDiff_weakHalfPlaneSol hγ
  have hweak : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (∇ u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu_cd.contDiffOn
  have hgradu_loc : LocallyIntegrableOn (fun x ↦ ∇ u x) Ω volume :=
    hweak.locallyIntegrableOn_gradient
  have hrhs_loc : LocallyIntegrableOn
      (fun x ↦ if 0 < u x then γ * u x ^ (γ - 1) else 0) Ω volume :=
    locallyIntegrableOn_weakHalfPlaneSol_rhs hγ Ω
  refine ⟨fun x ↦ ∇ u x, hweak, hrhs_loc, fun φ ↦ ?_⟩
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ +
      (if 0 < u x then γ * u x ^ (γ - 1) else 0) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hF_int : Integrable F volume := by
    refine Integrable.add (integrable_inner_gradient_test hgradu_loc φ) ?_
    simpa only [smul_eq_mul, mul_comm] using TestFunction.integrable_smul φ hrhs_loc
  have hF_neg : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 < 0 → F x = 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_const).mem_nhds hx] with y (hy : y 1 < 0)
      change u y = 0
      dsimp only [u]
      rw [weakHalfPlaneSol_eq hγ, max_eq_left hy.le, Real.zero_rpow ha0.ne', mul_zero]
    have hgrad0 : ∇ u x = 0 := by simp [gradient, hev.fderiv_eq]
    have hu0 : ¬ (0 < u x) := by
      dsimp only [u]
      rw [weakHalfPlaneSol_eq hγ, max_eq_left hx.le, Real.zero_rpow ha0.ne', mul_zero]
      exact lt_irrefl 0
    simp [F, hgrad0, hu0]
  have hpos_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hu_pos_eq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 1}, u x = c * x 1 ^ a :=
    fun x hx ↦ by dsimp only [u]; rw [weakHalfPlaneSol_eq hγ, max_eq_right hx.le]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp1_cd : ContDiff ℝ ∞ p1 := p1.contDiff
  have hu_cd2 : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 1 → ContDiffAt ℝ 2 u x := fun x hx ↦ by
    have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y 1 ^ a) x :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').comp x
        (hp1_cd.of_le (by simp)).contDiffAt)
    exact hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (hpos_open.mem_nhds hx) hu_pos_eq)
  have hu_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 1 →
      HasFDerivAt u ((c * a * x 1 ^ (a - 1)) • p1) x := fun x hx ↦ by
    have hd1 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).comp_hasFDerivAt x
      (p1.hasFDerivAt (x := x))).const_mul c
    have hclm : c • ((a * x 1 ^ (a - 1)) • p1) = (c * a * x 1 ^ (a - 1)) • p1 := by
      ext y; simp [mul_assoc]
    rw [hclm] at hd1
    exact hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (hpos_open.mem_nhds hx) hu_pos_eq)
  have hu_pde : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 1 → Δ u x = γ * u x ^ (γ - 1) := by
    intro x hx
    have hΔ := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      (((hu_cd2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    rw [Fin.sum_univ_two] at hΔ
    change Δ u x = fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec 0)) x (basisVec 0) +
      fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec 1)) x (basisVec 1) at hΔ
    have hf0 : (fun y ↦ fderiv ℝ u y (basisVec 0)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hpos_open.mem_nhds hx] with y hy
      rw [(hu_fderiv y hy).fderiv]; simp [p1, basisVec_zero]
    have hf1 : (fun y ↦ fderiv ℝ u y (basisVec 1)) =ᶠ[𝓝 x] fun y ↦ c * a * y 1 ^ (a - 1) := by
      filter_upwards [hpos_open.mem_nhds hx] with y hy
      rw [(hu_fderiv y hy).fderiv]; simp [p1, basisVec_one]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * a * y 1 ^ (a - 1))
        ((c * a * (a - 1) * x 1 ^ (a - 2)) • p1) x := by
      have h' := ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hx.ne')).comp_hasFDerivAt x
        (p1.hasFDerivAt (x := x))).const_mul (c * a)
      have hclm : (c * a) • (((a - 1) * x 1 ^ (a - 1 - 1)) • p1) =
          (c * a * (a - 1) * x 1 ^ (a - 2)) • p1 := by
        ext y; simp [show a - 1 - 1 = a - 2 by ring, mul_assoc]
      rwa [hclm] at h'
    have h0 : fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec 0)) x (basisVec 0) = 0 := by
      rw [hf0.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec 1)) x (basisVec 1) =
        c * a * (a - 1) * x 1 ^ (a - 2) := by
      rw [hf1.fderiv_eq, hd1.fderiv]; simp [p1, basisVec_one]
    rw [hΔ, h0, h1, zero_add]
    have hr := weakHalfPlaneSol_rhs_eq hγ x
    dsimp only at hr
    have hup : 0 < u x := by
      dsimp only [u]; rw [weakHalfPlaneSol_eq hγ, max_eq_right hx.le]
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos hx a)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hup h,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hr
    dsimp only [u, c, a] at hr ⊢
    exact hr.symm
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 2))
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      {x | x 0 ∈ Ioo (-R' - 1) (R' + 1) ∧ x 1 < R' + 1} := fun x hx ↦ by
    have hxR := mem_closedBall_zero_iff.mp (hR hx)
    have hle : ∀ i : Fin 2, |x i| ≤ R' := fun i ↦
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)).trans
        (hxR.trans (le_max_left _ _))
    exact ⟨⟨by linarith [(abs_le.mp (hle 0)).1], by linarith [(abs_le.mp (hle 0)).2]⟩,
      by linarith [(abs_le.mp (hle 1)).2]⟩
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, F x)
      (𝓝[>] 0) (𝓝 (∫ x, F x)) := by
    rw [integral_eq_setIntegral_pos_coord hF_neg]
    exact tendsto_truncated_setIntegral hF_int
  let φb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ := φ
  let M : ℝ := ‖φb‖
  have hM : ∀ x, |((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)| ≤ M := fun x ↦ by
    rw [← φ.coe_toBoundedContinuousFunction]
    exact (Real.norm_eq_abs _).symm.trans_le (BoundedContinuousFunction.norm_coe_le_norm φb x)
  have hlim_zero : Tendsto (fun ε : ℝ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, F x)
      (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun ε : ℝ ↦ 2 * (R' + 1) * (c * a * ε ^ (a - 1) * M))
        (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun ε : ℝ ↦ ε ^ (a - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr ha).ne'] using
          (Real.continuousAt_rpow_const 0 (a - 1) (Or.inr (sub_pos.mpr ha).le)).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using ((hr.const_mul (c * a)).mul_const M).const_mul (2 * (R' + 1))
    have habs : ∀ ε : ℝ, 0 < ε → ε < R' + 1 →
        |∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, F x| ≤
          2 * (R' + 1) * (c * a * ε ^ (a - 1) * M) := fun ε hε0 hε1 ↦ by
      rw [truncated_weakIntegral_eq_neg_boundary (x₁₀ := -R' - 1) (x₁₁ := R' + 1) (y₁ := R' + 1)
        (by linarith) hε1 φ
        (fun x₁ _ x₂ hx₂ ↦ hu_cd2 (vec2 x₁ x₂)
          ((vec2_apply_one x₁ x₂).symm ▸ hε0.trans_le hx₂.1))
        (fun x₁ _ x₂ hx₂ ↦ by
          dsimp only [u]
          rw [weakHalfPlaneSol_eq hγ, vec2_apply_one, max_eq_right (hε0.trans_le hx₂.1).le]
          exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hε0.trans_le hx₂.1) a))
        (fun x₁ _ x₂ hx₂ ↦ hu_pde (vec2 x₁ x₂)
          ((vec2_apply_one x₁ x₂).symm ▸ hε0.trans_le hx₂.1))
        hsupp, abs_neg]
      calc |∫ x₁ in (-R' - 1)..(R' + 1), fderiv ℝ u (vec2 x₁ ε) (vec2 0 1) *
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε)|
          ≤ (c * a * ε ^ (a - 1) * M) * |(R' + 1) - (-R' - 1)| := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x₁ _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul,
              (hu_fderiv (vec2 x₁ ε) ((vec2_apply_one x₁ ε).symm ▸ hε0)).fderiv]
            simp only [p1, smul_apply, PiLp.proj_apply, vec2_apply_one, smul_eq_mul, mul_one,
              abs_of_pos (show 0 < c * a * ε ^ (a - 1) by positivity)]
            exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
        _ = 2 * (R' + 1) * (c * a * ε ^ (a - 1) * M) := by
            rw [show (R' + 1) - (-R' - 1) = 2 * (R' + 1) by ring,
              abs_of_pos (by positivity)]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbd.neg) hbd ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R' + 1)] with ε hε
      linarith [(abs_le.mp (habs ε hε.1 hε.2)).1]
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R' + 1)] with ε hε
      linarith [(abs_le.mp (habs ε hε.1 hε.2)).2]
  exact tendsto_nhds_unique hlim_int hlim_zero

/-- `weakHalfPlaneSol γ` is a distributional solution of `Δ u = γ u^{γ - 1} χ_{u > 0}` on every
open set `Ω` for `γ ∈ (0, 2)` (Section 1 Eq. ). -/
theorem isDistributionalAltPhillipsSolOn_weakHalfPlaneSol {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    IsDistributionalAltPhillipsSolOn γ (weakHalfPlaneSol γ) Ω :=
  (isWeakAltPhillipsSolOn_weakHalfPlaneSol hγ Ω).isDistributionalAltPhillipsSolOn

end Papers.arxiv_2203_11663
