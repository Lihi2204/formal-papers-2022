module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2211_17058.FieldsFirstOrder

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Vakonomic First-Order Herglotz Variational Principle and Closed Action Dependence

Complete proofs for Sections 3.3–3.4 of *The Herglotz variational principle for dissipative field
theories* (`arXiv:2211.17058`), proved under standard Lean axioms:

1. **Unguarded vakonomic collapse and abnormal multiplier `λ ≡ 1` (`§3.3`)**: divergence-theorem
   proof of `isUnguardedVakonomicField_of_constrained`, abnormal stationarity
   `isMultiplierStationary1_const_one`, literal Corollary 3.4
   `isUnguardedVakonomicField_iff_exists_multiplier`, and counterexample
   `unguarded_vakonomic_field_collapse_counterexample`.
2. **Normal multiplier Euler–Lagrange equations and Theorem 3.5 (`§3.3`)**:
   `isMultiplierStationary1_iff_eulerLagrange`, connectedness propagation
   `lam_ne_one_of_isConnected` via Grönwall's inequality, normal-form Corollary 3.4
   `cor_vakonomic_iff_nowhere_abnormal_multiplier`, and Theorem 3.5
   `herglotz_principle_fields_vakonomic` on open star-convex domains via the Poincaré lemma.
3. **Dissipation 1-form, `ζ`-variations, and topological sharpness (`§3.4`)**:
   `extDeriv_dissipationFormPullback1_eq_zero_iff`,
   `vakonomic_iff_nonholonomic_of_closedActionDependence`,
   `fieldAction1_deriv_zeta_eq_zero_of_constrained`,
   `action_variation_zeta_eq_zero_of_closedActionDependence`, and
   `not_exists_normal_multiplier_annulus`.

## Main declarations

* `Papers.arxiv_2211_17058.isUnguardedVakonomicField_of_constrained`,
  `Papers.arxiv_2211_17058.isMultiplierStationary1_const_one`,
  `Papers.arxiv_2211_17058.isUnguardedVakonomicField_iff_exists_multiplier`,
  `Papers.arxiv_2211_17058.unguarded_vakonomic_field_collapse_counterexample`.
* `Papers.arxiv_2211_17058.isMultiplierStationary1_iff_eulerLagrange`,
  `Papers.arxiv_2211_17058.lam_ne_one_of_isConnected`,
  `Papers.arxiv_2211_17058.cor_vakonomic_iff_nowhere_abnormal_multiplier`,
  `Papers.arxiv_2211_17058.herglotz_principle_fields_vakonomic`.
* `Papers.arxiv_2211_17058.extDeriv_dissipationFormPullback1_eq_zero_iff`,
  `Papers.arxiv_2211_17058.vakonomic_iff_nonholonomic_of_closedActionDependence`,
  `Papers.arxiv_2211_17058.fieldAction1_deriv_zeta_eq_zero_of_constrained`,
  `Papers.arxiv_2211_17058.action_variation_zeta_eq_zero_of_closedActionDependence`,
  `Papers.arxiv_2211_17058.not_exists_normal_multiplier_annulus`.

## Source correspondence

* Section 3.3 (`\label{dfn:LagMultfield}`, `main.tex:737-762`):
  `isUnguardedVakonomicField_of_constrained`,
  `isMultiplierStationary1_const_one`, `isUnguardedVakonomicField_iff_exists_multiplier`,
  `unguarded_vakonomic_field_collapse_counterexample`, `isMultiplierStationary1_iff_eulerLagrange`,
  `cor_vakonomic_iff_nowhere_abnormal_multiplier`, `herglotz_principle_fields_vakonomic`.
* Section 3.4 (`\label{dfn:ClosedLag}`, `main.tex:820-846`):
  `extDeriv_dissipationFormPullback1_eq_zero_iff`,
  `vakonomic_iff_nonholonomic_of_closedActionDependence`,
  `fieldAction1_deriv_zeta_eq_zero_of_constrained`,
  `action_variation_zeta_eq_zero_of_closedActionDependence`,
  `not_exists_normal_multiplier_annulus`.

## Formalization Notes

* Section 3.3 (`\label{dfn:LagMultfield}`, `main.tex:737-762`): linearizing `Φ = 0` along interior
  variations forces `ℒ_{ξ¹} L = ∂_μ ξ^μ_z`, whose integral over `D` vanishes for every constrained
  section (`isUnguardedVakonomicField_of_constrained`), while `λ ≡ 1` makes `L_λ = z^μ_μ` a null
  divergence (`isMultiplierStationary1_const_one`). Requiring `∃ x ∈ D, λ x ≠ 1` in
  `IsVakonomicHerglotzField` (matching `main.tex:801`) repairs Theorem 3.5 on open star-convex
  domains, whereas `not_exists_normal_multiplier_annulus` shows topological sharpness on an annulus.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Directional-Derivative Identities & Unguarded Vakonomic Collapse (`§3.3`) -/

private lemma fderiv_apply_eq_sum_dirDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : (Fin m → ℝ) → F) (x v : Fin m → ℝ) :
    fderiv ℝ f x v = ∑ ν : Fin m, v ν • dirDeriv ν f x := by
  have hv : v = ∑ ν : Fin m, v ν • Pi.single ν (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, dirDeriv_apply]

private lemma dirDeriv_eq_deriv_line {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} {x : Fin m → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single μ 1)) 0 := by
  rw [dirDeriv_apply]
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single μ (1 : ℝ)) (Pi.single μ 1) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single μ 1) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hpath).deriv.symm

private lemma dirDeriv_comm_of_contDiffAt {m : ℕ} {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (μ ν : Fin m) :
    dirDeriv μ (dirDeriv ν f) x = dirDeriv ν (dirDeriv μ f) x := by
  have hff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd (σ τ : Fin m) :
      dirDeriv σ (dirDeriv τ f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single σ 1) (Pi.single τ 1) := by
    have hdef : dirDeriv τ f =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single τ (1 : ℝ))) ∘ fderiv ℝ f :=
      funext fun y ↦ dirDeriv_apply τ f y
    rw [dirDeriv_apply, hdef]
    have hproj :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single τ (1 : ℝ))).hasFDerivAt.comp x hff.hasFDerivAt)
    exact congrArg (fun A ↦ A (Pi.single σ 1)) hproj.fderiv
  rw [hd μ ν, hd ν μ]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single μ 1) (Pi.single ν 1)

private lemma dirDeriv_add_smul {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin m → ℝ) → F} {x : Fin m → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (s : ℝ) (μ : Fin m) :
    dirDeriv μ (f + s • g) x = dirDeriv μ f x + s • dirDeriv μ g x := by
  rw [dirDeriv_apply, dirDeriv_apply, dirDeriv_apply,
    (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul s)).fderiv]
  rfl

private lemma dz_diag_sum_firstJetProlong_add_smul {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {ρ ξ : FieldSection m U} {x : Fin m → ℝ}
    (hρ2 : DifferentiableAt ℝ ρ.2 x) (hξ2 : DifferentiableAt ℝ ξ.2 x) (s : ℝ) :
    (∑ μ : Fin m, (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x).dz μ μ) =
      actionDiv ρ.2 x + s * actionDiv ξ.2 x := by
  simp only [firstJetProlong_dz, actionDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hρμ : DifferentiableAt ℝ (fun y ↦ ρ.2 y μ) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).differentiableAt).comp x hρ2
  have hξμ : DifferentiableAt ℝ (fun y ↦ ξ.2 y μ) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).differentiableAt).comp x hξ2
  change dirDeriv μ ((fun y ↦ ρ.2 y μ) + s • fun y ↦ ξ.2 y μ) x = _
  simpa only [smul_eq_mul] using dirDeriv_add_smul hρμ hξμ s μ

private lemma hasDerivAt_lagrangian_along {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {ρ : FieldSection m U}
    (ξ : FieldSection m U) {x : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x)) :
    HasDerivAt (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
      (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x))
      (lieDerivLagrangian1 L ρ ξ x) 0 := by
  let p₀ : (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) :=
    (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x)
  let v₀ : (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) :=
    (0, ξ.1 x, (fun μ ↦ dirDeriv μ ξ.1 x), ξ.2 x)
  have hfun : (fun s : ℝ ↦
      (x, ρ.1 x + s • ξ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x),
        ρ.2 x + s • ξ.2 x)) = fun s ↦ p₀ + s • v₀ := by
    funext s
    refine Prod.ext (by simp [p₀, v₀])
      (Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) rfl))
  have hpath : HasDerivAt (fun s : ℝ ↦ p₀ + s • v₀) v₀ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add p₀
  have hL' : HasFDerivAt L (fderiv ℝ L p₀) (p₀ + (0 : ℝ) • v₀) := by
    simpa only [zero_smul, add_zero] using hL.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
      (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x))
      (fderiv ℝ L p₀ v₀) 0 := by
    have hcomp : (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
        (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x)) =
        L ∘ fun s ↦ p₀ + s • v₀ := congrArg (fun g ↦ L ∘ g) hfun
    rw [hcomp]
    exact hL'.comp_hasDerivAt 0 hpath
  rw [lieDerivLagrangian1_apply, hd.deriv]
  exact hd

private lemma deriv_constraintPhi1_along {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {ρ ξ : FieldSection m U} {x : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x))
    (hρ1 : DifferentiableAt ℝ ρ.1 x) (hξ1 : DifferentiableAt ℝ ξ.1 x)
    (hρ2 : DifferentiableAt ℝ ρ.2 x) (hξ2 : DifferentiableAt ℝ ξ.2 x) :
    deriv (fun s : ℝ ↦ constraintPhi1 L (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 =
      actionDiv ξ.2 x - lieDerivLagrangian1 L ρ ξ x := by
  have hfun : (fun s : ℝ ↦ constraintPhi1 L (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
      fun s ↦ (actionDiv ρ.2 x + s * actionDiv ξ.2 x) -
        L (x, ρ.1 x + s • ξ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x),
          ρ.2 x + s • ξ.2 x) := by
    funext s
    rw [constraintPhi1_apply, dz_diag_sum_firstJetProlong_add_smul hρ2 hξ2 s]
    have hdu : (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x).du =
        fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x :=
      funext fun μ ↦ (firstJetProlong_du _ x μ).trans (dirDeriv_add_smul hρ1 hξ1 s μ)
    rw [firstJetProlong_x, firstJetProlong_u, hdu, firstJetProlong_z]
    rfl
  have hdiv : HasDerivAt (fun s : ℝ ↦ actionDiv ρ.2 x + s * actionDiv ξ.2 x)
      (actionDiv ξ.2 x) 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (actionDiv ξ.2 x)).const_add (actionDiv ρ.2 x)
  rw [hfun]
  exact (hdiv.sub (hasDerivAt_lagrangian_along ξ hL)).deriv

private lemma lieDerivAugmented1_eq_at {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {lam : (Fin m → ℝ) → ℝ}
    {ρ ξ : FieldSection m U} {x : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x))
    (hρ1 : DifferentiableAt ℝ ρ.1 x) (hξ1 : DifferentiableAt ℝ ξ.1 x)
    (hρ2 : DifferentiableAt ℝ ρ.2 x) (hξ2 : DifferentiableAt ℝ ξ.2 x) :
    lieDerivAugmented1 L lam ρ ξ x =
      (1 - lam x) * lieDerivLagrangian1 L ρ ξ x + lam x * actionDiv ξ.2 x := by
  rw [lieDerivAugmented1_apply]
  have hfun : (fun s : ℝ ↦ augmentedLagrangian1 L lam
      (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
      fun s ↦ (1 - lam x) * L (x, ρ.1 x + s • ξ.1 x,
        (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x) +
        (lam x * actionDiv ρ.2 x + s * (lam x * actionDiv ξ.2 x)) := by
    funext s
    rw [augmentedLagrangian1_apply, constraintPhi1_apply,
      dz_diag_sum_firstJetProlong_add_smul hρ2 hξ2 s]
    have hdu : (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x).du =
        fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x :=
      funext fun μ ↦ (firstJetProlong_du _ x μ).trans (dirDeriv_add_smul hρ1 hξ1 s μ)
    rw [firstJetProlong_x, firstJetProlong_u, hdu, firstJetProlong_z]
    simp only [Pi.add_apply, Pi.smul_apply]
    ring
  have h1 := (hasDerivAt_lagrangian_along ξ hL).const_mul (1 - lam x)
  have h2 : HasDerivAt (fun s : ℝ ↦ lam x * actionDiv ρ.2 x + s * (lam x * actionDiv ξ.2 x))
      (lam x * actionDiv ξ.2 x) 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (lam x * actionDiv ξ.2 x)).const_add
        (lam x * actionDiv ρ.2 x)
  rw [hfun]
  exact (h1.add h2).deriv

/-- **Unguarded vakonomic collapse (`§3.3` erratum)**: on any open domain `D`, every smooth
constrained section `ρ` satisfies the literal unguarded Definition 3.3 (`IsUnguardedVakonomicField`)
because linearizing `Φ = 0` forces `ℒ_{ξ¹} L = ∂_μ ξ^μ_z`, whose integral vanishes by the
divergence theorem. -/
theorem isUnguardedVakonomicField_of_constrained {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ) :
    IsUnguardedVakonomicField D L ρ := by
  obtain ⟨hρ1, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  rw [isUnguardedVakonomicField_iff]
  intro ξ hξ hlin
  obtain ⟨hξ1_diff, -, -, hξ2_diff, hξ2_comp, hξ2_supp⟩ := (isInteriorFieldVariation_iff D ξ).mp hξ
  have heq : EqOn (lieDerivLagrangian1 L ρ ξ) (actionDiv ξ.2) D := fun x hx ↦ by
    have h0 := hlin x hx
    rw [deriv_constraintPhi1_along (hL.differentiable (by simp) _)
      ((hρ1.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx))
      (hξ1_diff.differentiable (by simp) x)
      ((hρ2.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx))
      (hξ2_diff.differentiable (by simp) x)] at h0
    linarith
  rw [setIntegral_congr_fun hD.measurableSet heq]
  exact setIntegral_actionDiv_eq_zero (hξ2_diff.of_le (by simp)) hξ2_comp hξ2_supp

/-- **Abnormal multiplier `λ ≡ 1` (`§3.3` erratum)**: for the constant multiplier `λ ≡ 1`, the
augmented Lagrangian `L_λ = z^μ_μ` is a null divergence, so `IsMultiplierStationary1` holds for
every section `ρ` whose action-density component `ρ.2` is differentiable on `D`. -/
theorem isMultiplierStationary1_const_one {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    (L : FirstOrderLagrangian (d + 1) U) {ρ : FieldSection (d + 1) U}
    (hρ2 : DifferentiableOn ℝ ρ.2 D) :
    IsMultiplierStationary1 D L ρ (fun _ ↦ 1) := by
  rw [isMultiplierStationary1_iff]
  intro ξ hξ
  obtain ⟨-, -, -, hξ2_diff, hξ2_comp, hξ2_supp⟩ := (isInteriorFieldVariation_iff D ξ).mp hξ
  have heq : EqOn (lieDerivAugmented1 L (fun _ ↦ 1) ρ ξ) (actionDiv ξ.2) D := fun x hx ↦ by
    rw [lieDerivAugmented1_apply]
    have hfun : (fun s : ℝ ↦ augmentedLagrangian1 L (fun _ ↦ 1)
        (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
        fun s ↦ actionDiv ρ.2 x + s * actionDiv ξ.2 x := by
      funext s
      rw [augmentedLagrangian1_apply, constraintPhi1_apply,
        dz_diag_sum_firstJetProlong_add_smul (hρ2.differentiableAt (hD.mem_nhds hx))
          (hξ2_diff.differentiable (by simp) x) s]
      ring
    rw [hfun]
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (actionDiv ξ.2 x)).const_add (actionDiv ρ.2 x)).deriv
  rw [setIntegral_congr_fun hD.measurableSet heq]
  exact setIntegral_actionDiv_eq_zero (hξ2_diff.of_le (by simp)) hξ2_comp hξ2_supp

/-- **Literal Corollary 3.4 (`main.tex:756-762`)**: without the normality requirement `λ ≠ 1`,
`IsUnguardedVakonomicField D L ρ` is equivalent to existence of a smooth stationary multiplier
`λ` on `D` (since both conditions hold unconditionally for every constrained section `ρ`). -/
theorem isUnguardedVakonomicField_iff_exists_multiplier {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ) :
    IsUnguardedVakonomicField D L ρ ↔
      ∃ lam : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ IsMultiplierStationary1 D L ρ lam := by
  obtain ⟨-, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  exact ⟨fun _ ↦ ⟨fun _ ↦ 1, contDiffOn_const,
    isMultiplierStationary1_const_one hD L (hρ2.differentiableOn (by simp))⟩,
    fun _ ↦ isUnguardedVakonomicField_of_constrained hD hL hρ⟩

/-- **Concrete counterexample to unguarded vakonomic stationarity (`§3.3` erratum)**: on the planar
open unit ball `D = Metric.ball 0 1`, for `L(x, u, u_μ, z) = (1/2)((u_0)^2 + (u_1)^2) - u - u z^1`
and smooth constrained section `ρ(x) = (x_0, ((1/2) x_0 - (1/2)(x_0)^2, 0))`, both the literal
unguarded vakonomic condition and unguarded multiplier stationarity (`λ ≡ 1`) hold, whereas `ρ`
satisfies neither the first-order Herglotz field equations nor closed action dependence. -/
theorem unguarded_vakonomic_field_collapse_counterexample :
    let D : Set (Fin 2 → ℝ) := Metric.ball 0 1
    let L : FirstOrderLagrangian 2 ℝ :=
      fun p ↦ (1 / 2 : ℝ) * (p.2.2.1 0 ^ 2 + p.2.2.1 1 ^ 2) - p.2.1 - p.2.1 * p.2.2.2 1
    let ρ : FieldSection 2 ℝ :=
      (fun x ↦ x 0, fun x ↦ ![(1 / 2 : ℝ) * x 0 - (1 / 2 : ℝ) * x 0 ^ 2, 0])
    IsOpen D ∧ ContDiff ℝ ∞ L ∧ ConstrainedFieldSections1 D L ρ ∧
      IsUnguardedVakonomicField D L ρ ∧ IsMultiplierStationary1 D L ρ (fun _ ↦ 1) ∧
      ¬ IsFirstOrderHerglotzFieldSolution D L ρ ∧ ¬ HasClosedActionDependenceAlong1 D L ρ := by
  intro D L ρ
  have hD : IsOpen D := Metric.isOpen_ball
  have hproj0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hL : ContDiff ℝ ∞ L := by
    have hu : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hdu0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    have hdu1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    have hz1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.2 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    exact ((contDiff_const.mul ((hdu0.pow 2).add (hdu1.pow 2))).sub hu).sub (hu.mul hz1)
  have hdu_fun (x : Fin 2 → ℝ) : (fun τ ↦ dirDeriv τ ρ.1 x) = ![1, 0] := by
    ext τ
    rw [dirDeriv_apply]
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x
      (Pi.single τ 1) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).fderiv]
    fin_cases τ <;> simp
  have hρ : ConstrainedFieldSections1 D L ρ := by
    rw [constrainedFieldSections1_iff]
    refine ⟨hproj0.contDiffOn, contDiffOn_pi.mpr fun i ↦ ?_, fun x _ ↦ ?_⟩
    · fin_cases i
      · exact ((contDiff_const.mul hproj0).sub (contDiff_const.mul (hproj0.pow 2))).contDiffOn
      · exact contDiffOn_const
    · have hj_du : (firstJetProlong ρ x).du = ![1, 0] :=
        (funext (firstJetProlong_du ρ x)).trans (hdu_fun x)
      rw [constraintPhi1_apply, Fin.sum_univ_two, firstJetProlong_dz, firstJetProlong_dz,
        firstJetProlong_x, firstJetProlong_u, hj_du, firstJetProlong_z]
      have hf0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 0 ^ 2)
          x := (((contDiff_const.mul hproj0).sub (contDiff_const.mul (hproj0.pow 2))).differentiable
            (by simp)) x
      have hdz0 : dirDeriv 0 (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 0 ^ 2) x =
          (1 / 2 : ℝ) - x 0 := by
        rw [dirDeriv_eq_deriv_line hf0 0]
        have hline : (fun t : ℝ ↦ (1 / 2 : ℝ) *
            ((x + t • Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1) 0) -
            (1 / 2 : ℝ) * ((x + t • Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1) 0) ^ 2) =
            fun t ↦ (1 / 2 : ℝ) * (x 0 + t) - (1 / 2 : ℝ) * (x 0 + t) ^ 2 := by
          ext t; simp
        have hd := ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (1 / 2 : ℝ)).sub
          ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).fun_pow 2).const_mul (1 / 2 : ℝ))).deriv
        rw [hline, ← Pi.sub_def, hd]
        norm_num
        ring
      have hdz1 : dirDeriv 1 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) x = 0 := by simp [dirDeriv_apply]
      change dirDeriv 0 (fun y ↦ (1 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 0 ^ 2) x +
          dirDeriv 1 (fun _ ↦ (0 : ℝ)) x - L (x, ρ.1 x, ![1, 0], ρ.2 x) = 0
      rw [hdz0, hdz1]
      simp only [L, ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  obtain ⟨hρ1, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  have h0D : (0 : Fin 2 → ℝ) ∈ D := Metric.mem_ball_self zero_lt_one
  refine ⟨hD, hL, hρ, isUnguardedVakonomicField_of_constrained hD hL hρ,
    isMultiplierStationary1_const_one hD L (hρ2.differentiableOn (by simp)), ?_, ?_⟩
  · intro hsol
    rw [isFirstOrderHerglotzFieldSolution_iff] at hsol
    have heq := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) (hsol 0 h0D)
    simp only [sub_apply, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul] at heq
    have hp_const (y : Fin 2 → ℝ) (μ : Fin 2) :
        partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ =
          partialUJet1 L 0 0 ![1, 0] 0 μ := by
      rw [partialUJet1_apply, partialUJet1_apply, congrFun (hdu_fun y) μ, hdu_fun y]
      have hfun : (fun w : ℝ ↦ L (y, ρ.1 y, Function.update ![1, 0] μ w, ρ.2 y)) =
          fun w ↦ (1 / 2 : ℝ) * (Function.update (![1, 0] : Fin 2 → ℝ) μ w 0 ^ 2 +
            Function.update (![1, 0] : Fin 2 → ℝ) μ w 1 ^ 2) - (y 0 - 0) := by ext w; simp [L, ρ]
      have hfun0 : (fun w : ℝ ↦ L (0, 0, Function.update ![1, 0] μ w, 0)) =
          fun w ↦ (1 / 2 : ℝ) * (Function.update (![1, 0] : Fin 2 → ℝ) μ w 0 ^ 2 +
            Function.update (![1, 0] : Fin 2 → ℝ) μ w 1 ^ 2) := by ext w; simp [L]
      rw [hfun, hfun0, fderiv_sub_const]
    have hd_zero (μ : Fin 2) :
        dirDeriv μ (fun y ↦ partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) 0 =
          0 := by
      rw [funext (fun y ↦ hp_const y μ), dirDeriv_apply, fderiv_const_apply, zero_apply]
    have hqu0 : partialU1 L 0 (ρ.1 0) (fun τ ↦ dirDeriv τ ρ.1 0) (ρ.2 0) 1 = -1 := by
      rw [partialU1_apply, hdu_fun 0]
      have hfun : (fun u' : ℝ ↦ L (0, u', ![1, 0], ρ.2 0)) = fun u' ↦ (1 / 2 : ℝ) - u' := by
        ext u'; simp [L, ρ]
      rw [hfun]; simp
    have hpz0 (ν : Fin 2) : partialZ1 L 0 (ρ.1 0) (fun τ ↦ dirDeriv τ ρ.1 0) (ρ.2 0) ν = 0 := by
      rw [partialZ1_apply, hdu_fun 0]
      have hfun : (fun r : ℝ ↦ L (0, ρ.1 0, ![1, 0], Function.update (ρ.2 0) ν r)) =
          fun _ ↦ (1 / 2 : ℝ) := by ext r; simp [L, ρ]
      rw [hfun, deriv_const]
    rw [hd_zero 0, hd_zero 1, hqu0, hpz0 0, hpz0 1] at heq
    simp at heq
  · intro hclosed
    rw [hasClosedActionDependenceAlong1_iff] at hclosed
    have heq := hclosed 0 h0D 1 0
    have hqz1 (y : Fin 2 → ℝ) :
        partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 1 = -y 0 := by
      rw [partialZ1_apply, hdu_fun y]
      have hfun : (fun r : ℝ ↦ L (y, ρ.1 y, ![1, 0], Function.update (ρ.2 y) 1 r)) =
          fun r ↦ ((1 / 2 : ℝ) - y 0) - y 0 * r := by ext r; simp [L, ρ]
      rw [hfun]
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (ρ.2 y 1)).const_mul (y 0)).const_sub ((1 / 2 : ℝ) - y 0)).deriv
    have hqz0 (y : Fin 2 → ℝ) :
        partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 0 = 0 := by
      rw [partialZ1_apply, hdu_fun y]
      have hfun : (fun r : ℝ ↦ L (y, ρ.1 y, ![1, 0], Function.update (ρ.2 y) 0 r)) =
          fun _ ↦ (1 / 2 : ℝ) - y 0 := by ext r; simp [L, ρ]
      rw [hfun, deriv_const]
    rw [funext hqz1, funext hqz0] at heq
    have hd0 : dirDeriv 0 (fun y : Fin 2 → ℝ ↦ -y 0) 0 = -1 := by
      rw [dirDeriv_apply]
      change fderiv ℝ (-⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) 0
        (Pi.single 0 1) = -1
      rw [((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := 0)).neg.fderiv]
      simp
    have hd1 : dirDeriv 1 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) 0 = 0 := by simp [dirDeriv_apply]
    linarith

/-! ### 2. Normal Multiplier Euler–Lagrange Equations & Connectedness (`§3.3`) -/

/-- **Euler–Lagrange characterization of multiplier stationarity (`main.tex:789-795`)**: on an
open domain `D`, `IsMultiplierStationary1 D L ρ lam` holds if and only if `(ρ, lam)` satisfies both
the `z`-variation equation `(1 - λ) ∂L/∂z^ν - ∂_ν λ = 0` and the `u`-variation equation
`∑_μ D_μ((1 - λ) ∂L/∂u_μ) - (1 - λ) ∂L/∂u = 0` on `D`. -/
theorem isMultiplierStationary1_iff_eulerLagrange {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {lam : (Fin (d + 1) → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D) :
    IsMultiplierStationary1 D L ρ lam ↔
      (∀ x ∈ D, ∀ ν : Fin (d + 1),
        (1 - lam x) * partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν -
          dirDeriv ν lam x = 0) ∧
      (∀ x ∈ D,
        (∑ μ : Fin (d + 1),
          dirDeriv μ (fun y ↦ (1 - lam y) •
            partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) x) -
          (1 - lam x) • partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) = 0) := by
  let P (x : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) : U →L[ℝ] ℝ :=
    partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ
  let Qu (x : Fin (d + 1) → ℝ) : U →L[ℝ] ℝ :=
    partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x)
  let Qz (x : Fin (d + 1) → ℝ) (ν : Fin (d + 1)) : ℝ :=
    partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν
  let Plam (x : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) : U →L[ℝ] ℝ := (1 - lam x) • P x μ
  let ELz (x : Fin (d + 1) → ℝ) (ν : Fin (d + 1)) : ℝ :=
    (1 - lam x) * Qz x ν - dirDeriv ν lam x
  let ELu (x : Fin (d + 1) → ℝ) : U →L[ℝ] ℝ :=
    (∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ Plam y μ) x) - (1 - lam x) • Qu x
  have hP_smooth (μ : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ P x μ) D :=
    contDiffOn_partialUJet1_along hD hL hρ1 hρ2 μ
  have hQu_smooth : ContDiffOn ℝ ∞ Qu D := contDiffOn_partialU1_along hD hL hρ1 hρ2
  have hQz_smooth (ν : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ Qz x ν) D :=
    contDiffOn_partialZ1_along hD hL hρ1 hρ2 ν
  have hPlam_smooth (μ : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ Plam x μ) D :=
    (contDiffOn_const.sub hlam).smul (hP_smooth μ)
  have hELz_cont (ν : Fin (d + 1)) : ContinuousOn (fun x ↦ ELz x ν) D :=
    ((continuousOn_const.sub hlam.continuousOn).mul (hQz_smooth ν).continuousOn).sub
      (contDiffOn_dirDeriv hD hlam ν).continuousOn
  have hELu_cont : ContinuousOn ELu D :=
    (continuousOn_finsetSum _ fun μ _ ↦
      (contDiffOn_dirDeriv hD (hPlam_smooth μ) μ).continuousOn).sub
      ((continuousOn_const.sub hlam.continuousOn).smul hQu_smooth.continuousOn)
  have hibp (ξ : FieldSection (d + 1) U) (hξ : IsInteriorFieldVariation D ξ) :
      (∫ x in D, lieDerivAugmented1 L lam ρ ξ x) =
        ∫ x in D, (-ELu x (ξ.1 x) + ∑ ν : Fin (d + 1), ELz x ν * ξ.2 x ν) := by
    obtain ⟨hξ1_diff, hξ1_comp, hξ1_supp, hξ2_diff, hξ2_comp, hξ2_supp⟩ :=
      (isInteriorFieldVariation_iff D ξ).mp hξ
    have hξ2_proj (ν : Fin (d + 1)) : ContDiff ℝ ∞ (fun y ↦ ξ.2 y ν) :=
      show ContDiff ℝ ∞ (⇑(ContinuousLinearMap.proj (R := ℝ) ν) ∘ ξ.2) from
        (ContinuousLinearMap.proj (R := ℝ) ν).contDiff.comp hξ2_diff
    have hpt : EqOn (lieDerivAugmented1 L lam ρ ξ)
        (fun x ↦ ((1 - lam x) * Qu x (ξ.1 x) + ∑ μ, Plam x μ (dirDeriv μ ξ.1 x)) +
          ((∑ ν, (1 - lam x) * Qz x ν * ξ.2 x ν) +
            ∑ ν, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x)) D := fun x hx ↦ by
      rw [lieDerivAugmented1_eq_at (hL.differentiable (by simp) _)
        ((hρ1.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx))
        (hξ1_diff.differentiable (by simp) x)
        ((hρ2.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx))
        (hξ2_diff.differentiable (by simp) x),
        lieDerivLagrangian1_eq (hL.differentiable (by simp) _), actionDiv_apply]
      simp only [Qu, P, Qz, Plam, smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
      ring
    have hu1_int : IntegrableOn (fun x ↦ (1 - lam x) * Qu x (ξ.1 x)) D :=
      integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp
        ((continuousOn_const.sub hlam.continuousOn).mul
          (hQu_smooth.continuousOn.clm_apply hξ1_diff.continuous.continuousOn))
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hu2_int : IntegrableOn (fun x ↦ ∑ μ, Plam x μ (dirDeriv μ ξ.1 x)) D :=
      integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp
        (continuousOn_finsetSum _ fun μ _ ↦ (hPlam_smooth μ).continuousOn.clm_apply
          ((contDiffOn_dirDeriv isOpen_univ hξ1_diff.contDiffOn μ).continuousOn.mono
            (subset_univ D)))
        fun x hx ↦ by simp [dirDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]
    have hu3_int : IntegrableOn (fun x ↦ ∑ μ, dirDeriv μ (fun y ↦ Plam y μ) x (ξ.1 x)) D :=
      integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp
        (continuousOn_finsetSum _ fun μ _ ↦
          (contDiffOn_dirDeriv hD (hPlam_smooth μ) μ).continuousOn.clm_apply
            hξ1_diff.continuous.continuousOn)
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hz1_int : IntegrableOn (fun x ↦ ∑ ν, (1 - lam x) * Qz x ν * ξ.2 x ν) D :=
      integrableOn_of_continuousOn_vanish_off_compact hD hξ2_comp hξ2_supp
        (continuousOn_finsetSum _ fun ν _ ↦
          (((continuousOn_const.sub hlam.continuousOn).mul (hQz_smooth ν).continuousOn).mul
            (hξ2_proj ν).continuous.continuousOn))
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hz2_int : IntegrableOn (fun x ↦ ∑ ν, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) D := by
      refine integrableOn_of_continuousOn_vanish_off_compact hD hξ2_comp hξ2_supp
        (continuousOn_finsetSum _ fun ν _ ↦ hlam.continuousOn.mul
          ((contDiffOn_dirDeriv isOpen_univ (hξ2_proj ν).contDiffOn ν).continuousOn.mono
            (subset_univ D))) fun x hx ↦ ?_
      have hsub (ν : Fin (d + 1)) : support (fun y ↦ ξ.2 y ν) ⊆ support ξ.2 := fun y hy h0 ↦
        hy (by simp [h0])
      simp [dirDeriv_apply, fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (closure_mono (hsub _) hm))]
    have hz3_int : IntegrableOn (fun x ↦ ∑ ν, dirDeriv ν lam x * ξ.2 x ν) D :=
      integrableOn_of_continuousOn_vanish_off_compact hD hξ2_comp hξ2_supp
        (continuousOn_finsetSum _ fun ν _ ↦
          (contDiffOn_dirDeriv hD hlam ν).continuousOn.mul (hξ2_proj ν).continuous.continuousOn)
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hz_ibp : (∫ x in D, ∑ ν, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) =
        -(∫ x in D, ∑ ν, dirDeriv ν lam x * ξ.2 x ν) := by
      let W : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x ν ↦ lam x * ξ.2 x ν
      have hW_on : ContDiffOn ℝ ∞ W D := contDiffOn_pi.mpr fun ν ↦ hlam.mul (hξ2_proj ν).contDiffOn
      have hW_zero : ∀ x ∉ tsupport ξ.2, W x = 0 := fun x hx ↦ by
        ext ν; simp [W, image_eq_zero_of_notMem_tsupport hx]
      obtain ⟨hW_diff, hW_comp, hW_supp⟩ :=
        contDiff_and_compactSupport_of_contDiffOn hD hξ2_comp hξ2_supp hW_on hW_zero
      have hdiv0 := setIntegral_actionDiv_eq_zero (hW_diff.of_le (by simp)) hW_comp
        (hW_supp.trans hξ2_supp)
      have hW_eq : EqOn (actionDiv W)
          (fun x ↦ (∑ ν, dirDeriv ν lam x * ξ.2 x ν) +
            ∑ ν, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) D := fun x hx ↦ by
        simp only [actionDiv_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hl_at := (hlam.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
        have hξ_at : DifferentiableAt ℝ (fun y ↦ ξ.2 y ν) x :=
          (hξ2_proj ν).differentiable (by simp) x
        rw [dirDeriv_apply]
        change fderiv ℝ (lam * fun y ↦ ξ.2 y ν) x (Pi.single ν 1) = _
        rw [(hl_at.hasFDerivAt.mul hξ_at.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv_apply]
        ring
      rw [setIntegral_congr_fun hD.measurableSet hW_eq, integral_add hz3_int hz2_int] at hdiv0
      linarith
    have hu12 : IntegrableOn (fun x ↦ (1 - lam x) * Qu x (ξ.1 x) +
        ∑ μ, Plam x μ (dirDeriv μ ξ.1 x)) D := hu1_int.add hu2_int
    have hz12 : IntegrableOn (fun x ↦ (∑ ν, (1 - lam x) * Qz x ν * ξ.2 x ν) +
        ∑ ν, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) D := hz1_int.add hz2_int
    have hu13 : IntegrableOn (fun x ↦ (1 - lam x) * Qu x (ξ.1 x) -
        ∑ μ, dirDeriv μ (fun y ↦ Plam y μ) x (ξ.1 x)) D := hu1_int.sub hu3_int
    have hz13 : IntegrableOn (fun x ↦ (∑ ν, (1 - lam x) * Qz x ν * ξ.2 x ν) -
        ∑ ν, dirDeriv ν lam x * ξ.2 x ν) D := hz1_int.sub hz3_int
    rw [setIntegral_congr_fun hD.measurableSet hpt, integral_add hu12 hz12,
      integral_add hu1_int hu2_int, integral_add hz1_int hz2_int,
      setIntegral_clm_dirDeriv_eq_neg hD hPlam_smooth hξ1_diff hξ1_comp hξ1_supp, hz_ibp,
      ← sub_eq_add_neg, ← integral_sub hu1_int hu3_int,
      ← sub_eq_add_neg, ← integral_sub hz1_int hz3_int, ← integral_add hu13 hz13]
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    simp only [ELu, ELz, sub_apply, sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      sub_mul]
    ring
  constructor
  · intro hstat
    rw [isMultiplierStationary1_iff] at hstat
    refine ⟨fun x hx ν ↦ ?_, fun x hx ↦ ?_⟩
    · refine eqOn_zero_of_setIntegral_smul_eq_zero hD (hELz_cont ν)
        (fun g hg_diff hg_comp hg_supp ↦ ?_) x hx
      let ξz : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun y ↦ Pi.single ν (g y)
      have hξz_diff : ContDiff ℝ ∞ ξz :=
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) ν).contDiff.comp
          hg_diff
      have hξz_supp : support ξz ⊆ tsupport g := fun y hy ↦
        subset_tsupport g fun hg0 ↦ hy (by simp [ξz, hg0])
      have hξz_comp : HasCompactSupport ξz :=
        HasCompactSupport.of_support_subset_isCompact hg_comp hξz_supp
      have hξz_tsupp : tsupport ξz ⊆ D :=
        (closure_minimal hξz_supp hg_comp.isClosed).trans hg_supp
      let ξ : FieldSection (d + 1) U := (0, ξz)
      have hvar : IsInteriorFieldVariation D ξ :=
        (isInteriorFieldVariation_iff D ξ).mpr
          ⟨contDiff_const, HasCompactSupport.zero, by simp [ξ], hξz_diff, hξz_comp, hξz_tsupp⟩
      have h0 := hstat ξ hvar
      rw [hibp ξ hvar] at h0
      have hcongr : (∫ y in D, (-ELu y (ξ.1 y) + ∑ τ, ELz y τ * ξ.2 y τ)) =
          ∫ y in D, g y * ELz y ν :=
        setIntegral_congr_fun hD.measurableSet fun y _ ↦ by simp [ξ, ξz, Pi.single_apply, mul_comm]
      exact hcongr.symm.trans h0
    · ext v
      simp only [zero_apply]
      refine eqOn_zero_of_setIntegral_smul_eq_zero hD (hELu_cont.clm_apply continuousOn_const)
        (fun g hg_diff hg_comp hg_supp ↦ ?_) x hx
      let ξu : (Fin (d + 1) → ℝ) → U := fun y ↦ g y • v
      have hξu_supp : tsupport ξu ⊆ D := (tsupport_smul_subset_left g (fun _ ↦ v)).trans hg_supp
      have hvar : IsInteriorFieldVariation D (ξu, 0) :=
        (isInteriorFieldVariation_iff D (ξu, 0)).mpr
          ⟨hg_diff.smul contDiff_const, hg_comp.smul_right, hξu_supp,
            contDiff_const, HasCompactSupport.zero, by simp⟩
      have h0 := hstat (ξu, 0) hvar
      rw [hibp (ξu, 0) hvar] at h0
      have hcongr : EqOn
          (fun y ↦ -ELu y ((ξu, (0 : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)).1 y) +
            ∑ τ, ELz y τ * (ξu, (0 : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)).2 y τ)
          (fun y ↦ -(g y * ELu y v)) D := fun y _ ↦ by simp [ξu]
      rw [setIntegral_congr_fun hD.measurableSet hcongr, integral_neg, neg_eq_zero] at h0
      exact h0
  · rintro ⟨hz, hu⟩
    rw [isMultiplierStationary1_iff]
    intro ξ hξ
    rw [hibp ξ hξ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hux : ELu x = 0 := hu x hx
    have hzx (ν : Fin (d + 1)) : ELz x ν = 0 := hz x hx ν
    simp [hux, hzx]

/-- **Connectedness propagation of normality (`§3.3`)**: if `λ` satisfies the multiplier
`z`-equation `(1 - λ) Q_z^ν - ∂_ν λ = 0` on an open connected domain `D` and `λ(x₀) ≠ 1` at one
point `x₀ ∈ D`, then `λ(x) ≠ 1` everywhere on `D`. -/
theorem lam_ne_one_of_isConnected {m : ℕ} {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    (hconn : IsConnected D) {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D)
    {Qz : (Fin m → ℝ) → Fin m → ℝ} (hQz : ContinuousOn Qz D)
    (heq : ∀ x ∈ D, ∀ ν : Fin m, (1 - lam x) * Qz x ν - dirDeriv ν lam x = 0)
    (hnorm : ∃ x₀ ∈ D, lam x₀ ≠ 1) :
    ∀ x ∈ D, lam x ≠ 1 := by
  let U₁ : Set (Fin m → ℝ) := {x ∈ D | lam x ≠ 1}
  let U₂ : Set (Fin m → ℝ) := {x ∈ D | lam x = 1}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxD, hne⟩
    have hcont := hlam.continuousOn.continuousAt (hD.mem_nhds hxD)
    filter_upwards [hD.mem_nhds hxD, hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)] with y hyD hy
    exact ⟨hyD, hy⟩
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    rintro x₁ ⟨hx₁D, hx₁_eq⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD x₁ hx₁D
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x₁ hr_pos) fun y hy_ball ↦ ?_
    refine ⟨hr_sub hy_ball, ?_⟩
    let γ : ℝ → Fin m → ℝ := fun t ↦ x₁ + t • (y - x₁)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦ by
      have hconv : γ t ∈ Metric.ball x₁ r := by
        have hlin : γ t = (1 - t) • x₁ + t • y := by
          ext i
          simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [hlin]
        exact convex_ball x₁ r (Metric.mem_ball_self hr_pos) hy_ball
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      exact hr_sub hconv
    let c : ℝ → ℝ := fun t ↦ ∑ ν : Fin m, (y ν - x₁ ν) * Qz (γ t) ν
    have hc_cont : ContinuousOn c (Icc 0 1) := by
      refine continuousOn_finsetSum _ fun ν _ ↦ continuousOn_const.mul ?_
      have hQzν : ContinuousOn (fun z ↦ Qz z ν) D :=
        ((ContinuousLinearMap.proj (R := ℝ) ν).continuous.comp_continuousOn hQz)
      exact hQzν.comp hγ_cont.continuousOn hγ_mem
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    let g : ℝ → ℝ := fun t ↦ 1 - lam (γ t)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (-(g t * c t)) t := by
      intro t ht
      have hγt : γ t ∈ D := hγ_mem t ht
      have hl_at := (hlam.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hγt)
      have hγ_d : HasDerivAt γ (y - x₁) t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x₁)).const_add x₁
      have hcomp := (hl_at.hasFDerivAt.comp_hasDerivAt t hγ_d).const_sub 1
      have hval : -(fderiv ℝ lam (γ t) (y - x₁)) = -(g t * c t) := by
        rw [fderiv_apply_eq_sum_dirDeriv]
        have hsum : (∑ ν : Fin m, (y - x₁) ν • dirDeriv ν lam (γ t)) = g t * c t := by
          simp only [c, Finset.mul_sum, Pi.sub_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          have hν := sub_eq_zero.mp (heq (γ t) hγt ν)
          simp only [g] at hν ⊢
          rw [← hν]
          ring
        rw [hsum]
      simpa only [g, Function.comp_def, hval] using hcomp
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      continuousOn_const.sub (hlam.continuousOn.comp hγ_cont.continuousOn hγ_mem)
    have hg0 : g 0 = 0 := by simp [g, γ, hx₁_eq]
    have hg_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg_cont
      (fun t ht ↦ (hg_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hg0
      (fun t ht ↦ by
        rw [norm_neg, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
    have hg1 := hg_zero 1 ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = y := by simp [γ]
    simp only [g, hγ1, sub_eq_zero] at hg1
    exact hg1.symm
  intro x hxD hxeq
  obtain ⟨x₀, hx₀D, hx₀ne⟩ := hnorm
  have hcov : D ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    by_cases hz1 : lam z = 1
    · exact Or.inr ⟨hz, hz1⟩
    · exact Or.inl ⟨hz, hz1⟩
  obtain ⟨z, -, ⟨-, hzne⟩, ⟨-, hzeq⟩⟩ := hconn.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
    ⟨x₀, hx₀D, hx₀D, hx₀ne⟩ ⟨x, hxD, hxD, hxeq⟩
  exact hzne hzeq

/-- **Corollary 3.4 (normal form, `main.tex:756-762, 801`)**: on an open connected domain `D`, a
constrained smooth section satisfies `IsVakonomicHerglotzField` if and only if it admits a smooth
stationary Lagrange multiplier `λ` that is nowhere equal to `1` on `D`. -/
theorem cor_vakonomic_iff_nowhere_abnormal_multiplier {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    (hconn : IsConnected D) {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ) :
    IsVakonomicHerglotzField D L ρ ↔
      ∃ lam : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∀ x ∈ D, lam x ≠ 1) ∧
        IsMultiplierStationary1 D L ρ lam := by
  obtain ⟨hρ1, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  rw [isVakonomicHerglotzField_iff]
  constructor
  · rintro ⟨lam, hlam, hnorm, hstat⟩
    have hel := (isMultiplierStationary1_iff_eulerLagrange hD hL hρ1 hρ2 hlam).mp hstat
    have hQz_cont : ContinuousOn
        (fun x ν ↦ partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν) D :=
      continuousOn_pi.mpr fun ν ↦ (contDiffOn_partialZ1_along hD hL hρ1 hρ2 ν).continuousOn
    exact ⟨lam, hlam, lam_ne_one_of_isConnected hD hconn hlam hQz_cont hel.1 hnorm, hstat⟩
  · rintro ⟨lam, hlam, hall, hstat⟩
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    exact ⟨lam, hlam, ⟨x₀, hx₀, hall x₀ hx₀⟩, hstat⟩

/-! ### 3. Dissipation 1-Form & Vakonomic Herglotz Theorem (`§3.3–3.4`) -/

private lemma contDiffOn_dissipationFormPullback1 {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian m U} (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    ContDiffOn ℝ ∞ (dissipationFormPullback1 L ρ) D := by
  have hsum : dissipationFormPullback1 L ρ =
      ∑ μ ∈ Finset.univ, fun x ↦
        partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ •
          ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ (0 : Fin 1)
            (ContinuousLinearMap.proj μ) := by
    ext x v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, Finset.sum_apply, dissipationFormPullback1_apply_single]
    simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  rw [hsum]
  refine Finset.sum_induction _ (fun g ↦ ContDiffOn ℝ ∞ g D) (fun _ _ ha hb ↦ ha.add hb)
    contDiffOn_const fun μ _ ↦ ?_
  exact (contDiffOn_partialZ1_along hD hL hρ1 hρ2 μ).smul contDiffOn_const

/-- **Exterior-derivative characterization of closed action dependence (`main.tex:836-841`)**:
on an open domain `D`, `HasClosedActionDependenceAlong1 D L ρ` holds if and only if the pulled-back
dissipation 1-form `(j¹ρ)^* θ_L` is closed (`d((j¹ρ)^* θ_L) = 0`) on `D`. -/
theorem extDeriv_dissipationFormPullback1_eq_zero_iff {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian m U} (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    HasClosedActionDependenceAlong1 D L ρ ↔
      ∀ x ∈ D, extDeriv (dissipationFormPullback1 L ρ) x = 0 := by
  let Qz (y : Fin m → ℝ) (μ : Fin m) : ℝ :=
    partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ
  let θ := dissipationFormPullback1 L ρ
  have hθ_smooth : ContDiffOn ℝ ∞ θ D := contDiffOn_dissipationFormPullback1 hD hL hρ1 hρ2
  have hθ_basis (y : Fin m → ℝ) (i : Fin m) : θ y (fun _ ↦ Pi.single i 1) = Qz y i := by
    have h1 : (fun _ : Fin 1 ↦ Pi.single i (1 : ℝ)) = ![Pi.single i 1] :=
      funext fun j ↦ by fin_cases j; rfl
    rw [h1, dissipationFormPullback1_apply_single]
    simp [Qz, Pi.single_apply]
  rw [hasClosedActionDependenceAlong1_iff]
  constructor
  · intro hclosed x hx
    have hθ_at : DifferentiableAt ℝ θ x :=
      (hθ_smooth.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
    ext u
    have hu : u = ![u 0, u 1] := funext fun j ↦ by fin_cases j <;> rfl
    rw [hu, TauCeti.extDeriv_apply_pair_eq_sum hθ_at (u 0) (u 1)]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, hθ_basis, smul_eq_mul,
      fderiv_apply_eq_sum_dirDeriv, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hclosed x hx i j]
    ring
  · intro hext x hx μ ν
    have hθ_at : DifferentiableAt ℝ θ x :=
      (hθ_smooth.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
    have hpair := TauCeti.extDeriv_apply_pair_of_differentiableAt hθ_at
      (Pi.single ν 1) (Pi.single μ 1)
    rw [hext x hx, funext (fun y ↦ hθ_basis y μ), funext (fun y ↦ hθ_basis y ν),
      ← dirDeriv_apply, ← dirDeriv_apply] at hpair
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hpair
    exact sub_eq_zero.mp hpair.symm

private lemma exists_potential_of_closedActionDependence {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {x₀ : Fin (d + 1) → ℝ} (hstar : StarConvex ℝ x₀ D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (hclosed : HasClosedActionDependenceAlong1 D L ρ) :
    ∃ h : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ ∞ h D ∧ h x₀ = 0 ∧
      ∀ x ∈ D, ∀ ν, dirDeriv ν h x =
        partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν := by
  have hθ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (dissipationFormPullback1 L ρ) D :=
    contDiffOn_dissipationFormPullback1 hD hL hρ1 hρ2
  have hθ_closed := (extDeriv_dissipationFormPullback1_eq_zero_iff hD hL hρ1 hρ2).mp hclosed
  obtain ⟨α, hα_smooth, hα_x₀, hα_ext⟩ :=
    hstar.exists_contDiffOn_forall_extDeriv_eq hD (le_top : (1 : ℕ∞) ≤ ⊤) hθ_smooth hθ_closed
  let eval0 : ((Fin (d + 1) → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Fin (d + 1) → ℝ) ℝ ![]).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
  refine ⟨fun x ↦ eval0 (α x), eval0.contDiff.comp_contDiffOn hα_smooth, by simp [hα_x₀],
    fun x hx ν ↦ ?_⟩
  have hα_at := (hα_smooth.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
  have hcomp := (eval0.hasFDerivAt.comp x hα_at.hasFDerivAt).fderiv
  have hd : dirDeriv ν (fun y ↦ eval0 (α y)) x = fderiv ℝ α x (Pi.single ν 1) ![] := by
    rw [dirDeriv_apply]
    exact congrArg (fun A ↦ A (Pi.single ν 1)) hcomp
  rw [hd, ← TauCeti.extDeriv_apply_fin_one, hα_ext x hx, dissipationFormPullback1_apply_single]
  simp [Pi.single_apply]

/-- **Theorem 3.5 — Vakonomic first-order Herglotz variational principle**: on an open
star-convex domain `D`, a smooth
constrained section `ρ` satisfies the normal vakonomic Herglotz principle if and only if it solves
the first-order Herglotz field equations and satisfies closed action dependence along `ρ`. -/
theorem herglotz_principle_fields_vakonomic {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {x₀ : Fin (d + 1) → ℝ} (hx₀ : x₀ ∈ D) (hstar : StarConvex ℝ x₀ D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ) :
    IsVakonomicHerglotzField D L ρ ↔
      IsFirstOrderHerglotzFieldSolution D L ρ ∧ HasClosedActionDependenceAlong1 D L ρ := by
  obtain ⟨hρ1, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  let P (x : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) : U →L[ℝ] ℝ :=
    partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ
  let Qu (x : Fin (d + 1) → ℝ) : U →L[ℝ] ℝ :=
    partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x)
  let Qz (x : Fin (d + 1) → ℝ) (ν : Fin (d + 1)) : ℝ :=
    partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν
  have hP_smooth (μ : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ P x μ) D :=
    contDiffOn_partialUJet1_along hD hL hρ1 hρ2 μ
  have hQz_smooth (ν : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ Qz x ν) D :=
    contDiffOn_partialZ1_along hD hL hρ1 hρ2 ν
  have hleib (lam : (Fin (d + 1) → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam D)
      (hz : ∀ x ∈ D, ∀ ν, (1 - lam x) * Qz x ν - dirDeriv ν lam x = 0) :
      ∀ x ∈ D,
        (∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ (1 - lam y) • P y μ) x) - (1 - lam x) • Qu x =
          (1 - lam x) • ((∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ P y μ) x) - Qu x -
            ∑ μ : Fin (d + 1), Qz x μ • P x μ) := by
    intro x hx
    have hl_at := (hlam.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
    have hterm (μ : Fin (d + 1)) :
        dirDeriv μ (fun y ↦ (1 - lam y) • P y μ) x =
          (1 - lam x) • dirDeriv μ (fun y ↦ P y μ) x - ((1 - lam x) * Qz x μ) • P x μ := by
      have hP_at := ((hP_smooth μ).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
      have h1l : HasFDerivAt (fun y ↦ 1 - lam y) (-fderiv ℝ lam x) x :=
        hl_at.hasFDerivAt.const_sub 1
      rw [dirDeriv_apply]
      change fderiv ℝ ((fun y ↦ 1 - lam y) • fun y ↦ P y μ) x (Pi.single μ 1) = _
      rw [(h1l.smul hP_at.hasFDerivAt).fderiv]
      have hzμ : dirDeriv μ lam x = (1 - lam x) * Qz x μ := (sub_eq_zero.mp (hz x hx μ)).symm
      ext v
      simp only [add_apply, smul_apply, smulRight_apply, neg_apply, sub_apply, smul_eq_mul,
        ← dirDeriv_apply, hzμ]
      ring
    ext v
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, hterm, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  constructor
  · intro hvak
    have hconn : IsConnected D := (hstar.isPathConnected hx₀).isConnected
    obtain ⟨lam, hlam, hne, hstat⟩ :=
      (cor_vakonomic_iff_nowhere_abnormal_multiplier hD hconn hL hρ).mp hvak
    obtain ⟨hz, hu⟩ := (isMultiplierStationary1_iff_eulerLagrange hD hL hρ1 hρ2 hlam).mp hstat
    refine ⟨?_, ?_⟩
    · rw [isFirstOrderHerglotzFieldSolution_iff]
      intro x hx
      have hu_x := hu x hx
      rw [hleib lam hlam hz x hx] at hu_x
      have h1ne : 1 - lam x ≠ 0 := sub_ne_zero.mpr (hne x hx).symm
      exact sub_eq_zero.mp ((smul_eq_zero.mp hu_x).resolve_left h1ne)
    · rw [hasClosedActionDependenceAlong1_iff]
      intro x hx μ ν
      have hcomm := dirDeriv_comm_of_contDiffAt (hlam.contDiffAt (hD.mem_nhds hx)) ν μ
      have hprod (σ τ : Fin (d + 1)) :
          dirDeriv σ (dirDeriv τ lam) x =
            -((1 - lam x) * Qz x σ * Qz x τ) + (1 - lam x) * dirDeriv σ (fun y ↦ Qz y τ) x := by
        have hev : dirDeriv τ lam =ᶠ[𝓝 x] ((fun y ↦ 1 - lam y) * fun y ↦ Qz y τ) := by
          filter_upwards [hD.mem_nhds hx] with y hy
          exact (sub_eq_zero.mp (hz y hy τ)).symm
        rw [dirDeriv_apply, hev.fderiv_eq]
        have hl_at := (hlam.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
        have hq_at :=
          ((hQz_smooth τ).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
        rw [((hl_at.hasFDerivAt.const_sub 1).mul hq_at.hasFDerivAt).fderiv]
        have hzσ : dirDeriv σ lam x = (1 - lam x) * Qz x σ := (sub_eq_zero.mp (hz x hx σ)).symm
        simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ← dirDeriv_apply, hzσ]
        ring
      rw [hprod ν μ, hprod μ ν] at hcomm
      have h1ne : 1 - lam x ≠ 0 := sub_ne_zero.mpr (hne x hx).symm
      exact mul_left_cancel₀ h1ne (by linarith)
  · rintro ⟨hsol, hclosed⟩
    obtain ⟨h, hh_smooth, hh0, hh_deriv⟩ :=
      exists_potential_of_closedActionDependence hD hstar hL hρ1 hρ2 hclosed
    let lam : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ 1 - Real.exp (-h x)
    have hlam_smooth : ContDiffOn ℝ ∞ lam D :=
      contDiffOn_const.sub (Real.contDiff_exp.comp_contDiffOn hh_smooth.neg)
    have hlam_x₀ : lam x₀ ≠ 1 := by simp [lam, hh0]
    have hz : ∀ x ∈ D, ∀ ν, (1 - lam x) * Qz x ν - dirDeriv ν lam x = 0 := by
      intro x hx ν
      have hh_at := (hh_smooth.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
      have hexp := (Real.hasDerivAt_exp (-h x)).comp_hasFDerivAt x hh_at.hasFDerivAt.neg
      have hdl : dirDeriv ν lam x = Real.exp (-h x) * dirDeriv ν h x := by
        have hlam_eq : lam = fun y ↦ 1 - (Real.exp ∘ (-h)) y := rfl
        rw [dirDeriv_apply, hlam_eq, (hexp.const_sub 1).fderiv]
        simp only [neg_apply, smul_apply, smul_eq_mul, ← dirDeriv_apply]
        ring
      rw [hdl, hh_deriv x hx ν]
      simp only [lam, Qz]
      ring
    rw [isVakonomicHerglotzField_iff]
    refine ⟨lam, hlam_smooth, ⟨x₀, hx₀, hlam_x₀⟩,
      (isMultiplierStationary1_iff_eulerLagrange hD hL hρ1 hρ2 hlam_smooth).mpr ⟨hz, ?_⟩⟩
    intro x hx
    rw [hleib lam hlam_smooth hz x hx]
    have hsol_x := (isFirstOrderHerglotzFieldSolution_iff D L ρ).mp hsol x hx
    rw [sub_eq_zero.mpr hsol_x, smul_zero]

/-- **Equivalence under closed action dependence (`main.tex:844`)**: on an open star-convex domain
`D`, whenever `HasClosedActionDependenceAlong1 D L ρ` holds, the vakonomic and non-holonomic
Herglotz variational principles are equivalent. -/
theorem vakonomic_iff_nonholonomic_of_closedActionDependence {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {x₀ : Fin (d + 1) → ℝ} (hx₀ : x₀ ∈ D) (hstar : StarConvex ℝ x₀ D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ)
    (hclosed : HasClosedActionDependenceAlong1 D L ρ) :
    IsVakonomicHerglotzField D L ρ ↔ IsNonholonomicHerglotzField D L ρ := by
  rw [herglotz_principle_fields_vakonomic hD hx₀ hstar hL hρ,
    ← herglotz_principle_fields_nonholonomic hD hL hρ]
  exact and_iff_left hclosed

/-! ### 4. Constrained `ζ`-Variations & Topological Sharpness on the Annulus (`§3.4`) -/

/-- **Constrained `ζ`-variation identity (`main.tex:828-832`)**: on a bounded open domain `D`, for
any field `σ` and smooth 1-parameter family `s ↦ ζ s` such that `(σ, ζ s)` satisfies
`constraintPhi1 = 0` on `D` for all `s` and `δζ(x) := (d/ds)|_{s=0} ζ_s(x)` has compact support
inside `D`, the action variation `(d/ds)|_{s=0} 𝒜(σ, ζ_s)` vanishes by Stokes' theorem. -/
theorem fieldAction1_deriv_zeta_eq_zero_of_constrained {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {L : FirstOrderLagrangian (d + 1) U}
    {σ : (Fin (d + 1) → ℝ) → U} {ζ : ℝ → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hϕ : ∀ s : ℝ, ∀ x ∈ D, constraintPhi1 L (firstJetProlong (σ, ζ s) x) = 0)
    (hsupp : tsupport (fun x ↦ deriv (fun s ↦ ζ s x) 0) ⊆ D) :
    deriv (fun s ↦ fieldAction1 D L (σ, ζ s)) 0 = 0 := by
  let δζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x ↦ deriv (fun s ↦ ζ s x) 0
  have hδζ_eq : δζ = fun x ↦ fderiv ℝ (Function.uncurry ζ) (0, x) (1, 0) := by
    ext x ν
    have hemb : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Fin (d + 1) → ℝ)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    exact congrFun (((hζ.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt 0 hemb).deriv)
      ν
  have hδζ_smooth : ContDiff ℝ ∞ δζ := by
    rw [hδζ_eq]
    exact (((hζ.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const)
  have hδζ_comp : HasCompactSupport δζ :=
    HasCompactSupport.of_support_subset_isCompact hbdd.isCompact_closure
      ((subset_tsupport δζ).trans (hsupp.trans subset_closure))
  let g (μ : Fin (d + 1)) (q : ℝ × (Fin (d + 1) → ℝ)) : ℝ := ζ q.1 q.2 μ
  have hg (μ : Fin (d + 1)) : ContDiff ℝ ∞ (g μ) :=
    show ContDiff ℝ ∞ (⇑(ContinuousLinearMap.proj (R := ℝ) μ) ∘ Function.uncurry ζ) from
      (ContinuousLinearMap.proj (R := ℝ) μ).contDiff.comp hζ
  let F : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun s x ↦ actionDiv (ζ s) x
  let F' : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun s x ↦
    ∑ μ : Fin (d + 1), fderiv ℝ (fderiv ℝ (g μ)) (s, x) (1, 0) (0, Pi.single μ 1)
  have hF_eq (s : ℝ) (x : Fin (d + 1) → ℝ) :
      F s x = ∑ μ : Fin (d + 1), fderiv ℝ (g μ) (s, x) (0, Pi.single μ 1) := by
    simp only [F, actionDiv_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dirDeriv_apply]
    have hemb : HasFDerivAt (fun y ↦ (s, y))
        ((0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    exact congrArg (fun A ↦ A (Pi.single μ 1))
      (((hg μ).differentiable (by simp) (s, x)).hasFDerivAt.comp x hemb).fderiv
  have hF_cont : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F = ∑ μ ∈ Finset.univ, fun q : ℝ × (Fin (d + 1) → ℝ) ↦
        fderiv ℝ (g μ) q (0, Pi.single μ 1) := by
      ext ⟨s, x⟩; rw [Function.uncurry_apply_pair, Finset.sum_apply, hF_eq s x]
    rw [heq]
    exact Finset.sum_induction _ Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const fun μ _ ↦
      (((hg μ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hF'_deriv (s : ℝ) (x : Fin (d + 1) → ℝ) : HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    rw [funext fun r ↦ hF_eq r x]
    refine HasDerivAt.fun_sum fun μ _ ↦ ?_
    have hgμ_f : ContDiff ℝ ∞ (fderiv ℝ (g μ)) := (hg μ).fderiv_right (m := ∞) (by simp)
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : Fin (d + 1) → ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hd1 := (hgμ_f.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s hpath
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single μ (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
      s hd1
  have hF'_cont : Continuous (Function.uncurry F') := by
    have heq : Function.uncurry F' = ∑ μ ∈ Finset.univ, fun q : ℝ × (Fin (d + 1) → ℝ) ↦
        fderiv ℝ (fderiv ℝ (g μ)) q (1, 0) (0, Pi.single μ 1) := by ext ⟨s, x⟩; simp [F']
    rw [heq]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const
      fun μ _ ↦ ?_
    have hg2 := ((hg μ).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    exact ((hg2.clm_apply contDiff_const).clm_apply contDiff_const).continuous
  have hFs_cont (s : ℝ) : Continuous (F s) :=
    hF_cont.comp ((continuous_const (y := s)).prodMk continuous_id)
  have hF'0_cont : Continuous (F' 0) :=
    hF'_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hbdd.isCompact_closure).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hbdd.measure_lt_top]⟩
  have hF0_int : Integrable (F 0) (volume.restrict D) := by
    obtain ⟨M₀, hM₀⟩ :=
      hbdd.isCompact_closure.exists_bound_of_continuousOn (hFs_cont 0).continuousOn
    refine Integrable.mono' (integrable_const M₀) (hFs_cont 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact hM₀ x (subset_closure hx)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall fun s ↦ (hFs_cont s).aestronglyMeasurable)
    hF0_int hF'0_cont.aestronglyMeasurable (bound := fun _ ↦ M)
    (by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx s hs
      exact hM (s, x) ⟨⟨hs.1.le, hs.2.le⟩, subset_closure hx⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun x s _ ↦ hF'_deriv s x)
  have hact_eq (s : ℝ) : fieldAction1 D L (σ, ζ s) = ∫ x in D, F s x := by
    rw [fieldAction1_apply]
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    have h0 := hϕ s x hx
    have hj_du : (firstJetProlong (σ, ζ s) x).du = fun μ ↦ dirDeriv μ σ x :=
      funext (firstJetProlong_du (σ, ζ s) x)
    rw [constraintPhi1_apply, firstJetProlong_x, firstJetProlong_u, hj_du, firstJetProlong_z] at h0
    have hdz : (∑ μ, (firstJetProlong (σ, ζ s) x).dz μ μ) = F s x := by simp [F, actionDiv_apply]
    linarith
  have hF'0_eq (x : Fin (d + 1) → ℝ) : F' 0 x = actionDiv δζ x := by
    simp only [F', actionDiv_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hgμ_f : ContDiff ℝ ∞ (fderiv ℝ (g μ)) := (hg μ).fderiv_right (m := ∞) (by simp)
    have hsymm := (((hg μ).contDiffAt (x := (0, x))).isSymmSndFDerivAt (by simp)).eq
      (1, 0) (0, Pi.single μ 1)
    have hδμ : (fun y ↦ δζ y μ) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin (d + 1) → ℝ))) ∘
          (fderiv ℝ (g μ) ∘ fun y ↦ ((0 : ℝ), y)) := by
      ext y
      simp only [hδζ_eq, Function.comp_apply, apply_apply]
      have hproj :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) μ).hasFDerivAt.comp
          (0, y) ((hζ.differentiable (by simp) (0, y)).hasFDerivAt)).fderiv
      exact (congrArg (fun A ↦ A (1, 0)) hproj).symm
    rw [dirDeriv_apply, hδμ]
    have hemb : HasFDerivAt (fun y ↦ ((0 : ℝ), y))
        ((0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) x :=
      (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have hc1 := (hgμ_f.differentiable (by simp) (0, x)).hasFDerivAt.comp x hemb
    have hc2 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin (d + 1) → ℝ))).hasFDerivAt.comp
      x hc1).fderiv
    exact hsymm.trans (congrArg (fun A ↦ A (Pi.single μ 1)) hc2).symm
  rw [funext hact_eq, hparam.2.deriv]
  simp_rw [hF'0_eq]
  exact setIntegral_actionDiv_eq_zero (hδζ_smooth.of_le (by simp)) hδζ_comp hsupp

/-- **Divergence-free `ζ`-variation vanishing under closed action dependence (`§3.4`,
`main.tex:828-832`)**: on an open star-convex domain `D`, closed action dependence along `ρ` forces
`∫_D ℒ_{(0, δζ)¹} L = 0` for every smooth compactly supported divergence-free variation `δζ`
(`actionDiv δζ = 0` on `D`); in particular, for any `z`-linear Lagrangian
`L(x, u, du, z) = L₀(x, u, du) + ∑_μ a_μ(x) z^μ`, `(d/ds)|_{s=0} 𝒜(ρ.1, ρ.2 + s δζ) =
∫_D (∑_μ a_μ δζ^μ) = 0`. -/
theorem action_variation_zeta_eq_zero_of_closedActionDependence {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {x₀ : Fin (d + 1) → ℝ} (hstar : StarConvex ℝ x₀ D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (hclosed : HasClosedActionDependenceAlong1 D L ρ)
    {δζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} (hδζ_diff : ContDiff ℝ ∞ δζ)
    (hδζ_comp : HasCompactSupport δζ) (hδζ_supp : tsupport δζ ⊆ D)
    (hdiv_free : ∀ x ∈ D, actionDiv δζ x = 0) :
    (∫ x in D, lieDerivLagrangian1 L ρ (0, δζ) x = 0) ∧
      ∀ (L₀ : (Fin (d + 1) → ℝ) × U × (Fin (d + 1) → U) → ℝ)
        (a : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ),
        (∀ x u du z, L (x, u, du, z) = L₀ (x, u, du) + ∑ μ, a x μ * z μ) →
        IntegrableOn (fun x ↦ L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x)) D →
        deriv (fun s : ℝ ↦ fieldAction1 D L (ρ.1, ρ.2 + s • δζ)) 0 = 0 ∧
          ∫ x in D, ∑ μ, a x μ * δζ x μ = 0 := by
  obtain ⟨h, hh_smooth, -, hh_deriv⟩ :=
    exists_potential_of_closedActionDependence hD hstar hL hρ1 hρ2 hclosed
  have hδζ_proj (ν : Fin (d + 1)) : ContDiff ℝ ∞ (fun y ↦ δζ y ν) :=
    show ContDiff ℝ ∞ (⇑(ContinuousLinearMap.proj (R := ℝ) ν) ∘ δζ) from
      (ContinuousLinearMap.proj (R := ℝ) ν).contDiff.comp hδζ_diff
  have hlie_zero : ∫ x in D, lieDerivLagrangian1 L ρ (0, δζ) x = 0 := by
    let W : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x ν ↦ h x * δζ x ν
    have hW_on : ContDiffOn ℝ ∞ W D :=
      contDiffOn_pi.mpr fun ν ↦ hh_smooth.mul (hδζ_proj ν).contDiffOn
    have hW_zero : ∀ x ∉ tsupport δζ, W x = 0 := fun x hx ↦ by
      ext ν; simp [W, image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨hW_diff, hW_comp, hW_supp⟩ :=
      contDiff_and_compactSupport_of_contDiffOn hD hδζ_comp hδζ_supp hW_on hW_zero
    have hpt : EqOn (lieDerivLagrangian1 L ρ (0, δζ)) (actionDiv W) D := fun x hx ↦ by
      rw [lieDerivLagrangian1_eq (hL.differentiable (by simp) _), actionDiv_apply]
      have hd0 (μ : Fin (d + 1)) : dirDeriv μ (0 : (Fin (d + 1) → ℝ) → U) x = 0 := by
        simp [dirDeriv_apply]
      simp only [Pi.zero_apply, map_zero, hd0, Finset.sum_const_zero, add_zero, zero_add]
      have hprod (ν : Fin (d + 1)) :
          dirDeriv ν (fun y ↦ h y * δζ y ν) x =
            dirDeriv ν h x * δζ x ν + h x * dirDeriv ν (fun y ↦ δζ y ν) x := by
        have hh_at := (hh_smooth.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
        have hδ_at : DifferentiableAt ℝ (fun y ↦ δζ y ν) x :=
          (hδζ_proj ν).differentiable (by simp) x
        rw [dirDeriv_apply]
        change fderiv ℝ (h * fun y ↦ δζ y ν) x (Pi.single ν 1) = _
        rw [(hh_at.hasFDerivAt.mul hδ_at.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv_apply]
        ring
      dsimp only [W]
      simp_rw [hprod]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← actionDiv_apply, hdiv_free x hx, mul_zero,
        add_zero]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [hh_deriv x hx ν]
    rw [setIntegral_congr_fun hD.measurableSet hpt]
    exact setIntegral_actionDiv_eq_zero (hW_diff.of_le (by simp)) hW_comp
      (hW_supp.trans hδζ_supp)
  refine ⟨hlie_zero, fun L₀ a hlin hInt0 ↦ ?_⟩
  have ha_eq (x : Fin (d + 1) → ℝ) (ν : Fin (d + 1)) :
      partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν = a x ν := by
    rw [partialZ1_apply]
    have hfun : (fun r : ℝ ↦ L (x, ρ.1 x, (fun τ ↦ dirDeriv τ ρ.1 x),
        Function.update (ρ.2 x) ν r)) =
        fun r ↦ a x ν * r + (L₀ (x, ρ.1 x, (fun τ ↦ dirDeriv τ ρ.1 x)) +
          (Finset.univ.erase ν).sum (fun μ ↦ a x μ * ρ.2 x μ)) := by
      ext r
      rw [hlin, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
      have her : (Finset.univ.erase ν).sum (fun μ ↦ a x μ * Function.update (ρ.2 x) ν r μ) =
          (Finset.univ.erase ν).sum (fun μ ↦ a x μ * ρ.2 x μ) :=
        Finset.sum_congr rfl fun μ hμ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
      simp only [Function.update_self, her]
      ring
    rw [hfun]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (ρ.2 x ν)).const_mul (a x ν)).add_const _).deriv
  have ha_lie : EqOn (fun x ↦ ∑ μ, a x μ * δζ x μ) (lieDerivLagrangian1 L ρ (0, δζ)) D :=
    fun x _ ↦ by
      rw [lieDerivLagrangian1_eq (hL.differentiable (by simp) _)]
      have hd0 (μ : Fin (d + 1)) : dirDeriv μ (0 : (Fin (d + 1) → ℝ) → U) x = 0 := by
        simp [dirDeriv_apply]
      simp only [Pi.zero_apply, map_zero, hd0, Finset.sum_const_zero, add_zero, zero_add, ha_eq x]
  have hint_a : IntegrableOn (fun x ↦ ∑ μ, a x μ * δζ x μ) D :=
    integrableOn_of_continuousOn_vanish_off_compact hD hδζ_comp hδζ_supp
      (continuousOn_finsetSum _ fun μ _ ↦
        (((contDiffOn_partialZ1_along hD hL hρ1 hρ2 μ).congr
          fun x _ ↦ (ha_eq x μ).symm).continuousOn.mul (hδζ_proj μ).continuous.continuousOn))
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have ha_int_zero : ∫ x in D, ∑ μ, a x μ * δζ x μ = 0 := by
    rw [setIntegral_congr_fun hD.measurableSet ha_lie, hlie_zero]
  have hact_lin (s : ℝ) : fieldAction1 D L (ρ.1, ρ.2 + s • δζ) = fieldAction1 D L ρ := by
    have hs_int : IntegrableOn (fun x ↦ s * ∑ μ, a x μ * δζ x μ) D := hint_a.const_mul s
    have hpt (x : Fin (d + 1) → ℝ) :
        L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), (ρ.2 + s • δζ) x) =
          L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x) + s * ∑ μ, a x μ * δζ x μ := by
      simp only [hlin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        add_assoc]
      congr 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [fieldAction1_apply, fieldAction1_apply]
    simp_rw [hpt]
    rw [integral_add hInt0 hs_int, integral_const_mul, ha_int_zero, mul_zero, add_zero]
  rw [funext hact_lin, deriv_const]
  exact ⟨rfl, ha_int_zero⟩

/-- **Topological sharpness on a non-simply-connected annulus (`§3.4`)**: on the open connected
planar annulus `D = {x : Fin 2 → ℝ | 1 < ‖x‖ ∧ ‖x‖ < 3}`, a smooth `z`-linear Lagrangian whose
dissipation 1-form restricts on `D` to the closed non-exact angle form
`(-x_1 dx^0 + x_0 dx^1) / (x_0^2 + x_1^2)` makes the zero section `ρ = (0, 0)` satisfy the
constraint, the first-order Herglotz field equations, and closed action dependence on `D`, yet `ρ`
admits no normal vakonomic Lagrange multiplier on `D`. -/
theorem not_exists_normal_multiplier_annulus :
    let D : Set (Fin 2 → ℝ) := {x | 1 < ‖x‖ ∧ ‖x‖ < 3}
    ∃ L : FirstOrderLagrangian 2 ℝ,
      let ρ : FieldSection 2 ℝ := (0, 0)
      IsOpen D ∧ IsConnected D ∧ ContDiff ℝ ∞ L ∧ ConstrainedFieldSections1 D L ρ ∧
        IsFirstOrderHerglotzFieldSolution D L ρ ∧ HasClosedActionDependenceAlong1 D L ρ ∧
        ¬ IsVakonomicHerglotzField D L ρ := by
  intro D
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let rSq (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2
  let χ (x : Fin 2 → ℝ) : ℝ := 1 - b (rSq x)
  let ω₀ (x : Fin 2 → ℝ) : ℝ := χ x * (-x 1 / rSq x)
  let ω₁ (x : Fin 2 → ℝ) : ℝ := χ x * (x 0 / rSq x)
  let L : FirstOrderLagrangian 2 ℝ := fun p ↦ ω₀ p.1 * p.2.2.2 0 + ω₁ p.1 * p.2.2.2 1
  refine ⟨L, ?_⟩
  intro ρ
  have hD_open : IsOpen D :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hunit_pos (θ : ℝ) : 0 < ‖![Real.cos θ, Real.sin θ]‖ := by
    rw [norm_pos_iff]
    intro h0
    have hc : Real.cos θ = 0 := congrFun h0 0
    have hs : Real.sin θ = 0 := congrFun h0 1
    have hcs := Real.cos_sq_add_sin_sq θ
    simp [hc, hs] at hcs
  have hD_conn : IsConnected D := by
    let Φ : ℝ × Ioo (1 : ℝ) 3 → Fin 2 → ℝ := fun q ↦
      ((q.2 : ℝ) / ‖![Real.cos q.1, Real.sin q.1]‖) • ![Real.cos q.1, Real.sin q.1]
    have hu_cont : Continuous (fun θ : ℝ ↦ ![Real.cos θ, Real.sin θ]) :=
      continuous_pi fun i ↦ by
        fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
    have hΦ_cont : Continuous Φ :=
      ((continuous_subtype_val.comp continuous_snd).div
        ((continuous_norm.comp hu_cont).comp continuous_fst)
        (fun q ↦ (hunit_pos q.1).ne')).smul (hu_cont.comp continuous_fst)
    have hΦ_range : range Φ = D := by
      ext x
      constructor
      · rintro ⟨⟨θ, r, hr1, hr3⟩, rfl⟩
        have hpos := hunit_pos θ
        have hnorm : ‖Φ (θ, ⟨r, hr1, hr3⟩)‖ = r := by
          simp only [Φ, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (zero_lt_one.trans hr1) hpos), div_mul_cancel₀ _ hpos.ne']
        exact ⟨by simpa [hnorm] using hr1, by simpa [hnorm] using hr3⟩
      · rintro ⟨hx1, hx3⟩
        let z : ℂ := ⟨x 0, x 1⟩
        let θ := Complex.arg z
        have hx_polar : x = ‖z‖ • ![Real.cos θ, Real.sin θ] := by
          ext i; fin_cases i <;> simp [z, θ]
        have hnorm_eq : ‖x‖ = ‖z‖ * ‖![Real.cos θ, Real.sin θ]‖ := by
          conv_lhs => rw [hx_polar]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
        refine ⟨⟨θ, ⟨‖x‖, hx1, hx3⟩⟩, ?_⟩
        simp only [Φ, hnorm_eq, mul_div_cancel_right₀ _ (hunit_pos θ).ne']
        exact hx_polar.symm
    have : ConnectedSpace (Ioo (1 : ℝ) 3) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
    rw [← hΦ_range]
    exact isConnected_range hΦ_cont
  have hp0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hrSq_smooth : ContDiff ℝ ∞ rSq := (hp0.pow 2).add (hp1.pow 2)
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub (b.contDiff.comp hrSq_smooth)
  have hω_smooth : ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ ω₁ := by
    have haux (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
        ContDiff ℝ ∞ (fun x ↦ χ x * (f x / rSq x)) := by
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hlt : rSq x < 1 / 2
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hrSq_smooth.continuous.continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds hlt)] with y hy
        have hnn : 0 ≤ rSq y := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hb1 : b (rSq y) = 1 := b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hy.le)
        simp [χ, hb1]
      · exact hχ_smooth.contDiffAt.mul (hf.contDiffAt.div hrSq_smooth.contDiffAt (by linarith))
    exact ⟨haux (fun x ↦ -x 1) hp1.neg, haux (fun x ↦ x 0) hp0⟩
  have hL_smooth : ContDiff ℝ ∞ L := by
    have hz0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.2 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    have hz1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.2 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    exact ((hω_smooth.1.comp contDiff_fst).mul hz0).add ((hω_smooth.2.comp contDiff_fst).mul hz1)
  have hχ_one_on_D : ∀ x ∈ D, χ x = 1 ∧ 0 < rSq x := by
    rintro x ⟨hx1, -⟩
    have hr1 : 1 < rSq x := by
      by_contra hle
      push Not at hle
      have hle_norm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        fin_cases i
        · simpa [Real.norm_eq_abs] using abs_le_one_iff_mul_self_le_one.mpr
            (by nlinarith [sq_nonneg (x 1)])
        · simpa [Real.norm_eq_abs] using abs_le_one_iff_mul_self_le_one.mpr
            (by nlinarith [sq_nonneg (x 0)])
      linarith
    have hb0 : b (rSq x) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr1)]; exact hr1.le)
    exact ⟨by simp [χ, hb0], zero_lt_one.trans hr1⟩
  have hρ_con : ConstrainedFieldSections1 D L ρ :=
    (constrainedFieldSections1_iff D L ρ).mpr ⟨contDiffOn_const, contDiffOn_const, fun x _ ↦ by
      simp [constraintPhi1_apply, firstJetProlong_z, ρ, L, dirDeriv_apply]⟩
  have hρ_sol : IsFirstOrderHerglotzFieldSolution D L ρ := by
    rw [isFirstOrderHerglotzFieldSolution_iff]
    intro x _
    have hpu (y : Fin 2 → ℝ) (μ : Fin 2) :
        partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ = 0 := by
      rw [partialUJet1_apply]
      have hfun : (fun w ↦ L (y, ρ.1 y, Function.update (fun τ ↦ dirDeriv τ ρ.1 y) μ w, ρ.2 y)) =
          Function.const ℝ (0 : ℝ) := by ext w; simp [L, ρ]
      rw [hfun, fderiv_const, Pi.zero_apply]
    have hqu : partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) = 0 := by
      rw [partialU1_apply]
      have hfun : (fun u' ↦ L (x, u', (fun τ ↦ dirDeriv τ ρ.1 x), ρ.2 x)) =
          Function.const ℝ (0 : ℝ) := by ext u'; simp [L, ρ]
      rw [hfun, fderiv_const, Pi.zero_apply]
    simp_rw [hpu, hqu]
    simp [dirDeriv_apply, fderiv_const_apply]
  have hpz0 (y : Fin 2 → ℝ) :
      partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 0 = ω₀ y := by
    rw [partialZ1_apply]
    have hfun : (fun r : ℝ ↦ L (y, ρ.1 y, (fun τ ↦ dirDeriv τ ρ.1 y),
        Function.update (ρ.2 y) 0 r)) = fun r ↦ ω₀ y * r := by ext r; simp [L, ρ]
    rw [hfun]
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (ρ.2 y 0)).const_mul (ω₀ y)).deriv
  have hpz1 (y : Fin 2 → ℝ) :
      partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 1 = ω₁ y := by
    rw [partialZ1_apply]
    have hfun : (fun r : ℝ ↦ L (y, ρ.1 y, (fun τ ↦ dirDeriv τ ρ.1 y),
        Function.update (ρ.2 y) 1 r)) = fun r ↦ ω₁ y * r := by ext r; simp [L, ρ]
    rw [hfun]
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (ρ.2 y 1)).const_mul (ω₁ y)).deriv
  have hρ_closed : HasClosedActionDependenceAlong1 D L ρ := by
    rw [hasClosedActionDependenceAlong1_iff]
    intro x hx μ ν
    have hx_rSq : rSq x ≠ 0 := (hχ_one_on_D x hx).2.ne'
    have hd_ω₀ : dirDeriv 1 ω₀ x = (x 1 ^ 2 - x 0 ^ 2) / rSq x ^ 2 := by
      rw [dirDeriv_eq_deriv_line (hω_smooth.1.differentiable (by simp) x) 1]
      have hpath_cont : Continuous (fun t : ℝ ↦ x + t • Pi.single (1 : Fin 2) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev : (fun t : ℝ ↦ ω₀ (x + t • Pi.single 1 1)) =ᶠ[𝓝 0]
          fun t ↦ -(x 1 + t) / (x 0 ^ 2 + (x 1 + t) ^ 2) := by
        filter_upwards [hpath_cont.continuousAt.preimage_mem_nhds
          (hD_open.mem_nhds (by simpa using hx))] with t ht
        simp [ω₀, (hχ_one_on_D _ ht).1, rSq]
      rw [hev.deriv_eq]
      have hn : HasDerivAt (fun t : ℝ ↦ -(x 1 + t)) (-1) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).neg
      have hd_den : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + (x 1 + t) ^ 2)
          ((2 : ℝ) * (x 1 + 0) ^ (2 - 1) * 1) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).fun_pow 2).const_add (x 0 ^ 2)
      have hden_ne : x 0 ^ 2 + (x 1 + 0) ^ 2 ≠ 0 := by simpa [rSq] using hx_rSq
      rw [← Pi.div_def, (hn.div hd_den hden_ne).deriv]
      simp only [add_zero, mul_one, rSq]
      ring
    have hd_ω₁ : dirDeriv 0 ω₁ x = (x 1 ^ 2 - x 0 ^ 2) / rSq x ^ 2 := by
      rw [dirDeriv_eq_deriv_line (hω_smooth.2.differentiable (by simp) x) 0]
      have hpath_cont : Continuous (fun t : ℝ ↦ x + t • Pi.single (0 : Fin 2) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev : (fun t : ℝ ↦ ω₁ (x + t • Pi.single 0 1)) =ᶠ[𝓝 0]
          fun t ↦ (x 0 + t) / ((x 0 + t) ^ 2 + x 1 ^ 2) := by
        filter_upwards [hpath_cont.continuousAt.preimage_mem_nhds
          (hD_open.mem_nhds (by simpa using hx))] with t ht
        simp [ω₁, (hχ_one_on_D _ ht).1, rSq]
      rw [hev.deriv_eq]
      have hn : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
      have hd_den : HasDerivAt (fun t : ℝ ↦ (x 0 + t) ^ 2 + x 1 ^ 2)
          ((2 : ℝ) * (x 0 + 0) ^ (2 - 1) * 1) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).fun_pow 2).add_const (x 1 ^ 2)
      have hden_ne : (x 0 + 0) ^ 2 + x 1 ^ 2 ≠ 0 := by simpa [rSq] using hx_rSq
      rw [← Pi.div_def, (hn.div hd_den hden_ne).deriv]
      simp only [add_zero, mul_one, rSq]
      ring
    fin_cases μ <;> fin_cases ν
    · rfl
    · change dirDeriv 1 (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 0) x =
        dirDeriv 0 (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 1) x
      rw [funext hpz0, funext hpz1, hd_ω₀, hd_ω₁]
    · change dirDeriv 0 (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 1) x =
        dirDeriv 1 (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) 0) x
      rw [funext hpz1, funext hpz0, hd_ω₁, hd_ω₀]
    · rfl
  refine ⟨hD_open, hD_conn, hL_smooth, hρ_con, hρ_sol, hρ_closed, ?_⟩
  intro hvak
  obtain ⟨lam, hlam, hne, hstat⟩ :=
    (cor_vakonomic_iff_nowhere_abnormal_multiplier hD_open hD_conn hL_smooth hρ_con).mp hvak
  obtain ⟨hz, -⟩ :=
    (isMultiplierStationary1_iff_eulerLagrange hD_open hL_smooth contDiffOn_const contDiffOn_const
      hlam).mp hstat
  let γ : ℝ → Fin 2 → ℝ := fun θ ↦ ![2 * Real.cos θ, 2 * Real.sin θ]
  have hγ_mem (θ : ℝ) : γ θ ∈ D := by
    have hcs := Real.cos_sq_add_sin_sq θ
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      rw [pi_norm_le_iff_of_nonneg zero_le_one] at hle
      have h0 : |2 * Real.cos θ| ≤ 1 := by
        simpa only [γ, Matrix.cons_val_zero, Real.norm_eq_abs] using hle 0
      have h1 : |2 * Real.sin θ| ≤ 1 := by
        simpa only [γ, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] using hle 1
      have hsq0 := abs_le_one_iff_mul_self_le_one.mp h0
      have hsq1 := abs_le_one_iff_mul_self_le_one.mp h1
      nlinarith
    · rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3)]
      intro i
      fin_cases i
      · change ‖2 * Real.cos θ‖ < 3
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [Real.abs_cos_le_one θ]
      · change ‖2 * Real.sin θ‖ < 3
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [Real.abs_sin_le_one θ]
  let u : ℝ → ℝ := fun θ ↦ 1 - lam (γ θ)
  let F : ℝ → ℝ := fun θ ↦ Real.exp θ * u θ
  have hF_deriv (θ : ℝ) : HasDerivAt F 0 θ := by
    have hγD := hγ_mem θ
    have hl_at := (hlam.differentiableOn (by simp)).differentiableAt (hD_open.mem_nhds hγD)
    have hγ_d : HasDerivAt γ ![-2 * Real.sin θ, 2 * Real.cos θ] θ := by
      have hγ_eq : γ = fun t ↦ (2 * Real.cos t) • Pi.single (0 : Fin 2) (1 : ℝ) +
          (2 * Real.sin t) • Pi.single (1 : Fin 2) (1 : ℝ) := by ext t i; fin_cases i <;> simp [γ]
      have hv_eq : (![-2 * Real.sin θ, 2 * Real.cos θ] : Fin 2 → ℝ) =
          (2 * -Real.sin θ) • Pi.single (0 : Fin 2) (1 : ℝ) +
            (2 * Real.cos θ) • Pi.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [mul_neg]
      rw [hγ_eq, hv_eq]
      exact (((Real.hasDerivAt_cos θ).const_mul 2).smul_const _).add
        (((Real.hasDerivAt_sin θ).const_mul 2).smul_const _)
    have hu_d : HasDerivAt u (-u θ) θ := by
      have hcomp := (hl_at.hasFDerivAt.comp_hasDerivAt θ hγ_d).const_sub 1
      have hval : -(fderiv ℝ lam (γ θ) ![-2 * Real.sin θ, 2 * Real.cos θ]) = -u θ := by
        rw [fderiv_apply_eq_sum_dirDeriv, Fin.sum_univ_two]
        have hz0 : dirDeriv 0 lam (γ θ) = (1 - lam (γ θ)) * ω₀ (γ θ) := by
          rw [← hpz0 (γ θ)]; exact (sub_eq_zero.mp (hz (γ θ) hγD 0)).symm
        have hz1 : dirDeriv 1 lam (γ θ) = (1 - lam (γ θ)) * ω₁ (γ θ) := by
          rw [← hpz1 (γ θ)]; exact (sub_eq_zero.mp (hz (γ θ) hγD 1)).symm
        rw [hz0, hz1]
        have hχ1 := (hχ_one_on_D (γ θ) hγD).1
        have hr4 : rSq (γ θ) = 4 := by
          simp only [rSq, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [Real.cos_sq_add_sin_sq θ]
        simp only [ω₀, ω₁, hχ1, hr4, u, γ, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        calc
          -(-2 * Real.sin θ * ((1 - lam ![2 * Real.cos θ, 2 * Real.sin θ]) *
              (1 * (-(2 * Real.sin θ) / 4))) +
            2 * Real.cos θ * ((1 - lam ![2 * Real.cos θ, 2 * Real.sin θ]) *
              (1 * (2 * Real.cos θ / 4))))
              = -(1 - lam ![2 * Real.cos θ, 2 * Real.sin θ]) *
                  (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = -(1 - lam ![2 * Real.cos θ, 2 * Real.sin θ]) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
      simpa only [u, Function.comp_def, hval] using hcomp
    have hprod := (Real.hasDerivAt_exp θ).mul hu_d
    have hF_def : F = fun t ↦ Real.exp t * u t := rfl
    rw [hF_def]
    convert hprod using 1
    ring
  have hF_const : F (2 * Real.pi) = F 0 :=
    is_const_of_deriv_eq_zero (fun θ ↦ (hF_deriv θ).differentiableAt)
      (fun θ ↦ (hF_deriv θ).deriv) (2 * Real.pi) 0
  have hγ_per : γ (2 * Real.pi) = γ 0 := by ext i; fin_cases i <;> simp [γ]
  have hu_per : u (2 * Real.pi) = u 0 := by simp [u, hγ_per]
  have hu0_ne : u 0 ≠ 0 := sub_ne_zero.mpr (hne (γ 0) (hγ_mem 0)).symm
  have hexp_gt : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  simp only [F, hu_per, Real.exp_zero, one_mul] at hF_const
  have hexp_eq : Real.exp (2 * Real.pi) = 1 :=
    mul_right_cancel₀ hu0_ne (hF_const.trans (one_mul (u 0)).symm)
  linarith

end Papers.arxiv_2211_17058
