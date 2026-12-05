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

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2211_17058.FieldFirstOrderDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# First-Order Non-Holonomic Herglotz Variational Principle for Fields

Complete proofs for Section 3.2 of *The Herglotz variational principle for dissipative field
theories* (`arXiv:2211.17058`), together with shared jet-derivative, compact-support, and
divergence-theorem lemmas on arbitrary Banach fibers `U`, proved under standard Lean axioms:

1. **Jet partial derivatives and vertical-lift contraction (`§3.2`)**: coordinate formula
   `constraintForce1_eq` for the vertical-lift contraction `φ(ξ¹)`, prolonged characterization
   `constraintForce1_firstJetProlong_eq_zero_iff`, pointwise Lie-derivative expansion
   `lieDerivLagrangian1_eq`, and smoothness of partial derivatives of `L` along smooth sections.
2. **Integration by parts and Theorem 3.2 (`§3.2`)**: divergence-theorem vanishing
   `setIntegral_actionDiv_eq_zero`, Banach-fiber integration by parts
   `setIntegral_clm_dirDeriv_eq_neg`, fundamental lemma of the calculus of variations
   `eqOn_zero_of_setIntegral_smul_eq_zero`, and equivalence
   `herglotz_principle_fields_nonholonomic` between the first-order Herglotz field equations and
   the non-holonomic variational principle on open domains.

## Main declarations

* `Papers.arxiv_2211_17058.constraintForce1_eq`,
  `Papers.arxiv_2211_17058.constraintForce1_firstJetProlong_eq_zero_iff`,
  `Papers.arxiv_2211_17058.lieDerivLagrangian1_eq`.
* `Papers.arxiv_2211_17058.setIntegral_actionDiv_eq_zero`,
  `Papers.arxiv_2211_17058.setIntegral_clm_dirDeriv_eq_neg`,
  `Papers.arxiv_2211_17058.eqOn_zero_of_setIntegral_smul_eq_zero`,
  `Papers.arxiv_2211_17058.herglotz_principle_fields_nonholonomic`.

## Source correspondence

* Section 3.2 (`main.tex:650, 694`): `constraintForce1_eq`,
  `constraintForce1_firstJetProlong_eq_zero_iff`, `herglotz_principle_fields_nonholonomic`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Coordinate Formula for `constraintForce1` and Jet Partial Derivatives -/

/-- Coordinate expression `φ(ξ¹)_μ = ξ^μ_z - (∂L / ∂u_μ)(ξ_u)` for the vertical-lift contraction of
`dΦ` with a prolonged variation. -/
theorem constraintForce1_eq {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : FirstOrderLagrangian m U) (j : FirstOrderJet m U) (ξu : U) (ξz : Fin m → ℝ)
    (μ : Fin m) :
    constraintForce1 L j ξu ξz μ = ξz μ - partialUJet1 L j.x j.u j.du j.z μ ξu := by
  rw [constraintForce1_apply, partialUJet1_apply]
  have hdu :
      fderiv ℝ (fun w ↦ constraintPhi1 L { j with du := Function.update j.du μ w }) (j.du μ) ξu =
        -fderiv ℝ (fun w ↦ L (j.x, j.u, Function.update j.du μ w, j.z)) (j.du μ) ξu := by
    simp only [constraintPhi1_apply]
    rw [fderiv_const_sub, neg_apply]
  have hdz (ν : Fin m) :
      deriv (fun r ↦ constraintPhi1 L
        { j with dz := Function.update j.dz ν (Function.update (j.dz ν) μ r) }) (j.dz ν μ) =
        if ν = μ then 1 else 0 := by
    split_ifs with hνμ
    · subst hνμ
      have hfun :
          (fun r ↦ constraintPhi1 L
            { j with dz := Function.update j.dz ν (Function.update (j.dz ν) ν r) }) =
            fun r ↦ r + ((Finset.univ.erase ν).sum (fun τ ↦ j.dz τ τ) -
              L (j.x, j.u, j.du, j.z)) := by
        ext r
        rw [constraintPhi1_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
        have herase :
            (Finset.univ.erase ν).sum (fun τ ↦
              Function.update j.dz ν (Function.update (j.dz ν) ν r) τ τ) =
            (Finset.univ.erase ν).sum (fun τ ↦ j.dz τ τ) := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ)]
        simp only [Function.update_self, herase]
        ring
      rw [hfun]
      exact ((hasDerivAt_id (j.dz ν ν)).add_const _).deriv
    · have hfun :
          (fun r ↦ constraintPhi1 L
            { j with dz := Function.update j.dz ν (Function.update (j.dz ν) μ r) }) =
            fun _ ↦ constraintPhi1 L j := by
        ext r
        simp only [constraintPhi1_apply, sub_left_inj]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases hτ : τ = ν
        · subst hτ
          rw [Function.update_self, Function.update_of_ne hνμ]
        · rw [Function.update_of_ne hτ]
      rw [hfun, deriv_const]
  simp only [hdu, hdz, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Along a prolonged section `j¹ρ`, the non-holonomic constraint `φ(ξ¹) = 0` solves for the
action-variation components as `ξ^μ_z = (∂L / ∂u_μ)(ξ_u)`. -/
theorem constraintForce1_firstJetProlong_eq_zero_iff {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) (x : Fin m → ℝ) (ξ : FieldSection m U) (μ : Fin m) :
    constraintForce1 L (firstJetProlong ρ x) (ξ.1 x) (ξ.2 x) μ = 0 ↔
      ξ.2 x μ = partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ (ξ.1 x) := by
  have hdu : (firstJetProlong ρ x).du = fun τ ↦ dirDeriv τ ρ.1 x :=
    funext (firstJetProlong_du ρ x)
  rw [constraintForce1_eq, firstJetProlong_x, firstJetProlong_u, hdu, firstJetProlong_z,
    sub_eq_zero]

private noncomputable def lagrangianInlU (m : ℕ) (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] : U →L[ℝ] (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) :=
  (0 : U →L[ℝ] Fin m → ℝ).prod
    ((ContinuousLinearMap.id ℝ U).prod
      ((0 : U →L[ℝ] Fin m → U).prod (0 : U →L[ℝ] Fin m → ℝ)))

private noncomputable def lagrangianInlDU (m : ℕ) (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] (μ : Fin m) : U →L[ℝ] (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) :=
  (0 : U →L[ℝ] Fin m → ℝ).prod
    ((0 : U →L[ℝ] U).prod
      ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin m ↦ U) μ).prod
        (0 : U →L[ℝ] Fin m → ℝ)))

private lemma partialU1_eq_fderiv_comp {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {x : Fin m → ℝ} {u : U} {du : Fin m → U}
    {z : Fin m → ℝ} (hL : DifferentiableAt ℝ L (x, u, du, z)) :
    partialU1 L x u du z = (fderiv ℝ L (x, u, du, z)).comp (lagrangianInlU m U) := by
  rw [partialU1_apply]
  have hemb : HasFDerivAt (fun u' : U ↦ (x, u', du, z)) (lagrangianInlU m U) u := by
    refine (hasFDerivAt_const x u).prodMk ?_
    refine (hasFDerivAt_id u).prodMk ?_
    exact (hasFDerivAt_const du u).prodMk (hasFDerivAt_const z u)
  exact (hL.hasFDerivAt.comp u hemb).fderiv

private lemma partialUJet1_eq_fderiv_comp {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {x : Fin m → ℝ} {u : U} {du : Fin m → U}
    {z : Fin m → ℝ} (hL : DifferentiableAt ℝ L (x, u, du, z)) (μ : Fin m) :
    partialUJet1 L x u du z μ = (fderiv ℝ L (x, u, du, z)).comp (lagrangianInlDU m U μ) := by
  rw [partialUJet1_apply]
  have hfun : (fun w : U ↦ (x, u, Function.update du μ w, z)) =
      fun w ↦ (x, u, du - Pi.single μ (du μ), z) + lagrangianInlDU m U μ w := by
    funext w
    refine Prod.ext (by simp [lagrangianInlDU])
      (Prod.ext (by simp [lagrangianInlDU])
        (Prod.ext ?_ (by simp [lagrangianInlDU])))
    ext τ
    by_cases hτ : τ = μ
    · subst hτ
      simp [lagrangianInlDU, ContinuousLinearMap.single_apply]
    · simp [lagrangianInlDU, ContinuousLinearMap.single_apply, hτ]
  have hemb : HasFDerivAt (fun w : U ↦ (x, u, Function.update du μ w, z))
      (lagrangianInlDU m U μ) (du μ) := by
    rw [hfun]
    exact (lagrangianInlDU m U μ).hasFDerivAt.const_add (x, u, du - Pi.single μ (du μ), z)
  have hL' : HasFDerivAt L (fderiv ℝ L (x, u, du, z)) (x, u, Function.update du μ (du μ), z) := by
    simpa only [Function.update_eq_self] using hL.hasFDerivAt
  exact (hL'.comp (du μ) hemb).fderiv

/-- Fréchet-derivative formula for the action partial derivative `∂L / ∂z^ν`. -/
theorem partialZ1_eq_fderiv_apply {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {L : FirstOrderLagrangian m U} {x : Fin m → ℝ} {u : U} {du : Fin m → U}
    {z : Fin m → ℝ} (hL : DifferentiableAt ℝ L (x, u, du, z)) (ν : Fin m) :
    partialZ1 L x u du z ν = fderiv ℝ L (x, u, du, z) (0, 0, 0, Pi.single ν 1) := by
  rw [partialZ1_apply]
  let v₀ : (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) := (0, 0, 0, Pi.single ν 1)
  have hfun : (fun r : ℝ ↦ (x, u, du, Function.update z ν r)) =
      fun r ↦ (x, u, du, z - Pi.single ν (z ν)) + r • v₀ := by
    funext r
    refine Prod.ext (by simp [v₀])
      (Prod.ext (by simp [v₀])
        (Prod.ext (by simp [v₀]) ?_))
    ext τ
    by_cases hτ : τ = ν
    · subst hτ
      simp [v₀]
    · simp [v₀, hτ]
  have hemb : HasDerivAt (fun r : ℝ ↦ (x, u, du, Function.update z ν r)) v₀ (z ν) := by
    rw [hfun]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (z ν)).smul_const v₀).const_add (x, u, du, z - Pi.single ν (z ν))
  have hL' : HasFDerivAt L (fderiv ℝ L (x, u, du, z)) (x, u, du, Function.update z ν (z ν)) := by
    simpa only [Function.update_eq_self] using hL.hasFDerivAt
  exact (hL'.comp_hasDerivAt (z ν) hemb).deriv

/-- Chain-rule expansion of `(j¹ρ)^*(ℒ_{ξ¹} L)(x)` into field, velocity, and action variations. -/
theorem lieDerivLagrangian1_eq {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : FirstOrderLagrangian m U} {ρ ξ : FieldSection m U} {x : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x)) :
    lieDerivLagrangian1 L ρ ξ x =
      partialU1 L x (ρ.1 x) (fun μ ↦ dirDeriv μ ρ.1 x) (ρ.2 x) (ξ.1 x) +
        (∑ μ : Fin m,
          partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ (dirDeriv μ ξ.1 x)) +
        ∑ ν : Fin m,
          partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν * ξ.2 x ν := by
  rw [lieDerivLagrangian1_apply]
  let du : Fin m → U := fun μ ↦ dirDeriv μ ρ.1 x
  let δdu : Fin m → U := fun μ ↦ dirDeriv μ ξ.1 x
  let p₀ : (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) := (x, ρ.1 x, du, ρ.2 x)
  let v₀ : (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) := (0, ξ.1 x, δdu, ξ.2 x)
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
  have hcomp : (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
      (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x)) =
      L ∘ fun s ↦ p₀ + s • v₀ := congrArg (fun g ↦ L ∘ g) hfun
  rw [hcomp, (hL'.comp_hasDerivAt 0 hpath).deriv]
  have hdecomp :
      v₀ = lagrangianInlU m U (ξ.1 x) +
        (∑ μ : Fin m, lagrangianInlDU m U μ (δdu μ)) +
        ∑ ν : Fin m, ξ.2 x ν • ((0 : Fin m → ℝ), (0 : U), (0 : Fin m → U), Pi.single ν 1) := by
    refine Prod.ext (by simp [v₀, lagrangianInlU, lagrangianInlDU, Prod.fst_sum]) ?_
    refine Prod.ext (by simp [v₀, lagrangianInlU, lagrangianInlDU, Prod.fst_sum, Prod.snd_sum]) ?_
    refine Prod.ext ?_ ?_
    · ext μ
      simp [v₀, lagrangianInlU, lagrangianInlDU, ContinuousLinearMap.single_apply,
        Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · ext ν
      simp [v₀, lagrangianInlU, lagrangianInlDU, Prod.snd_sum, Pi.single_apply]
  rw [hdecomp, map_add, map_add, map_sum, map_sum]
  simp only [p₀, partialU1_eq_fderiv_comp hL, partialUJet1_eq_fderiv_comp hL,
    partialZ1_eq_fderiv_apply hL, coe_comp, Function.comp_apply, map_smul, smul_eq_mul]
  ac_rfl

/-- Smoothness of directional partial derivatives on an open domain. -/
theorem contDiffOn_dirDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {f : (Fin m → ℝ) → F} (hf : ContDiffOn ℝ ∞ f D)
    (μ : Fin m) : ContDiffOn ℝ ∞ (dirDeriv μ f) D :=
  ((hf.fderivWithin hD.uniqueDiffOn (by simp)).clm_apply contDiffOn_const).congr fun x hx ↦ by
    rw [dirDeriv_apply, fderivWithin_of_isOpen hD hx]

private lemma contDiffOn_prolongTuple {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    ContDiffOn ℝ ∞ (fun x ↦ (x, ρ.1 x, (fun τ ↦ dirDeriv τ ρ.1 x), ρ.2 x)) D :=
  contDiffOn_id.prodMk (hρ1.prodMk
    ((contDiffOn_pi.mpr fun τ ↦ contDiffOn_dirDeriv hD hρ1 τ).prodMk hρ2))

/-- Smoothness of `∂L / ∂u` evaluated along a smooth section on an open domain. -/
theorem contDiffOn_partialU1_along {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : FirstOrderLagrangian m U}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D)
    (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    ContDiffOn ℝ ∞ (fun x ↦ partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x)) D := by
  let E := (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ)
  have hJ := contDiffOn_prolongTuple hD hρ1 hρ2
  have hLf : ContDiff ℝ ∞ (fderiv ℝ L) := hL.fderiv_right (m := ∞) (by simp)
  let projU : (E →L[ℝ] ℝ) →L[ℝ] (U →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ U E ℝ).flip (lagrangianInlU m U)
  refine (projU.contDiff.comp_contDiffOn (hLf.comp_contDiffOn hJ)).congr fun x _ ↦ ?_
  exact partialU1_eq_fderiv_comp (hL.differentiable (by simp) _)

/-- Smoothness of `∂L / ∂u_μ` evaluated along a smooth section on an open domain. -/
theorem contDiffOn_partialUJet1_along {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : FirstOrderLagrangian m U}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D)
    (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) (μ : Fin m) :
    ContDiffOn ℝ ∞ (fun x ↦ partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ) D := by
  let E := (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ)
  have hJ := contDiffOn_prolongTuple hD hρ1 hρ2
  have hLf : ContDiff ℝ ∞ (fderiv ℝ L) := hL.fderiv_right (m := ∞) (by simp)
  let projDU : (E →L[ℝ] ℝ) →L[ℝ] (U →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ U E ℝ).flip (lagrangianInlDU m U μ)
  refine (projDU.contDiff.comp_contDiffOn (hLf.comp_contDiffOn hJ)).congr fun x _ ↦ ?_
  exact partialUJet1_eq_fderiv_comp (hL.differentiable (by simp) _) μ

/-- Smoothness of `∂L / ∂z^ν` evaluated along a smooth section on an open domain. -/
theorem contDiffOn_partialZ1_along {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : FirstOrderLagrangian m U}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D)
    (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) (ν : Fin m) :
    ContDiffOn ℝ ∞ (fun x ↦ partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν) D := by
  let E := (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ)
  have hJ := contDiffOn_prolongTuple hD hρ1 hρ2
  have hLf : ContDiff ℝ ∞ (fderiv ℝ L) := hL.fderiv_right (m := ∞) (by simp)
  let evalZ : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : Fin m → ℝ), (0 : U), (0 : Fin m → U), Pi.single ν 1)
  refine (evalZ.contDiff.comp_contDiffOn (hLf.comp_contDiffOn hJ)).congr fun x _ ↦ ?_
  exact partialZ1_eq_fderiv_apply (hL.differentiable (by simp) _) ν

/-! ### 2. Integration by Parts and Non-Holonomic Herglotz Theorem (`§3.2`) -/

/-- Global smoothness and compact-support upgrade for a function smooth on an open domain `D` and
vanishing outside a compact subset `K ⊆ D`. -/
theorem contDiff_and_compactSupport_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D K : Set E} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f D) (hzero : ∀ x ∉ K, f x = 0) :
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ K := by
  have hsupp : Function.support f ⊆ K := fun x hx ↦ by
    by_contra hxK
    exact hx (hzero x hxK)
  have htsupp : tsupport f ⊆ K := closure_minimal hsupp hK.isClosed
  have hcomp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK hsupp
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hcomp, htsupp⟩
  by_cases hxD : x ∈ D
  · exact hf.contDiffAt (hD.mem_nhds hxD)
  · have hxK : x ∈ Kᶜ := fun hxK ↦ hxD (hKD hxK)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact hzero y hy

/-- Integrability on an open domain `D` for a function continuous on `D` and vanishing off a
compact subset `K ⊆ D`. -/
theorem integrableOn_of_continuousOn_vanish_off_compact {m : ℕ}
    {D K : Set (Fin m → ℝ)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {f : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f D) (hzero : ∀ x ∉ K, f x = 0) :
    IntegrableOn f D := by
  have hsupp : Function.support f ⊆ K := fun x hx ↦ by
    by_contra hxK
    exact hx (hzero x hxK)
  have hcomp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK hsupp
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxD : x ∈ D
    · exact hf.continuousAt (hD.mem_nhds hxD)
    · have hxK : x ∈ Kᶜ := fun hxK ↦ hxD (hKD hxK)
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero y hy
  exact (hcont.integrable_of_hasCompactSupport hcomp).integrableOn

/-- Divergence-theorem vanishing `∫_{x ∈ D} ∂_μ ζ^μ(x) dx = 0` for a `C¹` vector field compactly
supported inside `D`. -/
theorem setIntegral_actionDiv_eq_zero {d : ℕ} {D : Set (Fin (d + 1) → ℝ)}
    {ζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport ζ) (hsupp : tsupport ζ ⊆ D) :
    ∫ x in D, actionDiv ζ x = 0 := by
  have hpt (x : Fin (d + 1) → ℝ) :
      actionDiv ζ x = ∑ μ : Fin (d + 1), fderiv ℝ ζ x (Pi.single μ 1) μ := by
    rw [actionDiv_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dirDeriv_apply]
    have hd := (hζ.differentiable one_ne_zero x).hasFDerivAt
    have hproj :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) μ).hasFDerivAt.comp x hd)
    exact congrArg (fun A ↦ A (Pi.single μ 1)) hproj.fderiv
  have hcompl (x : Fin (d + 1) → ℝ) (hx : x ∉ D) : actionDiv ζ x = 0 := by
    have hnot : x ∉ tsupport ζ := fun hmem ↦ hx (hsupp hmem)
    rw [hpt, fderiv_of_notMem_tsupport ℝ hnot]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simp_rw [hpt]
  exact (MeasureTheory.integral_divergence_eq_zero hζ hc).2

/-- Integration by parts on an open domain `D` pairing a smooth `U →L[ℝ] ℝ`-valued field with
directional derivatives of a compactly supported `U`-valued variation. -/
theorem setIntegral_clm_dirDeriv_eq_neg {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {P : (Fin (d + 1) → ℝ) → Fin (d + 1) → U →L[ℝ] ℝ}
    (hP : ∀ μ, ContDiffOn ℝ ∞ (fun x ↦ P x μ) D)
    {ξu : (Fin (d + 1) → ℝ) → U} (hξ_diff : ContDiff ℝ ∞ ξu) (hξ_comp : HasCompactSupport ξu)
    (hξ_supp : tsupport ξu ⊆ D) :
    (∫ x in D, ∑ μ : Fin (d + 1), P x μ (dirDeriv μ ξu x)) =
      -(∫ x in D, ∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ P y μ) x (ξu x)) := by
  let W : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x μ ↦ P x μ (ξu x)
  have hW_on : ContDiffOn ℝ ∞ W D :=
    contDiffOn_pi.mpr fun μ ↦ (hP μ).clm_apply hξ_diff.contDiffOn
  have hW_zero : ∀ x ∉ tsupport ξu, W x = 0 := fun x hx ↦ by
    ext μ
    simp [W, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hW_diff, hW_comp, hW_supp⟩ :=
    contDiff_and_compactSupport_of_contDiffOn hD hξ_comp hξ_supp hW_on hW_zero
  have hdiv_zero : ∫ x in D, actionDiv W x = 0 :=
    setIntegral_actionDiv_eq_zero (hW_diff.of_le (by simp)) hW_comp (hW_supp.trans hξ_supp)
  let f₁ : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ∑ μ : Fin (d + 1), P x μ (dirDeriv μ ξu x)
  let f₂ : (Fin (d + 1) → ℝ) → ℝ :=
    fun x ↦ ∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ P y μ) x (ξu x)
  have hf₁_int : IntegrableOn f₁ D := by
    refine integrableOn_of_continuousOn_vanish_off_compact hD hξ_comp hξ_supp ?_ ?_
    · exact continuousOn_finsetSum _ fun μ _ ↦
        (hP μ).continuousOn.clm_apply
          ((contDiffOn_dirDeriv isOpen_univ hξ_diff.contDiffOn μ).continuousOn.mono
            (subset_univ D))
    · intro x hx
      simp [f₁, dirDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]
  have hf₂_int : IntegrableOn f₂ D := by
    refine integrableOn_of_continuousOn_vanish_off_compact hD hξ_comp hξ_supp ?_ ?_
    · exact continuousOn_finsetSum _ fun μ _ ↦
        (contDiffOn_dirDeriv hD (hP μ) μ).continuousOn.clm_apply hξ_diff.continuous.continuousOn
    · intro x hx
      simp [f₂, image_eq_zero_of_notMem_tsupport hx]
  have hsum_eq : EqOn (actionDiv W) (fun x ↦ f₁ x + f₂ x) D := fun x hx ↦ by
    simp only [actionDiv_apply, f₁, f₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hP_diff : DifferentiableAt ℝ (fun y ↦ P y μ) x :=
      ((hP μ).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
    have hξ_at : DifferentiableAt ℝ ξu x := hξ_diff.differentiable (by simp) x
    change dirDeriv μ (fun y ↦ P y μ (ξu y)) x = _
    rw [dirDeriv_apply, fderiv_clm_apply hP_diff hξ_at]
    simp [dirDeriv_apply]
  rw [setIntegral_congr_fun hD.measurableSet hsum_eq, integral_add hf₁_int hf₂_int] at hdiv_zero
  linarith

/-- Fundamental lemma of the calculus of variations on an open domain `D ⊆ Fin (d + 1) → ℝ`: a
continuous real-valued function orthogonal to all `C^∞` test functions compactly supported inside
`D` vanishes everywhere on `D`. -/
theorem eqOn_zero_of_setIntegral_smul_eq_zero {d : ℕ} {D : Set (Fin (d + 1) → ℝ)}
    (hD : IsOpen D) {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContinuousOn f D)
    (hint : ∀ g : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ D → ∫ x in D, g x * f x = 0) :
    ∀ x ∈ D, f x = 0 := by
  have hloc : LocallyIntegrableOn f D volume := hf.locallyIntegrableOn hD.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ D → f x = 0 := by
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg_diff hg_comp hg_supp ↦ ?_
    have hcompl (x : Fin (d + 1) → ℝ) (hx : x ∉ D) : g x • f x = 0 := by
      have hnot : x ∉ tsupport g := fun hmem ↦ hx (hg_supp hmem)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    simpa only [smul_eq_mul] using hint g hg_diff hg_comp hg_supp
  have hae_rest : f =ᵐ[volume.restrict D] (0 : (Fin (d + 1) → ℝ) → ℝ) :=
    (ae_restrict_iff' hD.measurableSet).mpr hae
  have heq : EqOn f 0 D :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae_rest hf continuousOn_const
      (hD.interior_eq.symm ▸ subset_closure)
  exact fun x hx ↦ heq hx

/-- **Non-holonomic first-order Herglotz variational principle**: on an open domain `D`, a
constrained smooth section `ρ` solves the first-order Herglotz field equations if and only if it
satisfies `IsNonholonomicHerglotzField D L ρ`. -/
theorem herglotz_principle_fields_nonholonomic {d : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin (d + 1) → ℝ)} (hD : IsOpen D)
    {L : FirstOrderLagrangian (d + 1) U} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection (d + 1) U} (hρ : ConstrainedFieldSections1 D L ρ) :
    IsFirstOrderHerglotzFieldSolution D L ρ ↔ IsNonholonomicHerglotzField D L ρ := by
  obtain ⟨hρ1, hρ2, -⟩ := (constrainedFieldSections1_iff D L ρ).mp hρ
  let P (x : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) : U →L[ℝ] ℝ :=
    partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ
  let Qu (x : Fin (d + 1) → ℝ) : U →L[ℝ] ℝ :=
    partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x)
  let Qz (x : Fin (d + 1) → ℝ) (ν : Fin (d + 1)) : ℝ :=
    partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) ν
  let EL (x : Fin (d + 1) → ℝ) : U →L[ℝ] ℝ :=
    (∑ μ : Fin (d + 1), dirDeriv μ (fun y ↦ P y μ) x) - Qu x -
      ∑ μ : Fin (d + 1), Qz x μ • P x μ
  have hP_smooth (μ : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ P x μ) D :=
    contDiffOn_partialUJet1_along hD hL hρ1 hρ2 μ
  have hQu_smooth : ContDiffOn ℝ ∞ Qu D :=
    contDiffOn_partialU1_along hD hL hρ1 hρ2
  have hQz_smooth (ν : Fin (d + 1)) : ContDiffOn ℝ ∞ (fun x ↦ Qz x ν) D :=
    contDiffOn_partialZ1_along hD hL hρ1 hρ2 ν
  have hEL_cont : ContinuousOn EL D := by
    refine ((continuousOn_finsetSum _ fun μ _ ↦
      (contDiffOn_dirDeriv hD (hP_smooth μ) μ).continuousOn).sub hQu_smooth.continuousOn).sub ?_
    exact continuousOn_finsetSum _ fun μ _ ↦
      (hQz_smooth μ).continuousOn.smul (hP_smooth μ).continuousOn
  have hibp (ξ : FieldSection (d + 1) U) (hξ : IsInteriorFieldVariation D ξ)
      (hc : ∀ x ∈ D, ∀ μ, constraintForce1 L (firstJetProlong ρ x) (ξ.1 x) (ξ.2 x) μ = 0) :
      (∫ x in D, lieDerivLagrangian1 L ρ ξ x) = ∫ x in D, -EL x (ξ.1 x) := by
    obtain ⟨hξ1_diff, hξ1_comp, hξ1_supp, -, -, -⟩ := (isInteriorFieldVariation_iff D ξ).mp hξ
    have hlie_on : EqOn (lieDerivLagrangian1 L ρ ξ)
        (fun x ↦ (Qu x (ξ.1 x) + ∑ μ, Qz x μ * P x μ (ξ.1 x)) +
          ∑ μ, P x μ (dirDeriv μ ξ.1 x)) D := fun x hx ↦ by
      rw [lieDerivLagrangian1_eq (hL.differentiable (by simp) _)]
      have hforce (μ : Fin (d + 1)) : ξ.2 x μ = P x μ (ξ.1 x) :=
        (constraintForce1_firstJetProlong_eq_zero_iff L ρ x ξ μ).mp (hc x hx μ)
      simp only [Qu, P, Qz, hforce]
      ring
    have hint1 : IntegrableOn (fun x ↦ Qu x (ξ.1 x) + ∑ μ, Qz x μ * P x μ (ξ.1 x)) D := by
      refine integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp ?_ ?_
      · refine (hQu_smooth.continuousOn.clm_apply hξ1_diff.continuous.continuousOn).add ?_
        exact continuousOn_finsetSum _ fun μ _ ↦
          (hQz_smooth μ).continuousOn.mul
            ((hP_smooth μ).continuousOn.clm_apply hξ1_diff.continuous.continuousOn)
      · intro x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hint2 : IntegrableOn (fun x ↦ ∑ μ, P x μ (dirDeriv μ ξ.1 x)) D := by
      refine integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp ?_ ?_
      · exact continuousOn_finsetSum _ fun μ _ ↦
          (hP_smooth μ).continuousOn.clm_apply
            ((contDiffOn_dirDeriv isOpen_univ hξ1_diff.contDiffOn μ).continuousOn.mono
              (subset_univ D))
      · intro x hx
        simp [dirDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]
    have hint3 : IntegrableOn (fun x ↦ ∑ μ, dirDeriv μ (fun y ↦ P y μ) x (ξ.1 x)) D := by
      refine integrableOn_of_continuousOn_vanish_off_compact hD hξ1_comp hξ1_supp ?_ ?_
      · exact continuousOn_finsetSum _ fun μ _ ↦
          (contDiffOn_dirDeriv hD (hP_smooth μ) μ).continuousOn.clm_apply
            hξ1_diff.continuous.continuousOn
      · intro x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
    rw [setIntegral_congr_fun hD.measurableSet hlie_on, integral_add hint1 hint2,
      setIntegral_clm_dirDeriv_eq_neg hD hP_smooth hξ1_diff hξ1_comp hξ1_supp,
      ← sub_eq_add_neg, ← integral_sub hint1 hint3]
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    simp only [EL, sub_apply, sum_apply, smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hsol
    rw [isFirstOrderHerglotzFieldSolution_iff] at hsol
    rw [isNonholonomicHerglotzField_iff]
    intro ξ hξ hc
    rw [hibp ξ hξ hc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_sol : EL x = 0 := by
      simp only [EL, P, Qu, Qz]
      rw [sub_eq_zero]
      exact hsol x hx
    simp [hx_sol]
  · intro hnh
    rw [isNonholonomicHerglotzField_iff] at hnh
    rw [isFirstOrderHerglotzFieldSolution_iff]
    intro x hx
    suffices hEL_zero : EL x = 0 by
      simpa only [EL, P, Qu, Qz, sub_eq_zero] using hEL_zero
    ext v
    simp only [zero_apply]
    refine eqOn_zero_of_setIntegral_smul_eq_zero hD (hEL_cont.clm_apply continuousOn_const)
      (fun g hg_diff hg_comp hg_supp ↦ ?_) x hx
    let ξu : (Fin (d + 1) → ℝ) → U := fun y ↦ g y • v
    let ξz : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun y μ ↦ g y * P y μ v
    have hξz_on : ContDiffOn ℝ ∞ ξz D :=
      contDiffOn_pi.mpr fun μ ↦ hg_diff.contDiffOn.mul ((hP_smooth μ).clm_apply contDiffOn_const)
    have hξz_zero : ∀ y ∉ tsupport g, ξz y = 0 := fun y hy ↦ by
      ext μ
      simp [ξz, image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨hξz_diff, hξz_comp, hξz_supp⟩ :=
      contDiff_and_compactSupport_of_contDiffOn hD hg_comp hg_supp hξz_on hξz_zero
    have hξu_supp : tsupport ξu ⊆ D := (tsupport_smul_subset_left g (fun _ ↦ v)).trans hg_supp
    have hξ_var : IsInteriorFieldVariation D (ξu, ξz) :=
      (isInteriorFieldVariation_iff D (ξu, ξz)).mpr
        ⟨hg_diff.smul contDiff_const, hg_comp.smul_right, hξu_supp,
          hξz_diff, hξz_comp, hξz_supp.trans hg_supp⟩
    have hc : ∀ y ∈ D, ∀ μ, constraintForce1 L (firstJetProlong ρ y) (ξu y) (ξz y) μ = 0 := by
      intro y _ μ
      rw [constraintForce1_firstJetProlong_eq_zero_iff L ρ y (ξu, ξz) μ]
      simp [ξu, ξz, P]
    have hzero := hnh (ξu, ξz) hξ_var hc
    rw [hibp (ξu, ξz) hξ_var hc] at hzero
    have hcongr : (∫ y in D, -EL y (ξu y)) = -(∫ y in D, g y * EL y v) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
      simp [ξu]
    linarith

end Papers.arxiv_2211_17058
