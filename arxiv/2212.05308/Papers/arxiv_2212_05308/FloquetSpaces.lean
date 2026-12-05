/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2212_05308.FloquetFlow
public import Papers.arxiv_2212_05308.ModulusSubspace

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Papers.arxiv_2212_05308.DiscreteLyapunov

/-!
# Floquet Multipliers, Exponents, and Floquet Spaces

Develops Floquet multipliers, Floquet exponents, and the Floquet (Lyapunov) space decomposition
for a $T$-periodic locally integrable linear ODE `x'(t) = A(t) x(t)` on a finite-dimensional real
normed space `E`, including real-generalized-eigenspace characterizations, dimension and propagator
invariance, two-sided continuous-time Lyapunov exponents, and time-reversal symmetry.

## Main declarations

- `Papers.arxiv_2212_05308.floquetMultipliers`,
  `Papers.arxiv_2212_05308.charpoly_monodromyAt_eq`,
  `Papers.arxiv_2212_05308.moduliSet_monodromyAt_eq`,
  `Papers.arxiv_2212_05308.mem_floquetMultipliers_iff`
- `Papers.arxiv_2212_05308.floquetExponents`,
  `Papers.arxiv_2212_05308.pos_of_mem_floquetMultipliers`,
  `Papers.arxiv_2212_05308.floquetExponent_lt_zero_iff`,
  `Papers.arxiv_2212_05308.mem_floquetExponents_iff`,
  `Papers.arxiv_2212_05308.zero_mem_floquetExponents_iff`
- `Papers.arxiv_2212_05308.floquetSpace`,
  `Papers.arxiv_2212_05308.floquetSpace_eq_modulusSubspace_log`,
  `Papers.arxiv_2212_05308.floquetSpace_eq_biSup_realGenEigenspace`,
  `Papers.arxiv_2212_05308.floquetSpace_eq_biSup_charpoly_realGenEigenspace`,
  `Papers.arxiv_2212_05308.floquetSpace_ne_bot_iff`
- `Papers.arxiv_2212_05308.isInternal_floquetSpace`,
  `Papers.arxiv_2212_05308.finrank_floquetSpace_eq`,
  `Papers.arxiv_2212_05308.floquetSpace_coe_eq_map`,
  `Papers.arxiv_2212_05308.floquetSpace_map_propagator`,
  `Papers.arxiv_2212_05308.floquetSpace_map_propagatorAt`,
  `Papers.arxiv_2212_05308.tendsto_lyapunov_iff_mem_floquetSpace`,
  `Papers.arxiv_2212_05308.tendsto_lyapunov_propagatorAt_iff_mem_floquetSpace`,
  `Papers.arxiv_2212_05308.tendsto_lyapunov_skewFlow_iff_mem_floquetSpace`,
  `Papers.arxiv_2212_05308.floquetSpace_timeReverse`,
  `Papers.arxiv_2212_05308.aeval_apply_commute`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 522–571`, ): `floquetMultipliers`, `floquetExponents`,
    `floquetExponent_lt_zero_iff`, `floquetSpace`, `floquetSpace_eq_biSup_realGenEigenspace`,
    `floquetSpace_eq_biSup_charpoly_realGenEigenspace`, `isInternal_floquetSpace`,
    `finrank_floquetSpace_eq`, `floquetSpace_map_propagator`, `floquetSpace_map_propagatorAt`,
    `tendsto_lyapunov_iff_mem_floquetSpace`, `tendsto_lyapunov_propagatorAt_iff_mem_floquetSpace`,
    `tendsto_lyapunov_skewFlow_iff_mem_floquetSpace`.
  - Section 4 (`lines 1215–1219`): `zero_mem_floquetExponents_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter MeasureTheory Module Module.End Polynomial Set Topology
open scoped Topology

private lemma tendsto_floor_div_atTop {T₀ : ℝ} (hT : 0 < T₀) :
    Tendsto (fun t : ℝ ↦ ⌊t / T₀⌋) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ (⌊t / T₀⌋ : ℝ) / t) atTop (𝓝 T₀⁻¹) := by
  refine ⟨tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ) * T₀,
    fun _ ht ↦ Int.le_floor.mpr ((le_div_iff₀ hT).mpr ht)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := T₀⁻¹)).sub tendsto_inv_atTop_zero)
      tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hdiv := div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one (t / T₀)] :
      t / T₀ - 1 < (⌊t / T₀⌋ : ℝ)) ht
    rw [sub_div, div_div, mul_comm T₀ t, ← div_div, div_self ht.ne', one_div] at hdiv
    simpa only [one_div] using hdiv.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hdiv := div_le_div_of_nonneg_right (Int.floor_le (t / T₀)) ht.le
    rwa [div_div, mul_comm T₀ t, ← div_div, div_self ht.ne', one_div] at hdiv

private lemma tendsto_floor_div_atBot {T₀ : ℝ} (hT : 0 < T₀) :
    Tendsto (fun t : ℝ ↦ ⌊t / T₀⌋) atBot atBot ∧
      Tendsto (fun t : ℝ ↦ (⌊t / T₀⌋ : ℝ) / t) atBot (𝓝 T₀⁻¹) := by
  refine ⟨tendsto_atBot_atBot.mpr fun N ↦ ⟨(N : ℝ) * T₀, fun _ ht ↦
      by exact_mod_cast (Int.floor_le (_ / T₀)).trans ((div_le_iff₀ hT).mpr ht)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := T₀⁻¹)).sub tendsto_inv_atBot_zero)
      ?_ ?_⟩
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hdiv := div_le_div_of_nonpos_of_le ht.le (Int.floor_le (t / T₀))
    rwa [div_div, mul_comm T₀ t, ← div_div, div_self ht.ne, one_div] at hdiv
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hdiv := div_le_div_of_nonpos_of_le ht.le
      (by linarith [Int.lt_floor_add_one (t / T₀)] : t / T₀ - 1 ≤ (⌊t / T₀⌋ : ℝ))
    rw [sub_div, div_div, mul_comm T₀ t, ← div_div, div_self ht.ne, one_div] at hdiv
    simpa only [one_div] using hdiv

/-! ### Floquet multipliers, exponents, and Floquet spaces -/

section FloquetSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma realGenEigenspace_eq_bot_of_aeval_charpoly_ne_zero (f : End ℝ E) {μ : ℂ}
    (hμ : aeval μ f.charpoly ≠ 0) : realGenEigenspace f μ ⊤ = ⊥ := by
  have hgen : genEigenspace (f.baseChange ℂ) μ ⊤ = ⊥ := by
    by_contra hne
    have hmax : maxGenEigenspace (f.baseChange ℂ) μ ≠ ⊥ := hne
    rw [maxGenEigenspace_eq_genEigenspace_finrank] at hmax
    have hr : (f.baseChange ℂ).charpoly.IsRoot μ :=
      (hasEigenvalue_iff_isRoot_charpoly (f.baseChange ℂ) μ).mp
        (hasEigenvalue_of_hasGenEigenvalue hmax)
    rw [LinearMap.charpoly_baseChange, IsRoot.def, eval_map_algebraMap] at hr
    exact hμ hr
  rw [realGenEigenspace_def, hgen, Submodule.restrictScalars_bot, Submodule.map_bot]

section FloquetDefs

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hper : Function.Periodic A T)
include A hA T hper

/-- The finite set of Floquet multiplier moduli `‖μ‖ > 0` of `x' = A(t) x`. -/
noncomputable def floquetMultipliers : Finset ℝ :=
  moduliSet (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly

theorem floquetMultipliers_def : floquetMultipliers A hA T hper =
    moduliSet (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly := by rfl

/-- The characteristic polynomial of `monodromyAt A hA T hper τ` is independent of `τ`. -/
theorem charpoly_monodromyAt_eq (τ : AddCircle T) :
    (monodromyAt A hA T hper τ : Module.End ℝ E).charpoly =
      (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    let e : E ≃ₗ[ℝ] E := (ODE.l1LinearPropagatorEquiv A hA s 0).toLinearEquiv
    have hconj : (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) =
        e.conj (monodromyAt A hA T hper 0 : Module.End ℝ E) := by
      apply LinearMap.ext; intro x
      simpa [e, monodromyAt_zero, LinearEquiv.conj_apply] using
        DFunLike.congr_fun (monodromyAt_eq_conj A hA T hper s) x
    rw [hconj, LinearEquiv.charpoly_conj]

/-- The complex-root modulus set of `monodromyAt A hA T hper τ` equals `floquetMultipliers`. -/
theorem moduliSet_monodromyAt_eq (τ : AddCircle T) :
    moduliSet (monodromyAt A hA T hper τ : Module.End ℝ E).charpoly =
      floquetMultipliers A hA T hper := by rw [floquetMultipliers_def, charpoly_monodromyAt_eq]

/-- The finite set of Floquet exponents `Real.log r / T` for `r ∈ floquetMultipliers`. -/
noncomputable def floquetExponents : Finset ℝ :=
  (floquetMultipliers A hA T hper).image (fun r ↦ Real.log r / T)

theorem floquetExponents_def : floquetExponents A hA T hper =
    (floquetMultipliers A hA T hper).image (fun r ↦ Real.log r / T) := by rfl

/-- The Floquet (Lyapunov) space `L(γ, τ)` at exponent `γ : ℝ` and phase `τ : AddCircle T`. -/
noncomputable def floquetSpace (γ : ℝ) (τ : AddCircle T) : Submodule ℝ E :=
  modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) (· = Real.exp (γ * T))

theorem floquetSpace_def (γ : ℝ) (τ : AddCircle T) : floquetSpace A hA T hper γ τ =
    modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) (· = Real.exp (γ * T)) := by rfl

/-- Logarithmic characterization of `floquetSpace` matching `T⁻¹ * log ‖μ‖ = γ` for `0 < T`. -/
theorem floquetSpace_eq_modulusSubspace_log [Fact (0 < T)] (γ : ℝ) (τ : AddCircle T) :
    floquetSpace A hA T hper γ τ =
      modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)
        (fun r ↦ 0 < r ∧ Real.log r / T = γ) := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  rw [floquetSpace_def]; congr 1; ext r
  exact ⟨by rintro rfl; exact ⟨Real.exp_pos _, by rw [Real.log_exp, mul_div_cancel_right₀ _ hT]⟩,
    by rintro ⟨hr, rfl⟩; rw [div_mul_cancel₀ _ hT, Real.exp_log hr]⟩

/-- Supremum characterization of `floquetSpace` over nonzero complex scalars `μ` with
`Real.log ‖μ‖ / T = γ`. -/
theorem floquetSpace_eq_biSup_realGenEigenspace [Fact (0 < T)] (γ : ℝ) (τ : AddCircle T) :
    floquetSpace A hA T hper γ τ =
      ⨆ (μ : ℂ) (_ : 0 < ‖μ‖ ∧ Real.log ‖μ‖ / T = γ),
        realGenEigenspace (monodromyAt A hA T hper τ : Module.End ℝ E) μ ⊤ := by
  rw [floquetSpace_eq_modulusSubspace_log, modulusSubspace_def]

end FloquetDefs

/-- Membership in `floquetMultipliers` via complex roots of the monodromy characteristic
polynomial. -/
theorem mem_floquetMultipliers_iff {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} {hper : Function.Periodic A T} {r : ℝ} :
    r ∈ floquetMultipliers A hA T hper ↔
      ∃ μ : ℂ, aeval μ (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly = 0 ∧ ‖μ‖ = r := by
  rw [floquetMultipliers_def,
    mem_moduliSet (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly_monic.ne_zero]

/-- Every Floquet multiplier modulus in `floquetMultipliers A hA T hper` is strictly positive. -/
theorem pos_of_mem_floquetMultipliers {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} {hper : Function.Periodic A T} {r : ℝ}
    (hr : r ∈ floquetMultipliers A hA T hper) : 0 < r :=
  pos_of_mem_charpoly_moduliSet (monodromyAt A hA T hper 0).toLinearEquiv hr

/-- For `0 < T` and `r ∈ floquetMultipliers A hA T hper`, `Real.log r / T < 0 ↔ r < 1`. -/
theorem floquetExponent_lt_zero_iff {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} [Fact (0 < T)] {hper : Function.Periodic A T} {r : ℝ}
    (hr : r ∈ floquetMultipliers A hA T hper) : Real.log r / T < 0 ↔ r < 1 := by
  rw [div_lt_iff₀ (Fact.out : 0 < T), zero_mul,
    Real.log_neg_iff (pos_of_mem_floquetMultipliers hr)]

@[simp] theorem mem_floquetExponents_iff {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} [Fact (0 < T)] {hper : Function.Periodic A T} {γ : ℝ} :
    γ ∈ floquetExponents A hA T hper ↔ Real.exp (γ * T) ∈ floquetMultipliers A hA T hper := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  rw [floquetExponents_def, Finset.mem_image]
  exact ⟨by rintro ⟨r, hr, rfl⟩; rwa [div_mul_cancel₀ _ hT,
    Real.exp_log (pos_of_mem_floquetMultipliers hr)],
    fun hexp ↦ ⟨Real.exp (γ * T), hexp, by rw [Real.log_exp, mul_div_cancel_right₀ _ hT]⟩⟩

/-- Zero is a Floquet exponent iff the monodromy operator admits a complex eigenvalue of modulus
`1`. -/
theorem zero_mem_floquetExponents_iff {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} [Fact (0 < T)] {hper : Function.Periodic A T} :
    (0 : ℝ) ∈ floquetExponents A hA T hper ↔
      ∃ μ : ℂ, aeval μ (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly = 0 ∧ ‖μ‖ = 1 := by
  rw [mem_floquetExponents_iff, zero_mul, Real.exp_zero, mem_floquetMultipliers_iff]

/-- `floquetSpace A hA T hper γ τ` is nontrivial iff `γ ∈ floquetExponents A hA T hper`. -/
theorem floquetSpace_ne_bot_iff {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
    {T : ℝ} [Fact (0 < T)] {hper : Function.Periodic A T} (γ : ℝ) (τ : AddCircle T) :
    floquetSpace A hA T hper γ τ ≠ ⊥ ↔ γ ∈ floquetExponents A hA T hper := by
  rw [floquetSpace_def, modulusSubspace_eq_ne_bot_iff, moduliSet_monodromyAt_eq,
    mem_floquetExponents_iff]

section FloquetTheorems

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hper : Function.Periodic A T)
include A hA T hper

/-- Representation of `floquetSpace` as the supremum of real generalized eigenspaces over all
Floquet multipliers (characteristic roots) with `Real.log ‖μ‖ / T = γ`. -/
theorem floquetSpace_eq_biSup_charpoly_realGenEigenspace [Fact (0 < T)]
    (γ : ℝ) (τ : AddCircle T) :
    floquetSpace A hA T hper γ τ =
      ⨆ (μ : ℂ) (_ : aeval μ (monodromyAt A hA T hper τ : Module.End ℝ E).charpoly = 0 ∧
          Real.log ‖μ‖ / T = γ),
        realGenEigenspace (monodromyAt A hA T hper τ : Module.End ℝ E) μ ⊤ := by
  let f : Module.End ℝ E := (monodromyAt A hA T hper τ : Module.End ℝ E)
  rw [floquetSpace_eq_biSup_realGenEigenspace]
  refine le_antisymm (iSup₂_le fun μ ⟨_, hlog⟩ ↦ ?_) (iSup₂_le fun μ ⟨hroot, hlog⟩ ↦ ?_)
  · by_cases hroot : aeval μ f.charpoly = 0
    · exact le_iSup₂_of_le μ ⟨hroot, hlog⟩ le_rfl
    · rw [realGenEigenspace_eq_bot_of_aeval_charpoly_ne_zero f hroot]; exact bot_le
  · have hmem : ‖μ‖ ∈ floquetMultipliers A hA T hper := by
      rw [← moduliSet_monodromyAt_eq A hA T hper τ, mem_moduliSet f.charpoly_monic.ne_zero]
      exact ⟨μ, hroot, rfl⟩
    exact le_iSup₂_of_le μ ⟨pos_of_mem_floquetMultipliers hmem, hlog⟩ le_rfl

/-- Internal direct-sum decomposition `E = ⨁ γ ∈ floquetExponents, L(γ, τ)` into Floquet spaces
at each phase `τ : AddCircle T`. -/
theorem isInternal_floquetSpace [Fact (0 < T)] (τ : AddCircle T) :
    DirectSum.IsInternal (fun γ : floquetExponents A hA T hper ↦
      floquetSpace A hA T hper (γ : ℝ) τ) := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let f : Module.End ℝ E := (monodromyAt A hA T hper τ : Module.End ℝ E)
  have hinj :
      Function.Injective (fun γ : floquetExponents A hA T hper ↦ Real.exp ((γ : ℝ) * T)) :=
    fun a b hab ↦ Subtype.ext ((mul_left_injective₀ hT) (Real.exp_injective hab))
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_modulusSubspace_eq f).comp hinj) ?_
  rw [eq_top_iff, ← iSup_modulusSubspace_eq_top f]
  refine iSup₂_le fun r hr ↦ ?_
  have hr' : r ∈ floquetMultipliers A hA T hper := by
    rwa [← moduliSet_monodromyAt_eq A hA T hper τ]
  have hrpos : 0 < r := pos_of_mem_floquetMultipliers hr'
  let γ₀ : ℝ := Real.log r / T
  have hγ₀ : γ₀ ∈ floquetExponents A hA T hper := by
    rw [mem_floquetExponents_iff]; simpa only [γ₀, div_mul_cancel₀ _ hT, Real.exp_log hrpos]
  have heq : modulusSubspace f (· = r) = floquetSpace A hA T hper γ₀ τ := by
    rw [floquetSpace_def]; congr 1; ext s
    simp only [γ₀, div_mul_cancel₀ _ hT, Real.exp_log hrpos]
  rw [heq]
  exact le_iSup (fun γ : floquetExponents A hA T hper ↦ floquetSpace A hA T hper (γ : ℝ) τ)
    ⟨γ₀, hγ₀⟩

private lemma modulusSubspace_monodromyAt_map_propagator (P : ℝ → Prop) (t s : ℝ) :
    (modulusSubspace
        (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) P).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      modulusSubspace
        (monodromyAt A hA T hper (phaseShift T t (s : AddCircle T)) : Module.End ℝ E) P := by
  let e : E ≃ₗ[ℝ] E := (ODE.l1LinearPropagatorEquiv A hA (t + s) s).toLinearEquiv
  have hconj : (monodromyAt A hA T hper (phaseShift T t (s : AddCircle T)) : Module.End ℝ E) =
      e.conj (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) := by
    apply LinearMap.ext; intro x
    simpa [e, LinearEquiv.conj_apply] using
      DFunLike.congr_fun (monodromyAt_conj_propagator A hA T hper t s) x
  rw [hconj, modulusSubspace_conj]; rfl

private lemma modulusSubspace_monodromyAt_coe_eq_map (P : ℝ → Prop) (s : ℝ) :
    modulusSubspace (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) P =
      (modulusSubspace (monodromyAt A hA T hper 0 : Module.End ℝ E) P).map
        (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  have h := (modulusSubspace_monodromyAt_map_propagator A hA T hper P s 0).symm
  rwa [phaseShift_coe, add_zero, AddCircle.coe_zero] at h

private lemma modulusSubspace_monodromyAt_map_propagatorAt (P : ℝ → Prop) (t : ℝ)
    (τ : AddCircle T) :
    (modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P).map
        (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      modulusSubspace (monodromyAt A hA T hper (phaseShift T t τ) : Module.End ℝ E) P := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    have he : (propagatorAt A hA T hper t (s : AddCircle T) : E →ₗ[ℝ] E) =
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) := by ext x; simp
    rw [he]; exact modulusSubspace_monodromyAt_map_propagator A hA T hper P t s

/-- Dimension invariance of `floquetSpace` across `τ : AddCircle T`. -/
theorem finrank_floquetSpace_eq (γ : ℝ) (τ : AddCircle T) :
    Module.finrank ℝ (floquetSpace A hA T hper γ τ) =
      Module.finrank ℝ (floquetSpace A hA T hper γ 0) := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    rw [floquetSpace_def, floquetSpace_def, modulusSubspace_monodromyAt_coe_eq_map]
    exact (((modulusSubspace (monodromyAt A hA T hper 0 : Module.End ℝ E)
      (· = Real.exp (γ * T))).equivMapOfInjective (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E)
      (ODE.l1LinearPropagatorEquiv A hA s 0).injective).symm).finrank_eq

/-- Transport of `floquetSpace` from phase `0` to `(s : AddCircle T)` by `U_A(s, 0)`. -/
theorem floquetSpace_coe_eq_map (γ s : ℝ) : floquetSpace A hA T hper γ (s : AddCircle T) =
    (floquetSpace A hA T hper γ 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) :=
  modulusSubspace_monodromyAt_coe_eq_map A hA T hper (· = Real.exp (γ * T)) s

/-- Propagator invariance of `floquetSpace` under `U_A(t + s, s)`. -/
theorem floquetSpace_map_propagator (γ t s : ℝ) :
    (floquetSpace A hA T hper γ (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      floquetSpace A hA T hper γ (phaseShift T t (s : AddCircle T)) :=
  modulusSubspace_monodromyAt_map_propagator A hA T hper (· = Real.exp (γ * T)) t s

/-- Propagator invariance of `floquetSpace` under `propagatorAt` for arbitrary `τ : AddCircle T`.
-/
theorem floquetSpace_map_propagatorAt (γ t : ℝ) (τ : AddCircle T) :
    (floquetSpace A hA T hper γ τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      floquetSpace A hA T hper γ (phaseShift T t τ) :=
  modulusSubspace_monodromyAt_map_propagatorAt A hA T hper (· = Real.exp (γ * T)) t τ

private lemma propagator_period_decomp_bounds (hT : 0 < T) (s : ℝ) :
    ∃ M₁ M₂ : ℝ, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ ∀ (t : ℝ) (x : E),
      let k : ℤ := ⌊t / T⌋; let e : E ≃L[ℝ] E := monodromyAt A hA T hper (s : AddCircle T)
      ‖ODE.l1LinearPropagator A (t + s) s x‖ ≤ M₁ * ‖(e ^ k) x‖ ∧
      ‖(e ^ k) x‖ ≤ M₂ * ‖ODE.l1LinearPropagator A (t + s) s x‖ := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ODE.continuous_l1LinearPropagator hA).comp
      ((continuous_id.add continuous_const).prodMk continuous_const)).continuousOn (s := Icc 0 T)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ODE.continuous_l1LinearPropagator hA).comp
      (continuous_const.prodMk (continuous_id.add continuous_const))).continuousOn (s := Icc 0 T)
  refine ⟨max B₁ 1, max B₂ 1, le_max_right _ _, le_max_right _ _, fun t x ↦ ?_⟩
  let k : ℤ := ⌊t / T⌋; let r : ℝ := t - (k : ℝ) * T
  let e : E ≃L[ℝ] E := monodromyAt A hA T hper (s : AddCircle T)
  have hr_mem : r ∈ Icc 0 T := ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (t / T))),
    by dsimp only [r]; linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩
  have hek : (e ^ k) x = ODE.l1LinearPropagator A ((k : ℝ) * T + s) s x := by
    change ((monodromyAt A hA T hper (s : AddCircle T)) ^ k) x = _
    rw [monodromyAt_coe, ODE.l1LinearPropagatorEquiv_int_mul_add hA hper s k]; simp
  have hfac : ODE.l1LinearPropagator A (t + s) s x =
      ODE.l1LinearPropagator A (r + s) s ((e ^ k) x) := by
    rw [hek, ← ContinuousLinearMap.comp_apply]
    have hshift : ODE.l1LinearPropagator A (r + s) s =
        ODE.l1LinearPropagator A (t + s) ((k : ℝ) * T + s) := by
      have hper_k := ODE.l1LinearPropagator_add_int_mul hA hper k (r + s) s
      rw [show (r + s) + (k : ℝ) * T = t + s by dsimp only [r]; ring,
        show s + (k : ℝ) * T = (k : ℝ) * T + s by ring] at hper_k; exact hper_k.symm
    rw [hshift, ODE.l1LinearPropagator_comp_of_locallyIntegrable hA (t + s) ((k : ℝ) * T + s) s]
  have hfac_inv : (e ^ k) x =
      ODE.l1LinearPropagator A s (r + s) (ODE.l1LinearPropagator A (t + s) s x) := by
    rw [hfac, ← ContinuousLinearMap.comp_apply,
      ODE.l1LinearPropagator_inv hA s (r + s), one_apply_eq_self]
  exact ⟨hfac ▸ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hB₁ r hr_mem).trans (le_max_left _ _)) (norm_nonneg _)),
    hfac_inv ▸ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hB₂ r hr_mem).trans (le_max_left _ _)) (norm_nonneg _))⟩

/-- **Continuous-time two-sided Lyapunov exponent characterization** along trajectories of
`ODE.l1LinearPropagator`. -/
theorem tendsto_lyapunov_iff_mem_floquetSpace [Fact (0 < T)] (γ s : ℝ) (x : E) :
    (x ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖ODE.l1LinearPropagator A (t + s) s x‖ / t) atTop (𝓝 γ) ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖ODE.l1LinearPropagator A (t + s) s x‖ / t) atBot (𝓝 γ)) ↔
      x ≠ 0 ∧ x ∈ floquetSpace A hA T hper γ (s : AddCircle T) := by
  by_cases hx : x = 0; · simp [hx]
  have hT : 0 < T := Fact.out
  let e : E ≃L[ℝ] E := monodromyAt A hA T hper (s : AddCircle T)
  have hdisc := tendsto_log_norm_zpow_div_iff e (r := Real.exp (γ * T)) (Real.exp_pos _) hx
  rw [Real.log_exp] at hdisc
  have hpow (k : ℤ) : (e ^ k) x = ODE.l1LinearPropagator A ((k : ℝ) * T + s) s x := by
    dsimp only [e]; rw [monodromyAt_coe, ODE.l1LinearPropagatorEquiv_int_mul_add hA hper s k]; simp
  have hpos_U (t : ℝ) : 0 < ‖ODE.l1LinearPropagator A (t + s) s x‖ := by
    rw [norm_pos_iff]; intro h0
    have h0' := congrArg (ODE.l1LinearPropagator A s (t + s)) h0
    rw [← ContinuousLinearMap.comp_apply, ODE.l1LinearPropagator_inv hA s (t + s),
      one_apply_eq_self, map_zero] at h0'
    exact hx h0'
  have hpos_e (k : ℤ) : 0 < ‖(e ^ k) x‖ := by rw [hpow]; exact hpos_U ((k : ℝ) * T)
  refine ⟨fun ⟨_, htop, hbot⟩ ↦ ⟨hx, hdisc.mp ⟨?_, ?_⟩⟩, fun ⟨_, hx_mem⟩ ↦ ?_⟩
  · refine ((htop.comp (tendsto_intCast_atTop_atTop.atTop_mul_const hT)).mul_const T).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℤ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; rw [hpow]; field_simp
  · refine ((hbot.comp ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hT)).mul_const
      T).congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℤ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply, id_eq]; rw [hpow]; field_simp
  · obtain ⟨hdisc_top, hdisc_bot⟩ := hdisc.mpr hx_mem
    obtain ⟨M₁, M₂, hM₁, hM₂, hbounds⟩ := propagator_period_decomp_bounds A hA T hper hT s
    have hlog (t : ℝ) : Real.log ‖(e ^ ⌊t / T⌋) x‖ - Real.log M₂ ≤
          Real.log ‖ODE.l1LinearPropagator A (t + s) s x‖ ∧
        Real.log ‖ODE.l1LinearPropagator A (t + s) s x‖ ≤
          Real.log ‖(e ^ ⌊t / T⌋) x‖ + Real.log M₁ := by
      have h1 := Real.log_le_log (hpos_U t) (hbounds t x).1
      have h2 := Real.log_le_log (hpos_e _) (hbounds t x).2
      rw [Real.log_mul (by linarith : (0 : ℝ) < M₁).ne' (hpos_e _).ne'] at h1
      rw [Real.log_mul (by linarith : (0 : ℝ) < M₂).ne' (hpos_U t).ne'] at h2
      exact ⟨by linarith, by linarith⟩
    have hsplit {t : ℝ} (hk0 : (⌊t / T⌋ : ℝ) ≠ 0) : Real.log ‖(e ^ ⌊t / T⌋) x‖ / t =
        (Real.log ‖(e ^ ⌊t / T⌋) x‖ / (⌊t / T⌋ : ℝ)) * ((⌊t / T⌋ : ℝ) / t) := by field_simp
    refine ⟨hx, ?_, ?_⟩
    · obtain ⟨hk_top, hdiv_top⟩ := tendsto_floor_div_atTop hT
      have hmain : Tendsto (fun t : ℝ ↦
          (Real.log ‖(e ^ ⌊t / T⌋) x‖ / (⌊t / T⌋ : ℝ)) * ((⌊t / T⌋ : ℝ) / t)) atTop (𝓝 γ) := by
        simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one] using
          (hdisc_top.comp hk_top).mul hdiv_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using
          hmain.sub ((tendsto_const_nhds (x := Real.log M₂)).div_atTop tendsto_id))
        (by simpa only [add_zero] using
          hmain.add ((tendsto_const_nhds (x := Real.log M₁)).div_atTop tendsto_id)) ?_ ?_ <;>
      · filter_upwards [eventually_gt_atTop (0 : ℝ),
          hk_top.eventually (eventually_ge_atTop (1 : ℤ))] with t ht hk1
        have hk0 : (⌊t / T⌋ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        first
        | (have h := div_le_div_of_nonneg_right (hlog t).1 ht.le; rwa [sub_div, hsplit hk0] at h)
        | (have h := div_le_div_of_nonneg_right (hlog t).2 ht.le; rwa [add_div, hsplit hk0] at h)
    · obtain ⟨hk_bot, hdiv_bot⟩ := tendsto_floor_div_atBot hT
      have hmain : Tendsto (fun t : ℝ ↦
          (Real.log ‖(e ^ ⌊t / T⌋) x‖ / (⌊t / T⌋ : ℝ)) * ((⌊t / T⌋ : ℝ) / t)) atBot (𝓝 γ) := by
        simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one] using
          (hdisc_bot.comp hk_bot).mul hdiv_bot
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [add_zero] using
          hmain.add ((tendsto_const_nhds (x := Real.log M₁)).div_atBot tendsto_id))
        (by simpa only [sub_zero] using
          hmain.sub ((tendsto_const_nhds (x := Real.log M₂)).div_atBot tendsto_id)) ?_ ?_ <;>
      · filter_upwards [eventually_lt_atBot (0 : ℝ),
          hk_bot.eventually (eventually_le_atBot (-1 : ℤ))] with t ht hk1
        have hk0 : (⌊t / T⌋ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        first
        | (have h := div_le_div_of_nonpos_of_le ht.le (hlog t).2; rwa [add_div, hsplit hk0] at h)
        | (have h := div_le_div_of_nonpos_of_le ht.le (hlog t).1; rwa [sub_div, hsplit hk0] at h)

/-- Phase-circle form of `tendsto_lyapunov_iff_mem_floquetSpace` using `propagatorAt`. -/
theorem tendsto_lyapunov_propagatorAt_iff_mem_floquetSpace [Fact (0 < T)]
    (γ : ℝ) (τ : AddCircle T) (x : E) :
    (x ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖propagatorAt A hA T hper t τ x‖ / t) atTop (𝓝 γ) ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖propagatorAt A hA T hper t τ x‖ / t) atBot (𝓝 γ)) ↔
      x ≠ 0 ∧ x ∈ floquetSpace A hA T hper γ τ := by
  induction τ using QuotientAddGroup.induction_on with
  | H s =>
    have heq (t : ℝ) : propagatorAt A hA T hper t (s : AddCircle T) x =
        ODE.l1LinearPropagator A (t + s) s x := by simp
    simp_rw [heq]; exact tendsto_lyapunov_iff_mem_floquetSpace A hA T hper γ s x

/-- Skew-product flow form of the two-sided continuous-time Lyapunov exponent characterization:
for `p : AddCircle T × E`, the fiber trajectory `(skewFlow A hA T hper t p).2` has forward and
backward Lyapunov exponent `γ` if and only if `0 ≠ p.2 ∈ floquetSpace A hA T hper γ p.1`. -/
theorem tendsto_lyapunov_skewFlow_iff_mem_floquetSpace [Fact (0 < T)]
    (γ : ℝ) (p : AddCircle T × E) :
    (p.2 ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖(skewFlow A hA T hper t p).2‖ / t) atTop (𝓝 γ) ∧
      Tendsto (fun t : ℝ ↦ Real.log ‖(skewFlow A hA T hper t p).2‖ / t) atBot (𝓝 γ)) ↔
      p.2 ≠ 0 ∧ p.2 ∈ floquetSpace A hA T hper γ p.1 := by
  simpa only [skewFlow_snd] using
    tendsto_lyapunov_propagatorAt_iff_mem_floquetSpace A hA T hper γ p.1 p.2

end FloquetTheorems

private lemma monodromyAt_timeReverse_toEnd {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (τ : AddCircle T) :
    (monodromyAt (timeReverse A) (locallyIntegrable_timeReverse hA) T
      (periodic_timeReverse hper) τ : Module.End ℝ E) =
      ((monodromyAt A hA T hper (-τ)).toLinearEquiv.symm : Module.End ℝ E) := by
  apply LinearMap.ext; intro x; exact DFunLike.congr_fun (monodromyAt_timeReverse hA hper τ) x

/-- Time-reversal symmetry of Floquet spaces: `L_{A_rev}(γ, τ) = L_A(-γ, -τ)`. -/
theorem floquetSpace_timeReverse {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (γ : ℝ) (τ : AddCircle T) :
    floquetSpace (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        γ τ =
      floquetSpace A hA T hper (-γ) (-τ) := by
  rw [floquetSpace_def, floquetSpace_def, monodromyAt_timeReverse_toEnd hA hper τ,
    modulusSubspace_symm]
  congr 1; ext r
  exact ⟨fun ⟨_, hr⟩ ↦ by rw [neg_mul, Real.exp_neg]; exact inv_injective (by simpa using hr),
    by rintro rfl; exact ⟨Real.exp_pos _, by rw [← Real.exp_neg]; ring_nf⟩⟩

end FloquetSpaces

/-- If two continuous linear endomorphisms `M, Q : E →L[ℝ] E` commute, then `Q` commutes with
evaluating any real polynomial `p : ℝ[X]` at `(M : Module.End ℝ E)`. -/
theorem aeval_apply_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Q : E →L[ℝ] E} (hMQ : Commute M Q) (p : Polynomial ℝ) (x : E) :
    aeval (M : Module.End ℝ E) p (Q x) = Q (aeval (M : Module.End ℝ E) p x) := by
  have hpow (m : ℕ) : ((M : Module.End ℝ E) ^ m) (Q x) = Q (((M : Module.End ℝ E) ^ m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [pow_succ', mul_apply_eq_comp]
      change M (((M : Module.End ℝ E) ^ m) (Q x)) = Q (M (((M : Module.End ℝ E) ^ m) x))
      rw [ih]
      change (M * Q) (((M : Module.End ℝ E) ^ m) x) = (Q * M) (((M : Module.End ℝ E) ^ m) x)
      exact DFunLike.congr_fun hMQ.eq _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, hpow]

end Papers.arxiv_2212_05308
