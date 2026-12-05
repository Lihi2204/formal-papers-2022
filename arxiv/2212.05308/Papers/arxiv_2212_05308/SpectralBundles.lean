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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2212_05308.FloquetSpaces
public import Papers.arxiv_2212_05308.ModulusProjections

import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Strict.Basic
import Papers.arxiv_2212_05308.DiscreteLyapunov

/-!
# Spectral Fibers, Whitney Subbundles, Projections, Uniform Bounds, and Time Reversal

Develops the invariant spectral fibers, Whitney subbundles, fiberwise subset/operator notation,
continuous fiber projections, time-reversal symmetries, uniform exponential contraction/expansion
and operator-norm bounds, and a discontinuous square-wave witness for a $T$-periodic locally
integrable linear ODE `x'(t) = A(t) x(t)` on a finite-dimensional real normed space `E`.

## Main declarations

- `Papers.arxiv_2212_05308.fiberBundleSet`, `Papers.arxiv_2212_05308.fiberwiseImage`,
  `Papers.arxiv_2212_05308.fiberwiseAdd`,
  `Papers.arxiv_2212_05308.fiberwiseImage_fiberBundleSet`
- `Papers.arxiv_2212_05308.stableFiber`, `Papers.arxiv_2212_05308.centerFiber`,
  `Papers.arxiv_2212_05308.unstableFiber`, `Papers.arxiv_2212_05308.centerStableFiber`,
  `Papers.arxiv_2212_05308.centerUnstableFiber`,
  `Papers.arxiv_2212_05308.isInternal_stable_center_unstable_fiber`,
  `Papers.arxiv_2212_05308.stableBundle`, `Papers.arxiv_2212_05308.centerBundle`,
  `Papers.arxiv_2212_05308.unstableBundle`,
  `Papers.arxiv_2212_05308.fiberwiseAdd_stable_center_unstable_eq_univ`,
  `Papers.arxiv_2212_05308.centerBundle_nontrivial_iff`
- `Papers.arxiv_2212_05308.modulusProjAt`, `Papers.arxiv_2212_05308.stableProjAt`,
  `Papers.arxiv_2212_05308.centerProjAt`, `Papers.arxiv_2212_05308.unstableProjAt`,
  `Papers.arxiv_2212_05308.exists_uniform_contraction_stableFiber`,
  `Papers.arxiv_2212_05308.exists_uniform_expansion_unstableFiber`,
  `Papers.arxiv_2212_05308.exists_uniform_norm_proj_le`,
  `Papers.arxiv_2212_05308.stableFiber_timeReverse`,
  `Papers.arxiv_2212_05308.squareWave_floquetExponents_witness`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 572–595`, `\eqref{bundle1}`): spectral fibers, Whitney subbundles,
    propagator transport, and `fiberwiseAdd_stable_center_unstable_eq_univ`.
  - Section 4 (`lines 966–975`, `1110–1145`, `1215–1219`): `fiberBundleSet`, `fiberwiseImage`,
    `fiberwiseAdd`, uniform contraction/projection bounds, time reversal, and
    `centerBundle_nontrivial_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter MeasureTheory Module Module.End Polynomial Set Topology ContinuousLinearMap
open scoped Pointwise Topology

/-! ### 1. Fibered subsets, fiberwise images, and fiberwise addition -/

section FiberwiseSets

variable {T : ℝ} {E F : Type*}

/-- Total-space subset `{(τ, x) | x ∈ K τ}` associated to fibers `K : AddCircle T → Set E`. -/
def fiberBundleSet (K : AddCircle T → Set E) : Set (AddCircle T × E) := {p | p.2 ∈ K p.1}
theorem fiberBundleSet_def (K : AddCircle T → Set E) :
    fiberBundleSet K = {p | p.2 ∈ K p.1} := by rfl
@[simp] theorem mem_fiberBundleSet_iff {K : AddCircle T → Set E} {p : AddCircle T × E} :
    p ∈ fiberBundleSet K ↔ p.2 ∈ K p.1 := by rfl

/-- Fiberwise image `{(τ, y) | ∃ x, (τ, x) ∈ S ∧ Y τ x = y}` under `Y : AddCircle T → E → F`. -/
def fiberwiseImage (Y : AddCircle T → E → F) (S : Set (AddCircle T × E)) : Set (AddCircle T × F) :=
  {p | ∃ x, (p.1, x) ∈ S ∧ Y p.1 x = p.2}
theorem fiberwiseImage_def (Y : AddCircle T → E → F) (S : Set (AddCircle T × E)) :
    fiberwiseImage Y S = {p | ∃ x, (p.1, x) ∈ S ∧ Y p.1 x = p.2} := by rfl
@[simp] theorem mem_fiberwiseImage_iff {Y : AddCircle T → E → F} {S : Set (AddCircle T × E)}
    {p : AddCircle T × F} : p ∈ fiberwiseImage Y S ↔ ∃ x, (p.1, x) ∈ S ∧ Y p.1 x = p.2 := by rfl
theorem fiberwiseImage_fiberBundleSet (Y : AddCircle T → E → F) (K : AddCircle T → Set E) :
    fiberwiseImage Y (fiberBundleSet K) = fiberBundleSet (fun τ ↦ Y τ '' K τ) := by
  ext ⟨τ, y⟩; simp [Set.mem_image]

/-- Fiberwise (Whitney) Minkowski sum `{(τ, x₁ + x₂) | (τ, x₁) ∈ S₁ ∧ (τ, x₂) ∈ S₂}`. -/
def fiberwiseAdd [Add E] (S₁ S₂ : Set (AddCircle T × E)) : Set (AddCircle T × E) :=
  {p | ∃ x₁ x₂, (p.1, x₁) ∈ S₁ ∧ (p.1, x₂) ∈ S₂ ∧ x₁ + x₂ = p.2}
theorem fiberwiseAdd_def [Add E] (S₁ S₂ : Set (AddCircle T × E)) :
    fiberwiseAdd S₁ S₂ = {p | ∃ x₁ x₂, (p.1, x₁) ∈ S₁ ∧ (p.1, x₂) ∈ S₂ ∧ x₁ + x₂ = p.2} := by rfl
@[simp] theorem mem_fiberwiseAdd_iff [Add E] {S₁ S₂ : Set (AddCircle T × E)}
    {p : AddCircle T × E} :
    p ∈ fiberwiseAdd S₁ S₂ ↔ ∃ x₁ x₂, (p.1, x₁) ∈ S₁ ∧ (p.1, x₂) ∈ S₂ ∧ x₁ + x₂ = p.2 := by rfl
theorem fiberwiseAdd_fiberBundleSet [Add E] (K₁ K₂ : AddCircle T → Set E) :
    fiberwiseAdd (fiberBundleSet K₁) (fiberBundleSet K₂) =
      fiberBundleSet (fun τ ↦ K₁ τ + K₂ τ) := by ext ⟨τ, x⟩; simp [Set.mem_add]

end FiberwiseSets

/-! ### 2. Spectral fibers, invariant Whitney subbundles, and fiber projections -/

section SpectralBundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section BundleDefs

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hper : Function.Periodic A T)
include A hA T hper

/-- The stable fiber `E_τ⁻` at phase `τ : AddCircle T`. -/
noncomputable def stableFiber (τ : AddCircle T) : Submodule ℝ E :=
  stableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)
/-- The center fiber `E_τ⁰` at phase `τ : AddCircle T`. -/
noncomputable def centerFiber (τ : AddCircle T) : Submodule ℝ E :=
  centerSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)
/-- The unstable fiber `E_τ⁺` at phase `τ : AddCircle T`. -/
noncomputable def unstableFiber (τ : AddCircle T) : Submodule ℝ E :=
  unstableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)
/-- The center-stable fiber `E_τ⁻,⁰` at phase `τ : AddCircle T`. -/
noncomputable def centerStableFiber (τ : AddCircle T) : Submodule ℝ E :=
  centerStableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)
/-- The center-unstable fiber `E_τ⁺,⁰` at phase `τ : AddCircle T`. -/
noncomputable def centerUnstableFiber (τ : AddCircle T) : Submodule ℝ E :=
  centerUnstableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E)

theorem stableFiber_def (τ : AddCircle T) : stableFiber A hA T hper τ =
    stableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) := by rfl
theorem centerFiber_def (τ : AddCircle T) : centerFiber A hA T hper τ =
    centerSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) := by rfl
theorem unstableFiber_def (τ : AddCircle T) : unstableFiber A hA T hper τ =
    unstableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) := by rfl
theorem centerStableFiber_def (τ : AddCircle T) : centerStableFiber A hA T hper τ =
    centerStableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) := by rfl
theorem centerUnstableFiber_def (τ : AddCircle T) : centerUnstableFiber A hA T hper τ =
    centerUnstableSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) := by rfl

private lemma eq_iSup_floquet [Fact (0 < T)] (τ : AddCircle T) {P Q : ℝ → Prop}
    (hPQ : ∀ r : ℝ, 0 < r → (P r ↔ Q (Real.log r / T))) :
    modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P =
      ⨆ (γ ∈ floquetExponents A hA T hper) (_ : Q γ), floquetSpace A hA T hper γ τ := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let f : Module.End ℝ E := (monodromyAt A hA T hper τ : Module.End ℝ E)
  refine le_antisymm ?_ (iSup₂_le fun γ _ ↦ iSup_le fun hQ ↦ ?_)
  · rw [modulusSubspace_def]; refine iSup₂_le fun μ hP ↦ ?_
    have hle₀ := realGenEigenspace_le_modulusSubspace f (P := (· = ‖μ‖)) rfl ⊤
    by_cases hbot : modulusSubspace f (· = ‖μ‖) = ⊥
    · exact (hle₀.trans_eq hbot).trans bot_le
    · have hr' : ‖μ‖ ∈ floquetMultipliers A hA T hper := by
        rwa [← moduliSet_monodromyAt_eq A hA T hper τ, ← modulusSubspace_eq_ne_bot_iff]
      have hrpos : 0 < ‖μ‖ := pos_of_mem_floquetMultipliers hr'
      let γ₀ : ℝ := Real.log ‖μ‖ / T
      have hγ₀ : γ₀ ∈ floquetExponents A hA T hper := by
        rw [mem_floquetExponents_iff]; simpa only [γ₀, div_mul_cancel₀ _ hT, Real.exp_log hrpos]
      have hfl : modulusSubspace f (· = ‖μ‖) = floquetSpace A hA T hper γ₀ τ := by
        rw [floquetSpace_def]; congr 1; ext s
        simp only [γ₀, div_mul_cancel₀ _ hT, Real.exp_log hrpos]
      exact le_iSup₂_of_le γ₀ hγ₀ (le_iSup_of_le ((hPQ ‖μ‖ hrpos).mp hP) (hle₀.trans_eq hfl))
  · rw [floquetSpace_def]; refine modulusSubspace_mono f fun r hr ↦ ?_
    subst hr; exact (hPQ _ (Real.exp_pos _)).mpr (by simpa [mul_div_cancel_right₀ _ hT] using hQ)

theorem stableFiber_eq_iSup_floquetSpace [Fact (0 < T)] (τ : AddCircle T) :
    stableFiber A hA T hper τ =
      ⨆ (γ ∈ floquetExponents A hA T hper) (_ : γ < 0), floquetSpace A hA T hper γ τ := by
  rw [stableFiber_def, stableSubspace_def]; exact eq_iSup_floquet A hA T hper τ fun _ hr ↦ by
    rw [div_lt_iff₀ Fact.out, zero_mul, Real.log_neg_iff hr]
theorem centerFiber_eq_floquetSpace_zero (τ : AddCircle T) :
    centerFiber A hA T hper τ = floquetSpace A hA T hper 0 τ := by
  rw [centerFiber_def, centerSubspace_def, floquetSpace_def, zero_mul, Real.exp_zero]
theorem unstableFiber_eq_iSup_floquetSpace [Fact (0 < T)] (τ : AddCircle T) :
    unstableFiber A hA T hper τ =
      ⨆ (γ ∈ floquetExponents A hA T hper) (_ : 0 < γ), floquetSpace A hA T hper γ τ := by
  rw [unstableFiber_def, unstableSubspace_def]; exact eq_iSup_floquet A hA T hper τ fun _ hr ↦ by
    rw [lt_div_iff₀ Fact.out, zero_mul, Real.log_pos_iff hr.le]
theorem centerStableFiber_eq_iSup_floquetSpace [Fact (0 < T)] (τ : AddCircle T) :
    centerStableFiber A hA T hper τ =
      ⨆ (γ ∈ floquetExponents A hA T hper) (_ : γ ≤ 0), floquetSpace A hA T hper γ τ := by
  rw [centerStableFiber_def, centerStableSubspace_def]
  exact eq_iSup_floquet A hA T hper τ fun _ hr ↦ by
    rw [div_le_iff₀ Fact.out, zero_mul, Real.log_nonpos_iff hr.le]
theorem centerUnstableFiber_eq_iSup_floquetSpace [Fact (0 < T)] (τ : AddCircle T) :
    centerUnstableFiber A hA T hper τ =
      ⨆ (γ ∈ floquetExponents A hA T hper) (_ : 0 ≤ γ), floquetSpace A hA T hper γ τ := by
  rw [centerUnstableFiber_def, centerUnstableSubspace_def]
  exact eq_iSup_floquet A hA T hper τ fun _ hr ↦ by
    rw [le_div_iff₀ Fact.out, zero_mul, Real.log_nonneg_iff hr]

theorem stableFiber_sup_centerFiber (τ : AddCircle T) :
    stableFiber A hA T hper τ ⊔ centerFiber A hA T hper τ = centerStableFiber A hA T hper τ :=
  stableSubspace_sup_centerSubspace _
theorem centerFiber_sup_unstableFiber (τ : AddCircle T) :
    centerFiber A hA T hper τ ⊔ unstableFiber A hA T hper τ = centerUnstableFiber A hA T hper τ :=
  centerSubspace_sup_unstableSubspace _
theorem isInternal_stable_center_unstable_fiber (τ : AddCircle T) :
    DirectSum.IsInternal
      ![stableFiber A hA T hper τ, centerFiber A hA T hper τ, unstableFiber A hA T hper τ] :=
  isInternal_stable_center_unstable _
theorem isCompl_stable_centerUnstable_fiber (τ : AddCircle T) :
    IsCompl (stableFiber A hA T hper τ) (centerUnstableFiber A hA T hper τ) :=
  isCompl_stableSubspace_centerUnstableSubspace _
theorem isCompl_centerStable_unstable_fiber (τ : AddCircle T) :
    IsCompl (centerStableFiber A hA T hper τ) (unstableFiber A hA T hper τ) :=
  isCompl_centerStableSubspace_unstableSubspace _

private lemma map_prop (P : ℝ → Prop) (t s : ℝ) :
    (modulusSubspace (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) P).map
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

private lemma coe_eq_map (P : ℝ → Prop) (s : ℝ) :
    modulusSubspace (monodromyAt A hA T hper (s : AddCircle T) : Module.End ℝ E) P =
      (modulusSubspace (monodromyAt A hA T hper 0 : Module.End ℝ E) P).map
        (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  have h := (map_prop A hA T hper P s 0).symm
  rwa [phaseShift_coe, add_zero, AddCircle.coe_zero] at h

private lemma map_propAt (P : ℝ → Prop) (t : ℝ) (τ : AddCircle T) :
    (modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P).map
        (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      modulusSubspace (monodromyAt A hA T hper (phaseShift T t τ) : Module.End ℝ E) P := by
  induction τ using QuotientAddGroup.induction_on with | H s =>
    have he : (propagatorAt A hA T hper t (s : AddCircle T) : E →ₗ[ℝ] E) =
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) := by ext x; simp
    rw [he]; exact map_prop A hA T hper P t s

theorem propagator_map_stableFiber (t s : ℝ) :
    (stableFiber A hA T hper (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      stableFiber A hA T hper (phaseShift T t (s : AddCircle T)) := by
  simp only [stableFiber_def, stableSubspace_def]; exact map_prop A hA T hper (· < 1) t s
theorem propagator_map_centerFiber (t s : ℝ) :
    (centerFiber A hA T hper (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      centerFiber A hA T hper (phaseShift T t (s : AddCircle T)) := by
  simp only [centerFiber_def, centerSubspace_def]; exact map_prop A hA T hper (· = 1) t s
theorem propagator_map_unstableFiber (t s : ℝ) :
    (unstableFiber A hA T hper (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      unstableFiber A hA T hper (phaseShift T t (s : AddCircle T)) := by
  simp only [unstableFiber_def, unstableSubspace_def]; exact map_prop A hA T hper (1 < ·) t s
theorem propagator_map_centerStableFiber (t s : ℝ) :
    (centerStableFiber A hA T hper (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      centerStableFiber A hA T hper (phaseShift T t (s : AddCircle T)) := by
  simp only [centerStableFiber_def, centerStableSubspace_def]
  exact map_prop A hA T hper (· ≤ 1) t s
theorem propagator_map_centerUnstableFiber (t s : ℝ) :
    (centerUnstableFiber A hA T hper (s : AddCircle T)).map
        (ODE.l1LinearPropagator A (t + s) s : E →ₗ[ℝ] E) =
      centerUnstableFiber A hA T hper (phaseShift T t (s : AddCircle T)) := by
  simp only [centerUnstableFiber_def, centerUnstableSubspace_def]
  exact map_prop A hA T hper (1 ≤ ·) t s

theorem propagatorAt_map_stableFiber (t : ℝ) (τ : AddCircle T) :
    (stableFiber A hA T hper τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      stableFiber A hA T hper (phaseShift T t τ) := by
  simp only [stableFiber_def, stableSubspace_def]; exact map_propAt A hA T hper (· < 1) t τ
theorem propagatorAt_map_centerFiber (t : ℝ) (τ : AddCircle T) :
    (centerFiber A hA T hper τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      centerFiber A hA T hper (phaseShift T t τ) := by
  simp only [centerFiber_def, centerSubspace_def]; exact map_propAt A hA T hper (· = 1) t τ
theorem propagatorAt_map_unstableFiber (t : ℝ) (τ : AddCircle T) :
    (unstableFiber A hA T hper τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      unstableFiber A hA T hper (phaseShift T t τ) := by
  simp only [unstableFiber_def, unstableSubspace_def]; exact map_propAt A hA T hper (1 < ·) t τ
theorem propagatorAt_map_centerStableFiber (t : ℝ) (τ : AddCircle T) :
    (centerStableFiber A hA T hper τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      centerStableFiber A hA T hper (phaseShift T t τ) := by
  simp only [centerStableFiber_def, centerStableSubspace_def]
  exact map_propAt A hA T hper (· ≤ 1) t τ
theorem propagatorAt_map_centerUnstableFiber (t : ℝ) (τ : AddCircle T) :
    (centerUnstableFiber A hA T hper τ).map (propagatorAt A hA T hper t τ : E →ₗ[ℝ] E) =
      centerUnstableFiber A hA T hper (phaseShift T t τ) := by
  simp only [centerUnstableFiber_def, centerUnstableSubspace_def]
  exact map_propAt A hA T hper (1 ≤ ·) t τ

theorem stableFiber_coe_eq_map (s : ℝ) : stableFiber A hA T hper (s : AddCircle T) =
    (stableFiber A hA T hper 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  simp only [stableFiber_def, stableSubspace_def]; exact coe_eq_map A hA T hper (· < 1) s
theorem centerFiber_coe_eq_map (s : ℝ) : centerFiber A hA T hper (s : AddCircle T) =
    (centerFiber A hA T hper 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  simp only [centerFiber_def, centerSubspace_def]; exact coe_eq_map A hA T hper (· = 1) s
theorem unstableFiber_coe_eq_map (s : ℝ) : unstableFiber A hA T hper (s : AddCircle T) =
    (unstableFiber A hA T hper 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  simp only [unstableFiber_def, unstableSubspace_def]; exact coe_eq_map A hA T hper (1 < ·) s
theorem centerStableFiber_coe_eq_map (s : ℝ) : centerStableFiber A hA T hper (s : AddCircle T) =
    (centerStableFiber A hA T hper 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  simp only [centerStableFiber_def, centerStableSubspace_def]
  exact coe_eq_map A hA T hper (· ≤ 1) s
theorem centerUnstableFiber_coe_eq_map (s : ℝ) :
    centerUnstableFiber A hA T hper (s : AddCircle T) =
      (centerUnstableFiber A hA T hper 0).map (ODE.l1LinearPropagator A s 0 : E →ₗ[ℝ] E) := by
  simp only [centerUnstableFiber_def, centerUnstableSubspace_def]
  exact coe_eq_map A hA T hper (1 ≤ ·) s

/-- The stable subbundle `ℰ⁻ = {(τ, x) | x ∈ E_τ⁻}` in `AddCircle T × E`. -/
def stableBundle : Set (AddCircle T × E) := {p | p.2 ∈ stableFiber A hA T hper p.1}
/-- The center subbundle `ℰ⁰ = {(τ, x) | x ∈ E_τ⁰}` in `AddCircle T × E`. -/
def centerBundle : Set (AddCircle T × E) := {p | p.2 ∈ centerFiber A hA T hper p.1}
/-- The unstable subbundle `ℰ⁺ = {(τ, x) | x ∈ E_τ⁺}` in `AddCircle T × E`. -/
def unstableBundle : Set (AddCircle T × E) := {p | p.2 ∈ unstableFiber A hA T hper p.1}
/-- The center-stable subbundle `ℰ⁻,⁰ = {(τ, x) | x ∈ E_τ⁻,⁰}` in `AddCircle T × E`. -/
def centerStableBundle : Set (AddCircle T × E) := {p | p.2 ∈ centerStableFiber A hA T hper p.1}
/-- The center-unstable subbundle `ℰ⁺,⁰ = {(τ, x) | x ∈ E_τ⁺,⁰}` in `AddCircle T × E`. -/
def centerUnstableBundle : Set (AddCircle T × E) :=
  {p | p.2 ∈ centerUnstableFiber A hA T hper p.1}

theorem stableBundle_def : stableBundle A hA T hper =
    {p | p.2 ∈ stableFiber A hA T hper p.1} := by rfl
theorem centerBundle_def : centerBundle A hA T hper =
    {p | p.2 ∈ centerFiber A hA T hper p.1} := by rfl
theorem unstableBundle_def : unstableBundle A hA T hper =
    {p | p.2 ∈ unstableFiber A hA T hper p.1} := by rfl
theorem centerStableBundle_def : centerStableBundle A hA T hper =
    {p | p.2 ∈ centerStableFiber A hA T hper p.1} := by rfl
theorem centerUnstableBundle_def : centerUnstableBundle A hA T hper =
    {p | p.2 ∈ centerUnstableFiber A hA T hper p.1} := by rfl

end BundleDefs

section MemBundle

variable {A : ℝ → E →L[ℝ] E} {hA : LocallyIntegrable A volume}
  {T : ℝ} {hper : Function.Periodic A T} {p : AddCircle T × E}

@[simp] theorem mem_stableBundle_iff :
    p ∈ stableBundle A hA T hper ↔ p.2 ∈ stableFiber A hA T hper p.1 := by rfl
@[simp] theorem mem_centerBundle_iff :
    p ∈ centerBundle A hA T hper ↔ p.2 ∈ centerFiber A hA T hper p.1 := by rfl
@[simp] theorem mem_unstableBundle_iff :
    p ∈ unstableBundle A hA T hper ↔ p.2 ∈ unstableFiber A hA T hper p.1 := by rfl
@[simp] theorem mem_centerStableBundle_iff :
    p ∈ centerStableBundle A hA T hper ↔ p.2 ∈ centerStableFiber A hA T hper p.1 := by rfl
@[simp] theorem mem_centerUnstableBundle_iff :
    p ∈ centerUnstableBundle A hA T hper ↔ p.2 ∈ centerUnstableFiber A hA T hper p.1 := by rfl

end MemBundle

section BundleAndProj

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) (hper : Function.Periodic A T)
include A hA T hper

theorem fiberwiseAdd_stable_center_eq_centerStableBundle :
    fiberwiseAdd (stableBundle A hA T hper) (centerBundle A hA T hper) =
      centerStableBundle A hA T hper := by
  ext ⟨τ, x⟩; simp only [mem_fiberwiseAdd_iff, mem_stableBundle_iff, mem_centerBundle_iff,
    mem_centerStableBundle_iff, ← stableFiber_sup_centerFiber, Submodule.mem_sup]
  exact ⟨fun ⟨u, v, hu, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩, fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩⟩
theorem fiberwiseAdd_center_unstable_eq_centerUnstableBundle :
    fiberwiseAdd (centerBundle A hA T hper) (unstableBundle A hA T hper) =
      centerUnstableBundle A hA T hper := by
  ext ⟨τ, x⟩; simp only [mem_fiberwiseAdd_iff, mem_centerBundle_iff, mem_unstableBundle_iff,
    mem_centerUnstableBundle_iff, ← centerFiber_sup_unstableFiber, Submodule.mem_sup]
  exact ⟨fun ⟨u, v, hu, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩, fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩⟩
theorem fiberwiseAdd_stable_centerUnstable_eq_univ :
    fiberwiseAdd (stableBundle A hA T hper) (centerUnstableBundle A hA T hper) = Set.univ := by
  ext ⟨τ, x⟩; simp only [mem_fiberwiseAdd_iff, mem_stableBundle_iff, mem_centerUnstableBundle_iff,
    Set.mem_univ, iff_true]
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_stable_centerUnstable_fiber A hA T hper τ).sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  exact ⟨u, v, hu, hv, rfl⟩
theorem fiberwiseAdd_centerStable_unstable_eq_univ :
    fiberwiseAdd (centerStableBundle A hA T hper) (unstableBundle A hA T hper) = Set.univ := by
  ext ⟨τ, x⟩; simp only [mem_fiberwiseAdd_iff, mem_centerStableBundle_iff, mem_unstableBundle_iff,
    Set.mem_univ, iff_true]
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_centerStable_unstable_fiber A hA T hper τ).sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  exact ⟨u, v, hu, hv, rfl⟩

/-- Total-space Whitney decomposition `(ℰ⁻ ⊕ ℰ⁰) ⊕ ℰ⁺ = AddCircle T × E`. -/
theorem fiberwiseAdd_stable_center_unstable_eq_univ :
    fiberwiseAdd (fiberwiseAdd (stableBundle A hA T hper) (centerBundle A hA T hper))
      (unstableBundle A hA T hper) = Set.univ := by
  rw [fiberwiseAdd_stable_center_eq_centerStableBundle, fiberwiseAdd_centerStable_unstable_eq_univ]

theorem centerFiber_ne_bot_iff (τ : AddCircle T) :
    centerFiber A hA T hper τ ≠ ⊥ ↔ centerFiber A hA T hper 0 ≠ ⊥ := by
  induction τ using QuotientAddGroup.induction_on with | H s =>
    rw [centerFiber_coe_eq_map, ne_eq, ne_eq]
    exact not_congr
      (Submodule.map_eq_bot_iff (e := (ODE.l1LinearPropagatorEquiv A hA s 0).toLinearEquiv))

/-- The center subbundle contains a nonzero fiber vector iff `centerFiber A hA T hper 0 ≠ ⊥`. -/
theorem centerBundle_nontrivial_iff :
    (∃ p ∈ centerBundle A hA T hper, p.2 ≠ 0) ↔ centerFiber A hA T hper 0 ≠ ⊥ := by
  refine ⟨fun ⟨⟨τ, x⟩, hx_mem, hx0⟩ ↦ ?_, fun hne ↦ ?_⟩
  · rw [← centerFiber_ne_bot_iff A hA T hper τ, Submodule.ne_bot_iff]; exact ⟨x, hx_mem, hx0⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne; exact ⟨(0, x), hx, hx0⟩

theorem centerBundle_nontrivial_iff_zero_mem_floquetExponents [Fact (0 < T)] :
    (∃ p ∈ centerBundle A hA T hper, p.2 ≠ 0) ↔ (0 : ℝ) ∈ floquetExponents A hA T hper := by
  rw [centerBundle_nontrivial_iff, centerFiber_eq_floquetSpace_zero, floquetSpace_ne_bot_iff]

theorem centerBundle_nontrivial_iff_exists_charpoly_root_norm_one :
    (∃ p ∈ centerBundle A hA T hper, p.2 ≠ 0) ↔
      ∃ μ : ℂ, aeval μ (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly = 0 ∧ ‖μ‖ = 1 := by
  rw [centerBundle_nontrivial_iff, centerFiber_def, centerSubspace_def,
    modulusSubspace_eq_ne_bot_iff,
    mem_moduliSet (monodromyAt A hA T hper 0 : Module.End ℝ E).charpoly_monic.ne_zero]

private lemma skewFlow_mem_iff (P : ℝ → Prop) (t : ℝ) (p : AddCircle T × E) :
    (skewFlow A hA T hper t p).2 ∈
        modulusSubspace (monodromyAt A hA T hper (skewFlow A hA T hper t p).1 : Module.End ℝ E) P ↔
      p.2 ∈ modulusSubspace (monodromyAt A hA T hper p.1 : Module.End ℝ E) P := by
  rw [skewFlow_fst, skewFlow_snd, ← map_propAt A hA T hper P t p.1, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ (propagatorAt A hA T hper t p.1).injective heq ▸ hy,
    fun hp ↦ ⟨p.2, hp, rfl⟩⟩

theorem skewFlow_mem_stableBundle_iff (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p ∈ stableBundle A hA T hper ↔ p ∈ stableBundle A hA T hper := by
  simp only [mem_stableBundle_iff, stableFiber_def, stableSubspace_def]
  exact skewFlow_mem_iff A hA T hper (· < 1) t p
theorem skewFlow_mem_centerBundle_iff (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p ∈ centerBundle A hA T hper ↔ p ∈ centerBundle A hA T hper := by
  simp only [mem_centerBundle_iff, centerFiber_def, centerSubspace_def]
  exact skewFlow_mem_iff A hA T hper (· = 1) t p
theorem skewFlow_mem_unstableBundle_iff (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p ∈ unstableBundle A hA T hper ↔ p ∈ unstableBundle A hA T hper := by
  simp only [mem_unstableBundle_iff, unstableFiber_def, unstableSubspace_def]
  exact skewFlow_mem_iff A hA T hper (1 < ·) t p
theorem skewFlow_mem_centerStableBundle_iff (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p ∈ centerStableBundle A hA T hper ↔
      p ∈ centerStableBundle A hA T hper := by
  simp only [mem_centerStableBundle_iff, centerStableFiber_def, centerStableSubspace_def]
  exact skewFlow_mem_iff A hA T hper (· ≤ 1) t p
theorem skewFlow_mem_centerUnstableBundle_iff (t : ℝ) (p : AddCircle T × E) :
    skewFlow A hA T hper t p ∈ centerUnstableBundle A hA T hper ↔
      p ∈ centerUnstableBundle A hA T hper := by
  simp only [mem_centerUnstableBundle_iff, centerUnstableFiber_def, centerUnstableSubspace_def]
  exact skewFlow_mem_iff A hA T hper (1 ≤ ·) t p

/-! ### 3. Fiber projections and phase continuity -/

/-- Bounded projection onto `modulusSubspace (monodromyAt A hA T hper τ) P`. -/
noncomputable def modulusProjAt (P : ℝ → Prop) (τ : AddCircle T) : E →L[ℝ] E :=
  modulusProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) P
/-- Bounded projection onto `stableFiber` along `centerUnstableFiber`. -/
noncomputable def stableProjAt (τ : AddCircle T) : E →L[ℝ] E := modulusProjAt A hA T hper (· < 1) τ
/-- Bounded projection onto `centerFiber` along `stableFiber ⊔ unstableFiber`. -/
noncomputable def centerProjAt (τ : AddCircle T) : E →L[ℝ] E := modulusProjAt A hA T hper (· = 1) τ
/-- Bounded projection onto `unstableFiber` along `centerStableFiber`. -/
noncomputable def unstableProjAt (τ : AddCircle T) : E →L[ℝ] E :=
  modulusProjAt A hA T hper (1 < ·) τ
/-- Bounded projection onto `centerStableFiber` along `unstableFiber`. -/
noncomputable def centerStableProjAt (τ : AddCircle T) : E →L[ℝ] E :=
  modulusProjAt A hA T hper (· ≤ 1) τ
/-- Bounded projection onto `centerUnstableFiber` along `stableFiber`. -/
noncomputable def centerUnstableProjAt (τ : AddCircle T) : E →L[ℝ] E :=
  modulusProjAt A hA T hper (1 ≤ ·) τ

theorem modulusProjAt_def (P : ℝ → Prop) (τ : AddCircle T) :
    modulusProjAt A hA T hper P τ =
      modulusProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) P := by rfl
theorem stableProjAt_def (τ : AddCircle T) : stableProjAt A hA T hper τ =
    stableProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) := by
  rw [stableProjAt, modulusProjAt_def, stableProjL_def]
theorem centerProjAt_def (τ : AddCircle T) : centerProjAt A hA T hper τ =
    centerProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) := by
  rw [centerProjAt, modulusProjAt_def, centerProjL_def]
theorem unstableProjAt_def (τ : AddCircle T) : unstableProjAt A hA T hper τ =
    unstableProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) := by
  rw [unstableProjAt, modulusProjAt_def, unstableProjL_def]
theorem centerStableProjAt_def (τ : AddCircle T) : centerStableProjAt A hA T hper τ =
    centerStableProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) := by
  rw [centerStableProjAt, modulusProjAt_def, centerStableProjL_def]
theorem centerUnstableProjAt_def (τ : AddCircle T) : centerUnstableProjAt A hA T hper τ =
    centerUnstableProjL (monodromyAt A hA T hper τ : E →L[ℝ] E) := by
  rw [centerUnstableProjAt, modulusProjAt_def, centerUnstableProjL_def]

@[simp] theorem range_modulusProjAt (P : ℝ → Prop) (τ : AddCircle T) :
    (modulusProjAt A hA T hper P τ).range =
      modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P := by
  rw [modulusProjAt_def, range_modulusProjL]; rfl
@[simp] theorem ker_modulusProjAt (P : ℝ → Prop) (τ : AddCircle T) :
    (modulusProjAt A hA T hper P τ).ker =
      modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) (fun r ↦ ¬ P r) := by
  rw [modulusProjAt_def, ker_modulusProjL]; rfl
@[simp] theorem isIdempotentElem_modulusProjAt (P : ℝ → Prop) (τ : AddCircle T) :
    IsIdempotentElem (modulusProjAt A hA T hper P τ) := isIdempotentElem_modulusProjL _ _

theorem modulusProjAt_apply_mem (P : ℝ → Prop) (τ : AddCircle T) (x : E) :
    modulusProjAt A hA T hper P τ x ∈
      modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P :=
  modulusProjL_apply_mem (monodromyAt A hA T hper τ : E →L[ℝ] E) P x
theorem modulusProjAt_apply_of_mem {P : ℝ → Prop} {τ : AddCircle T} {x : E}
    (hx : x ∈ modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) P) :
    modulusProjAt A hA T hper P τ x = x :=
  modulusProjL_apply_of_mem (monodromyAt A hA T hper τ : E →L[ℝ] E) hx
theorem modulusProjAt_apply_eq_zero_iff (P : ℝ → Prop) (τ : AddCircle T) (x : E) :
    modulusProjAt A hA T hper P τ x = 0 ↔
      x ∈ modulusSubspace (monodromyAt A hA T hper τ : Module.End ℝ E) (fun r ↦ ¬ P r) :=
  modulusProjL_apply_eq_zero_iff (monodromyAt A hA T hper τ : E →L[ℝ] E) P x
theorem commute_modulusProjAt_monodromyAt (P : ℝ → Prop) (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (modulusProjAt A hA T hper P τ) :=
  commute_modulusProjL _ _

@[simp] theorem range_stableProjAt (τ : AddCircle T) :
    (stableProjAt A hA T hper τ).range = stableFiber A hA T hper τ := by
  rw [stableProjAt, range_modulusProjAt, stableFiber_def, stableSubspace_def]
@[simp] theorem ker_stableProjAt (τ : AddCircle T) :
    (stableProjAt A hA T hper τ).ker = centerUnstableFiber A hA T hper τ := by
  rw [stableProjAt, ker_modulusProjAt, centerUnstableFiber_def, centerUnstableSubspace_def]
  congr 1; ext r; exact not_lt
@[simp] theorem range_centerProjAt (τ : AddCircle T) :
    (centerProjAt A hA T hper τ).range = centerFiber A hA T hper τ := by
  rw [centerProjAt, range_modulusProjAt, centerFiber_def, centerSubspace_def]
@[simp] theorem range_unstableProjAt (τ : AddCircle T) :
    (unstableProjAt A hA T hper τ).range = unstableFiber A hA T hper τ := by
  rw [unstableProjAt, range_modulusProjAt, unstableFiber_def, unstableSubspace_def]
@[simp] theorem ker_unstableProjAt (τ : AddCircle T) :
    (unstableProjAt A hA T hper τ).ker = centerStableFiber A hA T hper τ := by
  rw [unstableProjAt, ker_modulusProjAt, centerStableFiber_def, centerStableSubspace_def]
  congr 1; ext r; exact not_lt
@[simp] theorem range_centerStableProjAt (τ : AddCircle T) :
    (centerStableProjAt A hA T hper τ).range = centerStableFiber A hA T hper τ := by
  rw [centerStableProjAt, range_modulusProjAt, centerStableFiber_def, centerStableSubspace_def]
@[simp] theorem ker_centerStableProjAt (τ : AddCircle T) :
    (centerStableProjAt A hA T hper τ).ker = unstableFiber A hA T hper τ := by
  rw [centerStableProjAt, ker_modulusProjAt, unstableFiber_def, unstableSubspace_def]
  congr 1; ext r; exact not_le
@[simp] theorem range_centerUnstableProjAt (τ : AddCircle T) :
    (centerUnstableProjAt A hA T hper τ).range = centerUnstableFiber A hA T hper τ := by
  rw [centerUnstableProjAt, range_modulusProjAt, centerUnstableFiber_def,
    centerUnstableSubspace_def]
@[simp] theorem ker_centerUnstableProjAt (τ : AddCircle T) :
    (centerUnstableProjAt A hA T hper τ).ker = stableFiber A hA T hper τ := by
  rw [centerUnstableProjAt, ker_modulusProjAt, stableFiber_def, stableSubspace_def]
  congr 1; ext r; exact not_le

theorem commute_stableProjAt_monodromyAt (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (stableProjAt A hA T hper τ) :=
  commute_modulusProjAt_monodromyAt A hA T hper (· < 1) τ
theorem commute_centerProjAt_monodromyAt (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (centerProjAt A hA T hper τ) :=
  commute_modulusProjAt_monodromyAt A hA T hper (· = 1) τ
theorem commute_unstableProjAt_monodromyAt (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (unstableProjAt A hA T hper τ) :=
  commute_modulusProjAt_monodromyAt A hA T hper (1 < ·) τ
theorem commute_centerStableProjAt_monodromyAt (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (centerStableProjAt A hA T hper τ) :=
  commute_modulusProjAt_monodromyAt A hA T hper (· ≤ 1) τ
theorem commute_centerUnstableProjAt_monodromyAt (τ : AddCircle T) :
    Commute (monodromyAt A hA T hper τ : E →L[ℝ] E) (centerUnstableProjAt A hA T hper τ) :=
  commute_modulusProjAt_monodromyAt A hA T hper (1 ≤ ·) τ

omit A hA T hper in
private lemma modulusProjL_add_not (M : E →L[ℝ] E) (P Q : ℝ → Prop) (hPQ : ∀ r, Q r ↔ ¬ P r) :
    modulusProjL M P + modulusProjL M Q = ContinuousLinearMap.id ℝ E := by
  rw [show modulusProjL M Q = modulusProjL M (fun r ↦ ¬ P r) by congr 1; ext r; exact hPQ r]
  ext x
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((modulusSubspace_isCompl_not (M : Module.End ℝ E) P).sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  rw [add_apply, ContinuousLinearMap.id_apply, map_add, map_add, modulusProjL_apply_of_mem M hu,
    (modulusProjL_apply_eq_zero_iff M P v).mpr hv, add_zero,
    (modulusProjL_apply_eq_zero_iff M (fun r ↦ ¬ P r) u).mpr
      (modulusSubspace_mono _ (fun _ h hnot ↦ hnot h) hu),
    modulusProjL_apply_of_mem M hv, zero_add]

theorem stableProjAt_add_centerProjAt_add_unstableProjAt (τ : AddCircle T) :
    stableProjAt A hA T hper τ + centerProjAt A hA T hper τ + unstableProjAt A hA T hper τ =
      ContinuousLinearMap.id ℝ E := by
  rw [stableProjAt_def, centerProjAt_def, unstableProjAt_def]
  exact stableProjL_add_centerProjL_add_unstableProjL _
theorem stableProjAt_add_centerUnstableProjAt (τ : AddCircle T) :
    stableProjAt A hA T hper τ + centerUnstableProjAt A hA T hper τ =
      ContinuousLinearMap.id ℝ E :=
  modulusProjL_add_not _ _ _ fun _ ↦ not_lt.symm
theorem centerStableProjAt_add_unstableProjAt (τ : AddCircle T) :
    centerStableProjAt A hA T hper τ + unstableProjAt A hA T hper τ =
      ContinuousLinearMap.id ℝ E :=
  modulusProjL_add_not _ _ _ fun _ ↦ not_le.symm

theorem modulusProjAt_coe_eq_conj (P : ℝ → Prop) (s : ℝ) :
    modulusProjAt A hA T hper P (s : AddCircle T) =
      ODE.l1LinearPropagator A s 0 ∘L modulusProjAt A hA T hper P 0 ∘L
        ODE.l1LinearPropagator A 0 s := by
  let e : E ≃L[ℝ] E := ODE.l1LinearPropagatorEquiv A hA s 0
  have heq : (monodromyAt A hA T hper (s : AddCircle T) : E →L[ℝ] E) =
      e.toContinuousLinearMap ∘L (monodromyAt A hA T hper 0 : E →L[ℝ] E) ∘L
        e.symm.toContinuousLinearMap := by
    rw [monodromyAt_eq_conj, monodromyAt_zero, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv]
    rfl
  rw [modulusProjAt_def, modulusProjAt_def, heq, modulusProjL_conj]; rfl

theorem continuous_modulusProjAt (P : ℝ → Prop) :
    Continuous (fun τ : AddCircle T ↦ modulusProjAt A hA T hper P τ) := by
  rw [QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff]
  exact ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
    ((ODE.continuous_l1LinearPropagator_left hA 0).prodMk
      ((ContinuousLinearMap.compL ℝ E E E _).continuous.comp
        (ODE.continuous_l1LinearPropagator_right hA 0)))).congr
    fun s ↦ (modulusProjAt_coe_eq_conj A hA T hper P s).symm
theorem continuous_stableProjAt : Continuous (fun τ : AddCircle T ↦ stableProjAt A hA T hper τ) :=
  continuous_modulusProjAt A hA T hper (· < 1)
theorem continuous_centerProjAt : Continuous (fun τ : AddCircle T ↦ centerProjAt A hA T hper τ) :=
  continuous_modulusProjAt A hA T hper (· = 1)
theorem continuous_unstableProjAt :
    Continuous (fun τ : AddCircle T ↦ unstableProjAt A hA T hper τ) :=
  continuous_modulusProjAt A hA T hper (1 < ·)
theorem continuous_centerStableProjAt :
    Continuous (fun τ : AddCircle T ↦ centerStableProjAt A hA T hper τ) :=
  continuous_modulusProjAt A hA T hper (· ≤ 1)
theorem continuous_centerUnstableProjAt :
    Continuous (fun τ : AddCircle T ↦ centerUnstableProjAt A hA T hper τ) :=
  continuous_modulusProjAt A hA T hper (1 ≤ ·)

end BundleAndProj

/-! ### 4. Time-reversal symmetry and uniform exponential bounds -/

section TimeReverse

variable {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
  {T : ℝ} (hper : Function.Periodic A T)
include hA hper

private lemma rev_toEnd (τ : AddCircle T) :
    (monodromyAt (timeReverse A) (locallyIntegrable_timeReverse hA) T
      (periodic_timeReverse hper) τ : Module.End ℝ E) =
      ((monodromyAt A hA T hper (-τ)).toLinearEquiv.symm : Module.End ℝ E) := by
  apply LinearMap.ext; intro x; exact DFunLike.congr_fun (monodromyAt_timeReverse hA hper τ) x

private lemma rev_coe_symm (τ : AddCircle T) :
    (monodromyAt (timeReverse A) (locallyIntegrable_timeReverse hA) T
      (periodic_timeReverse hper) τ : E →L[ℝ] E) =
      ((monodromyAt A hA T hper (-τ)).symm : E →L[ℝ] E) := by
  ext x; exact congrArg (· x) (monodromyAt_timeReverse hA hper τ)

theorem stableFiber_timeReverse (τ : AddCircle T) :
    stableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = unstableFiber A hA T hper (-τ) := by
  rw [stableFiber_def, unstableFiber_def, rev_toEnd, stableSubspace_symm]
theorem unstableFiber_timeReverse (τ : AddCircle T) :
    unstableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = stableFiber A hA T hper (-τ) := by
  rw [unstableFiber_def, stableFiber_def, rev_toEnd, unstableSubspace_symm]
theorem centerFiber_timeReverse (τ : AddCircle T) :
    centerFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = centerFiber A hA T hper (-τ) := by
  rw [centerFiber_def, centerFiber_def, rev_toEnd, centerSubspace_symm]
theorem centerStableFiber_timeReverse (τ : AddCircle T) :
    centerStableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T
        (periodic_timeReverse hper) τ = centerUnstableFiber A hA T hper (-τ) := by
  rw [← stableFiber_sup_centerFiber, ← centerFiber_sup_unstableFiber,
    stableFiber_timeReverse, centerFiber_timeReverse, sup_comm]
theorem centerUnstableFiber_timeReverse (τ : AddCircle T) :
    centerUnstableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T
        (periodic_timeReverse hper) τ = centerStableFiber A hA T hper (-τ) := by
  rw [← centerFiber_sup_unstableFiber, ← stableFiber_sup_centerFiber,
    centerFiber_timeReverse, unstableFiber_timeReverse, sup_comm]
theorem stableFiber_timeReverse_zero :
    stableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        0 = unstableFiber A hA T hper 0 := by
  simpa only [neg_zero] using stableFiber_timeReverse hA hper 0
theorem unstableFiber_timeReverse_zero :
    unstableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        0 = stableFiber A hA T hper 0 := by
  simpa only [neg_zero] using unstableFiber_timeReverse hA hper 0
theorem stableProjAt_timeReverse (τ : AddCircle T) :
    stableProjAt (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = unstableProjAt A hA T hper (-τ) := by
  rw [stableProjAt_def, unstableProjAt_def, rev_coe_symm]; exact stableProjL_symm _
theorem unstableProjAt_timeReverse (τ : AddCircle T) :
    unstableProjAt (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = stableProjAt A hA T hper (-τ) := by
  rw [unstableProjAt_def, stableProjAt_def, rev_coe_symm]; exact unstableProjL_symm _
theorem centerProjAt_timeReverse (τ : AddCircle T) :
    centerProjAt (timeReverse A) (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
        τ = centerProjAt A hA T hper (-τ) := by
  rw [centerProjAt_def, centerProjAt_def, rev_coe_symm]; exact centerProjL_symm _

end TimeReverse

section UniformBounds

variable (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
  (T : ℝ) [Fact (0 < T)] (hper : Function.Periodic A T)
include A hA T hper

private lemma exists_conj_bounds_monodromyAt :
    ∃ (Φ : AddCircle T → E ≃L[ℝ] E) (R₁ R₂ : ℝ),
      (∀ τ : AddCircle T, (monodromyAt A hA T hper τ : E →L[ℝ] E) =
        (Φ τ).toContinuousLinearMap ∘L (monodromyAt A hA T hper 0 : E →L[ℝ] E) ∘L
          (Φ τ).symm.toContinuousLinearMap) ∧
      (∀ τ : AddCircle T, ‖(Φ τ : E →L[ℝ] E)‖ ≤ R₁) ∧
      (∀ τ : AddCircle T, ‖((Φ τ).symm : E →L[ℝ] E)‖ ≤ R₂) := by
  let Φ : AddCircle T → E ≃L[ℝ] E :=
    fun τ ↦ ODE.l1LinearPropagatorEquiv A hA (AddCircle.equivIco T 0 τ).1 0
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ODE.continuous_l1LinearPropagator_left hA 0).continuousOn (s := Icc 0 T)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ODE.continuous_l1LinearPropagator_right hA 0).continuousOn (s := Icc 0 T)
  refine ⟨Φ, R₁, R₂, fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · let s : ℝ := (AddCircle.equivIco T 0 τ).1
    rw [show monodromyAt A hA T hper τ = monodromyAt A hA T hper (s : AddCircle T) by
        rw [show (s : AddCircle T) = τ from AddCircle.coe_equivIco],
      monodromyAt_eq_conj, monodromyAt_zero]
    simp only [Φ, s, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv,
      ODE.l1LinearPropagatorEquiv_symm]
  · have h := (AddCircle.equivIco T 0 τ).2; simp only [zero_add] at h
    simpa only [Φ, ODE.toContinuousLinearMap_l1LinearPropagatorEquiv] using hR₁ _ ⟨h.1, h.2.le⟩
  · have h := (AddCircle.equivIco T 0 τ).2; simp only [zero_add] at h
    simpa only [Φ, ODE.l1LinearPropagatorEquiv_symm,
      ODE.toContinuousLinearMap_l1LinearPropagatorEquiv] using hR₂ _ ⟨h.1, h.2.le⟩

/-- Uniform exponential contraction bound on `stableFiber` across all phases `τ : AddCircle T`. -/
theorem exists_uniform_contraction_stableFiber :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (τ : AddCircle T) (n : ℕ) (x : E),
      x ∈ stableFiber A hA T hper τ →
      ‖((monodromyAt A hA T hper τ : E →L[ℝ] E) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  obtain ⟨Φ, R₁, R₂, hconj, hR₁, hR₂⟩ := exists_conj_bounds_monodromyAt A hA T hper
  obtain ⟨C, hC, a, ha, hbound⟩ := exists_uniform_norm_pow_le_on_stableSubspace_conj
    (monodromyAt A hA T hper 0 : E →L[ℝ] E) Φ hR₁ hR₂
  refine ⟨C, hC, a, ha, fun τ n x hx ↦ ?_⟩
  have hcoe : (monodromyAt A hA T hper τ : Module.End ℝ E) =
      ((monodromyAt A hA T hper τ : E →L[ℝ] E) : Module.End ℝ E) := by ext; rfl
  rw [stableFiber_def, hcoe, hconj τ] at hx; simpa only [← hconj τ] using hbound τ n x hx

/-- Uniform backward exponential contraction bound on `unstableFiber` across `τ : AddCircle T`. -/
theorem exists_uniform_contraction_unstableFiber_symm :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (τ : AddCircle T) (n : ℕ) (x : E),
      x ∈ unstableFiber A hA T hper τ →
      ‖(((monodromyAt A hA T hper τ).symm : E →L[ℝ] E) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  obtain ⟨C, hC, a, ha, hbound⟩ := exists_uniform_contraction_stableFiber (timeReverse A)
    (locallyIntegrable_timeReverse hA) T (periodic_timeReverse hper)
  refine ⟨C, hC, a, ha, fun τ n x hx ↦ ?_⟩
  have hmem : x ∈ stableFiber (timeReverse A) (locallyIntegrable_timeReverse hA) T
      (periodic_timeReverse hper) (-τ) := by rwa [stableFiber_timeReverse, neg_neg]
  simpa only [rev_coe_symm hA hper (-τ), neg_neg] using hbound (-τ) n x hmem

/-- Uniform forward exponential expansion bound on `unstableFiber` across `τ : AddCircle T`. -/
theorem exists_uniform_expansion_unstableFiber :
    ∃ c > (0 : ℝ), ∃ b > (1 : ℝ), ∀ (τ : AddCircle T) (n : ℕ) (x : E),
      x ∈ unstableFiber A hA T hper τ →
      c * b ^ n * ‖x‖ ≤ ‖((monodromyAt A hA T hper τ : E →L[ℝ] E) ^ n) x‖ := by
  obtain ⟨C, hC, a, ⟨ha0, ha1⟩, hbound⟩ :=
    exists_uniform_contraction_unstableFiber_symm A hA T hper
  refine ⟨C⁻¹, inv_pos.mpr (by linarith), a⁻¹, (one_lt_inv₀ ha0).mpr ha1, fun τ n x hx ↦ ?_⟩
  let e : E ≃L[ℝ] E := monodromyAt A hA T hper τ
  have hpow_mem : ((e : E →L[ℝ] E) ^ n) x ∈ unstableFiber A hA T hper τ := by
    rw [unstableFiber_def, unstableSubspace_def] at hx ⊢
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact mapsTo_modulusSubspace (e : Module.End ℝ E) (1 < ·) ih
  have hcancel (m : ℕ) (y : E) : (((e.symm : E →L[ℝ] E) ^ m) (((e : E →L[ℝ] E) ^ m) y)) = y := by
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change ((e.symm : E →L[ℝ] E) ^ m) (e.symm (e (((e : E →L[ℝ] E) ^ m) y))) = y
      rw [e.symm_apply_apply, ih]
  have h1 := hcancel n x ▸ hbound τ n (((e : E →L[ℝ] E) ^ n) x) hpow_mem
  have hC0 : 0 < C := by linarith
  calc C⁻¹ * a⁻¹ ^ n * ‖x‖ ≤ C⁻¹ * a⁻¹ ^ n * (C * a ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖) := by gcongr
    _ = (C⁻¹ * C) * (a⁻¹ * a) ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖ := by rw [mul_pow]; ring
    _ = ‖((e : E →L[ℝ] E) ^ n) x‖ := by
        rw [inv_mul_cancel₀ hC0.ne', inv_mul_cancel₀ ha0.ne', one_pow, one_mul, one_mul]

/-- Uniform operator-norm bound on all five spectral fiber projections across `τ : AddCircle T`. -/
theorem exists_uniform_norm_proj_le :
    ∃ K > (0 : ℝ), ∀ τ : AddCircle T,
      ‖stableProjAt A hA T hper τ‖ ≤ K ∧ ‖centerProjAt A hA T hper τ‖ ≤ K ∧
      ‖unstableProjAt A hA T hper τ‖ ≤ K ∧ ‖centerStableProjAt A hA T hper τ‖ ≤ K ∧
      ‖centerUnstableProjAt A hA T hper τ‖ ≤ K := by
  obtain ⟨Φ, R₁, R₂, hconj, hR₁, hR₂⟩ := exists_conj_bounds_monodromyAt A hA T hper
  have hP (P : ℝ → Prop) : ∃ K > (0 : ℝ), ∀ τ : AddCircle T,
      ‖modulusProjAt A hA T hper P τ‖ ≤ K := by
    obtain ⟨K, hK, hb⟩ := exists_uniform_norm_modulusProjL_le_conj
      (monodromyAt A hA T hper 0 : E →L[ℝ] E) Φ hR₁ hR₂ P
    exact ⟨K, hK, fun τ ↦ by rw [modulusProjAt_def, hconj τ]; exact hb τ⟩
  obtain ⟨K₁, _, hb₁⟩ := hP (· < 1); obtain ⟨K₂, _, hb₂⟩ := hP (· = 1)
  obtain ⟨K₃, _, hb₃⟩ := hP (1 < ·); obtain ⟨K₄, _, hb₄⟩ := hP (· ≤ 1)
  obtain ⟨K₅, _, hb₅⟩ := hP (1 ≤ ·)
  refine ⟨max K₁ (max K₂ (max K₃ (max K₄ K₅))), by positivity, fun τ ↦
    ⟨(hb₁ τ).trans (le_max_left _ _),
      (hb₂ τ).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb₃ τ).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hb₄ τ).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))),
      (hb₅ τ).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))⟩⟩

end UniformBounds

end SpectralBundles

/-! ### 5. Discontinuous periodic square-wave witness -/

section Witnesses

private lemma mem_realGenEigenspace_of_eigenvector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) {v : E} {μ : ℝ} (hv : M v = μ • v) :
    v ∈ realGenEigenspace (M : Module.End ℝ E) (μ : ℂ) ⊤ := by
  rw [realGenEigenspace_ofReal, Module.End.mem_genEigenspace]
  refine ⟨1, le_top, ?_⟩
  rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact sub_eq_zero.mpr hv

/-- Non-vacuity witness on the discontinuous `2`-periodic square-wave system
`A(t) = w(t) • diag(1, -1)` realizing Floquet exponents `±1/2` and nontrivial stable and unstable
fibers at every phase `τ : AddCircle 2`. -/
theorem squareWave_floquetExponents_witness :
    let w : ℝ → ℝ := {t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ))
    let B₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toLpCLM 2 (Matrix.diagonal ![1, -1])
    let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun t ↦ w t • B₀
    ∃ (hA : LocallyIntegrable A volume) (hper : Function.Periodic A 2),
      have _inst : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
      ¬ Continuous A ∧ (1 / 2 : ℝ) ∈ floquetExponents A hA 2 hper ∧
      (-1 / 2 : ℝ) ∈ floquetExponents A hA 2 hper ∧
      (∀ τ : AddCircle (2 : ℝ), stableFiber A hA 2 hper τ ≠ ⊥) ∧
      (∀ τ : AddCircle (2 : ℝ), unstableFiber A hA 2 hper τ ≠ ⊥) := by
  intro w B₀ A
  obtain ⟨hAnc, hA, hper, hU20, _, _, _⟩ := ODE.l1LinearPropagator_squareWave_two_zero
  have h2pos : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have he₁ : e₁ ≠ 0 := fun h ↦ by
    simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
  let M₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    monodromyAt A hA 2 hper (0 : AddCircle (2 : ℝ))
  have heig₀ : e₀ ∈ realGenEigenspace (M₀ : Module.End ℝ _) (Real.exp 1 : ℂ) ⊤ := by
    refine mem_realGenEigenspace_of_eigenvector M₀ ?_
    change (monodromyAt A hA 2 hper (0 : AddCircle (2 : ℝ))) e₀ = _
    rw [monodromyAt_zero, ODE.l1LinearPropagatorEquiv_apply, hU20]
    ext i; fin_cases i <;> simp [e₀, Matrix.toLpCLM_apply]
  have heig₁ : e₁ ∈ realGenEigenspace (M₀ : Module.End ℝ _) (Real.exp (-1) : ℂ) ⊤ := by
    refine mem_realGenEigenspace_of_eigenvector M₀ ?_
    change (monodromyAt A hA 2 hper (0 : AddCircle (2 : ℝ))) e₁ = _
    rw [monodromyAt_zero, ODE.l1LinearPropagatorEquiv_apply, hU20]
    ext i; fin_cases i <;> simp [e₁, Matrix.toLpCLM_apply]
  have hnorm (c : ℝ) : ‖((Real.exp c : ℝ) : ℂ)‖ = Real.exp c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_pos : (1 / 2 : ℝ) ∈ floquetExponents A hA 2 hper := by
    rw [← floquetSpace_ne_bot_iff (1 / 2) (0 : AddCircle (2 : ℝ)), Submodule.ne_bot_iff]
    refine ⟨e₀, ?_, he₀⟩; rw [floquetSpace_def, show (1 / 2 : ℝ) * 2 = 1 by norm_num]
    exact realGenEigenspace_le_modulusSubspace _ (hnorm 1) ⊤ heig₀
  have hexp_neg : (-1 / 2 : ℝ) ∈ floquetExponents A hA 2 hper := by
    rw [← floquetSpace_ne_bot_iff (-1 / 2) (0 : AddCircle (2 : ℝ)), Submodule.ne_bot_iff]
    refine ⟨e₁, ?_, he₁⟩; rw [floquetSpace_def, show (-1 / 2 : ℝ) * 2 = -1 by norm_num]
    exact realGenEigenspace_le_modulusSubspace _ (hnorm (-1)) ⊤ heig₁
  refine ⟨hA, hper, hAnc, hexp_pos, hexp_neg, fun τ hbot ↦ ?_, fun τ hbot ↦ ?_⟩
  · refine (floquetSpace_ne_bot_iff (-1 / 2) τ).mpr hexp_neg (le_bot_iff.mp ?_)
    rw [← hbot, stableFiber_eq_iSup_floquetSpace]
    exact le_iSup₂_of_le (-1 / 2) hexp_neg (le_iSup_of_le (by norm_num) le_rfl)
  · refine (floquetSpace_ne_bot_iff (1 / 2) τ).mpr hexp_pos (le_bot_iff.mp ?_)
    rw [← hbot, unstableFiber_eq_iSup_floquetSpace]
    exact le_iSup₂_of_le (1 / 2) hexp_pos (le_iSup_of_le (by norm_num) le_rfl)

end Witnesses

end Papers.arxiv_2212_05308
