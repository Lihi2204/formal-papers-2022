module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.EnergyTimeAverages

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Planar Vorticity Calculus and Vorticity Evolution

This module formalizes the two-dimensional (`d = 2`) vorticity calculus, vorticity transport
equation, planar Laplacian–vorticity identity, periodic integration by parts, and cubic vorticity
sign identity of `arXiv:2206.00414v2`:

1. Two-dimensional vorticity calculus and exact vorticity evolution equation
   `(\partial_t + u \cdot \nabla) \omega = \alpha_0 \omega + \mathrm{Re}_\nu^{-1} \Delta \omega -
   \mathrm{Re}_\beta \, \mathrm{curl}(|u|^2 u)` with vanishing vortex stretching.
2. Planar Laplacian–vorticity identity `\Delta u = \nabla^\perp \omega`, periodic integration by
   parts `-\int_{V_2} \omega \, \mathrm{curl}\,F = \int_{V_2} \langle \Delta u, F \rangle`, and
   the favorable cubic sign `-\int_{V_2} \omega \, \mathrm{curl}(|u|^2 u) =
   -\sum_j \int_{V_2} (2 \langle u, \partial_j u \rangle^2 + |u|^2 |\partial_j u|^2) \le 0`.

## Main declarations

* `Papers.arxiv_2206_00414.planarVorticity_gradient_eq_zero`,
  `Papers.arxiv_2206_00414.planarVorticity_laplacian_eq`,
  `Papers.arxiv_2206_00414.planarVorticity_directionalConvection_eq`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_timeDerivVec_eq_rhs`,
  `Papers.arxiv_2206_00414.contDiff_itt_rhs`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_planarVorticity`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.planarVorticity_evolution`.
* `Papers.arxiv_2206_00414.laplacian_two_eq_perp_grad_planarVorticity`,
  `Papers.arxiv_2206_00414.neg_setIntegral_planarVorticity_mul_eq_inner_laplacian`,
  `Papers.arxiv_2206_00414.neg_setIntegral_planarVorticity_mul_cubic_eq`,
  `Papers.arxiv_2206_00414.neg_setIntegral_planarVorticity_mul_cubic_nonpos`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:reg1}`, `\label{reg3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Planar Vorticity Calculus and Vorticity Evolution -/

private lemma differentiableAt_coord {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x := by
  simpa [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

private lemma contDiff_coord {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ n u) (i : Fin d) :
    ContDiff ℝ n (fun y ↦ u y i) := by
  simpa [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu

private lemma planarVorticity_add
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planarVorticity (fun y ↦ u y + v y) x = planarVorticity u x + planarVorticity v x := by
  have hu0 := differentiableAt_coord hu 0
  have hu1 := differentiableAt_coord hu 1
  have hv0 := differentiableAt_coord hv 0
  have hv1 := differentiableAt_coord hv 1
  rw [planarVorticity_apply, planarVorticity_apply, planarVorticity_apply]
  have h0 : (fun y ↦ (u y + v y) 1) = fun y ↦ u y 1 + v y 1 := rfl
  have h1 : (fun y ↦ (u y + v y) 0) = fun y ↦ u y 0 + v y 0 := rfl
  rw [h0, h1, coordPartial_add hu1 hv1 0, coordPartial_add hu0 hv0 1]
  ring

private lemma planarVorticity_sub
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planarVorticity (fun y ↦ u y - v y) x = planarVorticity u x - planarVorticity v x := by
  have hu0 := differentiableAt_coord hu 0
  have hu1 := differentiableAt_coord hu 1
  have hv0 := differentiableAt_coord hv 0
  have hv1 := differentiableAt_coord hv 1
  rw [planarVorticity_apply, planarVorticity_apply, planarVorticity_apply]
  have h0 : (fun y ↦ (u y - v y) 1) = fun y ↦ u y 1 - v y 1 := rfl
  have h1 : (fun y ↦ (u y - v y) 0) = fun y ↦ u y 0 - v y 0 := rfl
  rw [h0, h1, coordPartial_sub hu1 hv1 0, coordPartial_sub hu0 hv0 1]
  ring

private lemma planarVorticity_const_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVorticity (fun y ↦ c • u y) x = c * planarVorticity u x := by
  rw [planarVorticity_apply, planarVorticity_apply]
  have h0 : (fun y ↦ (c • u y) 1) = fun y ↦ c • u y 1 := rfl
  have h1 : (fun y ↦ (c • u y) 0) = fun y ↦ c • u y 0 := rfl
  rw [h0, h1, coordPartial_const_smul, coordPartial_const_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma gradient_apply_fin {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∇ p x j = coordPartial j p x := by
  have hinner : ⟪∇ p x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ∇ p x j := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hinner, inner_gradient_left, coordPartial_apply]

private lemma inner_gradient_eq_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (v x : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, ∇ f x⟫_ℝ = v 0 * coordPartial 0 f x + v 1 * coordPartial 1 f x := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [real_inner_comm, inner_gradient_left]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coordPartial_apply,
    coordPartial_apply]

/-- Curl of a gradient vanishes identically in two dimensions: `\mathrm{curl}(\nabla p) = 0`. -/
theorem planarVorticity_gradient_eq_zero {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : ContDiff ℝ 2 p) (x : EuclideanSpace ℝ (Fin 2)) :
    planarVorticity (∇ p) x = 0 := by
  rw [planarVorticity_apply]
  have h1 : (fun y ↦ ∇ p y 1) = coordPartial 1 p := funext fun y ↦ gradient_apply_fin p y 1
  have h0 : (fun y ↦ ∇ p y 0) = coordPartial 0 p := funext fun y ↦ gradient_apply_fin p y 0
  rw [h1, h0, coordPartial_comm hp 0 1 x, sub_self]

/-- Planar vorticity commutes with the Laplacian for `C^3` vector fields:
`\mathrm{curl}(\Delta u) = \Delta(\mathrm{curl}\, u)`. -/
theorem planarVorticity_laplacian_eq {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 3 u) (x : EuclideanSpace ℝ (Fin 2)) :
    planarVorticity (Δ u) x = Δ (planarVorticity u) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu0_3 : ContDiff ℝ 3 (fun y ↦ u y 0) := contDiff_coord hu 0
  have hu1_3 : ContDiff ℝ 3 (fun y ↦ u y 1) := contDiff_coord hu 1
  have hΔ_comp : ∀ i : Fin 2, (fun y ↦ Δ u y i) =
      fun y ↦ coordPartial 0 (coordPartial 0 (fun z ↦ u z i)) y +
        coordPartial 1 (coordPartial 1 (fun z ↦ u z i)) y := fun i ↦ funext fun y ↦ by
    rw [laplacian_eq_sum_coordPartial hu2 y, Fin.sum_univ_two, PiLp.add_apply]
    have hc : ∀ j : Fin 2, coordPartial j (coordPartial j u) y i =
        coordPartial j (coordPartial j (fun z ↦ u z i)) y := fun j ↦ by
      have hd1 : DifferentiableAt ℝ (coordPartial j u) y :=
        ((hu.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) j).differentiable
          (by simp) y)
      rw [coordPartial_euclidean_apply hd1 j i]
      congr 1
      ext z
      exact coordPartial_euclidean_apply (hu2.differentiable (by simp) z) j i
    rw [hc 0, hc 1]
  have hcd_dd : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2), ContDiff ℝ 3 f →
      ContDiff ℝ 1 (coordPartial j (coordPartial j f)) := fun f j hf ↦
    (hf.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) j).coordPartial
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j
  have hc10 : coordPartial 0 (fun y ↦ coordPartial 0 (coordPartial 0 (fun z ↦ u z 1)) y +
        coordPartial 1 (coordPartial 1 (fun z ↦ u z 1)) y) x =
      coordPartial 0 (coordPartial 0 (coordPartial 0 (fun z ↦ u z 1))) x +
        coordPartial 0 (coordPartial 1 (coordPartial 1 (fun z ↦ u z 1))) x :=
    coordPartial_add ((hcd_dd _ 0 hu1_3).differentiable one_ne_zero x)
      ((hcd_dd _ 1 hu1_3).differentiable one_ne_zero x) 0
  have hc01 : coordPartial 1 (fun y ↦ coordPartial 0 (coordPartial 0 (fun z ↦ u z 0)) y +
        coordPartial 1 (coordPartial 1 (fun z ↦ u z 0)) y) x =
      coordPartial 1 (coordPartial 0 (coordPartial 0 (fun z ↦ u z 0))) x +
        coordPartial 1 (coordPartial 1 (coordPartial 1 (fun z ↦ u z 0))) x :=
    coordPartial_add ((hcd_dd _ 0 hu0_3).differentiable one_ne_zero x)
      ((hcd_dd _ 1 hu0_3).differentiable one_ne_zero x) 1
  have hω_cd : ContDiff ℝ 2 (planarVorticity u) :=
    hu.planarVorticity (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hΔω : Δ (planarVorticity u) x =
      coordPartial 0 (coordPartial 0 (planarVorticity u)) x +
        coordPartial 1 (coordPartial 1 (planarVorticity u)) x := by
    rw [laplacian_eq_sum_coordPartial hω_cd x, Fin.sum_univ_two]
  have hω_d0 : coordPartial 0 (planarVorticity u) =
      fun y ↦ coordPartial 0 (coordPartial 0 (fun z ↦ u z 1)) y -
        coordPartial 0 (coordPartial 1 (fun z ↦ u z 0)) y := funext fun y ↦ by
    rw [planarVorticity_def]
    exact coordPartial_sub
      ((hu1_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 0).differentiable
        (by simp) y)
      ((hu0_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1).differentiable
        (by simp) y) 0
  have hω_d1 : coordPartial 1 (planarVorticity u) =
      fun y ↦ coordPartial 1 (coordPartial 0 (fun z ↦ u z 1)) y -
        coordPartial 1 (coordPartial 1 (fun z ↦ u z 0)) y := funext fun y ↦ by
    rw [planarVorticity_def]
    exact coordPartial_sub
      ((hu1_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 0).differentiable
        (by simp) y)
      ((hu0_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1).differentiable
        (by simp) y) 1
  have hsw1 : coordPartial 0 (coordPartial 1 (coordPartial 1 (fun z ↦ u z 1))) x =
      coordPartial 1 (coordPartial 1 (coordPartial 0 (fun z ↦ u z 1))) x := by
    rw [coordPartial_comm
      (hu1_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1) 0 1 x]
    congr 1
    ext y
    exact coordPartial_comm (hu1_3.of_le (by norm_num)) 0 1 y
  have hsw0 : coordPartial 1 (coordPartial 0 (coordPartial 0 (fun z ↦ u z 0))) x =
      coordPartial 0 (coordPartial 0 (coordPartial 1 (fun z ↦ u z 0))) x := by
    rw [coordPartial_comm
      (hu0_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 0) 1 0 x]
    congr 1
    ext y
    exact coordPartial_comm (hu0_3.of_le (by norm_num)) 1 0 y
  rw [planarVorticity_apply, hΔ_comp 1, hΔ_comp 0, hc10, hc01, hsw1, hsw0, hΔω, hω_d0, hω_d1,
    coordPartial_sub ((hcd_dd _ 0 hu1_3).differentiable one_ne_zero x)
      ((hu0_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1).coordPartial
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) 0 |>.differentiable one_ne_zero x) 0,
    coordPartial_sub
      ((hu1_3.coordPartial (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 0).coordPartial
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) 1 |>.differentiable one_ne_zero x)
      ((hcd_dd _ 1 hu0_3).differentiable one_ne_zero x) 1]
  ring

/-- Vanishing of the 2D vortex-stretching term: for a `C^2` divergence-free planar velocity `u`,
`\mathrm{curl}((u \cdot \nabla) u) = u \cdot \nabla \omega`. -/
theorem planarVorticity_directionalConvection_eq
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 2 u) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVorticity (TauCeti.PDE.directionalConvection u u) x =
      ⟪u x, ∇ (planarVorticity u) x⟫_ℝ := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u y 0
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u y 1
  have hu0_cd : ContDiff ℝ 2 u₀ := contDiff_coord hu 0
  have hu1_cd : ContDiff ℝ 2 u₁ := contDiff_coord hu 1
  have hu0_d : DifferentiableAt ℝ u₀ x := hu0_cd.differentiable (by simp) x
  have hu1_d : DifferentiableAt ℝ u₁ x := hu1_cd.differentiable (by simp) x
  have hd_cd : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f → ∀ j : Fin 2,
      ContDiff ℝ 1 (coordPartial j f) := fun f hf j ↦
    hf.coordPartial (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j
  have hconv_comp : ∀ i : Fin 2,
      (fun y ↦ TauCeti.PDE.directionalConvection u u y i) = fun y ↦
        u₀ y * coordPartial 0 (fun z ↦ u z i) y + u₁ y * coordPartial 1 (fun z ↦ u z i) y :=
    fun i ↦ funext fun y ↦ by
      have hu_exp : u y = u₀ y • EuclideanSpace.single 0 (1 : ℝ) +
          u₁ y • EuclideanSpace.single 1 (1 : ℝ) := by
        ext k
        fin_cases k <;> simp [u₀, u₁, EuclideanSpace.single]
      rw [TauCeti.PDE.directionalConvection_apply]
      conv_lhs => rw [hu_exp]
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, ← coordPartial_apply, ← coordPartial_apply,
        coordPartial_euclidean_apply (hu.differentiable (by simp) y) 0 i,
        coordPartial_euclidean_apply (hu.differentiable (by simp) y) 1 i]
  have h01_d : DifferentiableAt ℝ (coordPartial 0 u₁) x :=
    (hd_cd u₁ hu1_cd 0).differentiable one_ne_zero x
  have h11_d : DifferentiableAt ℝ (coordPartial 1 u₁) x :=
    (hd_cd u₁ hu1_cd 1).differentiable one_ne_zero x
  have h00_d : DifferentiableAt ℝ (coordPartial 0 u₀) x :=
    (hd_cd u₀ hu0_cd 0).differentiable one_ne_zero x
  have h10_d : DifferentiableAt ℝ (coordPartial 1 u₀) x :=
    (hd_cd u₀ hu0_cd 1).differentiable one_ne_zero x
  have hp01 : DifferentiableAt ℝ (fun y ↦ u₀ y * coordPartial 0 u₁ y) x := hu0_d.mul h01_d
  have hp11 : DifferentiableAt ℝ (fun y ↦ u₁ y * coordPartial 1 u₁ y) x := hu1_d.mul h11_d
  have hp00 : DifferentiableAt ℝ (fun y ↦ u₀ y * coordPartial 0 u₀ y) x := hu0_d.mul h00_d
  have hp10 : DifferentiableAt ℝ (fun y ↦ u₁ y * coordPartial 1 u₀ y) x := hu1_d.mul h10_d
  have hlhs : planarVorticity (TauCeti.PDE.directionalConvection u u) x =
      (u₀ x * (coordPartial 0 (coordPartial 0 u₁) x - coordPartial 0 (coordPartial 1 u₀) x) +
        u₁ x * (coordPartial 1 (coordPartial 0 u₁) x - coordPartial 1 (coordPartial 1 u₀) x)) +
      (coordPartial 0 u₁ x - coordPartial 1 u₀ x) *
        (coordPartial 0 u₀ x + coordPartial 1 u₁ x) := by
    rw [planarVorticity_apply, hconv_comp 1, hconv_comp 0]
    change coordPartial 0 (fun y ↦ u₀ y * coordPartial 0 u₁ y + u₁ y * coordPartial 1 u₁ y) x -
        coordPartial 1 (fun y ↦ u₀ y * coordPartial 0 u₀ y + u₁ y * coordPartial 1 u₀ y) x = _
    rw [coordPartial_add hp01 hp11 0, coordPartial_add hp00 hp10 1,
      coordPartial_mul hu0_d h01_d 0, coordPartial_mul hu1_d h11_d 0,
      coordPartial_mul hu0_d h00_d 1, coordPartial_mul hu1_d h10_d 1,
      coordPartial_comm hu0_cd 0 1 x, coordPartial_comm hu1_cd 1 0 x]
    ring
  have hdivx : coordPartial 0 u₀ x + coordPartial 1 u₁ x = 0 := by
    have h := hdiv x
    rwa [pointwiseDiv_eq_sum_coordPartial (hu.differentiable (by simp) x), Fin.sum_univ_two] at h
  have hω0 : coordPartial 0 (planarVorticity u) x =
      coordPartial 0 (coordPartial 0 u₁) x - coordPartial 0 (coordPartial 1 u₀) x := by
    rw [planarVorticity_def]
    exact coordPartial_sub h01_d h10_d 0
  have hω1 : coordPartial 1 (planarVorticity u) x =
      coordPartial 1 (coordPartial 0 u₁) x - coordPartial 1 (coordPartial 1 u₀) x := by
    rw [planarVorticity_def]
    exact coordPartial_sub h01_d h10_d 1
  rw [hlhs, hdivx, mul_zero, add_zero, ← hω0, ← hω1, inner_gradient_eq_two]

/-- Pointwise time-derivative expression solved by `\partial_t u(t)` along a smooth periodic
dimensionless ITT solution. -/
theorem isPeriodicITTSolutionOn_timeDerivVec_eq_rhs {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    timeDerivVec u t = fun y ↦
      P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y - P.Re_β • (‖u t y‖ ^ 2 • u t y) -
        TauCeti.PDE.directionalConvection (u t) (u t) y - ∇ (p t) y := funext fun y ↦ by
  have hpde := hsol.pde t ht y
  calc timeDerivVec u t y
      = (timeDerivVec u t y + TauCeti.PDE.directionalConvection (u t) (u t) y + ∇ (p t) y) -
          TauCeti.PDE.directionalConvection (u t) (u t) y - ∇ (p t) y := by abel
    _ = P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y - P.Re_β • (‖u t y‖ ^ 2 • u t y) -
          TauCeti.PDE.directionalConvection (u t) (u t) y - ∇ (p t) y := by rw [hpde]

/-- Smoothness (`C^\infty`) of the dimensionless ITT momentum right-hand side for `C^\infty`
velocity and pressure fields. -/
theorem contDiff_itt_rhs {d : ℕ} (P : DimensionlessITT)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun y ↦
      P.α₀ • u y + P.Re_ν⁻¹ • Δ u y - P.Re_β • (‖u y‖ ^ 2 • u y) -
        TauCeti.PDE.directionalConvection u u y - ∇ p y) := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ P.α₀ • u y) := hu.const_smul P.α₀
  have h2 : ContDiff ℝ ∞ (fun y ↦ P.Re_ν⁻¹ • Δ u y) :=
    (hu.laplacian (by simp)).const_smul P.Re_ν⁻¹
  have h3 : ContDiff ℝ ∞ (fun y ↦ P.Re_β • (‖u y‖ ^ 2 • u y)) := by
    have heq : (fun y ↦ P.Re_β • (‖u y‖ ^ 2 • u y)) =
        fun y ↦ P.Re_β • (⟪u y, u y⟫_ℝ • u y) :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact ((hu.inner ℝ hu).smul hu).const_smul P.Re_β
  have h4 : ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection u u) := by
    have heq : TauCeti.PDE.directionalConvection u u = fun y ↦ fderiv ℝ u y (u y) :=
      funext fun y ↦ TauCeti.PDE.directionalConvection_apply u u y
    rw [heq]
    exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply hu
  have h5 : ContDiff ℝ ∞ (∇ p) := hp.gradient_right (m := ∞) (by simp)
  exact (((h1.add h2).sub h3).sub h4).sub h5

/-- Time derivative of planar scalar vorticity along a smooth periodic 2D ITT solution on open
`U`: `\partial_t \omega(t, x) = \mathrm{curl}(\partial_t u(t))(x)`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_planarVorticity {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ planarVorticity (u τ) x)
      (planarVorticity (timeDerivVec u t) x) t := by
  let α₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let α₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hdt0 := (hsol.u_time_diff 1 α₀).2 t ht x
  have hdt1 := (hsol.u_time_diff 1 α₁).2 t ht x
  have hdiff_sub : HasDerivAt
      (fun τ ↦ multiPartialDeriv α₀ (u τ) x 1 - multiPartialDeriv α₁ (u τ) x 0)
      (multiPartialDeriv α₀ (timeDerivVec u t) x 1 -
        multiPartialDeriv α₁ (timeDerivVec u t) x 0) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hdt0).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hdt1)
  have hev : (fun τ ↦ planarVorticity (u τ) x) =ᶠ[𝓝 t]
      fun τ ↦ multiPartialDeriv α₀ (u τ) x 1 - multiPartialDeriv α₁ (u τ) x 0 := by
    filter_upwards [hU.mem_nhds ht] with τ hτ
    have hdτ : DifferentiableAt ℝ (u τ) x :=
      (hsol.u_spatial_smooth τ hτ).differentiable (by simp) x
    rw [planarVorticity_apply, ← coordPartial_euclidean_apply hdτ 0 1,
      ← coordPartial_euclidean_apply hdτ 1 0]
    rfl
  have hdt_cd : ContDiff ℝ ∞ (timeDerivVec u t) := by
    rw [isPeriodicITTSolutionOn_timeDerivVec_eq_rhs hsol ht]
    exact contDiff_itt_rhs P (hsol.u_spatial_smooth t ht) (hsol.p_spatial_smooth t ht)
  have hrhs_eq : multiPartialDeriv α₀ (timeDerivVec u t) x 1 -
      multiPartialDeriv α₁ (timeDerivVec u t) x 0 =
      planarVorticity (timeDerivVec u t) x := by
    have hdt_diff : DifferentiableAt ℝ (timeDerivVec u t) x :=
      hdt_cd.differentiable (by simp) x
    rw [planarVorticity_apply, ← coordPartial_euclidean_apply hdt_diff 0 1,
      ← coordPartial_euclidean_apply hdt_diff 1 0]
    rfl
  rw [hrhs_eq] at hdiff_sub
  exact hdiff_sub.congr_of_eventuallyEq hev

/-- Two-dimensional vorticity transport equation along a smooth periodic ITT solution:
`\partial_t \omega + u \cdot \nabla \omega = \alpha_0 \omega + \mathrm{Re}_\nu^{-1} \Delta \omega -
\mathrm{Re}_\beta \, \mathrm{curl}(|u|^2 u)`. -/
theorem IsPeriodicITTSolutionOn.planarVorticity_evolution {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U)
    (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun τ ↦ planarVorticity (u τ) x) t + ⟪u t x, ∇ (planarVorticity (u t)) x⟫_ℝ =
      P.α₀ * planarVorticity (u t) x + P.Re_ν⁻¹ * Δ (planarVorticity (u t)) x -
        P.Re_β * planarVorticity (fun y ↦ ‖u t y‖ ^ 2 • u t y) x := by
  have hu_cd := hsol.u_spatial_smooth t ht
  have hp_cd := hsol.p_spatial_smooth t ht
  have h1_cd : ContDiff ℝ ∞ (fun y ↦ P.α₀ • u t y) := hu_cd.const_smul P.α₀
  have h2_cd : ContDiff ℝ ∞ (fun y ↦ P.Re_ν⁻¹ • Δ (u t) y) :=
    (hu_cd.laplacian (by simp)).const_smul P.Re_ν⁻¹
  have h3_cd : ContDiff ℝ ∞ (fun y ↦ P.Re_β • (‖u t y‖ ^ 2 • u t y)) := by
    have heq : (fun y ↦ P.Re_β • (‖u t y‖ ^ 2 • u t y)) =
        fun y ↦ P.Re_β • (⟪u t y, u t y⟫_ℝ • u t y) :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact ((hu_cd.inner ℝ hu_cd).smul hu_cd).const_smul P.Re_β
  have h4_cd : ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection (u t) (u t)) := by
    have heq : TauCeti.PDE.directionalConvection (u t) (u t) =
        fun y ↦ fderiv ℝ (u t) y (u t y) :=
      funext fun y ↦ TauCeti.PDE.directionalConvection_apply (u t) (u t) y
    rw [heq]
    exact (hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply hu_cd
  have h5_cd : ContDiff ℝ ∞ (∇ (p t)) := hp_cd.gradient_right (m := ∞) (by simp)
  rw [(hsol.hasDerivAt_planarVorticity hU ht x).deriv,
    isPeriodicITTSolutionOn_timeDerivVec_eq_rhs hsol ht,
    planarVorticity_sub ((((h1_cd.add h2_cd).sub h3_cd).sub h4_cd).differentiable (by simp) x)
      (h5_cd.differentiable (by simp) x),
    planarVorticity_sub (((h1_cd.add h2_cd).sub h3_cd).differentiable (by simp) x)
      (h4_cd.differentiable (by simp) x),
    planarVorticity_sub ((h1_cd.add h2_cd).differentiable (by simp) x)
      (h3_cd.differentiable (by simp) x),
    planarVorticity_add (h1_cd.differentiable (by simp) x) (h2_cd.differentiable (by simp) x),
    planarVorticity_const_smul, planarVorticity_const_smul, planarVorticity_const_smul,
    planarVorticity_laplacian_eq (hu_cd.of_le (by norm_num)) x,
    planarVorticity_directionalConvection_eq (hu_cd.of_le (by norm_num)) (hsol.div_free t ht) x,
    planarVorticity_gradient_eq_zero (hp_cd.of_le (by norm_num)) x]
  ring

/-! ### 2. Planar Laplacian–Vorticity Identity and Cubic Sign -/

/-- For a `C^2` divergence-free planar vector field `u`, the vector Laplacian equals the
skew-gradient of scalar vorticity: `\Delta u = (-\partial_1 \omega, \partial_0 \omega)`. -/
theorem laplacian_two_eq_perp_grad_planarVorticity
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_cd : ContDiff ℝ 2 u) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ u x 0 = -coordPartial 1 (planarVorticity u) x ∧
      Δ u x 1 = coordPartial 0 (planarVorticity u) x := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u y 0
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u y 1
  have hu0_cd : ContDiff ℝ 2 u₀ := contDiff_coord hu_cd 0
  have hu1_cd : ContDiff ℝ 2 u₁ := contDiff_coord hu_cd 1
  have h00_cd : ContDiff ℝ 1 (coordPartial 0 u₀) := hu0_cd.coordPartial (by norm_num) 0
  have h10_cd : ContDiff ℝ 1 (coordPartial 1 u₀) := hu0_cd.coordPartial (by norm_num) 1
  have h01_cd : ContDiff ℝ 1 (coordPartial 0 u₁) := hu1_cd.coordPartial (by norm_num) 0
  have h11_cd : ContDiff ℝ 1 (coordPartial 1 u₁) := hu1_cd.coordPartial (by norm_num) 1
  have hdiv_sum : (fun y ↦ coordPartial 0 u₀ y + coordPartial 1 u₁ y) = 0 := funext fun y ↦ by
    have h := hdiv y
    rwa [pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable (by simp) y),
      Fin.sum_univ_two] at h
  have hdiv_d0 : coordPartial 0 (coordPartial 0 u₀) x + coordPartial 0 (coordPartial 1 u₁) x =
      0 := by
    rw [← coordPartial_add (h00_cd.differentiable one_ne_zero x)
      (h11_cd.differentiable one_ne_zero x) 0, hdiv_sum, coordPartial_zero, Pi.zero_apply]
  have hdiv_d1 : coordPartial 1 (coordPartial 0 u₀) x + coordPartial 1 (coordPartial 1 u₁) x =
      0 := by
    rw [← coordPartial_add (h00_cd.differentiable one_ne_zero x)
      (h11_cd.differentiable one_ne_zero x) 1, hdiv_sum, coordPartial_zero, Pi.zero_apply]
  have hΔ_comp : ∀ i : Fin 2, Δ u x i =
      coordPartial 0 (coordPartial 0 (fun z ↦ u z i)) x +
        coordPartial 1 (coordPartial 1 (fun z ↦ u z i)) x := fun i ↦ by
    rw [laplacian_eq_sum_coordPartial hu_cd x, Fin.sum_univ_two, PiLp.add_apply]
    have hc : ∀ j : Fin 2, coordPartial j (coordPartial j u) x i =
        coordPartial j (coordPartial j (fun z ↦ u z i)) x := fun j ↦ by
      have hd1 : DifferentiableAt ℝ (coordPartial j u) x :=
        (hu_cd.coordPartial (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j).differentiable
          one_ne_zero x
      rw [coordPartial_euclidean_apply hd1 j i]
      congr 1
      ext z
      exact coordPartial_euclidean_apply (hu_cd.differentiable (by simp) z) j i
    rw [hc 0, hc 1]
  have hω_d0 : coordPartial 0 (planarVorticity u) x =
      coordPartial 0 (coordPartial 0 u₁) x - coordPartial 0 (coordPartial 1 u₀) x := by
    rw [planarVorticity_def]
    exact coordPartial_sub (h01_cd.differentiable one_ne_zero x)
      (h10_cd.differentiable one_ne_zero x) 0
  have hω_d1 : coordPartial 1 (planarVorticity u) x =
      coordPartial 1 (coordPartial 0 u₁) x - coordPartial 1 (coordPartial 1 u₀) x := by
    rw [planarVorticity_def]
    exact coordPartial_sub (h01_cd.differentiable one_ne_zero x)
      (h10_cd.differentiable one_ne_zero x) 1
  have hcomm0 := coordPartial_comm hu0_cd 0 1 x
  have hcomm1 := coordPartial_comm hu1_cd 0 1 x
  constructor
  · rw [hΔ_comp 0, hω_d1]
    change coordPartial 0 (coordPartial 0 u₀) x + coordPartial 1 (coordPartial 1 u₀) x = _
    linarith
  · rw [hΔ_comp 1, hω_d0]
    change coordPartial 0 (coordPartial 0 u₁) x + coordPartial 1 (coordPartial 1 u₁) x = _
    linarith

/-- Periodic integration by parts in `2d`:
`-\int_{V_2} \omega(u)\,\mathrm{curl}(F) = \int_{V_2} \langle \Delta u, F \rangle`
for spatially `1`-periodic `u \in C^2` (`\mathrm{div}\, u = 0`) and `F \in C^1`. -/
theorem neg_setIntegral_planarVorticity_mul_eq_inner_laplacian
    {u F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hF_per : IsSpatiallyPeriodic 1 F)
    (hu_cd : ContDiff ℝ 2 u) (hF_cd : ContDiff ℝ 1 F)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 2, planarVorticity u x * planarVorticity F x =
      ∫ x in unitPeriodicBox 2, ⟪Δ u x, F x⟫_ℝ := by
  have hω_per : IsSpatiallyPeriodic 1 (planarVorticity u) := hu_per.planarVorticity
  have hω_cd : ContDiff ℝ 1 (planarVorticity u) := hu_cd.planarVorticity (by norm_num)
  have hF0_per : IsSpatiallyPeriodic 1 (fun y ↦ F y 0) := hF_per.comp (fun v ↦ v 0)
  have hF1_per : IsSpatiallyPeriodic 1 (fun y ↦ F y 1) := hF_per.comp (fun v ↦ v 1)
  have hF0_cd : ContDiff ℝ 1 (fun y ↦ F y 0) := contDiff_coord hF_cd 0
  have hF1_cd : ContDiff ℝ 1 (fun y ↦ F y 1) := contDiff_coord hF_cd 1
  have hibp0 := setIntegral_coordPartial_mul_periodicBox zero_lt_one hω_per hF1_per hω_cd hF1_cd 0
  have hibp1 := setIntegral_coordPartial_mul_periodicBox zero_lt_one hω_per hF0_per hω_cd hF0_cd 1
  rw [periodicBox_one] at hibp0 hibp1
  have hi_a : IntegrableOn (fun x ↦ planarVorticity u x * coordPartial 0 (fun y ↦ F y 1) x)
      (unitPeriodicBox 2) volume :=
    (hω_cd.continuous.mul (hF1_cd.coordPartial (m := 0) (by simp) 0).continuous).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hi_b : IntegrableOn (fun x ↦ planarVorticity u x * coordPartial 1 (fun y ↦ F y 0) x)
      (unitPeriodicBox 2) volume :=
    (hω_cd.continuous.mul (hF0_cd.coordPartial (m := 0) (by simp) 1).continuous).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hi_c : IntegrableOn (fun x ↦ coordPartial 0 (planarVorticity u) x * F x 1)
      (unitPeriodicBox 2) volume :=
    ((hω_cd.coordPartial (m := 0) (by simp) 0).continuous.mul hF1_cd.continuous).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hi_d : IntegrableOn (fun x ↦ coordPartial 1 (planarVorticity u) x * F x 0)
      (unitPeriodicBox 2) volume :=
    ((hω_cd.coordPartial (m := 0) (by simp) 1).continuous.mul hF0_cd.continuous).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hlhs : ∫ x in unitPeriodicBox 2, planarVorticity u x * planarVorticity F x =
      (∫ x in unitPeriodicBox 2, planarVorticity u x * coordPartial 0 (fun y ↦ F y 1) x) -
        (∫ x in unitPeriodicBox 2, planarVorticity u x * coordPartial 1 (fun y ↦ F y 0) x) := by
    have hpt : (fun x ↦ planarVorticity u x * planarVorticity F x) =
        fun x ↦ planarVorticity u x * coordPartial 0 (fun y ↦ F y 1) x -
          planarVorticity u x * coordPartial 1 (fun y ↦ F y 0) x := funext fun x ↦ by
      rw [planarVorticity_apply, planarVorticity_apply]; ring
    rw [hpt, integral_sub hi_a hi_b]
  have hrhs : ∫ x in unitPeriodicBox 2, ⟪Δ u x, F x⟫_ℝ =
      (∫ x in unitPeriodicBox 2, coordPartial 0 (planarVorticity u) x * F x 1) -
        (∫ x in unitPeriodicBox 2, coordPartial 1 (planarVorticity u) x * F x 0) := by
    have hpt : (fun x ↦ ⟪Δ u x, F x⟫_ℝ) =
        fun x ↦ coordPartial 0 (planarVorticity u) x * F x 1 -
          coordPartial 1 (planarVorticity u) x * F x 0 := funext fun x ↦ by
      have hperp := laplacian_two_eq_perp_grad_planarVorticity hu_cd hdiv x
      rw [PiLp.inner_apply, Fin.sum_univ_two, hperp.1, hperp.2]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hpt, integral_sub hi_c hi_d]
  linarith [hlhs, hrhs, hibp0, hibp1]

/-- Exact negative-definite identity for the cubic saturation vorticity pairing in 2D:
`-\int_{V_2} \omega(u)\,\mathrm{curl}(|u|^2 u) = -\sum_{j=0}^1 \int_{V_2} (2\langle u,
\partial_j u\rangle^2 + |u|^2 |\partial_j u|^2)`. -/
theorem neg_setIntegral_planarVorticity_mul_cubic_eq
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 2,
        planarVorticity u x * planarVorticity (fun y ↦ ‖u y‖ ^ 2 • u y) x =
      -∑ j : Fin 2, ∫ x in unitPeriodicBox 2,
        (2 * ⟪u x, coordPartial j u x⟫_ℝ ^ 2 + ‖u x‖ ^ 2 * ‖coordPartial j u x‖ ^ 2) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ ‖u y‖ ^ 2 • u y
  have hF_per : IsSpatiallyPeriodic 1 F := fun x j ↦ by
    dsimp only [F]
    rw [hu_per x j]
  have hF_cd : ContDiff ℝ 2 F := by
    have heq : F = fun y ↦ ⟪u y, u y⟫_ℝ • u y := funext fun y ↦ by
      dsimp only [F]; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (hu_cd.inner ℝ hu_cd).smul hu_cd
  have hstep1 := neg_setIntegral_planarVorticity_mul_eq_inner_laplacian
    hu_per hF_per hu_cd (hF_cd.of_le one_le_two) hdiv
  have hΔ_exp : (fun x ↦ ⟪Δ u x, F x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 2, ⟪coordPartial j (coordPartial j u) x, F x⟫_ℝ := funext fun x ↦ by
    rw [laplacian_eq_sum_coordPartial hu_cd x, sum_inner]
  have hint_j : ∀ j : Fin 2,
      IntegrableOn (fun x ↦ ⟪coordPartial j (coordPartial j u) x, F x⟫_ℝ)
        (unitPeriodicBox 2) volume := fun j ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := hu_cd.coordPartial (by norm_num) j
    have hcd2 : ContDiff ℝ 0 (coordPartial j (coordPartial j u)) :=
      hcd1.coordPartial (m := 0) (by simp) j
    exact (hcd2.continuous.inner hF_cd.continuous).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 2)
  have hF_deriv : ∀ j : Fin 2, ∀ x,
      coordPartial j F x = (2 * ⟪u x, coordPartial j u x⟫_ℝ) • u x +
        ‖u x‖ ^ 2 • coordPartial j u x := fun j x ↦ by
    have hu_d : DifferentiableAt ℝ u x := hu_cd.differentiable (by simp) x
    have hnsq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq (u y)).symm
    have hnsq_d : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
      rw [hnsq_eq]
      exact (hu_cd.inner ℝ hu_cd).differentiable (by simp) x
    have hnsq_p : coordPartial j (fun y ↦ ‖u y‖ ^ 2) x = 2 * ⟪u x, coordPartial j u x⟫_ℝ := by
      rw [hnsq_eq, coordPartial_inner hu_d hu_d j, real_inner_comm (coordPartial j u x) (u x)]
      ring
    change coordPartial j (fun y ↦ ‖u y‖ ^ 2 • u y) x = _
    rw [coordPartial_smul hnsq_d hu_d j, hnsq_p]
  have hibp_j : ∀ j : Fin 2,
      ∫ x in unitPeriodicBox 2, ⟪coordPartial j (coordPartial j u) x, F x⟫_ℝ =
        -∫ x in unitPeriodicBox 2,
          (2 * ⟪u x, coordPartial j u x⟫_ℝ ^ 2 +
            ‖u x‖ ^ 2 * ‖coordPartial j u x‖ ^ 2) := fun j ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := hu_cd.coordPartial (by norm_num) j
    have h := setIntegral_inner_coordPartial_periodicBox zero_lt_one
      (hu_per.coordPartial j) hF_per hcd1 (hF_cd.of_le one_le_two) j
    rw [periodicBox_one] at h
    rw [h]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ ?_
    rw [hF_deriv j x, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (coordPartial j u x) (u x)]
    ring
  rw [hstep1, hΔ_exp, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  simp_rw [hibp_j, Finset.sum_neg_distrib]

/-- Non-positivity of the 2D cubic vorticity integral:
`-\int_{V_2} \omega(u)\,\mathrm{curl}(|u|^2 u) \le 0` for `C^2` periodic divergence-free `u`. -/
theorem neg_setIntegral_planarVorticity_mul_cubic_nonpos
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 2,
        planarVorticity u x * planarVorticity (fun y ↦ ‖u y‖ ^ 2 • u y) x ≤ 0 := by
  rw [neg_setIntegral_planarVorticity_mul_cubic_eq hu_per hu_cd hdiv, neg_nonpos]
  refine Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg (measurableSet_unitPeriodicBox 2)
    fun x _ ↦ by positivity

end Papers.arxiv_2206_00414

end
