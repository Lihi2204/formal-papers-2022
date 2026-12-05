/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderSpaces
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniqueness and Symmetry Inheritance for the Linearized Oblique-Derivative Problem

This module proves uniqueness in $C^1_N(\overline{B}) \cap C^2(B)$ for the linearized
oblique-derivative problem on the unit ball with equatorial Dirichlet condition ($N \ge 2$),
together with reflection and axial-symmetry inheritance of solutions from the boundary data.

Because functions in `MemC1LastClosedBall` ($C^1_N(\overline{B})$) need only admit a continuous
vertical directional derivative $\partial_{x_N} v$ up to $\partial B$ rather than a full Fréchet
derivative on $\partial B$, the boundary Hopf step at a non-equatorial sphere maximum $x_0$ is
established via an annular Gaussian barrier on the interior touching ball centered at
$\frac{1}{2} x_0$, read along $s \mapsto x_0 - s e_N$ via the one-dimensional mean value theorem.

## Main declarations

* `Papers.arxiv_2212_00413.eq_zero_of_isObliqueEquatorSolution_zero`,
  `Papers.arxiv_2212_00413.oblique_equator_unique`,
  `Papers.arxiv_2212_00413.oblique_equator_unique_of_three_le`.
* `Papers.arxiv_2212_00413.isObliqueEquatorSolution_comp_reflectLast`,
  `Papers.arxiv_2212_00413.isOddLast_of_isObliqueEquatorSolution`,
  `Papers.arxiv_2212_00413.isObliqueEquatorSolution_comp_liftEquatorialLIE`,
  `Papers.arxiv_2212_00413.isAxiallySymmetric_of_isObliqueEquatorSolution`,
  `Papers.arxiv_2212_00413.isAxiallySymmetric_of_isObliqueEquatorSolution_const`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 2.1
 (lines 404–428) and Section 4 symmetry deductions (lines 1445–1450 and
1677–1682).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Laplacian RealInnerProductSpace

variable {N : ℕ}

/-! ### Linearity and Isometric Covariance of $C^1_N(\overline{B})$ -/

/-- For $v \in C^1_N(\overline{B})$ and $x \in B$, $t \mapsto v(x + t e_N)$ has derivative
`partialLastClosedBall hN v x` at $0$. -/
theorem hasDerivAt_add_smul_eLast_zero (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    HasDerivAt (fun t : ℝ ↦ v (x + t • eLast hN)) (partialLastClosedBall hN v x) 0 := by
  obtain ⟨_, hdiff, _⟩ := (memC1LastClosedBall_def hN v).mp hv
  rw [partialLastClosedBall_of_mem_ball hN v hx]
  exact (hdiff x hx).hasDerivAt

/-- For $v \in C^1_N(\overline{B})$ and $x_0 - \tau e_N \in B$, $t \mapsto v(x_0 - t e_N)$ has
derivative $-\partial_{x_N} v(x_0 - \tau e_N)$ at $\tau$. -/
theorem hasDerivAt_sub_smul_eLast (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v) {x₀ : EuclideanSpace ℝ (Fin N)} {τ : ℝ}
    (hτ : x₀ - τ • eLast hN ∈ Metric.ball 0 1) :
    HasDerivAt (fun t : ℝ ↦ v (x₀ - t • eLast hN))
      (-partialLastClosedBall hN v (x₀ - τ • eLast hN)) τ := by
  have h0 := hasDerivAt_add_smul_eLast_zero hN hv hτ
  have hlin : HasDerivAt (fun t : ℝ ↦ τ - t) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub τ
  have hcomp := h0.comp_of_eq τ hlin (sub_self τ).symm
  have hfun : (fun t : ℝ ↦ v (x₀ - t • eLast hN)) =
      (fun s : ℝ ↦ v ((x₀ - τ • eLast hN) + s • eLast hN)) ∘ (fun t : ℝ ↦ τ - t) := by
    funext t; dsimp only [Function.comp_apply]; congr 1; rw [sub_smul]; abel
  rw [hfun]; simpa using hcomp

private theorem memC1LastClosedBall_of_hasDerivAt (hN : 1 ≤ N)
    {w g : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContinuousOn w (Metric.closedBall 0 1))
    (hg : ContinuousOn g (Metric.closedBall 0 1))
    (hhd : ∀ x ∈ Metric.ball 0 1, HasDerivAt (fun t : ℝ ↦ w (x + t • eLast hN)) (g x) 0) :
    MemC1LastClosedBall hN w ∧
      Set.EqOn (partialLastClosedBall hN w) g (Metric.closedBall 0 1) := by
  refine ⟨(memC1LastClosedBall_def hN w).mpr
    ⟨hw, fun x hx ↦ (hhd x hx).differentiableAt, g, hg, fun x hx ↦ (hhd x hx).deriv⟩, ?_⟩
  rw [partialLastClosedBall_def]
  exact eqOn_closedBallExt_of_continuousOn hg fun x hx ↦ ((hhd x hx).deriv).symm

/-- Negation preserves `MemC1LastClosedBall` and negates `partialLastClosedBall` on
$\overline{B}$. -/
theorem memC1LastClosedBall_neg (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v) :
    MemC1LastClosedBall hN (-v) ∧
      Set.EqOn (partialLastClosedBall hN (-v))
        (fun x ↦ -partialLastClosedBall hN v x) (Metric.closedBall 0 1) :=
  memC1LastClosedBall_of_hasDerivAt hN (((memC1LastClosedBall_def hN v).mp hv).1.neg)
    (continuousOn_partialLastClosedBall hN hv).neg
    fun _ hx ↦ (hasDerivAt_add_smul_eLast_zero hN hv hx).neg

/-- Subtraction preserves `MemC1LastClosedBall` and subtracts `partialLastClosedBall` on
$\overline{B}$. -/
theorem memC1LastClosedBall_sub (hN : 1 ≤ N) {v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv₁ : MemC1LastClosedBall hN v₁) (hv₂ : MemC1LastClosedBall hN v₂) :
    MemC1LastClosedBall hN (v₁ - v₂) ∧
      Set.EqOn (partialLastClosedBall hN (v₁ - v₂))
        (fun x ↦ partialLastClosedBall hN v₁ x - partialLastClosedBall hN v₂ x)
        (Metric.closedBall 0 1) :=
  memC1LastClosedBall_of_hasDerivAt hN
    (((memC1LastClosedBall_def hN v₁).mp hv₁).1.sub ((memC1LastClosedBall_def hN v₂).mp hv₂).1)
    ((continuousOn_partialLastClosedBall hN hv₁).sub (continuousOn_partialLastClosedBall hN hv₂))
    fun _ hx ↦ (hasDerivAt_add_smul_eLast_zero hN hv₁ hx).sub
      (hasDerivAt_add_smul_eLast_zero hN hv₂ hx)

/-- Composition with `reflectLast hN` preserves `MemC1LastClosedBall` and negates the reflected
normal-axis derivative. -/
theorem memC1LastClosedBall_comp_reflectLast (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v) :
    MemC1LastClosedBall hN (v ∘ reflectLast hN) ∧
      Set.EqOn (partialLastClosedBall hN (v ∘ reflectLast hN))
        (fun x ↦ -partialLastClosedBall hN v (reflectLast hN x)) (Metric.closedBall 0 1) := by
  have hcb : MapsTo (reflectLast hN) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun _ hx ↦ (reflectLast_mem_closedBall_iff hN).mpr hx
  refine memC1LastClosedBall_of_hasDerivAt hN
    (((memC1LastClosedBall_def hN v).mp hv).1.comp (continuous_reflectLast hN).continuousOn hcb)
    (((continuousOn_partialLastClosedBall hN hv).comp
      (continuous_reflectLast hN).continuousOn hcb).neg) fun x hx ↦ ?_
  have h0 := hasDerivAt_add_smul_eLast_zero hN hv ((reflectLast_mem_ball_iff hN).mpr hx)
  have hcomp := h0.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
  have hfun : (fun t : ℝ ↦ (v ∘ reflectLast hN) (x + t • eLast hN)) =
      (fun s : ℝ ↦ v (reflectLast hN x + s • eLast hN)) ∘ (fun t : ℝ ↦ -t) := by
    funext t; dsimp only [Function.comp_apply]; congr 1
    rw [← reflectLastLIE_apply hN, map_add, map_smul, reflectLastLIE_apply, reflectLastLIE_apply,
      reflectLast_eLast, smul_neg, neg_smul]
  rw [hfun]; simpa using hcomp

/-- Composition with `liftEquatorialLIE hN R` preserves `MemC1LastClosedBall` and commutes with
`partialLastClosedBall` on $\overline{B}$. -/
theorem memC1LastClosedBall_comp_liftEquatorialLIE (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : MemC1LastClosedBall hN v) :
    MemC1LastClosedBall hN (v ∘ liftEquatorialLIE hN R) ∧
      Set.EqOn (partialLastClosedBall hN (v ∘ liftEquatorialLIE hN R))
        (partialLastClosedBall hN v ∘ liftEquatorialLIE hN R) (Metric.closedBall 0 1) := by
  let L := liftEquatorialLIE hN R
  have hL_cb : MapsTo L (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun _ hx ↦ by simpa [mem_closedBall_zero_iff, L.norm_map] using hx
  refine memC1LastClosedBall_of_hasDerivAt hN
    (((memC1LastClosedBall_def hN v).mp hv).1.comp L.continuous.continuousOn hL_cb)
    ((continuousOn_partialLastClosedBall hN hv).comp L.continuous.continuousOn hL_cb) fun x hx ↦ ?_
  have hL_b : L x ∈ Metric.ball 0 1 := by simpa [mem_ball_zero_iff, L.norm_map] using hx
  have hfun : (fun t : ℝ ↦ (v ∘ L) (x + t • eLast hN)) = fun t : ℝ ↦ v (L x + t • eLast hN) := by
    funext t; dsimp only [Function.comp_apply, L]; rw [map_add, map_smul, liftEquatorialLIE_eLast]
  rw [hfun]
  exact hasDerivAt_add_smul_eLast_zero hN hv hL_b

/-! ### Linearity and Reflection Covariance of `IsObliqueEquatorSolution` -/

/-- Replacing $\varphi$ on $\mathcal{S}$ and $\psi$ on $\mathcal{E}$ by pointwise equal functions
preserves `IsObliqueEquatorSolution`. -/
theorem isObliqueEquatorSolution_congr_data (hN : 1 ≤ N)
    {φ₁ φ₂ ψ₁ ψ₂ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution hN φ₁ ψ₁ v)
    (hφ : Set.EqOn φ₁ φ₂ (Metric.sphere 0 1)) (hψ : Set.EqOn ψ₁ ψ₂ (unitEquator hN)) :
    IsObliqueEquatorSolution hN φ₂ ψ₂ v := by
  rw [isObliqueEquatorSolution_def] at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  exact ⟨h1, h2, h3, fun x hx ↦ (h4 x hx).trans (hφ hx), fun x hx ↦ (h5 x hx).trans (hψ hx)⟩

/-- Negation of a solution of the oblique-derivative equator problem solves the negated data
problem. -/
theorem isObliqueEquatorSolution_neg (hN : 1 ≤ N) {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution hN φ ψ v) :
    IsObliqueEquatorSolution hN (-φ) (-ψ) (-v) := by
  rw [isObliqueEquatorSolution_def] at hv ⊢
  obtain ⟨hv_c1, hv_cd2, hv_lap, hv_sph, hv_eq⟩ := hv
  obtain ⟨hneg_c1, hneg_p⟩ := memC1LastClosedBall_neg hN hv_c1
  refine ⟨hneg_c1, hv_cd2.neg, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ by simp [hv_eq x hx]⟩
  · rw [congrFun laplacian_neg x, Pi.neg_apply, hv_lap x hx, neg_zero]
  · rw [hneg_p (sphere_subset_closedBall hx)]; dsimp only; rw [hv_sph x hx, Pi.neg_apply]

/-- The difference of two solutions of the oblique-derivative equator problem solves the problem
with difference boundary data. -/
theorem isObliqueEquatorSolution_sub (hN : 1 ≤ N)
    {φ₁ φ₂ ψ₁ ψ₂ v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv₁ : IsObliqueEquatorSolution hN φ₁ ψ₁ v₁) (hv₂ : IsObliqueEquatorSolution hN φ₂ ψ₂ v₂) :
    IsObliqueEquatorSolution hN (φ₁ - φ₂) (ψ₁ - ψ₂) (v₁ - v₂) := by
  rw [isObliqueEquatorSolution_def] at hv₁ hv₂ ⊢
  obtain ⟨hc1₁, hcd₁, hlap₁, hsph₁, heq₁⟩ := hv₁
  obtain ⟨hc1₂, hcd₂, hlap₂, hsph₂, heq₂⟩ := hv₂
  obtain ⟨hsub_c1, hsub_p⟩ := memC1LastClosedBall_sub hN hc1₁ hc1₂
  refine ⟨hsub_c1, hcd₁.sub hcd₂, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ by simp [heq₁ x hx, heq₂ x hx]⟩
  · rw [(hcd₁.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub
      (hcd₂.contDiffAt (isOpen_ball.mem_nhds hx)), hlap₁ x hx, hlap₂ x hx, sub_self]
  · rw [hsub_p (sphere_subset_closedBall hx)]; dsimp only
    rw [hsph₁ x hx, hsph₂ x hx, Pi.sub_apply]

private theorem contDiffOn_and_laplacian_comp_reflectLast (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd2 : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    (hv_lap : ∀ x ∈ Metric.ball 0 1, Δ v x = 0) :
    ContDiffOn ℝ 2 (v ∘ reflectLast hN) (Metric.ball 0 1) ∧
      ∀ x ∈ Metric.ball 0 1, Δ (v ∘ reflectLast hN) x = 0 := by
  have hfn : v ∘ reflectLast hN = v ∘ ⇑(reflectLastLIE hN) :=
    funext fun z ↦ congrArg v (reflectLastLIE_apply hN z).symm
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [hfn]
    exact hv_cd2.comp (reflectLastLIE hN).contDiff.contDiffOn
      fun y hy ↦ by simpa [reflectLastLIE_apply, reflectLast_mem_ball_iff] using hy
  · rw [hfn, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (reflectLastLIE hN) v) x,
      Function.comp_apply, reflectLastLIE_apply]
    exact hv_lap _ ((reflectLast_mem_ball_iff hN).mpr hx)

/-- If $v$ solves the oblique-derivative equator problem with data $(\varphi, \psi)$, then
$-(v \circ \mathrm{reflectLast})$ solves it with data $(\varphi \circ \mathrm{reflectLast}, -\psi)$.
-/
theorem isObliqueEquatorSolution_comp_reflectLast (hN : 1 ≤ N)
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : IsObliqueEquatorSolution hN φ ψ v) :
    IsObliqueEquatorSolution hN (φ ∘ reflectLast hN) (-ψ) (-(v ∘ reflectLast hN)) := by
  rw [isObliqueEquatorSolution_def] at hv ⊢
  obtain ⟨hv_c1, hv_cd2, hv_lap, hv_sph, hv_eq⟩ := hv
  obtain ⟨hw_c1, hw_p⟩ := memC1LastClosedBall_comp_reflectLast hN hv_c1
  obtain ⟨hneg_c1, hneg_p⟩ := memC1LastClosedBall_neg hN hw_c1
  obtain ⟨hw_cd2, hw_lap⟩ := contDiffOn_and_laplacian_comp_reflectLast hN hv_cd2 hv_lap
  refine ⟨hneg_c1, hw_cd2.neg, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [congrFun laplacian_neg x, Pi.neg_apply, hw_lap x hx, neg_zero]
  · rw [hneg_p (sphere_subset_closedBall hx)]; dsimp only
    rw [hw_p (sphere_subset_closedBall hx)]; dsimp only
    rw [neg_neg, hv_sph _ ((reflectLast_mem_sphere_iff hN).mpr hx), Function.comp_apply]
  · obtain ⟨_, hx0⟩ := (mem_unitEquator_iff hN).mp hx
    simp only [Pi.neg_apply, Function.comp_apply, (reflectLast_eq_self_iff hN).mpr hx0, hv_eq x hx]

/-! ### Oblique Annular Hopf Barrier and Uniqueness -/

private theorem touching_ball_norm_sq_id {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ Metric.sphere 0 1) (y : EuclideanSpace ℝ (Fin N)) :
    ‖y‖ ^ 2 + ‖y - x₀‖ ^ 2 = 2 * ‖y - (1 / 2 : ℝ) • x₀‖ ^ 2 + 1 / 2 := by
  set c₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • x₀
  have h1 : (y - c₀) + c₀ = y := sub_add_cancel y c₀
  have h2 : (y - c₀) - c₀ = y - x₀ := by simp only [c₀]; module
  have hc₀ : ‖c₀‖ ^ 2 = 1 / 4 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hx₀, mul_one]; norm_num
  have hpar := parallelogram_law_with_norm ℝ (y - c₀) c₀
  rw [h1, h2] at hpar
  nlinarith [hpar, hc₀]

private theorem laplacian_gaussian_barrier {N : ℕ} (γ : ℝ) (c₀ y : EuclideanSpace ℝ (Fin N)) :
    Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-γ * ‖z - c₀‖ ^ 2) - Real.exp (-γ / 4)) y =
      γ * (4 * γ * ‖y - c₀‖ ^ 2 - 2 * (N : ℝ)) * Real.exp (-γ * ‖y - c₀‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) - Real.exp (-γ / 4)
  have hρ_cd : ContDiff ℝ 2 ρ := ((contDiff_const.mul contDiff_id).exp).sub contDiff_const
  have hρ_d1 : deriv ρ = fun t ↦ -γ * Real.exp (-γ * t) := by
    funext t
    have hd : HasDerivAt ρ (Real.exp (-γ * t) * (-γ * 1)) t :=
      (((hasDerivAt_id t).const_mul (-γ)).exp).sub_const _
    simpa [mul_comm] using hd.deriv
  have hρ_d2 : deriv (deriv ρ) = fun t ↦ γ ^ 2 * Real.exp (-γ * t) := by
    rw [hρ_d1]; funext t
    have hd : HasDerivAt (fun s : ℝ ↦ -γ * Real.exp (-γ * s))
        (-γ * (Real.exp (-γ * t) * (-γ * 1))) t :=
      (((hasDerivAt_id t).const_mul (-γ)).exp).const_mul (-γ)
    rw [hd.deriv]; ring
  have hshift : (fun z : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-γ * ‖z - c₀‖ ^ 2) - Real.exp (-γ / 4)) =
      fun z ↦ (fun w : EuclideanSpace ℝ (Fin N) ↦ ρ (‖w‖ ^ 2)) (z + -c₀) := by
    funext z; simp [ρ, sub_eq_add_neg]
  rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
      (fun w : EuclideanSpace ℝ (Fin N) ↦ ρ (‖w‖ ^ 2)) (-c₀)) y,
    hρ_cd.laplacian_comp_norm_sq (y + -c₀), ← sub_eq_add_neg, hρ_d2, hρ_d1,
    finrank_euclideanSpace_fin]
  ring

private theorem annular_gaussian_barrier_le (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd2 : ContDiffOn ℝ 2 v (Metric.ball 0 1)) (hv_lap : ∀ x ∈ Metric.ball 0 1, Δ v x = 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀_sph : x₀ ∈ Metric.sphere 0 1)
    (hx₀_max : ∀ y ∈ Metric.closedBall 0 1, v y ≤ v x₀)
    (hx₀_lt : ∀ y ∈ Metric.ball 0 1, v y < v x₀) :
    Metric.ball ((1 / 2 : ℝ) • x₀) (1 / 2) ⊆ Metric.ball 0 1 ∧
      ∃ η > 0, ∀ y ∈ Metric.closedBall ((1 / 2 : ℝ) • x₀) (1 / 2) \
          Metric.ball ((1 / 2 : ℝ) • x₀) (1 / 4),
        v y + η * (Real.exp (-8 * (N : ℝ) * ‖y - (1 / 2 : ℝ) • x₀‖ ^ 2) -
          Real.exp (-8 * (N : ℝ) / 4)) ≤ v x₀ := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨eLast hN, 0, fun h ↦ by
      have hn := norm_eLast hN; rw [h, norm_zero] at hn; exact one_ne_zero hn.symm⟩
  set c₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • x₀
  have hcb_sub : Metric.closedBall c₀ (1 / 2) ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg y)]
    nlinarith [touching_ball_norm_sq_id hx₀_sph y, sq_nonneg ‖y - x₀‖, norm_nonneg (y - c₀)]
  have hb_sub : Metric.ball c₀ (1 / 2) ⊆ Metric.ball 0 1 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg y)]
    nlinarith [touching_ball_norm_sq_id hx₀_sph y, sq_nonneg ‖y - x₀‖, norm_nonneg (y - c₀)]
  have hS1_sub : Metric.sphere c₀ (1 / 4) ⊆ Metric.ball 0 1 :=
    fun y hy ↦ hb_sub (by rw [mem_ball, mem_sphere.mp hy]; norm_num)
  obtain ⟨z₁, hz₁_sph, hz₁_max⟩ := (isCompact_sphere c₀ (1 / 4)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num))
    (hv_cont.mono fun y hy ↦ ball_subset_closedBall (hS1_sub hy))
  set η : ℝ := v x₀ - v z₁
  have hη_pos : 0 < η := sub_pos.mpr (hx₀_lt z₁ (hS1_sub hz₁_sph))
  set γ : ℝ := 8 * (N : ℝ)
  have hγ_pos : 0 < γ := by linarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr hN]
  let b : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ Real.exp (-γ * ‖y - c₀‖ ^ 2) - Real.exp (-γ / 4)
  have hb_cd : ContDiff ℝ 2 b :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  set K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall c₀ (1 / 2) \ Metric.ball c₀ (1 / 4)
  have hint_sub : ∀ ⦃y⦄, y ∈ interior K → y ∈ Metric.ball 0 1 ∧ 1 / 4 ≤ ‖y - c₀‖ := fun y hy ↦ by
    have hy_b : y ∈ Metric.ball c₀ (1 / 2) := by
      rw [← interior_closedBall c₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      exact interior_mono sdiff_subset hy
    exact ⟨hb_sub hy_b, by simpa [mem_ball, dist_eq_norm] using (interior_subset hy).2⟩
  refine ⟨hb_sub, η, hη_pos, fun y hy ↦ ?_⟩
  have hpert := TauCeti.le_of_laplacian_nonneg_le_frontier
    ((isCompact_closedBall c₀ (1 / 2)).diff isOpen_ball)
    ((hv_cont.mono (sdiff_subset.trans hcb_sub)).add (hb_cd.continuous.continuousOn.const_smul η))
    (fun z hz ↦ (hv_cd2.contDiffAt (isOpen_ball.mem_nhds (hint_sub hz).1)).add
      (hb_cd.contDiffAt.const_smul η))
    (fun z hz ↦ by
      obtain ⟨hzB, hz_low⟩ := hint_sub hz
      have hcd_v : ContDiffAt ℝ 2 v z := hv_cd2.contDiffAt (isOpen_ball.mem_nhds hzB)
      have hsmul : η • b = fun w ↦ η • b w := rfl
      rw [hsmul, hcd_v.laplacian_add (hb_cd.contDiffAt.const_smul η), ← hsmul,
        laplacian_smul η hb_cd.contDiffAt, smul_eq_mul, hv_lap z hzB, zero_add,
        laplacian_gaussian_barrier]
      have hsq : (1 / 16 : ℝ) ≤ ‖z - c₀‖ ^ 2 := by nlinarith [hz_low]
      have hfac : 0 ≤ 4 * γ * ‖z - c₀‖ ^ 2 - 2 * (N : ℝ) := by
        simp only [γ]; nlinarith [hsq]
      exact mul_nonneg hη_pos.le (mul_nonneg (mul_nonneg hγ_pos.le hfac) (Real.exp_pos _).le))
    (fun z hz ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases TauCeti.frontier_closedBall_sdiff_ball_subset c₀ (1 / 4) (1 / 2) hz with h2 | h1
      · have hnorm : ‖z - c₀‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using h2
        have hb0 : b z = 0 := by dsimp only [b]; rw [hnorm]; ring_nf
        rw [hb0, mul_zero, add_zero]
        exact hx₀_max z (hcb_sub (sphere_subset_closedBall h2))
      · have hz_le : v z ≤ v z₁ := isMaxOn_iff.mp hz₁_max z h1
        have hb1 : b z ≤ 1 := by
          have hexp : Real.exp (-γ * ‖z - c₀‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - c₀‖])
          linarith [Real.exp_pos (-γ / 4)]
        nlinarith [mul_le_mul_of_nonneg_left hb1 hη_pos.le]) hy
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b, γ, neg_mul] using hpert

/-- Upper-hemisphere oblique Hopf contradiction: a harmonic function $v \in C^1_N(\overline{B})
\cap C^2(B)$ cannot attain a strict interior-dominated closed-ball maximum at an upper-hemisphere
point $x_0 \in \mathcal{S}$ where $\partial_{x_N} v(x_0) \le 0$. -/
private theorem false_of_upperHemisphere_strict_ball_max (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_c1 : MemC1LastClosedBall hN v)
    (hv_cd2 : ContDiffOn ℝ 2 v (Metric.ball 0 1)) (hv_lap : ∀ x ∈ Metric.ball 0 1, Δ v x = 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀_sph : x₀ ∈ Metric.sphere 0 1)
    (hx₀_pos : 0 < lastCoord hN x₀) (hx₀_p : partialLastClosedBall hN v x₀ ≤ 0)
    (hx₀_max : ∀ y ∈ Metric.closedBall 0 1, v y ≤ v x₀)
    (hx₀_lt : ∀ y ∈ Metric.ball 0 1, v y < v x₀) : False := by
  have hv_cont : ContinuousOn v (Metric.closedBall 0 1) :=
    ((memC1LastClosedBall_def hN v).mp hv_c1).1
  obtain ⟨hb_sub, η, hη_pos, hK_max⟩ :=
    annular_gaussian_barrier_le hN hv_cont hv_cd2 hv_lap hx₀_sph hx₀_max hx₀_lt
  set c₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • x₀
  set γ : ℝ := 8 * (N : ℝ)
  have hγ_pos : 0 < γ := by linarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr hN]
  set a₀ : ℝ := lastCoord hN x₀
  have ha₀_le_one : a₀ ≤ 1 :=
    (le_abs_self a₀).trans ((abs_lastCoord_le_norm hN x₀).trans_eq
      (mem_sphere_zero_iff_norm.mp hx₀_sph))
  set c_pos : ℝ := η * γ * (a₀ / 2) * Real.exp (-γ / 4)
  have hc_pos : 0 < c_pos := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp
    (continuousOn_partialLastClosedBall hN hv_c1) x₀ (sphere_subset_closedBall hx₀_sph)
    (c_pos / 2) (half_pos hc_pos)
  set s : ℝ := min (min (a₀ / 2) (1 / 8)) δ₁ / 2
  have hs_pos : 0 < s := by positivity
  have hs_a : s < a₀ / 2 :=
    (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_8 : s < 1 / 8 :=
    (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs_δ : s < δ₁ := (half_lt_self (by positivity)).trans_le (min_le_right _ _)
  have hray_sq : ∀ t : ℝ, ‖(x₀ - t • eLast hN) - c₀‖ ^ 2 = 1 / 4 - t * a₀ + t ^ 2 := fun t ↦ by
    have hsub : (x₀ - t • eLast hN) - c₀ = (1 / 2 : ℝ) • x₀ - t • eLast hN := by
      simp only [c₀]; module
    rw [hsub, norm_sub_sq_real, norm_smul, mem_sphere_zero_iff_norm.mp hx₀_sph, norm_smul,
      norm_eLast hN, inner_smul_left, inner_smul_right, inner_eLast_right hN x₀, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, mul_one, sq_abs,
      starRingEnd_apply, star_trivial]
    dsimp only [a₀]; ring
  have hray_ball : ∀ t ∈ Set.Ioc (0 : ℝ) s, x₀ - t • eLast hN ∈ Metric.ball 0 1 := fun t ht ↦
    hb_sub (by
      rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hray_sq t]
      nlinarith [ht.1, ht.2.trans_lt hs_a])
  have hys_K : x₀ - s • eLast hN ∈ Metric.closedBall c₀ (1 / 2) \ Metric.ball c₀ (1 / 4) :=
    ⟨ball_subset_closedBall (by
        rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hray_sq s]
        nlinarith [hs_pos, hs_a]),
      by
        rw [mem_ball, dist_eq_norm, not_lt, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), hray_sq s]
        nlinarith [hs_pos, hs_8, ha₀_le_one, sq_nonneg s]⟩
  have hbar_s : c_pos * s ≤ η * (Real.exp (-8 * (N : ℝ) * ‖(x₀ - s • eLast hN) - c₀‖ ^ 2) -
      Real.exp (-8 * (N : ℝ) / 4)) := by
    have hexp_eq : Real.exp (-8 * (N : ℝ) * ‖(x₀ - s • eLast hN) - c₀‖ ^ 2) =
        Real.exp (-γ / 4) * Real.exp (γ * (s * a₀ - s ^ 2)) := by
      rw [hray_sq s, ← Real.exp_add]; congr 1; dsimp only [γ]; ring
    have hlin := Real.add_one_le_exp (γ * (s * a₀ - s ^ 2))
    have hquad : a₀ / 2 * s ≤ s * a₀ - s ^ 2 := by nlinarith [hs_pos, hs_a]
    have hγq : γ * (a₀ / 2) * s ≤ γ * (s * a₀ - s ^ 2) := by nlinarith [hγ_pos, hquad]
    have hfac_pos : 0 < η * Real.exp (-γ / 4) := mul_pos hη_pos (Real.exp_pos _)
    rw [hexp_eq, show -8 * (N : ℝ) / 4 = -γ / 4 by dsimp only [γ]; ring]
    dsimp only [c_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlin hfac_pos.le,
      mul_le_mul_of_nonneg_left hγq hfac_pos.le]
  have hquot_ge : c_pos ≤ (v x₀ - v (x₀ - s • eLast hN)) / s := by
    rw [le_div_iff₀ hs_pos]; linarith [hK_max _ hys_K, hbar_s]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ v (x₀ - t • eLast hN)) (Set.Icc 0 s) :=
    hv_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [sphere_subset_closedBall hx₀_sph]
        · exact ball_subset_closedBall (hray_ball t ⟨ht_pos, ht.2⟩)
  obtain ⟨τ, hτ, hτ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ v (x₀ - t • eLast hN))
    (fun t : ℝ ↦ -partialLastClosedBall hN v (x₀ - t • eLast hN)) hs_pos hf_cont
    fun t ht ↦ hasDerivAt_sub_smul_eLast hN hv_c1 (hray_ball t ⟨ht.1, ht.2.le⟩)
  have hslope : partialLastClosedBall hN v (x₀ - τ • eLast hN) =
      (v x₀ - v (x₀ - s • eLast hN)) / s := by
    simp only [zero_smul, sub_zero] at hτ_eq
    have hneg := congrArg Neg.neg hτ_eq
    rw [neg_neg] at hneg; rw [hneg]; ring
  have hz_dist : dist (x₀ - τ • eLast hN) x₀ < δ₁ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_eLast hN, mul_one,
      Real.norm_of_nonneg hτ.1.le]
    exact hτ.2.trans hs_δ
  have hp_lt := hδ₁ (x₀ - τ • eLast hN)
    (ball_subset_closedBall (hray_ball τ ⟨hτ.1, hτ.2.le⟩)) hz_dist
  rw [Real.dist_eq] at hp_lt
  linarith [(abs_lt.mp hp_lt).2, hx₀_p, hquot_ge, hslope]

/-- Any homogeneous solution $v \in C^1_N(\overline{B}) \cap C^2(B)$ ($N \ge 2$) of the
oblique-derivative equator problem is nonpositive on $\overline{B}$. -/
theorem nonpos_of_isObliqueEquatorSolution_zero (hN : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) (fun _ ↦ 0) (fun _ ↦ 0) v) :
    ∀ x ∈ Metric.closedBall 0 1, v x ≤ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hv_c1, hv_cd2, hv_lap, hv_sph, hv_eq⟩ := (isObliqueEquatorSolution_def hN1 _ _ v).mp hv
  have hv_cont : ContinuousOn v (Metric.closedBall 0 1) :=
    ((memC1LastClosedBall_def hN1 v).mp hv_c1).1
  obtain ⟨x₀, hx₀_cb, hx₀_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
    ).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩ hv_cont
  have hx₀_le : ∀ y ∈ Metric.closedBall 0 1, v y ≤ v x₀ := isMaxOn_iff.mp hx₀_max
  intro x hx
  refine (hx₀_le x hx).trans ?_
  by_contra! hpos
  by_cases hint : ∃ p ∈ Metric.ball 0 1, v p = v x₀
  · obtain ⟨p, hp_b, hp_eq⟩ := hint
    have hconst_b : Set.EqOn v (Function.const _ (v p)) (Metric.ball 0 1) :=
      TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn isOpen_ball hp_b
        (convex_ball 0 1).isPreconnected
        (fun y hy ↦ hv_cd2.contDiffAt (isOpen_ball.mem_nhds hy))
        (fun y hy ↦ (hv_lap y hy).symm.le)
        (isMaxOn_iff.mpr fun y hy ↦ (hx₀_le y (ball_subset_closedBall hy)).trans_eq hp_eq.symm)
    have hconst_cb := eqOn_closedBall_of_ball one_pos hv_cont continuousOn_const hconst_b
    have hq_eq : equatorialJoin (eFirstEq hN) 0 ∈ unitEquator hN1 :=
      equatorialJoin_eFirstEq_mem_unitEquator hN
    have hq_cb : equatorialJoin (eFirstEq hN) 0 ∈ Metric.closedBall 0 1 :=
      sphere_subset_closedBall ((mem_unitEquator_iff hN1).mp hq_eq).1
    linarith [(hv_eq _ hq_eq).symm.trans ((hconst_cb hq_cb).trans hp_eq)]
  · push Not at hint
    have hlt_ball : ∀ y ∈ Metric.ball 0 1, v y < v x₀ :=
      fun y hy ↦ lt_of_le_of_ne (hx₀_le y (ball_subset_closedBall hy)) (hint y hy)
    have hx₀_sph : x₀ ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (le_antisymm
      (mem_closedBall_zero_iff.mp hx₀_cb)
      (not_lt.mp fun hlt ↦ (hlt_ball x₀ (mem_ball_zero_iff.mpr hlt)).false))
    have hx₀_ne : lastCoord hN1 x₀ ≠ 0 := fun h0 ↦
      hpos.ne' (hv_eq x₀ ((mem_unitEquator_iff hN1).mpr ⟨hx₀_sph, h0⟩))
    rcases lt_or_gt_of_ne hx₀_ne with hneg | hpos_last
    · obtain ⟨hw_c1, hw_p⟩ := memC1LastClosedBall_comp_reflectLast hN1 hv_c1
      obtain ⟨hw_cd2, hw_lap⟩ := contDiffOn_and_laplacian_comp_reflectLast hN1 hv_cd2 hv_lap
      set x₁ : EuclideanSpace ℝ (Fin N) := reflectLast hN1 x₀
      have hx₁_sph : x₁ ∈ Metric.sphere 0 1 := (reflectLast_mem_sphere_iff hN1).mpr hx₀_sph
      have hx₁_pos : 0 < lastCoord hN1 x₁ := by simp only [x₁, lastCoord_reflectLast]; linarith
      have hx₁_val : (v ∘ reflectLast hN1) x₁ = v x₀ := by simp [x₁]
      have hx₁_p : partialLastClosedBall hN1 (v ∘ reflectLast hN1) x₁ ≤ 0 := by
        rw [hw_p (sphere_subset_closedBall hx₁_sph)]; simp [x₁, hv_sph x₀ hx₀_sph]
      exact false_of_upperHemisphere_strict_ball_max hN1 hw_c1 hw_cd2 hw_lap hx₁_sph hx₁_pos
        hx₁_p (fun _ hy ↦ hx₁_val.symm ▸ hx₀_le _ ((reflectLast_mem_closedBall_iff hN1).mpr hy))
        (fun _ hy ↦ hx₁_val.symm ▸ hlt_ball _ ((reflectLast_mem_ball_iff hN1).mpr hy))
    · exact false_of_upperHemisphere_strict_ball_max hN1 hv_c1 hv_cd2 hv_lap hx₀_sph hpos_last
        (hv_sph x₀ hx₀_sph).le hx₀_le hlt_ball

/-- **Homogeneous uniqueness for the oblique-derivative equator problem** ($N \ge 2$): any solution
$v \in C^1_N(\overline{B}) \cap C^2(B)$ with $\partial_{x_N} v = 0$ on $\mathcal{S}$ and $v = 0$ on
$\mathcal{E}$ vanishes identically on $\overline{B}$. -/
theorem eq_zero_of_isObliqueEquatorSolution_zero (hN : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) (fun _ ↦ 0) (fun _ ↦ 0) v) :
    ∀ x ∈ Metric.closedBall 0 1, v x = 0 := by
  have hv_neg : IsObliqueEquatorSolution (by omega) (fun _ ↦ 0) (fun _ ↦ 0) (-v) :=
    isObliqueEquatorSolution_congr_data (by omega)
      (isObliqueEquatorSolution_neg (by omega) hv) (fun _ _ ↦ neg_zero) (fun _ _ ↦ neg_zero)
  intro x hx
  have h1 := nonpos_of_isObliqueEquatorSolution_zero hN hv x hx
  have h2 := nonpos_of_isObliqueEquatorSolution_zero hN hv_neg x hx
  simp only [Pi.neg_apply] at h2
  linarith

/-- **Uniqueness for the oblique-derivative equator problem** ($N \ge 2$): for any boundary data
$\varphi$ and $\psi$, at most one function in $C^1_N(\overline{B}) \cap C^2(B)$ solves the
problem on $\overline{B}$. -/
theorem oblique_equator_unique (hN : 2 ≤ N) {φ ψ v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv₁ : IsObliqueEquatorSolution (by omega) φ ψ v₁)
    (hv₂ : IsObliqueEquatorSolution (by omega) φ ψ v₂) :
    Set.EqOn v₁ v₂ (Metric.closedBall 0 1) := by
  have hdiff : IsObliqueEquatorSolution (by omega) (fun _ ↦ 0) (fun _ ↦ 0) (v₁ - v₂) :=
    isObliqueEquatorSolution_congr_data (by omega) (isObliqueEquatorSolution_sub (by omega) hv₁ hv₂)
      (fun x _ ↦ sub_self (φ x)) (fun x _ ↦ sub_self (ψ x))
  exact fun x hx ↦ sub_eq_zero.mp (eq_zero_of_isObliqueEquatorSolution_zero hN hdiff x hx)

/-- Uniqueness for the oblique-derivative equator problem in dimensions $N \ge 3$. -/
theorem oblique_equator_unique_of_three_le (hN : 3 ≤ N)
    {φ ψ v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv₁ : IsObliqueEquatorSolution (by omega) φ ψ v₁)
    (hv₂ : IsObliqueEquatorSolution (by omega) φ ψ v₂) :
    Set.EqOn v₁ v₂ (Metric.closedBall 0 1) :=
  oblique_equator_unique (by omega) hv₁ hv₂

/-! ### Reflection and Equatorial Rotational Symmetry Inheritance -/

/-- **Oddness inheritance**: when $\varphi$ is even in $x_N$ on $\mathcal{S}$ and $\psi \equiv 0$,
any solution $v \in C^1_N(\overline{B}) \cap C^2(B)$ ($N \ge 2$) of the oblique-derivative equator
problem is odd in $x_N$ on $\overline{B}$. -/
theorem isOddLast_of_isObliqueEquatorSolution (hN : 2 ≤ N)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ (fun _ ↦ 0) v)
    (hφ : ∀ x ∈ Metric.sphere 0 1, φ (reflectLast (by omega) x) = φ x) :
    IsOddLast (by omega) v := by
  have href : IsObliqueEquatorSolution (by omega) φ (fun _ ↦ 0) (-(v ∘ reflectLast (by omega))) :=
    isObliqueEquatorSolution_congr_data (by omega)
      (isObliqueEquatorSolution_comp_reflectLast (by omega) hv)
      (fun x hx ↦ hφ x hx) (fun _ _ ↦ neg_zero)
  have heq := oblique_equator_unique hN href hv
  rw [isOddLast_def]
  intro x hx
  have hx' := heq hx
  simp only [Pi.neg_apply, Function.comp_apply] at hx'
  linarith

/-- Oddness inheritance from `IsEvenLast` boundary data $\varphi$ with $\psi \equiv 0$. -/
theorem isOddLast_of_isObliqueEquatorSolution_of_isEvenLast (hN : 2 ≤ N)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ (fun _ ↦ 0) v) (hφ : IsEvenLast (by omega) φ) :
    IsOddLast (by omega) v :=
  isOddLast_of_isObliqueEquatorSolution hN hv
    fun x hx ↦ (isEvenLast_def (by omega) φ).mp hφ x (sphere_subset_closedBall hx)

/-- **Equatorial orthogonal invariance**: if $v$ solves the oblique-derivative equator problem with
data $(\varphi, \psi)$, then for every linear isometry equivalence $R$ of $\mathbb{R}^{N-1}$,
$v \circ \mathrm{liftEquatorialLIE}\,R$ solves it with pulled-back data. -/
theorem isObliqueEquatorSolution_comp_liftEquatorialLIE (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : IsObliqueEquatorSolution hN φ ψ v) :
    IsObliqueEquatorSolution hN (φ ∘ liftEquatorialLIE hN R) (ψ ∘ liftEquatorialLIE hN R)
      (v ∘ liftEquatorialLIE hN R) := by
  let L := liftEquatorialLIE hN R
  rw [isObliqueEquatorSolution_def] at hv ⊢
  obtain ⟨hv_c1, hv_cd2, hv_lap, hv_sph, hv_eq⟩ := hv
  obtain ⟨hw_c1, hw_p⟩ := memC1LastClosedBall_comp_liftEquatorialLIE hN R hv_c1
  have hL_b : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, L x ∈ Metric.ball 0 1 :=
    fun x hx ↦ by simpa [mem_ball_zero_iff, L.norm_map] using hx
  have hL_s : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, L x ∈ Metric.sphere 0 1 :=
    fun x hx ↦ by simpa [mem_sphere_zero_iff_norm, L.norm_map] using hx
  refine ⟨hw_c1, hv_cd2.comp L.contDiff.contDiffOn hL_b, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right L v) x, Function.comp_apply,
      hv_lap _ (hL_b x hx)]
  · rw [hw_p (sphere_subset_closedBall hx), Function.comp_apply, Function.comp_apply,
      hv_sph _ (hL_s x hx)]
  · obtain ⟨hx_s, hx_0⟩ := (mem_unitEquator_iff hN).mp hx
    exact hv_eq (L x) ((mem_unitEquator_iff hN).mpr ⟨hL_s x hx_s, by simp [L, hx_0]⟩)

/-- `axialProj` is invariant under every equatorial linear isometry equivalence. -/
theorem axialProj_liftEquatorialLIE (hN : 2 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    (x : EuclideanSpace ℝ (Fin N)) :
    axialProj hN (liftEquatorialLIE (by omega) R x) = axialProj hN x := by
  rw [axialProj_def, axialProj_def, equatorialProj_liftEquatorialLIE,
    LinearIsometryEquiv.norm_map, lastCoord_liftEquatorialLIE]

/-- **Axial symmetry inheritance**: if $\varphi$ is axially symmetric on $\mathcal{S}$ and $\psi$
is axially symmetric on $\mathcal{E}$, then any solution $v \in C^1_N(\overline{B}) \cap C^2(B)$
($N \ge 2$) of the oblique-derivative equator problem is axially symmetric on $\overline{B}$. -/
theorem isAxiallySymmetric_of_isObliqueEquatorSolution (hN : 2 ≤ N)
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ ψ v)
    (hφ : ∀ x ∈ Metric.sphere 0 1, φ x = φ (axialProj hN x))
    (hψ : ∀ x ∈ unitEquator (by omega), ψ x = ψ (axialProj hN x)) :
    IsAxiallySymmetric hN v := by
  rw [isAxiallySymmetric_def]
  intro x hx
  obtain ⟨R, hR⟩ := exists_equatorialLIE_eq_norm_eFirstEq hN (equatorialProj x)
  let L := liftEquatorialLIE (by omega) R
  have hL_sol : IsObliqueEquatorSolution (by omega) φ ψ (v ∘ L) := by
    refine isObliqueEquatorSolution_congr_data (by omega)
      (isObliqueEquatorSolution_comp_liftEquatorialLIE (by omega) R hv)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · have hLy : L y ∈ Metric.sphere 0 1 := by simpa [mem_sphere_zero_iff_norm, L.norm_map] using hy
      rw [Function.comp_apply, hφ (L y) hLy, axialProj_liftEquatorialLIE, ← hφ y hy]
    · obtain ⟨hy_s, hy_0⟩ := (mem_unitEquator_iff (by omega)).mp hy
      have hLy : L y ∈ unitEquator (by omega) := (mem_unitEquator_iff (by omega)).mpr
        ⟨by simpa [mem_sphere_zero_iff_norm, L.norm_map] using hy_s, by simp [L, hy_0]⟩
      rw [Function.comp_apply, hψ (L y) hLy, axialProj_liftEquatorialLIE, ← hψ y hy]
  have hLx : L x = axialProj hN x := by
    rw [← equatorialJoin_equatorialProj_lastCoord (by omega) (L x),
      equatorialProj_liftEquatorialLIE, lastCoord_liftEquatorialLIE, hR, ← axialProj_def]
  have heq := oblique_equator_unique hN hv hL_sol hx
  rwa [Function.comp_apply, hLx] at heq

/-- Axial symmetry inheritance when $\varphi \in C_{\mathrm{ax}}(\overline{B})$ and $\psi$ is
constant on $\mathbb{R}^N$. -/
theorem isAxiallySymmetric_of_isObliqueEquatorSolution_const (hN : 2 ≤ N)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ)
    (hv : IsObliqueEquatorSolution (by omega) φ (fun _ ↦ c) v)
    (hφ : IsAxiallySymmetric hN φ) :
    IsAxiallySymmetric hN v :=
  isAxiallySymmetric_of_isObliqueEquatorSolution hN hv
    (fun x hx ↦ (isAxiallySymmetric_def hN φ).mp hφ x (sphere_subset_closedBall hx))
    (fun _ _ ↦ rfl)

/-- Intended-domain witness: the laminar height potential $f(x) = x_N$ solves the
oblique-derivative equator problem with $\varphi \equiv 1$ and $\psi \equiv 0$. -/
theorem isObliqueEquatorSolution_heightPotential (hN : 1 ≤ N) :
    IsObliqueEquatorSolution hN (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (heightPotential hN) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞ω) (heightPotential hN) := contDiff_heightPotential hN
  obtain ⟨hc1, hext⟩ := memC1LastClosedBall_of_contDiffOn hN ((hcd.of_le (by norm_num)).contDiffOn)
  rw [isObliqueEquatorSolution_def]
  refine ⟨hc1, (hcd.of_le (by norm_num)).contDiffOn,
    fun x _ ↦ laplacian_heightPotential hN x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hext (sphere_subset_closedBall hx),
      partialLastExt_heightPotential hN (sphere_subset_closedBall hx)]
  · rw [heightPotential_apply, ((mem_unitEquator_iff hN).mp hx).2]

end Papers.arxiv_2212_00413
