module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Ibragimov, Ernest Zakirov, Ilya
   Indrupskiy, Daniil Anikeev, "Fundamentals in Peaceman Model for Well-Block radius For
   Non-Linear Flows Near Well", arXiv:2203.10140, https://arxiv.org/abs/2203.10140. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteGreenConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2203_10140.DiscreteBalance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous Green's Function Convergence and Peaceman Well-Block Asymptotics

This module formalizes the Green's function interpretation of the Peaceman well-block radius
from Ibragimov, Zakirov, Indrupskiy, and Anikeev, *Fundamentals in Peaceman Model for Well-Block
radius For Non-Linear Flows Near Well* (`arXiv:2203.10140`, `AAPeaceman_Find_Arch.tex`):

1. **Exterior sphere regularity of `squareDomain L`**: characterization of
   `closure (squareDomain L)` as `gridDomain L` and `frontier (squareDomain L)`, together with
   `hasPlanarExteriorSphere_squareDomain`.
2. **Discrete-to-continuous Green's function convergence and contour flux**: convergence of
   `NumericalAnalysis.discretePlanarGreen (squareDomain L)` and `fdWellMatrix` along `M → ∞`
   (`Δ = L / M → 0⁺`) via `NumericalAnalysis.discretePlanarGreen_tendsto_planarDirichletGreen` and
   `NumericalAnalysis.scaledDiscretePoisson_tendsto_planarDirichletGreen`, the Newtonian splitting
   `G = -(2π)⁻¹ log ‖z‖ + g = (2π)⁻¹ log (1 / ‖z‖) + g`, and the circle flux identity for the
   scaled Green's potential.
3. **Repaired Peaceman-for-Green asymptotics**: the exact difference splitting
   `4 (G(y) - G(x)) = (2 / π) log (Δ / R₀) + 4 (g(y) - g(x))`, interior corrector oscillation
   bound `|g(y) - g(x)| ≤ C (Δ + R₀)` on disks `closedBall 0 (2 * r₀) ⊆ U`, the repaired
   asymptotic equivalence `4 (G(y Δ) - G(x Δ)) - 1 = O(Δ) ↔ log (Δ / R₀ Δ) - π / 2 = O(Δ)`
   on general bounded open domains `U ⊆ ℂ` with `0 ∈ U` and the exterior sphere condition, the
   explicit Peaceman witness `R₀ Δ = Δ * exp (-π / 2)`, exact closed form on `ball 0 R`, and
   specialization to `squareDomain L`.

## Main declarations

* `closure_squareDomain`, `frontier_squareDomain`, `closedBall_subset_squareDomain`,
  `hasPlanarExteriorSphere_squareDomain`: geometric and regularity properties of `squareDomain L`.
* `discretePlanarGreen_squareDomain_tendsto_planarDirichletGreen`,
  `fdWellMatrix_tendsto_planarDirichletGreen`: convergence of the discrete Green's function and
  finite-difference well matrix `fdWellMatrix` on `squareDomain L`.
* `planarDirichletGreen_splitting`, `darcyScaledGreen_integral_normalDerivFlux_circleMap`,
  `integral_inwardFlux_planarDirichletGreen_circleMap`,
  `planarDirichletGreen_squareDomain_splitting`: Newtonian splitting and circle flux identities.
* `planarDirichletGreen_sub_eq_log_div_add_corrector`, `corrector_oscillation_bound_on_disk`,
  `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_ball_exact`,
  `peaceman_for_green_squareDomain`: repaired Peaceman-for-Green asymptotic equivalence, witnesses,
  and disk/square specializations.

## Source correspondence

* `AAPeaceman_Find_Arch.tex` (Section `Green-sec`, lines 385–508):
  * Eqs. `\eqref{green-function}`–`\eqref{total-rate-green}` and convergence theorem (lines
    426–435): `hasPlanarExteriorSphere_squareDomain`,
    `discretePlanarGreen_squareDomain_tendsto_planarDirichletGreen`,
    `fdWellMatrix_tendsto_planarDirichletGreen`, `planarDirichletGreen_splitting`,
    `darcyScaledGreen_integral_normalDerivFlux_circleMap`,
    `integral_inwardFlux_planarDirichletGreen_circleMap`,
    `planarDirichletGreen_squareDomain_splitting`.
  * Theorem `\ref{Peaceman-for-Green}` (lines 482–508):
    `planarDirichletGreen_sub_eq_log_div_add_corrector`, `corrector_oscillation_bound_on_disk`,
    `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_ball_exact`,
    `peaceman_for_green_squareDomain`.

## Formalization Notes

* In `AAPeaceman_Find_Arch.tex` (Section `Green-sec`), eq. `\eqref{total-rate-green}` writes the
  total contour flux `+q⁰` for `G` using the inward unit normal into the pole (equivalently, the
  outward normal flux of the scaled pressure `-(μ * q₀ / (k * h)) * G` multiplied by `h * (k / μ)`
  equals `+q₀`, while the outward normal flux of `G` itself is `-1`).
* In Theorem `\ref{Peaceman-for-Green}` (eq. `\eqref{G-Delta-G-R0}`), the signs of `G(x)|_{|x|=Δ}`
  and `G(y)|_{|y|=R₀}` are reversed relative to eq. `\eqref{green-function}`: since
  `G(z) = (2π)⁻¹ log (1 / ‖z‖) + g(z)` grows as `‖z‖ → 0`, for `R₀ = Δ e^{-π/2} < Δ` one has
  `4 (G|_{|y|=R₀} - G|_{|x|=Δ}) = 1 + O(Δ)` rather than `4 (G|_{|x|=Δ} - G|_{|y|=R₀}) = 1 + O(Δ)`.
  We also repair the existential implication into a two-sided asymptotic equivalence (`↔`) on
  arbitrary bounded open domains satisfying the exterior sphere condition, together with the
  explicit witness `R₀ Δ = Δ * exp (-π / 2)`.
-/

public section

noncomputable section

open Asymptotics Complex Filter InnerProductSpace Metric Set Topology

namespace Papers.arxiv_2203_10140

/-! ### 1. Geometry and Exterior Sphere Condition for `squareDomain L` -/

/-- For `0 < L`, the closure of the open square `squareDomain L` is `gridDomain L = [-L, L]²`. -/
theorem closure_squareDomain {L : ℝ} (hL : 0 < L) :
    closure (squareDomain L) = gridDomain L := by
  refine subset_antisymm
    (closure_minimal (squareDomain_subset_gridDomain L) (isClosed_gridDomain L))
    fun z hz ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  let w : ℂ := ⟨(1 - t) * z.re, (1 - t) * z.im⟩
  have hw_mem : w ∈ squareDomain L := by
    rw [mem_squareDomain]
    have hmul_lt : ∀ a : ℝ, |a| ≤ L → |(1 - t) * a| < L := fun a ha ↦ by
      rw [abs_mul, abs_of_pos h1mt_pos]
      calc (1 - t) * |a| ≤ (1 - t) * L := mul_le_mul_of_nonneg_left ha h1mt_pos.le
        _ < 1 * L := mul_lt_mul_of_pos_right (by linarith) hL
        _ = L := one_mul L
    exact ⟨hmul_lt z.re hz.1, hmul_lt z.im hz.2⟩
  refine ⟨w, hw_mem, ?_⟩
  have hdiff : z - w = (t : ℂ) * z := by
    apply Complex.ext <;> simp [w] <;> ring
  rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have ht_le : t ≤ ε / (2 * (‖z‖ + 1)) := min_le_right _ _
  calc t * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * ‖z‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg z)
    _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg z]
    _ < ε := half_lt_self hε

/-- For `0 < L`, the topological frontier of `squareDomain L` consists of all `z ∈ [-L, L]²`
with `|z.re| = L ∨ |z.im| = L`. -/
theorem frontier_squareDomain {L : ℝ} (hL : 0 < L) :
    frontier (squareDomain L) =
      {z : ℂ | |z.re| ≤ L ∧ |z.im| ≤ L ∧ (|z.re| = L ∨ |z.im| = L)} := by
  rw [(isOpen_squareDomain L).frontier_eq, closure_squareDomain hL]
  ext z
  simp only [Set.mem_sdiff, mem_gridDomain, mem_squareDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hre, him⟩, hnot⟩
    refine ⟨hre, him, ?_⟩
    rcases eq_or_lt_of_le hre with h1 | h1
    · exact Or.inl h1
    · rcases eq_or_lt_of_le him with h2 | h2
      · exact Or.inr h2
      · exact False.elim (hnot ⟨h1, h2⟩)
  · rintro ⟨hre, him, hbd⟩
    refine ⟨⟨hre, him⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases hbd with h | h <;> linarith

/-- Any closed disk `closedBall 0 r` with `r < L` is contained in `squareDomain L`. -/
theorem closedBall_subset_squareDomain {L r : ℝ} (hr : r < L) :
    closedBall (0 : ℂ) r ⊆ squareDomain L := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_squareDomain]
  exact ⟨(Complex.abs_re_le_norm z).trans_lt (hz.trans_lt hr),
    (Complex.abs_im_le_norm z).trans_lt (hz.trans_lt hr)⟩

private lemma hasPlanarExteriorSphere_step {U : Set ℂ} {ξ u : ℂ} (hu : ‖u‖ = 1)
    (hle : ∀ x ∈ closure U, (x.re - ξ.re) * u.re + (x.im - ξ.im) * u.im ≤ 0) :
    ∃ y : ℂ, y ≠ ξ ∧ ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y := by
  refine ⟨ξ + u, ?_, fun x hx hxξ ↦ ?_⟩
  · intro heq
    have hu0 : u = 0 := by
      calc u = (ξ + u) - ξ := by ring
        _ = ξ - ξ := by rw [heq]
        _ = 0 := sub_self ξ
    rw [hu0, norm_zero] at hu
    norm_num at hu
  · have hdist_ξ : dist ξ (ξ + u) = 1 := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hu]
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) hu
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
      linarith
    have hx_pos : 0 < (x.re - ξ.re) ^ 2 + (x.im - ξ.im) ^ 2 := by
      have hne : x - ξ ≠ 0 := sub_ne_zero.mpr hxξ
      have h := sq_pos_of_pos (norm_pos_iff.mpr hne)
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, ← sq, ← sq] at h
    have hsq : 1 < dist x (ξ + u) ^ 2 := by
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      have hle' := hle x hx
      nlinarith
    rw [hdist_ξ]
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by simpa using hsq)

/-- Every open square `squareDomain L` (`0 < L`) satisfies the exterior sphere condition
`NumericalAnalysis.HasPlanarExteriorSphere (squareDomain L)`. -/
theorem hasPlanarExteriorSphere_squareDomain {L : ℝ} (hL : 0 < L) :
    NumericalAnalysis.HasPlanarExteriorSphere (squareDomain L) := by
  intro ξ hξ
  rw [frontier_squareDomain hL] at hξ
  have hcl : ∀ x ∈ closure (squareDomain L), |x.re| ≤ L ∧ |x.im| ≤ L := by
    intro x hx
    rw [closure_squareDomain hL, mem_gridDomain] at hx
    exact hx
  rcases hξ.2.2 with hre | him
  · rcases (abs_eq hL.le).mp hre with hξ_eq | hξ_eq
    · refine hasPlanarExteriorSphere_step (u := (1 : ℂ)) (by simp) fun x hx ↦ ?_
      simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero]
      linarith [(abs_le.mp (hcl x hx).1).2]
    · refine hasPlanarExteriorSphere_step (u := (-1 : ℂ)) (by simp) fun x hx ↦ ?_
      simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
        mul_zero, add_zero]
      linarith [(abs_le.mp (hcl x hx).1).1]
  · rcases (abs_eq hL.le).mp him with hξ_eq | hξ_eq
    · refine hasPlanarExteriorSphere_step (u := Complex.I) (by simp) fun x hx ↦ ?_
      simp only [Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one]
      linarith [(abs_le.mp (hcl x hx).2).2]
    · refine hasPlanarExteriorSphere_step (u := -Complex.I) (by simp) fun x hx ↦ ?_
      simp only [Complex.neg_re, Complex.I_re, neg_zero, mul_zero, zero_add,
        Complex.neg_im, Complex.I_im]
      linarith [(abs_le.mp (hcl x hx).2).1]

/-! ### 2. Convergence of Discrete Green's Function and Well Matrix `fdWellMatrix` -/

/-- **Pointwise convergence of the discrete Green's function on `squareDomain L`**: for fixed
`z ∈ squareDomain L \ {0}`, `discretePlanarGreen (squareDomain L) Δ (gridSnap2D Δ z)` converges
to `planarDirichletGreen (squareDomain L) z` as `Δ → 0⁺`. -/
theorem discretePlanarGreen_squareDomain_tendsto_planarDirichletGreen
    {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ squareDomain L) (hz0 : z ≠ 0) :
    Tendsto
      (fun Δ : ℝ ↦ NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ
        (NumericalAnalysis.gridSnap2D Δ z))
      (𝓝[>] (0 : ℝ)) (𝓝 (NumericalAnalysis.planarDirichletGreen (squareDomain L) z)) := by
  exact NumericalAnalysis.discretePlanarGreen_tendsto_planarDirichletGreen
    (isOpen_squareDomain L) (isBounded_squareDomain L) (isConnected_squareDomain hL)
    (zero_mem_squareDomain hL) (hasPlanarExteriorSphere_squareDomain hL) hz hz0

/-- **Convergence of the finite-difference well matrix `fdWellMatrix`**: for fixed reservoir
parameters `k, h, μ, q : ℝ`, half-width `L > 0`, and interior point `z ∈ squareDomain L \ {0}`,
evaluating `fdWellMatrix k h μ q L M` at the snapped lattice point `gridSnap2D (L / M) z` converges
as `M → ∞` to `-(peacemanAlpha k h μ * q) * planarDirichletGreen (squareDomain L) z` (solving the
inward-flux Poisson problem `(k * h / μ) Δ p = q δ₀` with `p = 0` on `∂Ω₀`). -/
theorem fdWellMatrix_tendsto_planarDirichletGreen
    (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ squareDomain L) (hz0 : z ≠ 0) :
    Tendsto
      (fun M : ℕ ↦
        fdWellMatrix k h μ q L M (NumericalAnalysis.gridSnap2D (L / (M : ℝ)) z))
      atTop
      (𝓝 (-(peacemanAlpha k h μ * q) *
        NumericalAnalysis.planarDirichletGreen (squareDomain L) z)) := by
  have hscaled := NumericalAnalysis.scaledDiscretePoisson_tendsto_planarDirichletGreen
    (isOpen_squareDomain L) (isBounded_squareDomain L) (isConnected_squareDomain hL)
    (zero_mem_squareDomain hL) (hasPlanarExteriorSphere_squareDomain hL) hz hz0 k h μ q
  have hstep_nhds : Tendsto (fun M : ℕ ↦ L / (M : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hstep : Tendsto (fun M : ℕ ↦ L / (M : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hstep_nhds, eventually_atTop.mpr
      ⟨1, fun M hM ↦ div_pos hL (Nat.cast_pos.mpr hM)⟩⟩
  have hcomp := hscaled.comp hstep
  have heq_fun : (fun M : ℕ ↦ -((μ * q) / (k * h)) *
      NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / (M : ℝ))
        (NumericalAnalysis.gridSnap2D (L / (M : ℝ)) z)) =
      fun M : ℕ ↦ fdWellMatrix k h μ q L M (NumericalAnalysis.gridSnap2D (L / (M : ℝ)) z) := by
    ext M
    rw [fdWellMatrix_def]
  have hlim_eq : -(μ * q / (k * h)) * NumericalAnalysis.planarDirichletGreen (squareDomain L) z =
      -(peacemanAlpha k h μ * q) * NumericalAnalysis.planarDirichletGreen (squareDomain L) z := by
    rw [peacemanAlpha_def]
    ring
  rw [← hlim_eq]
  simpa only [Function.comp_def, heq_fun] using hcomp

/-- Newtonian splitting of `planarDirichletGreen U` into the logarithmic fundamental solution
`-(2π)⁻¹ log ‖z‖ = (2π)⁻¹ log (1 / ‖z‖)` and the harmonic corrector `planarDirichletCorrector U`. -/
theorem planarDirichletGreen_splitting (U : Set ℂ) (z : ℂ) :
    NumericalAnalysis.planarDirichletGreen U z =
        -(2 * Real.pi)⁻¹ * Real.log ‖z‖ + NumericalAnalysis.planarDirichletCorrector U z ∧
      NumericalAnalysis.planarDirichletGreen U z =
        (2 * Real.pi)⁻¹ * Real.log (1 / ‖z‖) + NumericalAnalysis.planarDirichletCorrector U z := by
  have h1 : NumericalAnalysis.planarDirichletGreen U z =
      -(2 * Real.pi)⁻¹ * Real.log ‖z‖ + NumericalAnalysis.planarDirichletCorrector U z := by
    rw [NumericalAnalysis.planarDirichletGreen_def, TauCeti.planarNewtonianKernel_def]
  refine ⟨h1, ?_⟩
  rw [h1, one_div, Real.log_inv]
  ring

private lemma normalDerivFlux_one_const_mul {c : ℝ} {u : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (γ t)) :
    PaperLib.Green.normalDerivFlux 1 (fun w ↦ c * u w) γ t =
      c * PaperLib.Green.normalDerivFlux 1 u γ t := by
  simp only [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul,
    fderiv_const_mul hu, smul_apply, smul_eq_mul]

/-- **Darcy contour flux identity for scaled Dirichlet Green's functions**: on any bounded open
domain `U ⊆ ℂ` with `0 ∈ U` and any circle `circleMap 0 r` (`0 < r`, `closedBall 0 r ⊆ U`), the
scaled Green's function `p(z) = -(μ q₀ / (k h)) G_U(z)` satisfies
`h * (k / μ) * ∫ 0..2π, normalDerivFlux 1 p (circleMap 0 r) t = q₀` (corresponding to inward
production rate `q₀`, i.e., outward normal flux `-q₀` for `q₀ * G_U`). -/
theorem darcyScaledGreen_integral_normalDerivFlux_circleMap
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    {k h μ : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0) (q₀ : ℝ)
    {r : ℝ} (hr : 0 < r) (hball : closedBall (0 : ℂ) r ⊆ U) :
    h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1
        (fun z : ℂ ↦ -(μ * q₀ / (k * h)) * NumericalAnalysis.planarDirichletGreen U z)
        (circleMap 0 r) t) = q₀ := by
  have hharm := NumericalAnalysis.planarDirichletGreen_harmonicOnNhd hU hb h0
  have hcongr : EqOn
      (PaperLib.Green.normalDerivFlux 1
        (fun z : ℂ ↦ -(μ * q₀ / (k * h)) * NumericalAnalysis.planarDirichletGreen U z)
        (circleMap 0 r))
      (fun t : ℝ ↦ -(μ * q₀ / (k * h)) *
        PaperLib.Green.normalDerivFlux 1 (NumericalAnalysis.planarDirichletGreen U)
          (circleMap 0 r) t)
      (uIcc 0 (2 * Real.pi)) := fun t _ ↦ by
    have hnorm : ‖circleMap (0 : ℂ) r t‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hmem : circleMap (0 : ℂ) r t ∈ U \ {0} := by
      refine ⟨hball (mem_closedBall_zero_iff.mpr hnorm.le), ?_⟩
      intro heq
      rw [heq, norm_zero] at hnorm
      exact hr.ne hnorm
    have hdiff : DifferentiableAt ℝ (NumericalAnalysis.planarDirichletGreen U)
        (circleMap (0 : ℂ) r t) :=
      ((hharm (circleMap (0 : ℂ) r t) hmem).1.differentiableAt (by norm_num))
    exact normalDerivFlux_one_const_mul hdiff
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    NumericalAnalysis.integral_normalDerivFlux_planarDirichletGreen_circleMap hU hb h0 hr hball]
  field_simp [hk, hh, hμ]

/-- **Total inward contour flux for `q₀ * planarDirichletGreen U`**: since the outward normal flux
of `planarDirichletGreen U` around `circleMap 0 r` (`closedBall 0 r ⊆ U`) is `-1`, the inward
normal flux of `q₀ * G_U` equals `q₀`. -/
theorem integral_inwardFlux_planarDirichletGreen_circleMap
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    (q₀ : ℝ) {r : ℝ} (hr : 0 < r) (hball : closedBall (0 : ℂ) r ⊆ U) :
    -(q₀ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 (NumericalAnalysis.planarDirichletGreen U)
        (circleMap 0 r) t) = q₀ := by
  rw [NumericalAnalysis.integral_normalDerivFlux_planarDirichletGreen_circleMap hU hb h0 hr hball]
  ring

/-- **Green's function splitting, regularity, and contour flux on `squareDomain L`**: on
`squareDomain L` (`0 < L`), `planarDirichletGreen` decomposes into the Newtonian fundamental
solution plus a harmonic corrector continuous on `gridDomain L`, vanishes on `frontier`, and
carries Darcy production flux `q₀` across every circle `circleMap 0 r` (`0 < r < L`). -/
theorem planarDirichletGreen_squareDomain_splitting
    {k h μ L r : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) (hr : 0 < r) (hrL : r < L) (q₀ : ℝ) :
    (∀ z : ℂ, NumericalAnalysis.planarDirichletGreen (squareDomain L) z =
        -(2 * Real.pi)⁻¹ * Real.log ‖z‖ +
          NumericalAnalysis.planarDirichletCorrector (squareDomain L) z) ∧
      (∀ z : ℂ, NumericalAnalysis.planarDirichletGreen (squareDomain L) z =
        (2 * Real.pi)⁻¹ * Real.log (1 / ‖z‖) +
          NumericalAnalysis.planarDirichletCorrector (squareDomain L) z) ∧
      HarmonicOnNhd (NumericalAnalysis.planarDirichletCorrector (squareDomain L))
        (squareDomain L) ∧
      ContinuousOn (NumericalAnalysis.planarDirichletCorrector (squareDomain L))
        (gridDomain L) ∧
      (∀ ξ ∈ frontier (squareDomain L),
        NumericalAnalysis.planarDirichletGreen (squareDomain L) ξ = 0) ∧
      h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1
          (fun z : ℂ ↦ -(μ * q₀ / (k * h)) *
            NumericalAnalysis.planarDirichletGreen (squareDomain L) z)
          (circleMap 0 r) t) = q₀ := by
  have hU := isOpen_squareDomain L
  have hb := isBounded_squareDomain L
  have h0 := zero_mem_squareDomain hL
  have hext := hasPlanarExteriorSphere_squareDomain hL
  refine ⟨fun z ↦ (planarDirichletGreen_splitting (squareDomain L) z).1,
    fun z ↦ (planarDirichletGreen_splitting (squareDomain L) z).2,
    NumericalAnalysis.planarDirichletCorrector_harmonicOnNhd hU hb h0, ?_, ?_, ?_⟩
  · rw [← closure_squareDomain hL]
    exact NumericalAnalysis.planarDirichletCorrector_continuousOn hU hb h0 hext
  · intro ξ hξ
    exact NumericalAnalysis.planarDirichletGreen_eq_zero_of_mem_frontier hU hb h0 hext hξ
  · exact darcyScaledGreen_integral_normalDerivFlux_circleMap hU hb h0 hk hh hμ q₀ hr
      (closedBall_subset_squareDomain hrL)

/-! ### 3. Repaired Peaceman-for-Green Asymptotics and Witnesses -/

/-- **Exact radial Green difference identity**: for any domain `U ⊆ ℂ`, positive radii `0 < Δ, R₀`,
and points `x ∈ sphere 0 Δ`, `y ∈ sphere 0 R₀`,
`4 (G_U(y) - G_U(x)) = (2 / π) log (Δ / R₀) + 4 (g_U(y) - g_U(x))`. -/
theorem planarDirichletGreen_sub_eq_log_div_add_corrector
    (U : Set ℂ) {Δ R₀ : ℝ} (hΔ : 0 < Δ) (hR₀ : 0 < R₀)
    {x y : ℂ} (hx : x ∈ sphere (0 : ℂ) Δ) (hy : y ∈ sphere (0 : ℂ) R₀) :
    4 * (NumericalAnalysis.planarDirichletGreen U y -
        NumericalAnalysis.planarDirichletGreen U x) =
      (2 / Real.pi) * Real.log (Δ / R₀) +
        4 * (NumericalAnalysis.planarDirichletCorrector U y -
          NumericalAnalysis.planarDirichletCorrector U x) := by
  have hxn : ‖x‖ = Δ := mem_sphere_zero_iff_norm.mp hx
  have hyn : ‖y‖ = R₀ := mem_sphere_zero_iff_norm.mp hy
  rw [NumericalAnalysis.planarDirichletGreen_def, NumericalAnalysis.planarDirichletGreen_def,
    TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def, hxn, hyn,
    Real.log_div hΔ.ne' hR₀.ne']
  ring

/-- **Interior oscillation estimate for the harmonic corrector**: if `U` is a bounded open domain
with `0 ∈ U`, exterior sphere regularity, and `closedBall 0 (2 * r₀) ⊆ U` (`0 < r₀`), there is a
constant `C ≥ 0` such that `|g_U(y) - g_U(x)| ≤ C (Δ + R₀)` whenever `‖x‖ = Δ ≤ r₀` and
`‖y‖ = R₀ ≤ r₀`. -/
theorem corrector_oscillation_bound_on_disk
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    (hext : NumericalAnalysis.HasPlanarExteriorSphere U) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : closedBall (0 : ℂ) (2 * r₀) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Δ R₀ : ℝ}, 0 < Δ → Δ ≤ r₀ → 0 < R₀ → R₀ ≤ r₀ →
      ∀ {x y : ℂ}, ‖x‖ = Δ → ‖y‖ = R₀ →
        |NumericalAnalysis.planarDirichletCorrector U y -
          NumericalAnalysis.planarDirichletCorrector U x| ≤ C * (Δ + R₀) := by
  obtain ⟨C, hC0, hClip⟩ := NumericalAnalysis.planarDirichletCorrector_lipschitzOn_closedBall
    hU hb h0 hext hr₀ hball
  refine ⟨C, hC0, fun {Δ R₀} _ hΔ _ hR₀ {x y} hx hy ↦ ?_⟩
  have hx_cb : x ∈ closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hx.symm ▸ hΔ)
  have hy_cb : y ∈ closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hy.symm ▸ hR₀)
  have hxy : ‖y - x‖ ≤ Δ + R₀ := by
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ = Δ + R₀ := by rw [hx, hy]; ring
  calc |NumericalAnalysis.planarDirichletCorrector U y -
        NumericalAnalysis.planarDirichletCorrector U x|
      ≤ C * ‖y - x‖ := hClip y hy_cb x hx_cb
    _ ≤ C * (Δ + R₀) := mul_le_mul_of_nonneg_left hxy hC0

/-- **Repaired Peaceman-for-Green Asymptotic Theorem**: on any bounded open domain `U ⊆ ℂ` with
`0 ∈ U` and the exterior sphere condition (`HasPlanarExteriorSphere U`), if `x Δ` and `y Δ` satisfy
`‖x Δ‖ = Δ` and `‖y Δ‖ = R₀ Δ` with `0 < R₀ Δ ≤ K * Δ` as `Δ → 0⁺`, then
`4 (G_U(y Δ) - G_U(x Δ)) - 1 = O(Δ)` if and only if `log (Δ / R₀ Δ) - π / 2 = O(Δ)`. -/
theorem peaceman_for_green_asymptotic
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    (hext : NumericalAnalysis.HasPlanarExteriorSphere U)
    {R₀ : ℝ → ℝ} {x y : ℝ → ℂ}
    (hx : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖x Δ‖ = Δ)
    (hy : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖y Δ‖ = R₀ Δ)
    (hR₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 < R₀ Δ ∧ R₀ Δ ≤ K * Δ) :
    (fun Δ : ℝ ↦
        4 * (NumericalAnalysis.planarDirichletGreen U (y Δ) -
          NumericalAnalysis.planarDirichletGreen U (x Δ)) - 1) =O[𝓝[>] (0 : ℝ)] id ↔
      (fun Δ : ℝ ↦ Real.log (Δ / R₀ Δ) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU 0 h0
  let r₀ : ℝ := r₁ / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hball : closedBall (0 : ℂ) (2 * r₀) ⊆ U := fun z hz ↦ by
    apply hr₁U
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    dsimp [r₀] at hz
    linarith
  obtain ⟨C, hC0, hCbound⟩ := corrector_oscillation_bound_on_disk hU hb h0 hext hr₀ hball
  obtain ⟨K, hK0, hK_ev⟩ := hR₀
  let δ : ℝ := min r₀ (r₀ / (K + 1))
  have hδ : 0 < δ := lt_min hr₀ (div_pos hr₀ (by linarith))
  have hIoo : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  let f : ℝ → ℝ := fun Δ ↦
    4 * (NumericalAnalysis.planarDirichletGreen U (y Δ) -
      NumericalAnalysis.planarDirichletGreen U (x Δ)) - 1
  let h : ℝ → ℝ := fun Δ ↦ Real.log (Δ / R₀ Δ) - Real.pi / 2
  let err : ℝ → ℝ := fun Δ ↦
    4 * (NumericalAnalysis.planarDirichletCorrector U (y Δ) -
      NumericalAnalysis.planarDirichletCorrector U (x Δ))
  have hrel : f =ᶠ[𝓝[>] (0 : ℝ)] fun Δ ↦ (2 / Real.pi) * h Δ + err Δ := by
    filter_upwards [hIoo, hx, hy, hK_ev] with Δ hΔIoo hxΔ hyΔ hKΔ
    have hΔ_pos : 0 < Δ := hΔIoo.1
    have hsplit := planarDirichletGreen_sub_eq_log_div_add_corrector U hΔ_pos hKΔ.1
      (mem_sphere_zero_iff_norm.mpr hxΔ) (mem_sphere_zero_iff_norm.mpr hyΔ)
    dsimp only [f, h, err]
    rw [hsplit]
    have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    linarith [show (2 / Real.pi) * (Real.log (Δ / R₀ Δ) - Real.pi / 2) =
      (2 / Real.pi) * Real.log (Δ / R₀ Δ) - 1 by rw [mul_sub, hpi]]
  have herr : err =O[𝓝[>] (0 : ℝ)] id := by
    refine IsBigO.of_bound (4 * C * (1 + K)) ?_
    filter_upwards [hIoo, hx, hy, hK_ev] with Δ hΔIoo hxΔ hyΔ hKΔ
    have hΔ_pos : 0 < Δ := hΔIoo.1
    have hΔ_lt_r₀ : Δ < r₀ := hΔIoo.2.trans_le (min_le_left _ _)
    have hΔ_lt_div : Δ < r₀ / (K + 1) := hΔIoo.2.trans_le (min_le_right _ _)
    have hR₀_le_r₀ : R₀ Δ ≤ r₀ := by
      have h1 : K * Δ ≤ (K + 1) * Δ := by nlinarith
      have h2 : (K + 1) * Δ < r₀ := (lt_div_iff₀' (by linarith : 0 < K + 1)).mp hΔ_lt_div
      linarith [hKΔ.2]
    have hosc := hCbound hΔ_pos hΔ_lt_r₀.le hKΔ.1 hR₀_le_r₀ hxΔ hyΔ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hΔ_pos]
    dsimp only [err]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsum : Δ + R₀ Δ ≤ (1 + K) * Δ := by linarith [hKΔ.2]
    calc 4 * |NumericalAnalysis.planarDirichletCorrector U (y Δ) -
          NumericalAnalysis.planarDirichletCorrector U (x Δ)|
        ≤ 4 * (C * (Δ + R₀ Δ)) := by gcongr
      _ ≤ 4 * (C * ((1 + K) * Δ)) := by gcongr
      _ = 4 * C * (1 + K) * Δ := by ring
  constructor
  · intro hf_bigO
    have hrel' : h =ᶠ[𝓝[>] (0 : ℝ)] fun Δ ↦ (Real.pi / 2) * (f Δ - err Δ) := by
      filter_upwards [hrel] with Δ hΔeq
      rw [hΔeq]
      field_simp [Real.pi_ne_zero]
      ring
    have hmul : (fun Δ ↦ (Real.pi / 2) * (f Δ - err Δ)) =O[𝓝[>] (0 : ℝ)] id :=
      (hf_bigO.sub herr).const_mul_left (Real.pi / 2)
    exact hmul.congr' hrel'.symm EventuallyEq.rfl
  · intro hh_bigO
    have hsum : (fun Δ ↦ (2 / Real.pi) * h Δ + err Δ) =O[𝓝[>] (0 : ℝ)] id :=
      (hh_bigO.const_mul_left (2 / Real.pi)).add herr
    exact hsum.congr' hrel.symm EventuallyEq.rfl

/-- **Explicit Peaceman well-block witness**: for any bounded open domain `U ⊆ ℂ` with `0 ∈ U` and
`HasPlanarExteriorSphere U`, choosing `R₀ Δ = Δ * exp (-π / 2)` makes `log (Δ / R₀ Δ) - π / 2`
vanish identically for `Δ > 0` and yields `4 (G_U(y Δ) - G_U(x Δ)) - 1 = O(Δ)` whenever
`‖x Δ‖ = Δ` and `‖y Δ‖ = R₀ Δ`. -/
theorem peaceman_for_green_witness
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    (hext : NumericalAnalysis.HasPlanarExteriorSphere U)
    {x y : ℝ → ℂ}
    (hx : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖x Δ‖ = Δ)
    (hy : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖y Δ‖ = Δ * Real.exp (-(Real.pi / 2))) :
    (fun Δ : ℝ ↦
        4 * (NumericalAnalysis.planarDirichletGreen U (y Δ) -
          NumericalAnalysis.planarDirichletGreen U (x Δ)) - 1) =O[𝓝[>] (0 : ℝ)] id ∧
      (∀ Δ : ℝ, 0 < Δ →
        Real.log (Δ / (Δ * Real.exp (-(Real.pi / 2)))) - Real.pi / 2 = 0) ∧
      (fun Δ : ℝ ↦
        Real.log (Δ / (Δ * Real.exp (-(Real.pi / 2)))) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] id := by
  have hexact : ∀ Δ : ℝ, 0 < Δ →
      Real.log (Δ / (Δ * Real.exp (-(Real.pi / 2)))) - Real.pi / 2 = 0 := fun Δ hΔ ↦ by
    have hdiv : Δ / (Δ * Real.exp (-(Real.pi / 2))) = Real.exp (Real.pi / 2) := by
      rw [div_mul_eq_div_div, div_self hΔ.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp, sub_self]
  have hlogO : (fun Δ : ℝ ↦
      Real.log (Δ / (Δ * Real.exp (-(Real.pi / 2)))) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] id := by
    have hev0 : (fun Δ : ℝ ↦
        Real.log (Δ / (Δ * Real.exp (-(Real.pi / 2)))) - Real.pi / 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (0 : ℝ → ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      exact hexact Δ hΔ
    exact (isBigO_zero (id : ℝ → ℝ) (𝓝[>] (0 : ℝ))).congr' hev0.symm EventuallyEq.rfl
  have hR₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      0 < Δ * Real.exp (-(Real.pi / 2)) ∧ Δ * Real.exp (-(Real.pi / 2)) ≤ K * Δ := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have hexp_pos : 0 < Real.exp (-(Real.pi / 2)) := Real.exp_pos _
    have hexp_le : Real.exp (-(Real.pi / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [Real.pi_pos]
    have hle : Δ * Real.exp (-(Real.pi / 2)) ≤ 1 * Δ := by
      calc Δ * Real.exp (-(Real.pi / 2)) ≤ Δ * 1 := mul_le_mul_of_nonneg_left hexp_le hΔ.le
        _ = 1 * Δ := by ring
    exact ⟨mul_pos hΔ hexp_pos, hle⟩
  exact ⟨(peaceman_for_green_asymptotic hU hb h0 hext hx hy hR₀).mpr hlogO, hexact, hlogO⟩

/-- **Exact Peaceman-for-Green identity on the open disk `ball 0 R`**: since the harmonic corrector
is constant on `closedBall 0 R`, `4 (G_{B_R}(y) - G_{B_R}(x)) = 1` holds if and only if
`log (Δ / R₀) = π / 2` (with zero remainder). -/
theorem peaceman_for_green_ball_exact
    {R Δ R₀ : ℝ} (hR : 0 < R) (hΔ0 : 0 < Δ) (hΔR : Δ ≤ R)
    (hR₀0 : 0 < R₀) (hR₀R : R₀ ≤ R)
    {x y : ℂ} (hx : ‖x‖ = Δ) (hy : ‖y‖ = R₀) :
    4 * (NumericalAnalysis.planarDirichletGreen (ball 0 R) y -
        NumericalAnalysis.planarDirichletGreen (ball 0 R) x) = 1 ↔
      Real.log (Δ / R₀) = Real.pi / 2 := by
  have hx_cb : x ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (hx.symm ▸ hΔR)
  have hy_cb : y ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (hy.symm ▸ hR₀R)
  have hsplit := planarDirichletGreen_sub_eq_log_div_add_corrector (ball (0 : ℂ) R) hΔ0 hR₀0
    (mem_sphere_zero_iff_norm.mpr hx) (mem_sphere_zero_iff_norm.mpr hy)
  rw [NumericalAnalysis.planarDirichletCorrector_ball hR hx_cb,
    NumericalAnalysis.planarDirichletCorrector_ball hR hy_cb, sub_self, mul_zero,
    add_zero] at hsplit
  rw [hsplit]
  constructor
  · intro heq
    have hmul := congrArg (fun t ↦ (Real.pi / 2) * t) heq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hmul
    linarith
  · intro hlog
    rw [hlog]
    field_simp [Real.pi_ne_zero]

/-- **Specialization of Peaceman-for-Green asymptotics to the square reservoir domain
`squareDomain L`**: gives an explicit interior corrector oscillation bound on `closedBall 0 (L / 4)`
and verifies the repaired asymptotic `4 (G_{Ω₀}(R₀ Δ) - G_{Ω₀}(Δ)) - 1 = O(Δ)` for
`R₀ Δ = Δ * exp (-π / 2)` along the positive real axis. -/
theorem peaceman_for_green_squareDomain {L : ℝ} (hL : 0 < L) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {Δ R₀ : ℝ}, 0 < Δ → Δ ≤ L / 4 → 0 < R₀ → R₀ ≤ L / 4 →
      ∀ {x y : ℂ}, ‖x‖ = Δ → ‖y‖ = R₀ →
        |NumericalAnalysis.planarDirichletCorrector (squareDomain L) y -
          NumericalAnalysis.planarDirichletCorrector (squareDomain L) x| ≤ C * (Δ + R₀)) ∧
      (fun Δ : ℝ ↦
        4 * (NumericalAnalysis.planarDirichletGreen (squareDomain L)
              ((Δ * Real.exp (-(Real.pi / 2)) : ℝ) : ℂ) -
            NumericalAnalysis.planarDirichletGreen (squareDomain L) (Δ : ℂ)) - 1) =O[𝓝[>] (0 : ℝ)]
        id := by
  have hU := isOpen_squareDomain L
  have hb := isBounded_squareDomain L
  have h0 := zero_mem_squareDomain hL
  have hext := hasPlanarExteriorSphere_squareDomain hL
  have hosc := corrector_oscillation_bound_on_disk hU hb h0 hext (r₀ := L / 4) (by linarith)
    (closedBall_subset_squareDomain (by linarith))
  have hx : ∀ᶠ Δ : ℝ in 𝓝[>] (0 : ℝ), ‖(Δ : ℂ)‖ = Δ := by
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    rw [Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hy : ∀ᶠ Δ : ℝ in 𝓝[>] (0 : ℝ),
      ‖((Δ * Real.exp (-(Real.pi / 2)) : ℝ) : ℂ)‖ = Δ * Real.exp (-(Real.pi / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have hnn : 0 ≤ Δ * Real.exp (-(Real.pi / 2)) :=
      mul_nonneg hΔ.le (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  exact ⟨hosc, (peaceman_for_green_witness hU hb h0 hext hx hy).1⟩

end Papers.arxiv_2203_10140

end
