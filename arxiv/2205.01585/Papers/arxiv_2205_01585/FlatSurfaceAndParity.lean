module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v2), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes
public import Papers.arxiv_2205_01585.EulerApproximation
public import Papers.arxiv_2205_01585.ModalFlow
public import Papers.arxiv_2205_01585.SurfaceBasis
public import Papers.arxiv_2205_01585.WeaklyNonlinearModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2205_01585.GreenIdentities
import Papers.arxiv_2205_01585.SpectralProjection

/-!
# Flat-Surface Dirichlet–Neumann Formulation, Errata Disproofs, and Parity Selection

Establishes the flat-surface Dirichlet–Neumann operator $\hat\partial_y$, the corrected
$(\beta, \zeta)$ system and its equivalence with `SatisfiesWeaklyNonlinearSystem`, refutations of
the source sign/boundary-bracket/parity errata, even-subspace invariance, exact `(1, 1, 2)`
cubic interaction formulas refuting odd-subspace invariance, and index symmetry of $\mathcal{B}$
for Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v2`).

## Main declarations

- `Papers.arxiv_2205_01585.flatSurfaceDN`,
  `Papers.arxiv_2205_01585.flatSurfaceEq1Rhs`,
  `Papers.arxiv_2205_01585.flatSurfaceEq2Rhs`,
  `Papers.arxiv_2205_01585.SatisfiesFlatSurfaceSystem`,
  `Papers.arxiv_2205_01585.flatSurfaceSystem_iff_weaklyNonlinearSystem`: flat-surface
  Dirichlet–Neumann operator and corrected system.
- `Papers.arxiv_2205_01585.freeSurfaceFromFlat`,
  `Papers.arxiv_2205_01585.freeSurfaceFromFlat_eq_eulerSurface`: Euler free-surface link.
- `Papers.arxiv_2205_01585.literalSurfaceEq2Rhs`,
  `Papers.arxiv_2205_01585.eq_2_50_sign_disproof_of_sol`,
  `Papers.arxiv_2205_01585.eq_2_50_rhs_ne_weaklyNonlinearEq2Rhs`,
  `Papers.arxiv_2205_01585.eq_2_50_sign_disproof`,
  `Papers.arxiv_2205_01585.literalAppendixI2Rhs`,
  `Papers.arxiv_2205_01585.appendix_ibp_unhalved_disproof`: source sign and boundary-bracket
  disproofs.
- `Papers.arxiv_2205_01585.tripleIntegral0_eq_zero_of_odd_sum`,
  `Papers.arxiv_2205_01585.weaklyNonlinear_even_invariance`,
  `Papers.arxiv_2205_01585.spectralRhsB_even_invariant`,
  `Papers.arxiv_2205_01585.spectralRhsA_even_invariant`: parity selection and even-subspace
  invariance.
- `Papers.arxiv_2205_01585.tripleIntegral0_1_1_2_neg`,
  `Papers.arxiv_2205_01585.interactionB_1_1_2_neg`,
  `Papers.arxiv_2205_01585.odd_subspace_not_invariant`,
  `Papers.arxiv_2205_01585.table_B_symmetry_vs_242_422`: `(1, 1, 2)` counterexamples to
  odd-subspace invariance and exact symmetry of $\mathcal{B}$.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.7 (, ,
  , , Remark ,
  lines 1120--1190), §3.1 (Table , lines 1508--1610), and Appendix
  (, lines 2300--2328).

## Formalization Notes

- Equation `(2.49)` (, line 1165) prints $\partial_s^2 \psi$ instead of
  $\partial_s^2 \zeta$ in the advection-like term; corrected in `flatSurfaceEq1Rhs`.
- Equation `(2.50)` (, line 1170) prints
  `+(1/2) * ((∂_s ζ)^2 + (∂̂_y ζ)^2)` instead of `-(1/2) * (...)`; disproved in
  `eq_2_50_sign_disproof_of_sol`, `eq_2_50_rhs_ne_weaklyNonlinearEq2Rhs`, and
  `eq_2_50_sign_disproof`, and corrected in `flatSurfaceEq2Rhs` and `SatisfiesFlatSurfaceSystem`.
- Remark  (line 1136) and line 1523 assert vanishing of triple integrals
  and `B(n_1, n_1, n_3)` for even $m, n_3$ and odd $n_1, n_2$; refuted for $(1, 1, 2)$ by
  `tripleIntegral0_1_1_2_neg`, `interactionB_1_1_2_neg`, and `odd_subspace_not_invariant`.
- Table  (lines 1594--1601) prints asymmetric numerical values for `(4, 2, 2)`
  (`4.8398834...`) versus `(2, 4, 2)` (`4.8815185...`) and `(4, 2, 4)` versus `(2, 4, 4)`;
  `table_B_symmetry_vs_242_422` proves exact equality.
- Appendix  (lines 2324--2325) omits `1/2` on the boundary bracket; refuted for
  $V(x, y) = x y$ in `appendix_ibp_unhalved_disproof`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter InnerProductSpace MeasureTheory Set
open scoped Real InnerProductSpace Topology

/-! ### Flat-Surface Dirichlet–Neumann System and Sign Disproofs -/

/-- Flat-surface Dirichlet–Neumann operator $\hat\partial_y \zeta(s) = \partial_y u(s, B)$
acting on a wedge potential `u`. -/
def flatSurfaceDN (B : ℝ) (u : Plane → ℝ) (s : ℝ) : ℝ :=
  partialY u (point2 s B)

theorem flatSurfaceDN_def (B : ℝ) (u : Plane → ℝ) (s : ℝ) :
    flatSurfaceDN B u s = partialY u (point2 s B) := by rfl

/-- Action of the flat-surface Dirichlet–Neumann operator on a normalized Kirchhoff–Lamb mode. -/
theorem flatSurfaceDN_normalMode {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) (s : ℝ) :
    flatSurfaceDN B (normalMode B n) s = g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s :=
  partialY_normalMode_restSurface hB hg n s

/-- Action of the flat-surface Dirichlet–Neumann operator on a finite modal linear combination. -/
theorem flatSurfaceDN_modalSum {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    (b : ℕ → ℝ) (S : Finset ℕ) (s : ℝ) :
    flatSurfaceDN B (modalPotential b S B) s =
      ∑ n ∈ S, b n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) :=
  partialY_modalSum_restSurface hB hg b S s

/-- Symmetry of the flat-surface Dirichlet–Neumann operator with respect to the $L^2([-B, B])$
inner product. -/
theorem flatSurfaceDN_symmetric {B : ℝ} (hB : 0 ≤ B) {u v : Plane → ℝ}
    (hu : IsWedgePotential u) (hv : IsWedgePotential v) :
    (∫ s in (-B)..B, u (point2 s B) * flatSurfaceDN B v s) =
      ∫ s in (-B)..B, flatSurfaceDN B u s * v (point2 s B) := by
  simp_rw [flatSurfaceDN_def]
  exact green_second_identity_restTriangle hB hu hv

/-- Nonnegativity of the quadratic form associated with the flat-surface Dirichlet–Neumann
operator on any wedge potential. -/
theorem flatSurfaceDN_nonneg {B : ℝ} (hB : 0 ≤ B) {u : Plane → ℝ} (hu : IsWedgePotential u) :
    0 ≤ ∫ s in (-B)..B, u (point2 s B) * flatSurfaceDN B u s := by
  simp_rw [flatSurfaceDN_def]
  rw [green_first_identity_restTriangle hB hu]
  exact intervalIntegral.integral_nonneg hB fun y hy ↦
    intervalIntegral.integral_nonneg (by linarith [hy.1]) fun _ _ ↦ sq_nonneg _

/-- Zero mean flux across $[-B, B]$ for the flat-surface Dirichlet–Neumann operator applied to
any wedge potential. -/
theorem flatSurfaceDN_integral_eq_zero {B : ℝ} (hB : 0 ≤ B) {u : Plane → ℝ}
    (hu : IsWedgePotential u) : (∫ s in (-B)..B, flatSurfaceDN B u s) = 0 := by
  simp_rw [flatSurfaceDN_def]
  exact integral_partialY_restSurface_eq_zero hB hu

/-- Right-endpoint wall tangency condition in flat-surface Dirichlet–Neumann form. -/
theorem flatSurfaceDN_endpoint_right {B : ℝ} (hB : 0 < B) {u : Plane → ℝ}
    (hu : IsWedgePotential u) :
    deriv (fun σ ↦ u (point2 σ B)) B - flatSurfaceDN B u B = 0 := by
  have hd := hu.differentiableAt (by simp [abs_of_pos hB] : point2 B B ∈ wedgeDomain)
  rw [deriv_slice_x hd, flatSurfaceDN_def, hu.wallNeumann.partialX_eq_partialY hB, sub_self]

/-- Left-endpoint wall tangency condition in flat-surface Dirichlet–Neumann form. -/
theorem flatSurfaceDN_endpoint_left {B : ℝ} (hB : 0 < B) {u : Plane → ℝ}
    (hu : IsWedgePotential u) :
    -deriv (fun σ ↦ u (point2 σ B)) (-B) - flatSurfaceDN B u (-B) = 0 := by
  have hd := hu.differentiableAt (by simp [abs_of_pos hB] : point2 (-B) B ∈ wedgeDomain)
  rw [deriv_slice_x hd, flatSurfaceDN_def, hu.wallNeumann.partialX_neg_eq_neg_partialY hB]; ring

/-- Kinematic right-hand side of the weakly nonlinear water-wave evolution equation in
flat-surface Dirichlet–Neumann form. -/
def flatSurfaceEq1Rhs (V ψ : Plane → ℝ → ℝ) (B ε s t : ℝ) : ℝ :=
  flatSurfaceDN B (fun r ↦ ψ r t) s +
    ε * (deriv (flatSurfaceDN B (fun r ↦ ψ r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
      deriv (deriv (fun σ ↦ ψ (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s)

theorem flatSurfaceEq1Rhs_def (V ψ : Plane → ℝ → ℝ) (B ε s t : ℝ) :
    flatSurfaceEq1Rhs V ψ B ε s t =
      flatSurfaceDN B (fun r ↦ ψ r t) s +
        ε * (deriv (flatSurfaceDN B (fun r ↦ ψ r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
          deriv (deriv (fun σ ↦ ψ (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s) := by
  rfl

/-- Dynamic Bernoulli right-hand side of the weakly nonlinear water-wave evolution equation in
flat-surface Dirichlet–Neumann form, carrying the physical negative kinetic-energy term
$-\frac{1}{2} ((\partial_s \zeta)^2 + (\hat\partial_y \zeta)^2)$. -/
def flatSurfaceEq2Rhs (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) : ℝ :=
  -g * flatSurfaceDN B (fun r ↦ V r t) s +
    ε * (g * (deriv (flatSurfaceDN B (fun r ↦ V r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
        deriv (deriv (fun σ ↦ V (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s) -
      (1 / 2 : ℝ) * (deriv (fun σ ↦ ψ (point2 σ B) t) s ^ 2 +
        flatSurfaceDN B (fun r ↦ ψ r t) s ^ 2))

theorem flatSurfaceEq2Rhs_def (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) :
    flatSurfaceEq2Rhs V ψ B g ε s t =
      -g * flatSurfaceDN B (fun r ↦ V r t) s +
        ε * (g * (deriv (flatSurfaceDN B (fun r ↦ V r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
            deriv (deriv (fun σ ↦ V (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s) -
          (1 / 2 : ℝ) * (deriv (fun σ ↦ ψ (point2 σ B) t) s ^ 2 +
            flatSurfaceDN B (fun r ↦ ψ r t) s ^ 2)) := by
  rfl

/-- Weakly nonlinear $(\beta, \zeta)$ water-wave system in flat-surface Dirichlet–Neumann
variables on $[-B, B] \times \{B\}$. -/
def SatisfiesFlatSurfaceSystem (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) : Prop :=
  (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
    (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ flatSurfaceDN B (fun r ↦ V r τ) s) t =
        flatSurfaceEq1Rhs V ψ B ε s t) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ ψ (point2 s B) τ) t = flatSurfaceEq2Rhs V ψ B g ε s t)

theorem satisfiesFlatSurfaceSystem_def (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) :
    SatisfiesFlatSurfaceSystem V ψ B g ε ↔
      (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
        (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ flatSurfaceDN B (fun r ↦ V r τ) s) t =
            flatSurfaceEq1Rhs V ψ B ε s t) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ ψ (point2 s B) τ) t = flatSurfaceEq2Rhs V ψ B g ε s t) := by rfl

private lemma flatSurface_partials_eq {u : Plane → ℝ} (hu : IsWedgePotential u) {B s : ℝ}
    (hs : s ∈ Icc (-B) B) :
    deriv (fun σ ↦ u (point2 σ B)) s = partialX u (point2 s B) ∧
    deriv (flatSurfaceDN B u) s = partialXY u (point2 s B) ∧
    deriv (deriv (fun σ ↦ u (point2 σ B))) s = -partialYY u (point2 s B) := by
  have hr : point2 s B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
  have hcd2 : ContDiffAt ℝ 2 u (point2 s B) := hu.contDiffAt hr
  have hcont : ContinuousAt (fun σ : ℝ ↦ point2 σ B) s :=
    (continuous_point2 continuous_id continuous_const).continuousAt
  have hev_x : (fun σ ↦ deriv (fun τ ↦ u (point2 τ B)) σ) =ᶠ[𝓝 s]
      fun σ ↦ partialX u (point2 σ B) := by
    filter_upwards [hcont.eventually (hcd2.eventually (by norm_num))] with σ hσ
    exact deriv_slice_x (hσ.differentiableAt (by norm_num))
  have hd_xy : deriv (flatSurfaceDN B u) s = partialXY u (point2 s B) := by
    rw [show flatSurfaceDN B u = fun σ ↦ partialY u (point2 σ B) from
        funext (flatSurfaceDN_def B u), partialXY_def]
    exact deriv_slice_x ((contDiffAt_partialY (k := 1) hcd2).differentiableAt one_ne_zero)
  have hd_xx : deriv (deriv (fun σ ↦ u (point2 σ B))) s = -partialYY u (point2 s B) := by
    rw [hev_x.deriv_eq,
      show deriv (fun σ ↦ partialX u (point2 σ B)) s = partialX (partialX u) (point2 s B) from
        deriv_slice_x ((contDiffAt_partialX (k := 1) hcd2).differentiableAt one_ne_zero),
      ← partialXX_def]
    linarith [hu.partialXX_add_partialYY_eq_zero hr]
  exact ⟨hev_x.self_of_nhds, hd_xy, hd_xx⟩

private lemma flatSurfaceEq1Rhs_eq {V ψ : Plane → ℝ → ℝ} {B ε s t : ℝ}
    (hV : IsWedgePotential (fun r ↦ V r t)) (hψ : IsWedgePotential (fun r ↦ ψ r t))
    (hs : s ∈ Icc (-B) B) :
    flatSurfaceEq1Rhs V ψ B ε s t = weaklyNonlinearEq1Rhs V ψ B ε s t := by
  obtain ⟨hVx, _, _⟩ := flatSurface_partials_eq hV hs
  obtain ⟨_, hψxy, hψxx⟩ := flatSurface_partials_eq hψ hs
  rw [flatSurfaceEq1Rhs_def, weaklyNonlinearEq1Rhs_def, flatSurfaceDN_def, flatSurfaceDN_def,
    hVx, hψxy, hψxx]; ring

private lemma flatSurfaceEq2Rhs_eq {V ψ : Plane → ℝ → ℝ} {B g ε s t : ℝ}
    (hV : IsWedgePotential (fun r ↦ V r t)) (hψ : IsWedgePotential (fun r ↦ ψ r t))
    (hs : s ∈ Icc (-B) B) :
    flatSurfaceEq2Rhs V ψ B g ε s t = weaklyNonlinearEq2Rhs V ψ B g ε s t := by
  obtain ⟨hVx, hVxy, hVxx⟩ := flatSurface_partials_eq hV hs
  obtain ⟨hψx, _, _⟩ := flatSurface_partials_eq hψ hs
  rw [flatSurfaceEq2Rhs_def, weaklyNonlinearEq2Rhs_def, flatSurfaceDN_def, flatSurfaceDN_def,
    hVx, hVxy, hVxx, hψx, norm_sq_gradient]; ring

/-- Equivalence between the flat-surface Dirichlet–Neumann formulation and the coordinate
weakly nonlinear PDE system on $[-B, B] \times \{B\}$. -/
theorem flatSurfaceSystem_iff_weaklyNonlinearSystem (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) :
    SatisfiesFlatSurfaceSystem V ψ B g ε ↔ SatisfiesWeaklyNonlinearSystem V ψ B g ε := by
  rw [satisfiesFlatSurfaceSystem_def, satisfiesWeaklyNonlinearSystem_def]
  constructor <;> rintro ⟨hV, hψ, h1, h2⟩ <;> refine ⟨hV, hψ, fun t s hs ↦ ?_, fun t s hs ↦ ?_⟩
  · rw [← flatSurfaceEq1Rhs_eq (hV t) (hψ t) hs]; simpa only [flatSurfaceDN_def] using h1 t s hs
  · rw [← flatSurfaceEq2Rhs_eq (hV t) (hψ t) hs]; exact h2 t s hs
  · rw [flatSurfaceEq1Rhs_eq (hV t) (hψ t) hs]; simpa only [flatSurfaceDN_def] using h1 t s hs
  · rw [flatSurfaceEq2Rhs_eq (hV t) (hψ t) hs]; exact h2 t s hs

/-- Free-surface parametrization in flat-surface variables
$[s + \epsilon\,\partial_s \beta(s, t),\, B + \epsilon\,\hat\partial_y \beta(s, t)]$. -/
def freeSurfaceFromFlat (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) : Plane :=
  point2 (s + ε * deriv (fun σ ↦ V (point2 σ B)) s) (B + ε * flatSurfaceDN B V s)

theorem freeSurfaceFromFlat_def (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    freeSurfaceFromFlat ε B V s =
      point2 (s + ε * deriv (fun σ ↦ V (point2 σ B)) s) (B + ε * flatSurfaceDN B V s) := by rfl

/-- Identification of `freeSurfaceFromFlat` with `eulerSurface` on $[-B, B]$ for any wedge
potential. -/
theorem freeSurfaceFromFlat_eq_eulerSurface {ε B s : ℝ} {V : Plane → ℝ}
    (hV : IsWedgePotential V) (hs : s ∈ Icc (-B) B) :
    freeSurfaceFromFlat ε B V s = eulerSurface ε B V s := by
  rw [freeSurfaceFromFlat_def, eulerSurface_def, (flatSurface_partials_eq hV hs).1,
    flatSurfaceDN_def]

/-- Dynamic Bernoulli right-hand side with the reversed positive kinetic-energy sign
$+\frac{1}{2} ((\partial_s \zeta)^2 + (\hat\partial_y \zeta)^2)$. -/
def literalSurfaceEq2Rhs (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) : ℝ :=
  -g * flatSurfaceDN B (fun r ↦ V r t) s +
    ε * (g * (deriv (flatSurfaceDN B (fun r ↦ V r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
        deriv (deriv (fun σ ↦ V (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s) +
      (1 / 2 : ℝ) * (deriv (fun σ ↦ ψ (point2 σ B) t) s ^ 2 +
        flatSurfaceDN B (fun r ↦ ψ r t) s ^ 2))

theorem literalSurfaceEq2Rhs_def (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) :
    literalSurfaceEq2Rhs V ψ B g ε s t =
      -g * flatSurfaceDN B (fun r ↦ V r t) s +
        ε * (g * (deriv (flatSurfaceDN B (fun r ↦ V r t)) s * deriv (fun σ ↦ V (point2 σ B) t) s -
            deriv (deriv (fun σ ↦ V (point2 σ B) t)) s * flatSurfaceDN B (fun r ↦ V r t) s) +
          (1 / 2 : ℝ) * (deriv (fun σ ↦ ψ (point2 σ B) t) s ^ 2 +
            flatSurfaceDN B (fun r ↦ ψ r t) s ^ 2)) := by rfl

/-- Every `SatisfiesWeaklyNonlinearSystem` solution with `ε ≠ 0` and nonvanishing surface
gradient `∇ψ(s, B, t) ≠ 0` refutes the reversed-sign dynamic Bernoulli equation
`literalSurfaceEq2Rhs`. -/
theorem eq_2_50_sign_disproof_of_sol {V ψ : Plane → ℝ → ℝ} {B g ε s t : ℝ}
    (hsys : SatisfiesWeaklyNonlinearSystem V ψ B g ε) (hε : ε ≠ 0) (hs : s ∈ Icc (-B) B)
    (hgrad : gradient (fun r ↦ ψ r t) (point2 s B) ≠ 0) :
    deriv (fun τ ↦ ψ (point2 s B) τ) t ≠ literalSurfaceEq2Rhs V ψ B g ε s t := by
  have hflat := (flatSurfaceSystem_iff_weaklyNonlinearSystem V ψ B g ε).mpr hsys
  obtain ⟨_, hψ, _, h2⟩ := (satisfiesFlatSurfaceSystem_def V ψ B g ε).mp hflat
  obtain ⟨hψx, _, _⟩ := flatSurface_partials_eq (hψ t) hs
  have hnorm_pos : 0 < deriv (fun σ ↦ ψ (point2 σ B) t) s ^ 2 +
      flatSurfaceDN B (fun r ↦ ψ r t) s ^ 2 := by
    rw [hψx, flatSurfaceDN_def, ← norm_sq_gradient]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad)
  intro heq
  rw [h2 t s hs, flatSurfaceEq2Rhs_def, literalSurfaceEq2Rhs_def] at heq
  exact (mul_ne_zero hε hnorm_pos.ne') (by linarith)

private lemma lowestMode_slice_derivs (B s : ℝ) :
    deriv (fun σ ↦ lowestMode B (point2 σ B)) s = partialX (lowestMode B) (point2 s B) ∧
    deriv (fun σ ↦ lowestMode B (point2 σ B)) s = Real.sqrt (3 / (2 * B ^ 5)) * B := by
  have hL : (fun σ ↦ lowestMode B (point2 σ B)) = fun σ ↦ Real.sqrt (3 / (2 * B ^ 5)) * B * σ :=
    funext fun σ ↦ by simp [lowestMode_def]; ring
  exact ⟨deriv_slice_x ((contDiff_lowestMode (n := 1) B).differentiable one_ne_zero _),
    by rw [hL]; simp⟩

/-- Explicit discrepancy between the reversed-sign dynamic right-hand side `literalSurfaceEq2Rhs`
and `weaklyNonlinearEq2Rhs` on `V = 0` and `ψ = lowestMode B`. -/
theorem eq_2_50_rhs_ne_weaklyNonlinearEq2Rhs {B : ℝ} (hB : 0 < B) (g ε s : ℝ) (hε : ε ≠ 0) :
    let V : Plane → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : Plane → ℝ → ℝ := fun r _ ↦ lowestMode B r
    literalSurfaceEq2Rhs V ψ B g ε s 0 ≠ weaklyNonlinearEq2Rhs V ψ B g ε s 0 := by
  intro V ψ
  obtain ⟨hdx, hdval⟩ := lowestMode_slice_derivs B s
  have h0y : ∀ σ, flatSurfaceDN B (fun _ ↦ (0 : ℝ)) σ = 0 :=
    fun σ ↦ by rw [flatSurfaceDN_def, partialY_const]
  have hdn0 : deriv (flatSurfaceDN B (fun _ ↦ (0 : ℝ))) s = 0 := by rw [funext h0y, deriv_const]
  have hVdx : deriv (fun σ ↦ V (point2 σ B) 0) s = 0 := deriv_const s 0
  have hVdxx : deriv (fun σ ↦ deriv (fun τ ↦ V (point2 τ B) 0) σ) s = 0 := by
    rw [show (fun σ ↦ deriv (fun τ ↦ V (point2 τ B) 0) σ) = fun _ ↦ (0 : ℝ) from
      funext fun σ ↦ deriv_const σ 0, deriv_const]
  have hpos : 0 < deriv (fun σ ↦ lowestMode B (point2 σ B)) s ^ 2 +
      flatSurfaceDN B (lowestMode B) s ^ 2 := by
    have hpx_pos : 0 < deriv (fun σ ↦ lowestMode B (point2 σ B)) s := by
      rw [hdval]; exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hB
    nlinarith [sq_pos_of_pos hpx_pos, sq_nonneg (flatSurfaceDN B (lowestMode B) s)]
  have hxy0 : partialXY (fun _ : Plane ↦ (0 : ℝ)) (point2 s B) = 0 := by
    rw [partialXY_def, show partialY (fun _ : Plane ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ partialY_const 0 _, partialX_const]
  have hyy0 : partialYY (fun _ : Plane ↦ (0 : ℝ)) (point2 s B) = 0 := by
    rw [partialYY_def, show partialY (fun _ : Plane ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ partialY_const 0 _, partialY_const]
  rw [literalSurfaceEq2Rhs_def, weaklyNonlinearEq2Rhs_def]
  change -g * flatSurfaceDN B (fun _ ↦ 0) s + ε * (g * (deriv (flatSurfaceDN B (fun _ ↦ 0)) s *
      deriv (fun σ ↦ V (point2 σ B) 0) s - deriv (deriv (fun σ ↦ V (point2 σ B) 0)) s *
      flatSurfaceDN B (fun _ ↦ 0) s) + (1 / 2 : ℝ) * (deriv (fun σ ↦ lowestMode B (point2 σ B))
      s ^ 2 + flatSurfaceDN B (lowestMode B) s ^ 2)) ≠
    -g * partialY (fun _ ↦ 0) (point2 s B) + ε * (g * (partialXY (fun _ ↦ 0) (point2 s B) *
      partialX (fun _ ↦ 0) (point2 s B) + partialYY (fun _ ↦ 0) (point2 s B) *
      partialY (fun _ ↦ 0) (point2 s B)) -
      (1 / 2 : ℝ) * ‖gradient (lowestMode B) (point2 s B)‖ ^ 2)
  rw [h0y s, hdn0, hVdx, hVdxx, partialY_const, partialX_const, hxy0, hyy0,
    norm_sq_gradient, ← hdx, ← flatSurfaceDN_def B (lowestMode B) s]
  intro heq; exact (mul_ne_zero hε hpos.ne') (by linarith)

/-- Explicit counterexample to the reversed-sign dynamic Bernoulli equation: for `B > 0`, `ε ≠ 0`,
`g`, and `s`, the wedge potentials `V(r, t) = t * Φ₁(r)` and
`ψ(r, t) = Φ₁(r) - t * ((ε / 2) * ‖∇Φ₁(s, B)‖²)` satisfy the kinematic flat-surface equation at
`t = 0` for all `σ ∈ [-B, B]` and satisfy `flatSurfaceEq2Rhs` at `(s, 0)` while refuting
`literalSurfaceEq2Rhs`. -/
theorem eq_2_50_sign_disproof {B : ℝ} (hB : 0 < B) (g ε s : ℝ) (hε : ε ≠ 0) :
    let c : ℝ := (ε / 2 : ℝ) * ‖gradient (lowestMode B) (point2 s B)‖ ^ 2
    let V : Plane → ℝ → ℝ := fun r t ↦ t * lowestMode B r
    let ψ : Plane → ℝ → ℝ := fun r t ↦ lowestMode B r - t * c
    (∀ t, IsWedgePotential (fun r ↦ V r t)) ∧
    (∀ t, IsWedgePotential (fun r ↦ ψ r t)) ∧
    (∀ σ ∈ Icc (-B) B,
      deriv (fun τ ↦ flatSurfaceDN B (fun r ↦ V r τ) σ) 0 = flatSurfaceEq1Rhs V ψ B ε σ 0) ∧
    deriv (fun τ ↦ ψ (point2 s B) τ) 0 = flatSurfaceEq2Rhs V ψ B g ε s 0 ∧
    deriv (fun τ ↦ ψ (point2 s B) τ) 0 ≠ literalSurfaceEq2Rhs V ψ B g ε s 0 := by
  intro c V ψ
  have hV0_fun : (fun r ↦ V r 0) = fun _ ↦ (0 : ℝ) := funext fun r ↦ by simp [V]
  have hψ0_fun : (fun r ↦ ψ r 0) = lowestMode B := funext fun r ↦ by simp [ψ]
  have hV_dt : ∀ σ, deriv (fun τ ↦ flatSurfaceDN B (fun r ↦ V r τ) σ) 0 =
      flatSurfaceDN B (lowestMode B) σ := fun σ ↦ by
    rw [show (fun τ ↦ flatSurfaceDN B (fun r ↦ V r τ) σ) =
        fun τ ↦ τ * flatSurfaceDN B (lowestMode B) σ from funext fun τ ↦ by
      rw [flatSurfaceDN_def, flatSurfaceDN_def,
        partialY_const_mul τ ((contDiff_lowestMode (n := 1) B).differentiable one_ne_zero _)]]
    simp
  have hψ_dt : deriv (fun τ ↦ ψ (point2 s B) τ) 0 = -c := by
    change deriv (fun τ ↦ lowestMode B (point2 s B) - τ * c) 0 = -c; simp
  have h0_eq : flatSurfaceDN B (fun r ↦ V r 0) = fun _ ↦ 0 := funext fun σ ↦ by
    rw [flatSurfaceDN_def, hV0_fun, partialY_const]
  have hVx0 : ∀ σ, deriv (fun τ ↦ V (point2 τ B) 0) σ = 0 := fun σ ↦ by
    rw [show (fun τ ↦ V (point2 τ B) 0) = fun _ ↦ 0 from funext fun _ ↦ by simp [V], deriv_const]
  obtain ⟨hdx, hdval⟩ := lowestMode_slice_derivs B s
  have hc_ne : c ≠ 0 := by
    have hpx_pos : 0 < partialX (lowestMode B) (point2 s B) := by
      rw [← hdx, hdval]; exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hB
    have hn_pos : 0 < ‖gradient (lowestMode B) (point2 s B)‖ ^ 2 := by
      rw [norm_sq_gradient]
      nlinarith [sq_pos_of_pos hpx_pos, sq_nonneg (partialY (lowestMode B) (point2 s B))]
    exact mul_ne_zero (div_ne_zero hε two_ne_zero) hn_pos.ne'
  have hnorm_eq : deriv (fun σ ↦ ψ (point2 σ B) 0) s ^ 2 +
      flatSurfaceDN B (fun r ↦ ψ r 0) s ^ 2 = ‖gradient (lowestMode B) (point2 s B)‖ ^ 2 := by
    rw [show (fun σ ↦ ψ (point2 σ B) 0) = fun σ ↦ lowestMode B (point2 σ B) from
        funext fun σ ↦ by simp [ψ], hψ0_fun, hdx, flatSurfaceDN_def, norm_sq_gradient]
  refine ⟨fun t ↦ isWedgePotential_const_mul (isWedgePotential_lowestMode B) t, fun t ↦ by
    simpa [ψ, sub_eq_add_neg] using
      isWedgePotential_add (isWedgePotential_lowestMode B) (isWedgePotential_const (-(t * c))),
    fun σ _ ↦ by rw [hV_dt σ, flatSurfaceEq1Rhs_def, hψ0_fun, h0_eq, hVx0 σ]; ring, ?_, ?_⟩
  · rw [hψ_dt, flatSurfaceEq2Rhs_def, h0_eq, hVx0 s,
      show deriv (fun τ ↦ deriv (fun u ↦ V (point2 u B) 0) τ) s = 0 from by
        rw [funext hVx0, deriv_const],
      show deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 from deriv_const s 0, hnorm_eq]
    dsimp [c]; ring
  · rw [hψ_dt, literalSurfaceEq2Rhs_def, h0_eq, hVx0 s,
      show deriv (fun τ ↦ deriv (fun u ↦ V (point2 u B) 0) τ) s = 0 from by
        rw [funext hVx0, deriv_const],
      show deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 from deriv_const s 0, hnorm_eq]
    intro heq; exact hc_ne (by dsimp [c] at heq ⊢; linarith)

/-- Integration-by-parts expression for the quadratic Euler volume coefficient with an unhalved
boundary bracket. -/
def literalAppendixI2Rhs (B : ℝ) (V : Plane → ℝ) : ℝ :=
  -(∫ s in (-B)..B, partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s) +
    (partialX V (point2 B B) * partialY V (point2 B B) -
      partialX V (point2 (-B) B) * partialY V (point2 (-B) B))

theorem literalAppendixI2Rhs_def (B : ℝ) (V : Plane → ℝ) :
    literalAppendixI2Rhs B V =
      -(∫ s in (-B)..B, partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s) +
        (partialX V (point2 B B) * partialY V (point2 B B) -
          partialX V (point2 (-B) B) * partialY V (point2 (-B) B)) := by rfl

/-- Refutation of the unhalved boundary-bracket volume formula: for $V(x, y) = x y$ and $B > 0$,
`literalAppendixI2Rhs B V = 0`, whereas the exact coefficient `eulerVolumeQuadCoeff B V` equals
$-B^2 \ne 0$. -/
theorem appendix_ibp_unhalved_disproof {B : ℝ} (hB : 0 < B) :
    let V : Plane → ℝ := fun r ↦ r 0 * r 1
    IsWedgePotential V ∧
      literalAppendixI2Rhs B V = 0 ∧
      eulerVolumeQuadCoeff B V = -B ^ 2 ∧
      literalAppendixI2Rhs B V ≠ eulerVolumeQuadCoeff B V := by
  intro V
  have hpx : ∀ x y : ℝ, partialX V (point2 x y) = y := fun x y ↦ by
    rw [← deriv_slice_x (((contDiff_coord0 (n := 1)).mul
      (contDiff_coord1 (n := 1))).differentiable one_ne_zero _)]
    simp [point2_zero_apply, point2_one_apply]
  have hpy : ∀ x y : ℝ, partialY V (point2 x y) = x := fun x y ↦ by
    rw [← deriv_slice_y (((contDiff_coord0 (n := 1)).mul
      (contDiff_coord1 (n := 1))).differentiable one_ne_zero _)]
    simp [point2_zero_apply, point2_one_apply]
  have hibp := eulerVolumeQuadCoeff_eq_ibp hB.le isWedgePotential_xy
  have hcoeff := (eulerVolumeQuadCoeff_xy_ne_zero hB).1
  have hlit : literalAppendixI2Rhs B V = 0 := by
    have hdiff : literalAppendixI2Rhs B V - eulerVolumeQuadCoeff B V =
        (partialX V (point2 B B) * partialY V (point2 B B) -
          partialX V (point2 (-B) B) * partialY V (point2 (-B) B)) / 2 := by
      rw [literalAppendixI2Rhs_def, hibp]; ring
    rw [hpx, hpy, hpx, hpy, hcoeff] at hdiff; linarith
  exact ⟨isWedgePotential_xy, hlit, hcoeff, by rw [hlit, hcoeff]; nlinarith⟩

/-! ### Parity Selection, Even-Subspace Invariance, and `(1, 1, 2)` Counterexamples -/

private def modeParitySign (n : ℕ) : ℝ := if Even n then 1 else -1

private lemma deriv_comp_neg_at {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f (-s)) :
    deriv (fun τ ↦ f (-τ)) s = -deriv f (-s) := by
  change deriv (f ∘ Neg.neg) s = _
  rw [deriv_comp s hf (hasDerivAt_neg s).differentiableAt, (hasDerivAt_neg s).deriv]
  ring

private lemma surfaceMode_neg_parity (B : ℝ) (n : ℕ) (s : ℝ) :
    surfaceMode B n (-s) = modeParitySign n * surfaceMode B n s := by
  dsimp [modeParitySign]; split_ifs with hev
  · rw [one_mul, surfaceMode_neg_of_even B hev]
  · rw [neg_one_mul, surfaceMode_neg_of_odd B (Nat.not_even_iff_odd.mp hev)]

private lemma deriv_surfaceMode_neg_parity (B : ℝ) (n : ℕ) (s : ℝ) :
    deriv (surfaceMode B n) (-s) = -modeParitySign n * deriv (surfaceMode B n) s := by
  have h1 := deriv_comp_neg_at
    (((contDiff_surfaceMode (k := 1) B n).differentiable one_ne_zero) (-s))
  rw [show (fun τ ↦ surfaceMode B n (-τ)) = fun τ ↦ modeParitySign n * surfaceMode B n τ from
    funext (surfaceMode_neg_parity B n), deriv_const_mul_field] at h1
  linarith

private lemma secondDeriv_surfaceMode_neg_parity (B : ℝ) (n : ℕ) (s : ℝ) :
    deriv (deriv (surfaceMode B n)) (-s) =
      modeParitySign n * deriv (deriv (surfaceMode B n)) s := by
  have hd : Differentiable ℝ (deriv (surfaceMode B n)) := by
    rw [show deriv (surfaceMode B n) = fun σ ↦ partialX (normalMode B n) (point2 σ B) from
      funext fun σ ↦ (partialX_normalMode_restSurface B n σ).symm]
    exact ((contDiff_partialX (n := 1) (contDiff_normalMode B n)).comp
      (contDiff_point2 contDiff_id contDiff_const)).differentiable one_ne_zero
  have h1 := deriv_comp_neg_at (hd (-s))
  rw [show (fun τ ↦ deriv (surfaceMode B n) (-τ)) = fun τ ↦
    (-modeParitySign n) * deriv (surfaceMode B n) τ from
    funext (deriv_surfaceMode_neg_parity B n), deriv_const_mul_field] at h1
  linarith

private lemma modeParitySign_mul_eq_neg_one {n₁ n₂ m : ℕ} (hodd : Odd (n₁ + n₂ + m)) :
    modeParitySign n₁ * modeParitySign n₂ * modeParitySign m = -1 := by
  rcases Nat.even_or_odd n₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases Nat.even_or_odd n₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ <;>
    rcases Nat.even_or_odd m with ⟨k₃, rfl⟩ | ⟨k₃, rfl⟩ <;>
    obtain ⟨t, ht⟩ := hodd <;>
    first
    | omega
    | simp [modeParitySign, show Even (k₁ + k₁) from ⟨k₁, rfl⟩,
        show Even (k₂ + k₂) from ⟨k₂, rfl⟩, show Even (k₃ + k₃) from ⟨k₃, rfl⟩,
        show ¬ Even (2 * k₁ + 1) by simp, show ¬ Even (2 * k₂ + 1) by simp,
        show ¬ Even (2 * k₃ + 1) by simp]

private lemma integral_eq_zero_of_odd_fun (B : ℝ) {f : ℝ → ℝ} (hf : ∀ s, f (-s) = -f s) :
    (∫ s in (-B)..B, f s) = 0 := by
  have h1 : (∫ s in (-B)..B, f (-s)) = ∫ s in (-B)..B, f s := by
    simp [intervalIntegral.integral_comp_neg (f := f) (a := -B) (b := B)]
  have h2 : (∫ s in (-B)..B, f (-s)) = -∫ s in (-B)..B, f s := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private lemma integral_triple_odd_eq_zero (B : ℝ) {f₁ f₂ f₃ : ℝ → ℝ} {s₁ s₂ s₃ : ℝ}
    (h1 : ∀ s, f₁ (-s) = s₁ * f₁ s) (h2 : ∀ s, f₂ (-s) = s₂ * f₂ s)
    (h3 : ∀ s, f₃ (-s) = s₃ * f₃ s) (hs : s₁ * s₂ * s₃ = -1) :
    (∫ s in (-B)..B, f₁ s * f₂ s * f₃ s) = 0 :=
  integral_eq_zero_of_odd_fun B fun s ↦ by
    rw [h1, h2, h3]
    calc s₁ * f₁ s * (s₂ * f₂ s) * (s₃ * f₃ s)
        = (s₁ * s₂ * s₃) * (f₁ s * f₂ s * f₃ s) := by ring
      _ = -(f₁ s * f₂ s * f₃ s) := by rw [hs]; ring

/-- Vanishing of the triple surface overlap integral $I_{n_1, n_2, m}$ whenever $n_1 + n_2 + m$
is odd. -/
theorem tripleIntegral0_eq_zero_of_odd_sum (B : ℝ) {n₁ n₂ m : ℕ} (hodd : Odd (n₁ + n₂ + m)) :
    tripleIntegral0 B n₁ n₂ m = 0 :=
  tripleIntegral0_def B n₁ n₂ m ▸ integral_triple_odd_eq_zero B (surfaceMode_neg_parity B n₁)
    (surfaceMode_neg_parity B n₂) (surfaceMode_neg_parity B m)
    (modeParitySign_mul_eq_neg_one hodd)

/-- Vanishing of the first-derivative triple surface overlap integral whenever $n_1 + n_2 + m$ is
odd. -/
theorem tripleIntegralDeriv_eq_zero_of_odd_sum (B : ℝ) {n₁ n₂ m : ℕ} (hodd : Odd (n₁ + n₂ + m)) :
    tripleIntegralDeriv B n₁ n₂ m = 0 :=
  tripleIntegralDeriv_def B n₁ n₂ m ▸ integral_triple_odd_eq_zero B
    (deriv_surfaceMode_neg_parity B n₁) (deriv_surfaceMode_neg_parity B n₂)
    (surfaceMode_neg_parity B m) (by linarith [modeParitySign_mul_eq_neg_one hodd])

/-- Vanishing of the second-derivative triple surface overlap integral whenever $n_1 + n_2 + m$ is
odd. -/
theorem tripleIntegralSecondDeriv_eq_zero_of_odd_sum (B : ℝ) {n₁ n₂ m : ℕ}
    (hodd : Odd (n₁ + n₂ + m)) : tripleIntegralSecondDeriv B n₁ n₂ m = 0 :=
  tripleIntegralSecondDeriv_def B n₁ n₂ m ▸ integral_triple_odd_eq_zero B
    (secondDeriv_surfaceMode_neg_parity B n₁) (surfaceMode_neg_parity B n₂)
    (surfaceMode_neg_parity B m) (modeParitySign_mul_eq_neg_one hodd)

/-- Vanishing of the cubic interaction coefficient $\mathcal{A}(n_1, n_2, m)$ whenever
$n_1 + n_2 + m$ is odd. -/
theorem interactionA_eq_zero_of_odd_sum (B g : ℝ) {n₁ n₂ m : ℕ} (hodd : Odd (n₁ + n₂ + m)) :
    interactionA B g n₁ n₂ m = 0 := by
  rw [interactionA_def, tripleIntegralDeriv_eq_zero_of_odd_sum B hodd,
    tripleIntegralSecondDeriv_eq_zero_of_odd_sum B hodd, mul_zero, mul_zero, sub_zero]

/-- Vanishing of the cubic interaction coefficient $\mathcal{B}(n_1, n_2, m)$ whenever
$n_1 + n_2 + m$ is odd. -/
theorem interactionB_eq_zero_of_odd_sum (B g : ℝ) {n₁ n₂ m : ℕ} (hodd : Odd (n₁ + n₂ + m)) :
    interactionB B g n₁ n₂ m = 0 := by
  rw [interactionB_def, tripleIntegralDeriv_eq_zero_of_odd_sum B hodd,
    tripleIntegral0_eq_zero_of_odd_sum B hodd, mul_zero, zero_add]

/-- The flat-surface Dirichlet–Neumann operator preserves even spatial parity on $[-B, B]$. -/
theorem flatSurfaceDN_even_of_even {B s : ℝ} {u : Plane → ℝ} (hu : IsWedgePotential u)
    (heven : ∀ x y, u (point2 (-x) y) = u (point2 x y)) (hs : s ∈ Icc (-B) B) :
    flatSurfaceDN B u (-s) = flatSurfaceDN B u s := by
  have hr1 : point2 (-s) B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
  have hr2 : point2 s B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
  rw [flatSurfaceDN_def, flatSurfaceDN_def, ← deriv_slice_y (hu.differentiableAt hr1),
    ← deriv_slice_y (hu.differentiableAt hr2),
    show (fun y ↦ u (point2 (-s) y)) = fun y ↦ u (point2 s y) from funext fun y ↦ heven s y]

private lemma even_potential_partials_neg {B s : ℝ} {u : Plane → ℝ} (hu : IsWedgePotential u)
    (heven : ∀ x y, u (point2 (-x) y) = u (point2 x y)) (hs : s ∈ Icc (-B) B) :
    partialY u (point2 (-s) B) = partialY u (point2 s B) ∧
    partialX u (point2 (-s) B) = -partialX u (point2 s B) ∧
    partialXY u (point2 (-s) B) = -partialXY u (point2 s B) ∧
    partialYY u (point2 (-s) B) = partialYY u (point2 s B) := by
  have hr1 : point2 (-s) B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
  have hr2 : point2 s B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
  have hc1 : ContinuousAt (fun σ : ℝ ↦ point2 σ B) s :=
    (continuous_point2 continuous_id continuous_const).continuousAt
  have hc2 : ContinuousAt (fun σ : ℝ ↦ point2 (-σ) B) s :=
    (continuous_point2 continuous_id.neg continuous_const).continuousAt
  have hY_ev : (fun σ ↦ partialY u (point2 (-σ) B)) =ᶠ[𝓝 s] fun σ ↦ partialY u (point2 σ B) := by
    filter_upwards [hc2.eventually ((hu.contDiffAt hr1).eventually (by norm_num)),
      hc1.eventually ((hu.contDiffAt hr2).eventually (by norm_num))] with σ h1 h2
    rw [← deriv_slice_y (h1.differentiableAt (by norm_num)),
      ← deriv_slice_y (h2.differentiableAt (by norm_num)),
      show (fun y ↦ u (point2 (-σ) y)) = fun y ↦ u (point2 σ y) from funext (heven σ)]
  have hX_ev : (fun σ ↦ partialX u (point2 (-σ) B)) =ᶠ[𝓝 s]
      fun σ ↦ -partialX u (point2 σ B) := by
    filter_upwards [hc2.eventually ((hu.contDiffAt hr1).eventually (by norm_num)),
      hc1.eventually ((hu.contDiffAt hr2).eventually (by norm_num))] with σ h1 h2
    have hcomp := deriv_comp_neg_at
      (hasDerivAt_slice_x (h1.differentiableAt (by norm_num))).differentiableAt
    rw [show (fun τ ↦ u (point2 (-τ) B)) = fun τ ↦ u (point2 τ B) from
      funext fun τ ↦ heven τ B] at hcomp
    rw [← deriv_slice_x (h1.differentiableAt (by norm_num)),
      ← deriv_slice_x (h2.differentiableAt (by norm_num))]
    linarith
  have hXY : partialXY u (point2 (-s) B) = -partialXY u (point2 s B) := by
    have hcomp := deriv_comp_neg_at (hasDerivAt_slice_x ((contDiffAt_partialY (k := 1)
      (hu.contDiffAt hr1)).differentiableAt one_ne_zero)).differentiableAt
    rw [hY_ev.deriv_eq] at hcomp
    rw [partialXY_def, partialXY_def,
      ← deriv_slice_x ((contDiffAt_partialY (k := 1) (hu.contDiffAt hr1)).differentiableAt
        one_ne_zero),
      ← deriv_slice_x ((contDiffAt_partialY (k := 1) (hu.contDiffAt hr2)).differentiableAt
        one_ne_zero)]
    linarith
  have hXX : partialXX u (point2 (-s) B) = partialXX u (point2 s B) := by
    have hcomp := deriv_comp_neg_at (hasDerivAt_slice_x ((contDiffAt_partialX (k := 1)
      (hu.contDiffAt hr1)).differentiableAt one_ne_zero)).differentiableAt
    rw [hX_ev.deriv_eq, show (fun σ ↦ -partialX u (point2 σ B)) =
      -(fun σ ↦ partialX u (point2 σ B)) from rfl, deriv.neg] at hcomp
    rw [partialXX_def, partialXX_def,
      ← deriv_slice_x ((contDiffAt_partialX (k := 1) (hu.contDiffAt hr1)).differentiableAt
        one_ne_zero),
      ← deriv_slice_x ((contDiffAt_partialX (k := 1) (hu.contDiffAt hr2)).differentiableAt
        one_ne_zero)]
    linarith
  exact ⟨hY_ev.self_of_nhds, hX_ev.self_of_nhds, hXY, by
    linarith [hu.partialXX_add_partialYY_eq_zero hr1, hu.partialXX_add_partialYY_eq_zero hr2, hXX]⟩

/-- PDE-level even-subspace invariance: if $V(\cdot, t)$ and $\psi(\cdot, t)$ are even in $x$,
then both weakly nonlinear right-hand sides are even in $s$ on $[-B, B]$. -/
theorem weaklyNonlinear_even_invariance {V ψ : Plane → ℝ → ℝ} {B g ε s t : ℝ}
    (hV : IsWedgePotential (fun r ↦ V r t)) (hψ : IsWedgePotential (fun r ↦ ψ r t))
    (hV_even : ∀ x y, V (point2 (-x) y) t = V (point2 x y) t)
    (hψ_even : ∀ x y, ψ (point2 (-x) y) t = ψ (point2 x y) t) (hs : s ∈ Icc (-B) B) :
    weaklyNonlinearEq1Rhs V ψ B ε (-s) t = weaklyNonlinearEq1Rhs V ψ B ε s t ∧
      weaklyNonlinearEq2Rhs V ψ B g ε (-s) t = weaklyNonlinearEq2Rhs V ψ B g ε s t := by
  obtain ⟨hVy, hVx, hVxy, hVyy⟩ := even_potential_partials_neg hV hV_even hs
  obtain ⟨hψy, hψx, hψxy, hψyy⟩ := even_potential_partials_neg hψ hψ_even hs
  rw [weaklyNonlinearEq1Rhs_def, weaklyNonlinearEq1Rhs_def, weaklyNonlinearEq2Rhs_def,
    weaklyNonlinearEq2Rhs_def, norm_sq_gradient, norm_sq_gradient,
    hVy, hVx, hVxy, hVyy, hψy, hψx, hψxy, hψyy]
  constructor <;> ring

private lemma sum_interaction_eq_zero_of_even (S : Finset ℕ) (K : ℕ → ℕ → ℝ) {x y : ℕ → ℝ}
    (hx : ∀ n, Odd n → x n = 0) (hy : ∀ n, Odd n → y n = 0)
    (hK : ∀ n₁ n₂, Even n₁ → Even n₂ → K n₁ n₂ = 0) :
    ∑ n₁ ∈ S, ∑ n₂ ∈ S, K n₁ n₂ * x n₁ * y n₂ = 0 :=
  Finset.sum_eq_zero fun n₁ _ ↦ Finset.sum_eq_zero fun n₂ _ ↦ by
    rcases Nat.even_or_odd n₁ with h1 | h1 <;> rcases Nat.even_or_odd n₂ with h2 | h2
    · rw [hK n₁ n₂ h1 h2, zero_mul, zero_mul]
    · rw [hy n₂ h2, mul_zero]
    · rw [hx n₁ h1, mul_zero, zero_mul]
    · rw [hx n₁ h1, mul_zero, zero_mul]

/-- Spectral-level even-subspace invariance for `spectralRhsB`: if all odd-indexed modes vanish,
then the forcing on every odd mode `m` vanishes. -/
theorem spectralRhsB_even_invariant (B g ε : ℝ) (S : Finset ℕ) {b a : ℕ → ℝ}
    (hb : ∀ n, Odd n → b n = 0) (ha : ∀ n, Odd n → a n = 0) {m : ℕ} (hm : Odd m) :
    spectralRhsB B g ε S b a m = 0 := by
  rw [spectralRhsB_def, ha m hm, zero_add, sum_interaction_eq_zero_of_even S _ ha hb
    (fun n₁ n₂ h1 h2 ↦ interactionA_eq_zero_of_odd_sum B g ((h1.add h2).add_odd hm)), mul_zero]

/-- Spectral-level even-subspace invariance for `spectralRhsA`: if all odd-indexed modes vanish,
then the forcing on every odd mode `m` vanishes. -/
theorem spectralRhsA_even_invariant (B g ε : ℝ) (S : Finset ℕ) {b a : ℕ → ℝ}
    (hb : ∀ n, Odd n → b n = 0) (ha : ∀ n, Odd n → a n = 0) {m : ℕ} (hm : Odd m) :
    spectralRhsA B g ε S b a m = 0 := by
  rw [spectralRhsA_def, hb m hm, mul_zero, zero_add,
    sum_interaction_eq_zero_of_even S _ hb hb
      (fun n₁ n₂ h1 h2 ↦ interactionA_eq_zero_of_odd_sum B g ((h1.add h2).add_odd hm)),
    sum_interaction_eq_zero_of_even S _ ha ha
      (fun n₁ n₂ h1 h2 ↦ interactionB_eq_zero_of_odd_sum B g ((h1.add h2).add_odd hm)),
    mul_zero, mul_zero, sub_zero]

/-- Exact closed form of the `(1, 1, 2)` triple overlap integral:
`I_{1, 1, 2} = -12 * sin u₂ / (u₂ ^ 3 * tildeC B 2)`. -/
theorem tripleIntegral0_1_1_2_eq {B : ℝ} (hB : 0 < B) :
    tripleIntegral0 B 1 1 2 =
      -12 * Real.sin (scaledWavenumber 2) / (scaledWavenumber 2 ^ 3 * tildeC B 2) := by
  set u := scaledWavenumber 2
  set α := modeWavenumber B 2
  have hu_mem := scaledWavenumber_even_mem 0
  have hu_pos : 0 < u := by linarith [hu_mem.1, Real.pi_pos]
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hα_val : α = u / B := modeWavenumber_def B 2
  have hα_ne : α ≠ 0 := (hα_val ▸ div_pos hu_pos hB).ne'
  have hαB : α * B = u := modeWavenumber_mul_self hB.ne' 2
  have hcos_ne : Real.cos u ≠ 0 := cos_scaledWavenumber_ne_zero le_rfl
  have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hC_pos : 0 < tildeC B 2 := tildeC_pos hB le_rfl
  have hsinh_eq : Real.sinh u = -(Real.sin u / Real.cos u) * Real.cosh u := by
    have ht : Real.tanh u = -(Real.sin u / Real.cos u) := by
      rw [← Real.tan_eq_sin_div_cos]; linarith [(scaledWavenumber_even_spec 0).2]
    rw [Real.tanh_eq_sinh_div_cosh] at ht
    exact (div_eq_iff hcosh_ne).mp ht
  let Fh : ℝ → ℝ := fun s ↦
    (s ^ 2 / α + 2 / α ^ 3) * Real.sinh (α * s) - (2 * s / α ^ 2) * Real.cosh (α * s)
  have hFh : ∀ s ∈ uIcc (-B) B, HasDerivAt Fh (s ^ 2 * Real.cosh (α * s)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun τ ↦ τ ^ 2 / α + 2 / α ^ 3) (2 * s / α) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const α).add_const (2 / α ^ 3)
    have hd2 : HasDerivAt (fun τ ↦ Real.sinh (α * τ)) (Real.cosh (α * s) * α) s :=
      (Real.hasDerivAt_sinh (α * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul α)
    have hd3 : HasDerivAt (fun τ ↦ 2 * τ / α ^ 2) (2 / α ^ 2) s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).div_const (α ^ 2)
    have hd4 : HasDerivAt (fun τ ↦ Real.cosh (α * τ)) (Real.sinh (α * s) * α) s :=
      (Real.hasDerivAt_cosh (α * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul α)
    convert (hd1.mul hd2).sub (hd3.mul hd4) using 1; field_simp [hα_ne]; ring
  let Fc : ℝ → ℝ := fun s ↦
    (s ^ 2 / α - 2 / α ^ 3) * Real.sin (α * s) + (2 * s / α ^ 2) * Real.cos (α * s)
  have hFc : ∀ s ∈ uIcc (-B) B, HasDerivAt Fc (s ^ 2 * Real.cos (α * s)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun τ ↦ τ ^ 2 / α - 2 / α ^ 3) (2 * s / α) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const α).sub_const (2 / α ^ 3)
    have hd2 : HasDerivAt (fun τ ↦ Real.sin (α * τ)) (Real.cos (α * s) * α) s :=
      (Real.hasDerivAt_sin (α * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul α)
    have hd3 : HasDerivAt (fun τ ↦ 2 * τ / α ^ 2) (2 / α ^ 2) s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).div_const (α ^ 2)
    have hd4 : HasDerivAt (fun τ ↦ Real.cos (α * τ)) (-Real.sin (α * s) * α) s :=
      (Real.hasDerivAt_cos (α * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul α)
    convert (hd1.mul hd2).add (hd3.mul hd4) using 1; field_simp [hα_ne]; ring
  have hIh : (∫ s in (-B)..B, s ^ 2 * Real.cosh (α * s)) =
      2 * ((B ^ 2 / α + 2 / α ^ 3) * Real.sinh u - (2 * B / α ^ 2) * Real.cosh u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFh
      (((continuous_pow 2).mul (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    dsimp [Fh]; rw [show α * -B = -u by rw [← hαB]; ring, hαB, Real.sinh_neg, Real.cosh_neg]; ring
  have hIc : (∫ s in (-B)..B, s ^ 2 * Real.cos (α * s)) =
      2 * ((B ^ 2 / α - 2 / α ^ 3) * Real.sin u + (2 * B / α ^ 2) * Real.cos u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFc
      (((continuous_pow 2).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    dsimp [Fc]; rw [show α * -B = -u by rw [← hαB]; ring, hαB, Real.sin_neg, Real.cos_neg]; ring
  have hIxi : (∫ s in (-B)..B, s ^ 2 * tildeXi B 2 s) = -8 * B ^ 3 * Real.sin u / u ^ 3 := by
    have hsplit : (fun s ↦ s ^ 2 * tildeXi B 2 s) = fun s ↦
        (Real.cos u / Real.cosh u) * (s ^ 2 * Real.cosh (α * s)) + s ^ 2 * Real.cos (α * s) :=
      funext fun s ↦ by rw [tildeXi_def, edgeFun_def]; ring
    have hc1 : Continuous (fun s ↦
        (Real.cos u / Real.cosh u) * (s ^ 2 * Real.cosh (α * s))) :=
      continuous_const.mul ((continuous_pow 2).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
    have hc2 : Continuous (fun s ↦ s ^ 2 * Real.cos (α * s)) :=
      (continuous_pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [hsplit, intervalIntegral.integral_add
        (hc1.intervalIntegrable (-B) B) (hc2.intervalIntegrable (-B) B),
      intervalIntegral.integral_const_mul, hIh, hIc, hsinh_eq, hα_val]
    field_simp [hB.ne', hu_ne, hcos_ne, hcosh_ne]; ring
  have hprod : (fun s ↦ surfaceMode B 1 s * surfaceMode B 1 s * surfaceMode B 2 s) =
      fun s ↦ (3 / (2 * B ^ 3 * tildeC B 2)) * (s ^ 2 * tildeXi B 2 s) := funext fun s ↦ by
    rw [surfaceMode_one, lowestMode_def, point2_zero_apply, point2_one_apply,
      surfaceMode_of_even hB.ne' le_rfl even_two s]
    have hsq : Real.sqrt (3 / (2 * B ^ 5)) ^ 2 = 3 / (2 * B ^ 5) := Real.sq_sqrt (by positivity)
    calc Real.sqrt (3 / (2 * B ^ 5)) * s * B * (Real.sqrt (3 / (2 * B ^ 5)) * s * B) *
          ((tildeC B 2)⁻¹ * tildeXi B 2 s)
        = Real.sqrt (3 / (2 * B ^ 5)) ^ 2 * B ^ 2 * (tildeC B 2)⁻¹ * (s ^ 2 * tildeXi B 2 s) := by
          ring
      _ = (3 / (2 * B ^ 3 * tildeC B 2)) * (s ^ 2 * tildeXi B 2 s) := by
          rw [hsq]; field_simp [hB.ne', hC_pos.ne']
  rw [tripleIntegral0_def, hprod, intervalIntegral.integral_const_mul, hIxi]
  field_simp [hB.ne', hC_pos.ne', hu_ne]; ring

/-- Strict negativity of the `(1, 1, 2)` triple surface overlap integral for every $B > 0$. -/
theorem tripleIntegral0_1_1_2_neg {B : ℝ} (hB : 0 < B) : tripleIntegral0 B 1 1 2 < 0 := by
  rw [tripleIntegral0_1_1_2_eq hB]
  have hu_mem := scaledWavenumber_even_mem 0
  have hu_pos : 0 < scaledWavenumber 2 := by linarith [hu_mem.1, Real.pi_pos]
  have hsin : 0 < Real.sin (scaledWavenumber 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by simpa using hu_mem.2)
  exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos (pow_pos hu_pos 3) (tildeC_pos hB le_rfl))

private lemma deriv_surfaceMode_one (B s : ℝ) :
    deriv (surfaceMode B 1) s = Real.sqrt (3 / (2 * B ^ 5)) * B := by
  rw [show surfaceMode B 1 = fun σ ↦ Real.sqrt (3 / (2 * B ^ 5)) * B * σ from funext fun σ ↦ by
    rw [surfaceMode_one, lowestMode_def, point2_zero_apply, point2_one_apply]; ring]
  simp

/-- Vanishing of the `(1, 1, 2)` first-derivative triple surface overlap integral for every
$B > 0$. -/
theorem tripleIntegralDeriv_1_1_2_eq_zero {B : ℝ} (hB : 0 < B) :
    tripleIntegralDeriv B 1 1 2 = 0 := by
  rw [tripleIntegralDeriv_def, show (fun s ↦ deriv (surfaceMode B 1) s *
      deriv (surfaceMode B 1) s * surfaceMode B 2 s) = fun s ↦
      (Real.sqrt (3 / (2 * B ^ 5)) * B) ^ 2 * surfaceMode B 2 s from funext fun s ↦ by
        rw [deriv_surfaceMode_one]; ring,
    intervalIntegral.integral_const_mul, integral_surfaceMode_eq_zero hB (by omega), mul_zero]

/-- Vanishing of the `(1, 1, 2)` second-derivative triple surface overlap integral. -/
theorem tripleIntegralSecondDeriv_1_1_2_eq_zero (B : ℝ) :
    tripleIntegralSecondDeriv B 1 1 2 = 0 := by
  have hdd : ∀ s, deriv (deriv (surfaceMode B 1)) s = 0 := fun s ↦ by
    rw [show deriv (surfaceMode B 1) = fun _ ↦ Real.sqrt (3 / (2 * B ^ 5)) * B from
      funext (deriv_surfaceMode_one B), deriv_const]
  rw [tripleIntegralSecondDeriv_def, show (fun s ↦ deriv (deriv (surfaceMode B 1)) s *
      surfaceMode B 1 s * surfaceMode B 2 s) = fun _ ↦ 0 from funext fun s ↦ by
        rw [hdd s, zero_mul, zero_mul],
    intervalIntegral.integral_zero]

/-- Vanishing of the cubic interaction coefficient $\mathcal{A}(1, 1, 2)$ for every $B > 0$. -/
theorem interactionA_1_1_2_eq_zero {B : ℝ} (hB : 0 < B) (g : ℝ) :
    interactionA B g 1 1 2 = 0 := by
  simp [interactionA_def, tripleIntegralDeriv_1_1_2_eq_zero hB,
    tripleIntegralSecondDeriv_1_1_2_eq_zero B]

/-- Strict negativity of the cubic interaction coefficient `interactionB B g 1 1 2` for all
`B > 0` and `g > 0`. -/
theorem interactionB_1_1_2_neg {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    interactionB B g 1 1 2 < 0 := by
  rw [interactionB_def, tripleIntegralDeriv_1_1_2_eq_zero hB, zero_add, dispersionFreqSq_one]
  exact mul_neg_of_pos_of_neg (by positivity) (tripleIntegral0_1_1_2_neg hB)

/-- Non-invariance of the odd-mode subspace: a pure odd-mode state (`b = 0`,
`a n = if n = 1 then 1 else 0`) produces nonzero forcing in the even mode `m = 2` whenever
`B > 0`, `g > 0`, and `ε ≠ 0`. -/
theorem odd_subspace_not_invariant {B g ε : ℝ} (hB : 0 < B) (hg : 0 < g) (hε : ε ≠ 0) :
    let b : ℕ → ℝ := fun _ ↦ 0
    let a : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let S : Finset ℕ := {1, 2}
    (∀ n, Even n → b n = 0 ∧ a n = 0) ∧ spectralRhsA B g ε S b a 2 ≠ 0 := by
  intro b a S
  refine ⟨fun n hn ↦ ⟨rfl, ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hn) Nat.not_even_one⟩, ?_⟩
  rw [spectralRhsA_def]
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have hsumB : ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionB B g n₁ n₂ 2 * a n₁ * a n₂ =
      interactionB B g 1 1 2 := by simp [S, Finset.sum_insert h12, a]
  rw [show -dispersionFreqSq B g 2 * b 2 = 0 by simp [b],
    show ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ 2 * b n₁ * b n₂ = 0 by simp [b],
    hsumB, zero_add, mul_zero, zero_sub, neg_ne_zero]
  exact mul_ne_zero (div_ne_zero hε two_ne_zero) (interactionB_1_1_2_neg hB hg).ne

/-- Exact index symmetry of the cubic interaction tensor $\mathcal{B}$ at `(4, 2, 2) = (2, 4, 2)`
and `(4, 2, 4) = (2, 4, 4)`. -/
theorem table_B_symmetry_vs_242_422 (B g : ℝ) :
    interactionB B g 4 2 2 = interactionB B g 2 4 2 ∧
      interactionB B g 4 2 4 = interactionB B g 2 4 4 :=
  ⟨interactionB_comm B g 2 4 2, interactionB_comm B g 2 4 4⟩

end Papers.arxiv_2205_01585
