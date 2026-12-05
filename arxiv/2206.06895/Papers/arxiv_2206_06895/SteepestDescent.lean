module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hilbert-Space Steepest Descent and Palais--Smale Minimization

This module formalizes the Hilbert-space steepest-descent variational existence theory from
Section 4.4 (*Existence of a solution*) of Sarti, Galeotti, and Citti, *The cortical V1 transform
as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`), working at full real Hilbert-space
generality without finite-dimensional restrictions:

- **Riesz gradient representation (`Papers.arxiv_2206_06895.rieszGrad`)**: the Fréchet--Riesz
  vector field $\nabla J(u) \in S$ representing $dJ(u)(h) = \langle \nabla J(u), h \rangle_S$, its
  isometric equivalence with `fderiv ℝ J` (norm, distance, continuity, and Lipschitz constants),
  first-order convexity inequalities, and monotonicity
  $\langle \nabla J(u) - \nabla J(v), u - v \rangle \ge 0$.
- **Steepest-descent Cauchy problem (`Papers.arxiv_2206_06895.steepestDescentFlow`)**: global
  well-posedness, orbit derivative, forward uniqueness on $[0, \infty)$ for curves solving
  $\tilde u' = -\nabla J$, and energy dissipation
  $\frac{d}{dt} J(\tilde u(t)) = -\|\nabla J(\tilde u(t))\|^2$ together with
  $\int_0^T \|\nabla J(\tilde u(t))\|^2\,dt = J(\tilde u(0)) - J(\tilde u(T))$.
- **Palais--Smale characterization and asymptotic convergence
  (`Papers.arxiv_2206_06895.isPalaisSmaleSeqAt_iff_rieszGrad`,
  `Papers.arxiv_2206_06895.exists_tendsto_isMinOn_of_steepestDescent`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_tendsto_isMinOn`)**: bridge to
  `TauCeti.IsPalaisSmaleSeqAt`, `TauCeti.IsPalaisSmaleAt`, and `TauCeti.IsPalaisSmale`, Lyapunov
  monotonicity of $t \mapsto \|\tilde u(t) - w\|$ toward any critical point $w$ of a convex
  functional, and asymptotic convergence $\lim_{t \to \infty} \tilde u(t) = u$ to a global
  minimizer and critical point under convexity, $C^{1,1}$ regularity, the Palais--Smale condition,
  and boundedness below.

## Main declarations

- `Papers.arxiv_2206_06895.rieszGrad`: Riesz gradient $\nabla J : S \to S$ of
  $J : S \to \mathbb{R}$.
- `Papers.arxiv_2206_06895.inner_rieszGrad_left`, `Papers.arxiv_2206_06895.norm_rieszGrad`,
  `Papers.arxiv_2206_06895.lipschitzWith_rieszGrad_iff`,
  `Papers.arxiv_2206_06895.lipschitzWith_neg_rieszGrad`: isometric duality and Lipschitz transfer
  between `fderiv ℝ J` and `rieszGrad J`.
- `Papers.arxiv_2206_06895.inner_rieszGrad_le_sub_of_convexOn`,
  `Papers.arxiv_2206_06895.sub_le_inner_rieszGrad_of_convexOn`,
  `Papers.arxiv_2206_06895.nonneg_inner_rieszGrad_sub_of_convexOn`: first-order convexity and
  monotonicity of `rieszGrad`.
- `Papers.arxiv_2206_06895.steepestDescentFlow`,
  `Papers.arxiv_2206_06895.hasDerivAt_steepestDescentFlow`,
  `Papers.arxiv_2206_06895.eq_steepestDescentFlow_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2206_06895.hasDerivAt_comp_neg_rieszGrad`,
  `Papers.arxiv_2206_06895.antitoneOn_comp_neg_rieszGrad`,
  `Papers.arxiv_2206_06895.integral_zero_norm_rieszGrad_sq_eq_sub`: global steepest-descent flow,
  forward uniqueness on $[0, \infty)$, and energy dissipation.
- `Papers.arxiv_2206_06895.isPalaisSmaleSeqAt_iff_rieszGrad`,
  `Papers.arxiv_2206_06895.isPalaisSmaleAt_iff_rieszGrad`,
  `Papers.arxiv_2206_06895.isPalaisSmale_iff_rieszGrad`: Riesz-gradient characterizations of
  Palais--Smale sequences and compactness conditions.
- `Papers.arxiv_2206_06895.antitoneOn_norm_sub_of_fderiv_eq_zero`,
  `Papers.arxiv_2206_06895.exists_tendsto_isMinOn_of_steepestDescent`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_tendsto_isMinOn`: convergence of steepest-descent
  trajectories and flows to global minimizers on arbitrary real Hilbert spaces.

## Source correspondence

Read against `M155595.tex` (`arXiv:2206.06895v2`, Section 4.4,
lines 520--560):

- Riesz gradient representation (`\nabla J`, lines 528--531):
  `Papers.arxiv_2206_06895.rieszGrad`, `Papers.arxiv_2206_06895.rieszGrad_def`,
  `Papers.arxiv_2206_06895.inner_rieszGrad_left`,
  `Papers.arxiv_2206_06895.inner_rieszGrad_right`, `Papers.arxiv_2206_06895.norm_rieszGrad`,
  `Papers.arxiv_2206_06895.rieszGrad_eq_zero_iff`,
  `Papers.arxiv_2206_06895.lipschitzWith_rieszGrad_iff`,
  `Papers.arxiv_2206_06895.lipschitzWith_neg_rieszGrad`,
  `Papers.arxiv_2206_06895.inner_rieszGrad_le_sub_of_convexOn`,
  `Papers.arxiv_2206_06895.sub_le_inner_rieszGrad_of_convexOn`,
  `Papers.arxiv_2206_06895.nonneg_inner_rieszGrad_sub_of_convexOn`.
- Steepest-descent Cauchy problem `\label{Ca}` and Remark 4.2 (lines 532--541):
  `Papers.arxiv_2206_06895.steepestDescentFlow`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_def`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_zero`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_congr`,
  `Papers.arxiv_2206_06895.hasDerivAt_steepestDescentFlow`,
  `Papers.arxiv_2206_06895.eq_steepestDescentFlow_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2206_06895.eq_steepestDescentFlow_of_hasDerivAt`,
  `Papers.arxiv_2206_06895.hasDerivAt_comp_neg_rieszGrad`,
  `Papers.arxiv_2206_06895.antitoneOn_comp_neg_rieszGrad`,
  `Papers.arxiv_2206_06895.integral_norm_rieszGrad_sq_eq_sub`,
  `Papers.arxiv_2206_06895.integral_zero_norm_rieszGrad_sq_eq_sub`,
  `Papers.arxiv_2206_06895.integral_zero_norm_rieszGrad_sq_le_sub_iInf`.
- Definition 4.3 (Palais--Smale condition, lines 544--548):
  `Papers.arxiv_2206_06895.isPalaisSmaleSeqAt_iff_rieszGrad`,
  `Papers.arxiv_2206_06895.isPalaisSmaleAt_iff_rieszGrad`,
  `Papers.arxiv_2206_06895.isPalaisSmale_iff_rieszGrad` (bridging to `TauCeti.IsPalaisSmaleSeqAt`,
  `TauCeti.IsPalaisSmaleAt`, and `TauCeti.IsPalaisSmale`).
- Theorem 4.4 (`\label{questo}`, lines 550--554, citing Ambrosetti--Malchiodi):
  `Papers.arxiv_2206_06895.antitoneOn_norm_sub_of_fderiv_eq_zero`,
  `Papers.arxiv_2206_06895.exists_tendsto_isMinOn_of_steepestDescent`,
  `Papers.arxiv_2206_06895.steepestDescentFlow_tendsto_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_06895

open Filter MeasureTheory Set Topology
open scoped NNReal InnerProductSpace

/-! ### Riesz gradient representation and convexity monotonicity -/

section RieszGrad

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- The *Riesz gradient* $\nabla J(u) \in S$ of a functional $J : S \to \mathbb{R}$ on a real
Hilbert space $S$, defined as the Fréchet--Riesz dual vector of `fderiv ℝ J u` so that
$\langle \nabla J(u), h \rangle_{\mathbb{R}} = dJ(u)(h)$ for all $h \in S$ (and $0$ where $J$ is
not Fréchet differentiable). -/
def rieszGrad (J : S → ℝ) (u : S) : S :=
  (InnerProductSpace.toDual ℝ S).symm (fderiv ℝ J u)

/-- Definitional expansion of `rieszGrad`. -/
theorem rieszGrad_def (J : S → ℝ) (u : S) :
    rieszGrad J u = (InnerProductSpace.toDual ℝ S).symm (fderiv ℝ J u) := rfl

/-- Riesz representation identity $\langle \nabla J(u), h \rangle_{\mathbb{R}} = dJ(u)(h)$ with
`rieszGrad J u` in the left slot. -/
@[simp, grind =]
theorem inner_rieszGrad_left (J : S → ℝ) (u h : S) :
    ⟪rieszGrad J u, h⟫_ℝ = fderiv ℝ J u h :=
  InnerProductSpace.toDual_symm_apply

/-- Riesz representation identity $\langle h, \nabla J(u) \rangle_{\mathbb{R}} = dJ(u)(h)$ with
`rieszGrad J u` in the right slot. -/
@[simp, grind =]
theorem inner_rieszGrad_right (J : S → ℝ) (h u : S) :
    ⟪h, rieszGrad J u⟫_ℝ = fderiv ℝ J u h := by
  rw [real_inner_comm, inner_rieszGrad_left]

/-- Applying `InnerProductSpace.toDual ℝ S` to `rieszGrad J u` recovers `fderiv ℝ J u`. -/
@[simp]
theorem toDual_rieszGrad (J : S → ℝ) (u : S) :
    InnerProductSpace.toDual ℝ S (rieszGrad J u) = fderiv ℝ J u :=
  (InnerProductSpace.toDual ℝ S).apply_symm_apply (fderiv ℝ J u)

/-- The Hilbert norm of `rieszGrad J u` equals the operator norm of `fderiv ℝ J u`. -/
@[simp, grind =]
theorem norm_rieszGrad (J : S → ℝ) (u : S) :
    ‖rieszGrad J u‖ = ‖fderiv ℝ J u‖ :=
  (InnerProductSpace.toDual ℝ S).symm.norm_map (fderiv ℝ J u)

/-- The metric distance between Riesz gradients equals the operator-norm distance between Fréchet
derivatives. -/
theorem dist_rieszGrad (J : S → ℝ) (u v : S) :
    dist (rieszGrad J u) (rieszGrad J v) = dist (fderiv ℝ J u) (fderiv ℝ J v) :=
  (InnerProductSpace.toDual ℝ S).symm.isometry.dist_eq (fderiv ℝ J u) (fderiv ℝ J v)

/-- The Riesz gradient vanishes at `u` if and only if the Fréchet derivative vanishes at `u`. -/
@[simp, grind =]
theorem rieszGrad_eq_zero_iff {J : S → ℝ} {u : S} :
    rieszGrad J u = 0 ↔ fderiv ℝ J u = 0 :=
  (InnerProductSpace.toDual ℝ S).symm.map_eq_zero_iff

/-- Continuity of `rieszGrad J` is equivalent to continuity of `fderiv ℝ J`. -/
theorem continuous_rieszGrad_iff {J : S → ℝ} :
    Continuous (rieszGrad J) ↔ Continuous (fderiv ℝ J) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (InnerProductSpace.toDual ℝ S).symm.continuous.comp h⟩
  have heq : (InnerProductSpace.toDual ℝ S ∘ rieszGrad J) = fderiv ℝ J :=
    funext (toDual_rieszGrad J)
  exact heq ▸ (InnerProductSpace.toDual ℝ S).continuous.comp h

/-- `rieszGrad J` is `K`-Lipschitz if and only if `fderiv ℝ J` is `K`-Lipschitz. -/
theorem lipschitzWith_rieszGrad_iff {J : S → ℝ} {K : ℝ≥0} :
    LipschitzWith K (rieszGrad J) ↔ LipschitzWith K (fderiv ℝ J) := by
  simp only [lipschitzWith_iff_dist_le_mul, dist_rieszGrad]

/-- If `fderiv ℝ J` is `K`-Lipschitz, then the negative Riesz gradient `u ↦ -rieszGrad J u` is
`K`-Lipschitz. -/
theorem lipschitzWith_neg_rieszGrad {J : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) :
    LipschitzWith K (fun u ↦ -rieszGrad J u) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_neg_neg, dist_rieszGrad]
    exact hlip.dist_le_mul u v

/-- **Supporting-hyperplane inequality for convex functionals.** If `J : S → ℝ` is convex on
`Set.univ` and everywhere Fréchet differentiable, then
$\langle \nabla J(u), v - u \rangle_{\mathbb{R}} \le J(v) - J(u)$ for all $u, v \in S$. -/
theorem inner_rieszGrad_le_sub_of_convexOn {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) (u v : S) :
    ⟪rieszGrad J u, v - u⟫_ℝ ≤ J v - J u := by
  let γ : ℝ → S := fun t ↦ (1 - t) • u + t • v
  have hγ_conv : ConvexOn ℝ Set.univ (J ∘ γ) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hlin : (a * s + b * t) • v + (1 - (a * s + b * t)) • u =
        a • ((1 - s) • u + s • v) + b • ((1 - t) • u + t • v) := by
      calc (a * s + b * t) • v + (1 - (a * s + b * t)) • u
          = (a * s + b * t) • v + ((a + b) - (a * s + b * t)) • u := by rw [hab]
        _ = (a * (1 - s) + b * (1 - t)) • u + (a * s + b * t) • v := by
            rw [add_comm]; congr 2; ring
        _ = a • ((1 - s) • u + s • v) + b • ((1 - t) • u + t • v) := by module
    have hγ_aff : γ (a * s + b * t) = a • γ s + b • γ t := by
      simpa only [γ, add_comm] using hlin
    simp only [Function.comp_apply, smul_eq_mul]
    rw [hγ_aff]
    simpa only [smul_eq_mul] using hconv.2 (mem_univ (γ s)) (mem_univ (γ t)) ha hb hab
  have hγ_deriv : HasDerivAt γ (v - u) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (1 - t) • u) ((-1 : ℝ) • u) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const u
    have h₂ : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (h₁.fun_add h₂).congr_deriv (by simp [neg_add_eq_sub])
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  have hcomp_deriv : HasDerivAt (J ∘ γ) (fderiv ℝ J u (v - u)) 0 := by
    have hd := (hdiff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    rwa [hγ0] at hd
  have hslope := hγ_conv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hcomp_deriv
  rw [inner_rieszGrad_left]
  simpa only [slope_def_field, Function.comp_apply, hγ0, hγ1, sub_zero, div_one] using hslope

/-- **Upper bound on $J(u) - J(v)$ via `rieszGrad J u`.** For convex differentiable `J : S → ℝ`,
$J(u) - J(v) \le \langle \nabla J(u), u - v \rangle_{\mathbb{R}}$ for all $u, v \in S$. -/
theorem sub_le_inner_rieszGrad_of_convexOn {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) (u v : S) :
    J u - J v ≤ ⟪rieszGrad J u, u - v⟫_ℝ := by
  have h := inner_rieszGrad_le_sub_of_convexOn hconv hdiff u v
  have hneg : ⟪rieszGrad J u, v - u⟫_ℝ = -⟪rieszGrad J u, u - v⟫_ℝ := by
    rw [← neg_sub u v, inner_neg_right]
  linarith

/-- **Monotonicity of `rieszGrad` for convex functionals.** If `J : S → ℝ` is convex on `Set.univ`
and everywhere Fréchet differentiable, then
$0 \le \langle \nabla J(u) - \nabla J(v), u - v \rangle_{\mathbb{R}}$ for all $u, v \in S$. -/
theorem nonneg_inner_rieszGrad_sub_of_convexOn {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) (u v : S) :
    0 ≤ ⟪rieszGrad J u - rieszGrad J v, u - v⟫_ℝ := by
  rw [inner_sub_left]
  linarith [sub_le_inner_rieszGrad_of_convexOn hconv hdiff u v,
    inner_rieszGrad_le_sub_of_convexOn hconv hdiff v u]

/-- For a convex everywhere Fréchet differentiable functional `J : S → ℝ`, a point `u` is a global
minimizer on `Set.univ` if and only if `fderiv ℝ J u = 0`. -/
theorem isMinOn_iff_fderiv_eq_zero_of_convexOn {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) {u : S} :
    IsMinOn J Set.univ u ↔ fderiv ℝ J u = 0 := by
  refine ⟨fun hmin ↦ (hmin.isLocalMin univ_mem).fderiv_eq_zero, fun hdf v _ ↦ ?_⟩
  change J u ≤ J v
  have h := inner_rieszGrad_le_sub_of_convexOn hconv hdiff u v
  rw [rieszGrad_eq_zero_iff.mpr hdf, inner_zero_left] at h
  linarith

end RieszGrad

/-! ### Steepest-descent Cauchy problem, forward uniqueness, and energy dissipation -/

section SteepestDescentFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- **Global steepest-descent flow** of a $C^{1,1}$ functional $J : S \to \mathbb{R}$ on a real
Hilbert space $S$, assembling the unique global solutions of $\tilde u'(t) = -\nabla J(\tilde u(t))$
into a `Flow ℝ S` via `TauCeti.flowOfLipschitz`. -/
def steepestDescentFlow (J : S → ℝ) {K : ℝ≥0} (hlip : LipschitzWith K (fderiv ℝ J)) : Flow ℝ S :=
  TauCeti.flowOfLipschitz (fun u ↦ -rieszGrad J u) (lipschitzWith_neg_rieszGrad hlip)

/-- Definitional expansion of `steepestDescentFlow`. -/
theorem steepestDescentFlow_def (J : S → ℝ) {K : ℝ≥0} (hlip : LipschitzWith K (fderiv ℝ J)) :
    steepestDescentFlow J hlip =
      TauCeti.flowOfLipschitz (fun u ↦ -rieszGrad J u) (lipschitzWith_neg_rieszGrad hlip) := rfl

/-- Initial condition $\tilde u(0) = u_0$ of `steepestDescentFlow`. -/
@[simp]
theorem steepestDescentFlow_zero {J : S → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K (fderiv ℝ J))
    (u₀ : S) : steepestDescentFlow J hlip 0 u₀ = u₀ :=
  Flow.map_zero_apply (steepestDescentFlow J hlip) u₀

/-- Semigroup law for `steepestDescentFlow`. -/
theorem steepestDescentFlow_add {J : S → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K (fderiv ℝ J))
    (t₁ t₂ : ℝ) (u₀ : S) :
    steepestDescentFlow J hlip (t₁ + t₂) u₀ =
      steepestDescentFlow J hlip t₁ (steepestDescentFlow J hlip t₂ u₀) :=
  Flow.map_add (steepestDescentFlow J hlip) t₁ t₂ u₀

/-- `steepestDescentFlow` is independent of the chosen Lipschitz constant `K` for `fderiv ℝ J`. -/
theorem steepestDescentFlow_congr {J : S → ℝ} {K K' : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) (hlip' : LipschitzWith K' (fderiv ℝ J)) :
    steepestDescentFlow J hlip = steepestDescentFlow J hlip' :=
  TauCeti.flowOfLipschitz_congr (lipschitzWith_neg_rieszGrad hlip)
    (lipschitzWith_neg_rieszGrad hlip')

/-- Continuity in time of each steepest-descent orbit `t ↦ steepestDescentFlow J hlip t u₀`. -/
theorem continuous_steepestDescentFlow {J : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) (u₀ : S) :
    Continuous (fun t ↦ steepestDescentFlow J hlip t u₀) :=
  (steepestDescentFlow J hlip).continuous continuous_id continuous_const

/-- **Global existence and differential equation for steepest descent.** Every orbit of
`steepestDescentFlow` satisfies $\tilde u'(t) = -\nabla J(\tilde u(t))$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_steepestDescentFlow {J : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) (u₀ : S) (t : ℝ) :
    HasDerivAt (fun s ↦ steepestDescentFlow J hlip s u₀)
      (-rieszGrad J (steepestDescentFlow J hlip t u₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_neg_rieszGrad hlip) u₀ t

/-- **Forward global uniqueness on $[0, \infty)$.** Any curve $\tilde u : \mathbb{R} \to S$ with
$\tilde u(0) = u_0$ satisfying `HasDerivWithinAt ũ (-rieszGrad J (ũ t)) (Set.Ici 0) t` for all
$t \ge 0$ coincides on $[0, \infty)$ with `steepestDescentFlow J hlip · u₀`. -/
theorem eq_steepestDescentFlow_of_hasDerivWithinAt_Ici {J : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) {ũ : ℝ → S} {u₀ : S} (h0 : ũ 0 = u₀)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (-rieszGrad J (ũ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ũ t = steepestDescentFlow J hlip t u₀ := by
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn (lipschitzWith_neg_rieszGrad hlip)
    hderiv (t := t) (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  rwa [h0, ← steepestDescentFlow_def] at heq

/-- **Forward uniqueness on $[0, \infty)$ for two-sided differentiable curves.** If `ũ 0 = u₀` and
`HasDerivAt ũ (-rieszGrad J (ũ t)) t` for every `t ≥ 0`, then
`ũ t = steepestDescentFlow J hlip t u₀` for all `t ≥ 0`. -/
theorem eq_steepestDescentFlow_of_hasDerivAt {J : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (fderiv ℝ J)) {ũ : ℝ → S} {u₀ : S} (h0 : ũ 0 = u₀)
    (hderiv : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ũ t = steepestDescentFlow J hlip t u₀ :=
  eq_steepestDescentFlow_of_hasDerivWithinAt_Ici hlip h0
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) ht

/-- **Instantaneous energy dissipation.** Along any curve satisfying
$\tilde u'(t) = -\nabla J(\tilde u(t))$ at time $t$, the composite energy $J \circ \tilde u$ has
derivative $-\|\nabla J(\tilde u(t))\|^2$. -/
theorem hasDerivAt_comp_neg_rieszGrad {J : S → ℝ} (hdiff : Differentiable ℝ J) {ũ : ℝ → S} {t : ℝ}
    (hũ : HasDerivAt ũ (-rieszGrad J (ũ t)) t) :
    HasDerivAt (J ∘ ũ) (-‖rieszGrad J (ũ t)‖ ^ 2) t := by
  have hcomp := (hdiff (ũ t)).hasFDerivAt.comp_hasDerivAt t hũ
  have hval : fderiv ℝ J (ũ t) (-rieszGrad J (ũ t)) = -‖rieszGrad J (ũ t)‖ ^ 2 := by
    rw [map_neg, ← inner_rieszGrad_left, real_inner_self_eq_norm_sq]
  rwa [hval] at hcomp

/-- **Monotone energy decay on $[0, \infty)$.** For differentiable `J : S → ℝ`, the energy
`J ∘ ũ` is antitone on `Set.Ici 0` along any curve satisfying `ũ'(t) = -rieszGrad J (ũ t)` for
all `t ≥ 0`. -/
theorem antitoneOn_comp_neg_rieszGrad {J : S → ℝ} (hdiff : Differentiable ℝ J) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) :
    AntitoneOn (J ∘ ũ) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hasDerivAt_comp_neg_rieszGrad hdiff (hũ t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hasDerivAt_comp_neg_rieszGrad hdiff (hũ t (interior_subset ht))).hasDerivWithinAt)
    fun t _ ↦ neg_nonpos.mpr (sq_nonneg _)

/-- **Integral energy dissipation identity on $[a, b] \subseteq [0, \infty)$.** For continuously
Fréchet differentiable `J : S → ℝ` and any steepest-descent curve `ũ` on `[0, ∞)`,
$\int_a^b \|\nabla J(\tilde u(t))\|^2\,dt = J(\tilde u(a)) - J(\tilde u(b))$ whenever
$0 \le a \le b$. -/
theorem integral_norm_rieszGrad_sq_eq_sub {J : S → ℝ} (hdiff : Differentiable ℝ J)
    (hcont_df : Continuous (fderiv ℝ J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ‖rieszGrad J (ũ t)‖ ^ 2 = J (ũ a) - J (ũ b) := by
  have hcont_ũ : ContinuousOn ũ (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ (hũ t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hcont_norm : Continuous (fun u : S ↦ ‖rieszGrad J u‖ ^ 2) :=
    (continuous_pow 2).comp (by simpa only [norm_rieszGrad] using hcont_df.norm)
  have hcont_g : ContinuousOn (fun t ↦ ‖rieszGrad J (ũ t)‖ ^ 2) (uIcc a b) :=
    hcont_norm.comp_continuousOn hcont_ũ
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (-(J ∘ ũ)) (‖rieszGrad J (ũ t)‖ ^ 2) t := by
    rw [uIcc_of_le hab]
    intro t ht
    have hd := (hasDerivAt_comp_neg_rieszGrad hdiff (hũ t (ha.trans ht.1))).neg
    rwa [neg_neg] at hd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
  simp only [Pi.neg_apply, Function.comp_apply] at hint
  linarith

/-- **Integral energy dissipation identity on $[0, T]$.** For continuously Fréchet differentiable
`J : S → ℝ` and any steepest-descent curve `ũ` on `[0, ∞)`,
$\int_0^T \|\nabla J(\tilde u(t))\|^2\,dt = J(\tilde u(0)) - J(\tilde u(T))$ for all $T \ge 0$. -/
theorem integral_zero_norm_rieszGrad_sq_eq_sub {J : S → ℝ} (hdiff : Differentiable ℝ J)
    (hcont_df : Continuous (fderiv ℝ J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖rieszGrad J (ũ t)‖ ^ 2 = J (ũ 0) - J (ũ T) :=
  integral_norm_rieszGrad_sq_eq_sub hdiff hcont_df hũ le_rfl hT

/-- **Uniform $L^2$ gradient dissipation bound from boundedness below.** When `J` is bounded below
on `S`, every steepest-descent trajectory on `[0, ∞)` satisfies
$\int_0^T \|\nabla J(\tilde u(t))\|^2\,dt \le J(\tilde u(0)) - \inf_S J$ for all $T \ge 0$. -/
theorem integral_zero_norm_rieszGrad_sq_le_sub_iInf {J : S → ℝ} (hdiff : Differentiable ℝ J)
    (hcont_df : Continuous (fderiv ℝ J)) (hbdd : BddBelow (Set.range J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖rieszGrad J (ũ t)‖ ^ 2 ≤ J (ũ 0) - ⨅ v, J v := by
  rw [integral_zero_norm_rieszGrad_sq_eq_sub hdiff hcont_df hũ hT]
  linarith [ciInf_le hbdd (ũ T)]

end SteepestDescentFlow

/-! ### Palais--Smale condition in terms of the Riesz gradient -/

section PalaisSmaleBridge

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- On a real Hilbert space `S`, `TauCeti.IsPalaisSmaleSeqAt J m u` is equivalent to
`J (u n) → m` and `‖rieszGrad J (u n)‖ → 0` as `n → ∞`. -/
theorem isPalaisSmaleSeqAt_iff_rieszGrad {J : S → ℝ} {m : ℝ} {u : ℕ → S} :
    TauCeti.IsPalaisSmaleSeqAt J m u ↔
      Tendsto (J ∘ u) atTop (𝓝 m) ∧ Tendsto (fun n ↦ ‖rieszGrad J (u n)‖) atTop (𝓝 0) := by
  simp only [TauCeti.isPalaisSmaleSeqAt_iff, norm_rieszGrad]

/-- Levelwise Palais--Smale condition `TauCeti.IsPalaisSmaleAt J m` expressed via `rieszGrad J`. -/
theorem isPalaisSmaleAt_iff_rieszGrad {J : S → ℝ} {m : ℝ} :
    TauCeti.IsPalaisSmaleAt J m ↔
      ∀ u : ℕ → S, Tendsto (J ∘ u) atTop (𝓝 m) →
        Tendsto (fun n ↦ ‖rieszGrad J (u n)‖) atTop (𝓝 0) →
        ∃ x₀ : S, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x₀) := by
  simp only [TauCeti.isPalaisSmaleAt_iff, isPalaisSmaleSeqAt_iff_rieszGrad, and_imp]

/-- Global Palais--Smale condition `TauCeti.IsPalaisSmale J` expressed via `rieszGrad J`. -/
theorem isPalaisSmale_iff_rieszGrad {J : S → ℝ} :
    TauCeti.IsPalaisSmale J ↔
      ∀ (m : ℝ) (u : ℕ → S), Tendsto (J ∘ u) atTop (𝓝 m) →
        Tendsto (fun n ↦ ‖rieszGrad J (u n)‖) atTop (𝓝 0) →
        ∃ x₀ : S, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x₀) := by
  simp only [TauCeti.isPalaisSmale_iff, isPalaisSmaleAt_iff_rieszGrad]

end PalaisSmaleBridge

/-! ### Asymptotic convergence of steepest descent to global minimizers -/

section AsymptoticConvergence

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- Time derivative of the squared distance $t \mapsto \|\tilde u(t) - w\|^2$ to any reference point
$w \in S$ along a curve solving $\tilde u'(t) = -\nabla J(\tilde u(t))$. -/
theorem hasDerivAt_norm_sub_sq_of_steepestDescent {J : S → ℝ} {ũ : ℝ → S} {t : ℝ}
    (hũ : HasDerivAt ũ (-rieszGrad J (ũ t)) t) (w : S) :
    HasDerivAt (fun s ↦ ‖ũ s - w‖ ^ 2) (2 * ⟪-rieszGrad J (ũ t), ũ t - w⟫_ℝ) t := by
  rw [real_inner_comm]
  exact (hũ.sub_const w).norm_sq

/-- **Contraction toward critical points.** For a convex everywhere Fréchet differentiable
functional `J : S → ℝ`, if `w : S` is any critical point (`fderiv ℝ J w = 0`) and `ũ : ℝ → S`
solves `ũ'(t) = -rieszGrad J (ũ t)` for all `t ≥ 0`, then `t ↦ ‖ũ t - w‖` is antitone on
`Set.Ici 0`. -/
theorem antitoneOn_norm_sub_of_fderiv_eq_zero {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {w : S} (hw : fderiv ℝ J w = 0) :
    AntitoneOn (fun t ↦ ‖ũ t - w‖) (Set.Ici 0) := by
  have hw_grad : rieszGrad J w = 0 := rieszGrad_eq_zero_iff.mpr hw
  have hsq_anti : AntitoneOn (fun t ↦ ‖ũ t - w‖ ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦
        (hasDerivAt_norm_sub_sq_of_steepestDescent (hũ t ht) w).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_norm_sub_sq_of_steepestDescent
        (hũ t (interior_subset ht)) w).hasDerivWithinAt) fun t _ ↦ ?_
    have hmon := nonneg_inner_rieszGrad_sub_of_convexOn hconv hdiff (ũ t) w
    rw [hw_grad, sub_zero] at hmon
    rw [inner_neg_left]
    linarith
  intro s hs t ht hst
  have hle : ‖ũ t - w‖ ^ 2 ≤ ‖ũ s - w‖ ^ 2 := hsq_anti hs ht hst
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-- **Existence of asymptotically critical sample times along steepest descent.** For any
everywhere Fréchet differentiable functional `J : S → ℝ` with continuous `fderiv ℝ J` that is
bounded below, every steepest-descent curve `ũ` on `[0, ∞)` admits times `t_n ∈ [n, n + 1]`
satisfying `t_n → ∞` and `‖rieszGrad J (ũ (t_n))‖ → 0`. -/
theorem exists_tendsto_atTop_and_norm_rieszGrad_zero {J : S → ℝ} (hdiff : Differentiable ℝ J)
    (hcont_df : Continuous (fderiv ℝ J)) (hbdd : BddBelow (Set.range J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) :
    ∃ t_seq : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ t_seq n ∧ t_seq n ≤ (n : ℝ) + 1) ∧
      Tendsto t_seq atTop atTop ∧
      Tendsto (fun n ↦ ‖rieszGrad J (ũ (t_seq n))‖) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ J (ũ n)
  have ha_anti : Antitone a := fun m n hmn ↦
    antitoneOn_comp_neg_rieszGrad hdiff hũ (Nat.cast_nonneg m) (Nat.cast_nonneg n)
      (Nat.cast_le.mpr hmn)
  have ha_bdd : BddBelow (Set.range a) :=
    ⟨⨅ v, J v, forall_mem_range.mpr fun n ↦ ciInf_le hbdd (ũ n)⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti ha_bdd
  have ha_shift : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 (⨅ n, a n)) :=
    (tendsto_add_atTop_iff_nat 1).mpr ha_lim
  have ha_diff : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using ha_lim.sub ha_shift
  let g : ℝ → ℝ := fun t ↦ ‖rieszGrad J (ũ t)‖ ^ 2
  have hcont_norm : Continuous (fun u : S ↦ ‖rieszGrad J u‖ ^ 2) :=
    (continuous_pow 2).comp (by simpa only [norm_rieszGrad] using hcont_df.norm)
  have hg_cont (n : ℕ) : ContinuousOn g (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    hcont_norm.comp_continuousOn fun t ht ↦
      (hũ t ((Nat.cast_nonneg n).trans ht.1)).continuousAt.continuousWithinAt
  have hexists (n : ℕ) : ∃ t ∈ Icc (n : ℝ) ((n : ℝ) + 1),
      ∀ s ∈ Icc (n : ℝ) ((n : ℝ) + 1), g t ≤ g s :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) (hg_cont n)
  choose t_seq ht_mem ht_min using hexists
  have hg_le (n : ℕ) : g (t_seq n) ≤ a n - a (n + 1) := by
    have hmono : ∫ _ in (n : ℝ)..((n : ℝ) + 1), g (t_seq n) ≤
        ∫ s in (n : ℝ)..((n : ℝ) + 1), g s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hg_cont n).intervalIntegrable_of_Icc (by linarith)) (ht_min n)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul,
      integral_norm_rieszGrad_sq_eq_sub hdiff hcont_df hũ (Nat.cast_nonneg n) (by linarith)]
      at hmono
    simpa only [a, Nat.cast_add, Nat.cast_one] using hmono
  have hg_zero : Tendsto (fun n ↦ g (t_seq n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_diff
      (fun _ ↦ sq_nonneg _) hg_le
  have hnorm_zero : Tendsto (fun n ↦ ‖rieszGrad J (ũ (t_seq n))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hg_zero
    simpa only [Function.comp_def, g, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨t_seq, ht_mem,
    tendsto_atTop_mono (fun n ↦ (ht_mem n).1) tendsto_natCast_atTop_atTop, hnorm_zero⟩

/-- Any forward-convergent steepest-descent trajectory of a bounded-below continuously Fréchet
differentiable functional `J : S → ℝ` converges to a critical point (`fderiv ℝ J u = 0`). -/
theorem fderiv_eq_zero_of_tendsto_steepestDescent {J : S → ℝ} (hdiff : Differentiable ℝ J)
    (hcont_df : Continuous (fderiv ℝ J)) (hbdd : BddBelow (Set.range J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) {u : S}
    (hlim : Tendsto ũ atTop (𝓝 u)) :
    fderiv ℝ J u = 0 := by
  obtain ⟨t_seq, -, ht_top, hgrad_zero⟩ :=
    exists_tendsto_atTop_and_norm_rieszGrad_zero hdiff hcont_df hbdd hũ
  have hnorm_lim : Tendsto (fun n ↦ ‖rieszGrad J (ũ (t_seq n))‖) atTop (𝓝 ‖fderiv ℝ J u‖) := by
    simpa only [Function.comp_def, norm_rieszGrad] using
      (hcont_df.norm.tendsto u).comp (hlim.comp ht_top)
  exact norm_eq_zero.mp (tendsto_nhds_unique hnorm_lim hgrad_zero)

/-- **Trajectory-level steepest-descent convergence theorem on Hilbert spaces.** Let `J : S → ℝ`
be convex, everywhere Fréchet differentiable with continuous `fderiv ℝ J`, bounded below, and
Palais--Smale at the infimum level `⨅ v, J v`. Every curve `ũ : ℝ → S` satisfying
`ũ'(t) = -rieszGrad J (ũ t)` for all `t ≥ 0` converges as `t → ∞` to a global minimizer `u` of `J`
with `fderiv ℝ J u = 0`. -/
theorem exists_tendsto_isMinOn_of_steepestDescent {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) (hcont_df : Continuous (fderiv ℝ J))
    (hps : TauCeti.IsPalaisSmaleAt J (⨅ v, J v)) (hbdd : BddBelow (Set.range J)) {ũ : ℝ → S}
    (hũ : ∀ t ≥ 0, HasDerivAt ũ (-rieszGrad J (ũ t)) t) :
    ∃ u : S, Tendsto ũ atTop (𝓝 u) ∧ IsMinOn J Set.univ u ∧ fderiv ℝ J u = 0 := by
  obtain ⟨v_star, -, hv_eq, hv_df⟩ :=
    TauCeti.exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt hdiff hbdd hps
  have hv_anti := antitoneOn_norm_sub_of_fderiv_eq_zero hconv hdiff hũ hv_df
  have hv_bdd (t : ℝ) (ht : 0 ≤ t) : ‖ũ t - v_star‖ ≤ ‖ũ 0 - v_star‖ :=
    hv_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  obtain ⟨t_seq, ht_mem, -, hgrad_zero⟩ :=
    exists_tendsto_atTop_and_norm_rieszGrad_zero hdiff hcont_df hbdd hũ
  have ht_nonneg (n : ℕ) : 0 ≤ t_seq n := (Nat.cast_nonneg n).trans (ht_mem n).1
  have hval_upper (n : ℕ) :
      J (ũ (t_seq n)) ≤ (⨅ v, J v) + ‖rieszGrad J (ũ (t_seq n))‖ * ‖ũ 0 - v_star‖ := by
    have hsub : J (ũ (t_seq n)) - J v_star ≤
        ⟪rieszGrad J (ũ (t_seq n)), ũ (t_seq n) - v_star⟫_ℝ :=
      sub_le_inner_rieszGrad_of_convexOn hconv hdiff (ũ (t_seq n)) v_star
    have hcs : ⟪rieszGrad J (ũ (t_seq n)), ũ (t_seq n) - v_star⟫_ℝ ≤
        ‖rieszGrad J (ũ (t_seq n))‖ * ‖ũ 0 - v_star‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hv_bdd (t_seq n) (ht_nonneg n)) (norm_nonneg _))
    linarith [hv_eq]
  have hupper_lim :
      Tendsto (fun n ↦ (⨅ v, J v) + ‖rieszGrad J (ũ (t_seq n))‖ * ‖ũ 0 - v_star‖)
        atTop (𝓝 (⨅ v, J v)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hgrad_zero.mul_const ‖ũ 0 - v_star‖)
  have hJ_lim : Tendsto (J ∘ fun n ↦ ũ (t_seq n)) atTop (𝓝 (⨅ v, J v)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
      (fun n ↦ ciInf_le hbdd (ũ (t_seq n))) hval_upper
  have hps_seq : TauCeti.IsPalaisSmaleSeqAt J (⨅ v, J v) (fun n ↦ ũ (t_seq n)) :=
    isPalaisSmaleSeqAt_iff_rieszGrad.mpr ⟨hJ_lim, hgrad_zero⟩
  obtain ⟨u, σ, hσ, hsubseq_lim⟩ := hps (fun n ↦ ũ (t_seq n)) hps_seq
  have hu_eq : J u = ⨅ v, J v :=
    tendsto_nhds_unique ((hdiff.continuous.tendsto u).comp hsubseq_lim)
      (hJ_lim.comp hσ.tendsto_atTop)
  have hu_min : IsMinOn J Set.univ u := fun z _ ↦ hu_eq.trans_le (ciInf_le hbdd z)
  have hu_df : fderiv ℝ J u = 0 := (hu_min.isLocalMin univ_mem).fderiv_eq_zero
  have hu_anti := antitoneOn_norm_sub_of_fderiv_eq_zero hconv hdiff hũ hu_df
  have hnorm_subseq : Tendsto (fun k ↦ ‖ũ (t_seq (σ k)) - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hsubseq_lim
  have hu_tendsto : Tendsto ũ atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_subseq ε hε
    refine ⟨t_seq (σ N), fun t ht ↦ ?_⟩
    have hτ_nn : 0 ≤ t_seq (σ N) := ht_nonneg (σ N)
    have ht_nn : 0 ≤ t := hτ_nn.trans ht
    have hle : ‖ũ t - u‖ ≤ ‖ũ (t_seq (σ N)) - u‖ := hu_anti hτ_nn ht_nn ht
    have hlt : ‖ũ (t_seq (σ N)) - u‖ < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hle.trans_lt hlt
  exact ⟨u, hu_tendsto, hu_min, hu_df⟩

/-- **Hilbert-space steepest-descent minimization.** If a functional `J : S → ℝ` on a real Hilbert
space `S` is convex, of class $C^{1,1}$ (everywhere Fréchet differentiable with `K`-Lipschitz
derivative `fderiv ℝ J`), satisfies the Palais--Smale condition, and is bounded below, then for
every initial datum `u₀ : S` the steepest-descent trajectory `t ↦ steepestDescentFlow J hlip t u₀`
converges as `t → ∞` to a global minimizer `u` of `J`, which in particular satisfies
`fderiv ℝ J u = 0`. -/
theorem steepestDescentFlow_tendsto_isMinOn {J : S → ℝ} (hconv : ConvexOn ℝ Set.univ J)
    (hdiff : Differentiable ℝ J) {K : ℝ≥0} (hlip : LipschitzWith K (fderiv ℝ J))
    (hps : TauCeti.IsPalaisSmale J) (hbdd : BddBelow (Set.range J)) (u₀ : S) :
    ∃ u : S, Tendsto (fun t ↦ steepestDescentFlow J hlip t u₀) atTop (𝓝 u) ∧
      IsMinOn J Set.univ u ∧ fderiv ℝ J u = 0 :=
  exists_tendsto_isMinOn_of_steepestDescent hconv hdiff hlip.continuous (hps (⨅ v, J v)) hbdd
    fun t _ ↦ hasDerivAt_steepestDescentFlow hlip u₀ t

end AsymptoticConvergence

end Papers.arxiv_2206_06895

end
