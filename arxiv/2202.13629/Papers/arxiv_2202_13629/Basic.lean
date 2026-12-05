module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cheng, Jiahui Hong, "Local strict
   singular characteristics II: existence for stationary equation on $\mathbb{R}^2$",
   arXiv:2202.13629, https://arxiv.org/abs/2202.13629. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Differentiability

/-!
# Semiconcave Functions, Superdifferentials, and Minimal Supergradients

Formalization of Section 2 of Wei Cheng and Jiahui Hong, *Local strict singular characteristics II:
existence for stationary equation on $\mathbb{R}^2$* (`arXiv:2202.13629`):

1. **Subdifferentials, superdifferentials, reachable gradients, and singular sets**:
   `subdifferentialSet`, `superdifferentialSet`, `reachableGradients`, `singularSet`, and
   `IsLocallySemiConcaveOn` on `EuclideanSpace ℝ (Fin n)`.
2. **Basic properties of the superdifferential**: nonemptiness, convexity, compactness,
   inclusion of reachable gradients in the topological frontier, upper semicontinuity,
   differentiability and $C^1$ regularity when single-valued, and convex-hull generation by
   reachable gradients (`superdifferentialSet_eq_convexHull_reachableGradients`).
3. **Paraboloid characterization**: `mem_superdifferentialSet_iff_paraboloid` characterizing
   $D^+u(x)$ via global upper paraboloids of opening $C$.
4. **Viscosity solutions and extreme-point structure**: `IsHamiltonianStrictConvexP`,
   `IsSemiconcaveViscositySol`, and `structure_of_superdifferential` identifying
   $\mathrm{ext}(D^+u(x))$, $D^*u(x)$, and $\{p \in D^+u(x) : H(x, p, u(x)) = 0\}$.
5. **Exposed faces and the minimal supergradient**: `exposedFace`, face properties, uniqueness and
   exposed-face characterization of minimizers of strictly convex $C^1$ functions,
   `minimalSupergrad` $p^\#(x)$, and `minimalCharVel` $v^\#(x) = H_p(x, p^\#(x), u(x))$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2202_13629

/-! ### Section 2.1: Subdifferential, Superdifferential, Reachable Gradients, Singular Set -/

section Definitions

variable {n : ℕ}

/-- The Fréchet subdifferential $D^-u(x)$ of `u : EuclideanSpace ℝ (Fin n) → ℝ` on `Ω` at `x`. -/
def subdifferentialSet (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≥ -ε * ‖y - x‖}

/-- Definitional unfolding of `subdifferentialSet`. -/
theorem subdifferentialSet_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subdifferentialSet Ω u x =
      {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≥ -ε * ‖y - x‖} := rfl

/-- Membership characterization for `subdifferentialSet`. -/
@[simp] theorem mem_subdifferentialSet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ subdifferentialSet Ω u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≥ -ε * ‖y - x‖ := Iff.rfl

/-- The Fréchet superdifferential $D^+u(x)$ of `u : EuclideanSpace ℝ (Fin n) → ℝ` on `Ω` at `x`. -/
def superdifferentialSet (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖}

/-- Definitional unfolding of `superdifferentialSet`. -/
theorem superdifferentialSet_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    superdifferentialSet Ω u x =
      {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖} := rfl

/-- Membership characterization for `superdifferentialSet`. -/
@[simp] theorem mem_superdifferentialSet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ superdifferentialSet Ω u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖ := Iff.rfl

/-- `p` belongs to `subdifferentialSet Ω u x` iff `-p` belongs to
`superdifferentialSet Ω (-u) x`. -/
theorem mem_subdifferentialSet_iff_neg_mem_superdifferentialSet
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ subdifferentialSet Ω u x ↔ -p ∈ superdifferentialSet Ω (-u) x := by
  simp only [mem_subdifferentialSet_iff, mem_superdifferentialSet_iff, Pi.neg_apply,
    inner_neg_left, ge_iff_le]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun y ↦ ?_)
  exact imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Local invariance of membership in `superdifferentialSet` under neighborhood congruence. -/
theorem mem_superdifferentialSet_congr_nhds {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (hΩ₁ : Ω₁ ∈ 𝓝 x) (hΩ₂ : Ω₂ ∈ 𝓝 x) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    p ∈ superdifferentialSet Ω₁ u₁ x ↔ p ∈ superdifferentialSet Ω₂ u₂ x := by
  have hx : u₁ x = u₂ x := hu.eq_of_nhds
  simp only [mem_superdifferentialSet_iff]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hΩ₁, hu] with y hy hy₁ hyu _; rw [← hx, ← hyu]; exact hy hy₁
  · filter_upwards [h, hΩ₂, hu] with y hy hy₂ hyu _; rw [hx, hyu]; exact hy hy₂

/-- Local equality of `superdifferentialSet` under neighborhood congruence. -/
theorem superdifferentialSet_congr_nhds {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΩ₁ : Ω₁ ∈ 𝓝 x) (hΩ₂ : Ω₂ ∈ 𝓝 x) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    superdifferentialSet Ω₁ u₁ x = superdifferentialSet Ω₂ u₂ x :=
  Set.ext fun _ ↦ mem_superdifferentialSet_congr_nhds hΩ₁ hΩ₂ hu

/-- Local equality of `superdifferentialSet` on open neighborhoods of `x`. -/
theorem superdifferentialSet_eq_of_isOpen {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΩ₁ : IsOpen Ω₁) (hx₁ : x ∈ Ω₁) (hΩ₂ : IsOpen Ω₂) (hx₂ : x ∈ Ω₂) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    superdifferentialSet Ω₁ u₁ x = superdifferentialSet Ω₂ u₂ x :=
  superdifferentialSet_congr_nhds (hΩ₁.mem_nhds hx₁) (hΩ₂.mem_nhds hx₂) hu

/-- If `u` has gradient `g` at `x`, then `g ∈ superdifferentialSet Ω u x`. -/
theorem gradient_mem_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hg : HasGradientAt u g x) : g ∈ superdifferentialSet Ω u x := by
  rw [mem_superdifferentialSet_iff]
  intro ε hε
  filter_upwards [(hasGradientAt_iff_isLittleO.1 hg).bound hε] with y hy _
  rw [Real.norm_eq_abs] at hy; exact (le_abs_self _).trans hy

/-- At a point `x` in an open set `Ω` where `u` has gradient `g`, every supergradient equals `g`. -/
theorem eq_gradient_of_mem_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x g p : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hg : HasGradientAt u g x) (hp : p ∈ superdifferentialSet Ω u x) :
    p = g := by
  by_contra hne
  set d := p - g
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlim : Tendsto (fun t : ℝ ↦ x - t • d) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hgrad :=
    (hasGradientAt_iff_isLittleO.1 hg).bound (div_pos hd_pos (by norm_num : (0 : ℝ) < 4))
  have hsup := (mem_superdifferentialSet_iff.1 hp) (‖d‖ / 4) (div_pos hd_pos (by norm_num))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 ≤ (‖d‖ / 2) * ‖d‖ := by
    filter_upwards [hlim.eventually (hΩ.eventually_mem hx), hlim.eventually hgrad,
      hlim.eventually hsup, self_mem_nhdsWithin] with t htΩ hgt hst (ht : 0 < t)
    have hst' := hst htΩ
    rw [sub_sub_cancel_left] at hgt hst'
    have hgt1 := (abs_le.1 (Real.norm_eq_abs _ ▸ hgt)).1
    simp only [norm_neg, norm_smul, Real.norm_of_nonneg ht.le, inner_neg_right,
      real_inner_smul_right] at hgt1 hst'
    have hdiff : ⟪g, d⟫_ℝ - ⟪p, d⟫_ℝ = -‖d‖ ^ 2 := by
      rw [← inner_sub_left, ← neg_sub p g, inner_neg_left, real_inner_self_eq_norm_sq]
    exact le_of_mul_le_mul_left (by nlinarith) ht
  obtain ⟨_, hbad⟩ := (hev.and self_mem_nhdsWithin).exists
  nlinarith

/-- At a point `x` in an open set `Ω` where `u` has gradient `g`, `superdifferentialSet Ω u x`
is the singleton `{g}`. -/
theorem superdifferentialSet_eq_singleton_of_hasGradientAt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hg : HasGradientAt u g x) :
    superdifferentialSet Ω u x = {g} :=
  Set.ext fun _ ↦ ⟨fun hp ↦ eq_gradient_of_mem_superdifferentialSet hΩ hx hg hp,
    fun hp ↦ hp ▸ gradient_mem_superdifferentialSet hg⟩

/-- The set of reachable (limiting) gradients $D^*u(x)$ of `u` on `Ω` at `x`. -/
def reachableGradients (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∃ seq : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, seq k ∈ Ω ∧ seq k ≠ x ∧ DifferentiableAt ℝ u (seq k)) ∧
    Tendsto seq atTop (𝓝 x) ∧ Tendsto (fun k ↦ gradient u (seq k)) atTop (𝓝 p)}

/-- Definitional unfolding of `reachableGradients`. -/
theorem reachableGradients_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reachableGradients Ω u x = {p | ∃ seq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, seq k ∈ Ω ∧ seq k ≠ x ∧ DifferentiableAt ℝ u (seq k)) ∧
      Tendsto seq atTop (𝓝 x) ∧ Tendsto (fun k ↦ gradient u (seq k)) atTop (𝓝 p)} := rfl

/-- Membership characterization for `reachableGradients`. -/
@[simp] theorem mem_reachableGradients_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ reachableGradients Ω u x ↔ ∃ seq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, seq k ∈ Ω ∧ seq k ≠ x ∧ DifferentiableAt ℝ u (seq k)) ∧
      Tendsto seq atTop (𝓝 x) ∧ Tendsto (fun k ↦ gradient u (seq k)) atTop (𝓝 p) := Iff.rfl

/-- The singular set $\Sigma(u) = \{x \in \Omega : D^+u(x) \text{ is not a singleton}\}$. -/
def singularSet (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | ¬(superdifferentialSet Ω u x).Subsingleton}

/-- Definitional unfolding of `singularSet`. -/
theorem singularSet_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    singularSet Ω u = {x ∈ Ω | ¬(superdifferentialSet Ω u x).Subsingleton} := rfl

/-- Membership characterization for `singularSet`. -/
@[simp] theorem mem_singularSet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ singularSet Ω u ↔ x ∈ Ω ∧ ¬(superdifferentialSet Ω u x).Subsingleton := Iff.rfl

/-- Local semiconcavity with linear modulus on `Ω`. -/
def IsLocallySemiConcaveOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∃ C : ℝ, TauCeti.IsSemiConcaveOn C (Metric.ball x r) u

/-- Definitional unfolding of `IsLocallySemiConcaveOn`. -/
theorem isLocallySemiConcaveOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLocallySemiConcaveOn Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∃ C : ℝ, TauCeti.IsSemiConcaveOn C (Metric.ball x r) u := Iff.rfl

/-- Global semiconcavity on an open set `Ω` implies local semiconcavity on `Ω`. -/
theorem isLocallySemiConcaveOn_of_isSemiConcaveOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hΩ : IsOpen Ω)
    (hu : TauCeti.IsSemiConcaveOn C Ω u) : IsLocallySemiConcaveOn Ω u := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  exact ⟨r, hr, hball, C, hu.subset hball⟩

end Definitions

/-! ### Section 2.2: Paraboloid Characterization (Proposition 2.2) -/

section ParaboloidCharacterization

variable {n : ℕ}

private lemma paraboloid_iff_quad_sub (C : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y p : EuclideanSpace ℝ (Fin n)) :
    u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 ↔
      ((C / 2) * ‖x‖ ^ 2 - u x) + ⟪y - x, C • x - p⟫_ℝ ≤ (C / 2) * ‖y‖ ^ 2 - u y := by
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h; linarith
  have hin : ⟪y - x, C • x - p⟫_ℝ = C * ⟪x, y - x⟫_ℝ - ⟪p, y - x⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_comm (y - x) x, real_inner_comm (y - x) p]
  rw [hnorm, hin]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Proposition 2.2** (characterization of $D^+u(x)$ via upper paraboloids):
on a convex open set `Ω`, for a `C`-semiconcave function `u`, `p ∈ D^+u(x)` if and only if
`u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2` for all `y ∈ Ω`. -/
theorem mem_superdifferentialSet_iff_paraboloid {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u) (hx : x ∈ Ω) :
    p ∈ superdifferentialSet Ω u x ↔
      ∀ y ∈ Ω, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
  refine ⟨fun hp y hy ↦ ?_, fun hpar ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp
    have hconv := hu.convexOn_half_mul_norm_sq_sub hΩc
    have hnorm_diff : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)
    suffices hgoal : ∀ ε > 0, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ by
      by_contra hlt; push Not at hlt
      set δ := u y - (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2)
      have hδ : 0 < δ := sub_pos.2 hlt
      have hbound := hgoal (δ / (2 * ‖y - x‖)) (by positivity)
      have hsimpl : (δ / (2 * ‖y - x‖)) * ‖y - x‖ = δ / 2 := by field_simp
      dsimp only [δ] at hsimpl; linarith
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ +
          ((|C| + 1) / 2) * t * ‖y - x‖ ^ 2 := by
      filter_upwards [hlim.eventually ((mem_superdifferentialSet_iff.1 hp) ε hε),
        self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t hsup (ht0 : 0 < t) ht1
      have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
      have hzt_mem : x + t • (y - x) ∈ Ω :=
        hcomb ▸ hΩc hx hy (sub_nonneg.2 ht1.2.le) ht0.le (sub_add_cancel 1 t)
      have hconv_t := hconv.2 hx hy (sub_nonneg.2 ht1.2.le) ht0.le (sub_add_cancel 1 t)
      rw [hcomb] at hconv_t; simp only [smul_eq_mul] at hconv_t
      have hsup_t := hsup hzt_mem
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
        at hsup_t
      have hnorm_zt : ‖x + t • (y - x)‖ ^ 2 =
          ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2 := by
        have h := norm_add_sq_real x (t • (y - x))
        rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at h; linarith
      have hnorm_y : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        have h := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h; linarith
      rw [hnorm_zt, hnorm_y] at hconv_t
      have hconv_simple : (C / 2) * t ^ 2 * ‖y - x‖ ^ 2 - (u (x + t • (y - x)) - u x) ≤
          (C / 2) * t * ‖y - x‖ ^ 2 - (t * u y - t * u x) := by
        linarith [show (C / 2) * (‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2) -
            u (x + t • (y - x)) = (C / 2) * ‖x‖ ^ 2 + (C / 2) * (2 * t * ⟪x, y - x⟫_ℝ) +
              (C / 2) * t ^ 2 * ‖y - x‖ ^ 2 - (u (x + t • (y - x)) - u x) - u x by ring,
          show (1 - t) * ((C / 2) * ‖x‖ ^ 2 - u x) +
            t * ((C / 2) * (‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2) - u y) =
            (C / 2) * ‖x‖ ^ 2 + (C / 2) * (2 * t * ⟪x, y - x⟫_ℝ) +
              (C / 2) * t * ‖y - x‖ ^ 2 - (t * u y - t * u x) - u x by ring]
      have hlin : t * (u y - (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖)) ≤
          (-C) * (t ^ 2 * ‖y - x‖ ^ 2 / 2) := by
        linarith [show t * (u y - (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖)) =
            (t * u y - t * u x) - t * ⟪p, y - x⟫_ℝ - (C / 2) * t * ‖y - x‖ ^ 2 -
              ε * (t * ‖y - x‖) by ring,
          show (-C) * (t ^ 2 * ‖y - x‖ ^ 2 / 2) = -((C / 2) * t ^ 2 * ‖y - x‖ ^ 2) by ring]
      have hnegC : -C ≤ |C| + 1 := (neg_le_abs C).trans (le_add_of_nonneg_right zero_le_one)
      have hquad_le : (-C) * (t ^ 2 * ‖y - x‖ ^ 2 / 2) ≤
          t * (((|C| + 1) / 2) * t * ‖y - x‖ ^ 2) := by
        rw [show t * (((|C| + 1) / 2) * t * ‖y - x‖ ^ 2) =
          (|C| + 1) * (t ^ 2 * ‖y - x‖ ^ 2 / 2) by ring]
        exact mul_le_mul_of_nonneg_right hnegC (by positivity)
      linarith [le_of_mul_le_mul_left (hlin.trans hquad_le) ht0]
    have hlimR : Tendsto (fun t : ℝ ↦
        u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ +
          ((|C| + 1) / 2) * t * ‖y - x‖ ^ 2)
        (𝓝[>] 0)
        (𝓝 (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖)) := by
      have h0 : Tendsto (fun t : ℝ ↦
          u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ +
            ((|C| + 1) / 2) * t * ‖y - x‖ ^ 2)
          (𝓝 0)
          (𝓝 (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ +
            ((|C| + 1) / 2) * 0 * ‖y - x‖ ^ 2)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.mul (continuous_id.tendsto 0)).mul
          tendsto_const_nhds)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimR hev
  · rw [mem_superdifferentialSet_iff]
    intro ε hε
    set M := |C| + 1
    have hM : 0 < M := by positivity
    filter_upwards [Metric.ball_mem_nhds x (show 0 < 2 * ε / M by positivity)] with y hyB hyΩ
    have hy_norm : ‖y - x‖ ≤ 2 * ε / M := by rw [← dist_eq_norm]; exact (mem_ball.1 hyB).le
    have hCM : C ≤ M := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
    calc u y - u x - ⟪p, y - x⟫_ℝ ≤ (C / 2) * ‖y - x‖ ^ 2 := by linarith [hpar y hyΩ]
      _ ≤ (M / 2) * ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
      _ = (M / 2 * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_eq (by field_simp)

/-- Sufficiency half of **Proposition 2.2**: if `u` admits an upper paraboloid of opening `C` at
every point of `Ω`, then `u` is `C`-semiconcave on `Ω` and every supporting slope belongs to
`superdifferentialSet Ω u x`. -/
theorem isSemiConcaveOn_and_mem_superdifferentialSet_of_forall_paraboloid
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩc : Convex ℝ Ω)
    (h : ∀ x ∈ Ω, ∃ p, ∀ y ∈ Ω, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) :
    TauCeti.IsSemiConcaveOn C Ω u ∧
      ∀ x ∈ Ω, ∀ p, (∀ y ∈ Ω, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) →
        p ∈ superdifferentialSet Ω u x := by
  have hsemi : TauCeti.IsSemiConcaveOn C Ω u := (TauCeti.isSemiConcaveOn_iff).2 h
  exact ⟨hsemi, fun x hx p hp ↦ (mem_superdifferentialSet_iff_paraboloid hΩc hsemi hx).2 hp⟩

/-- Monotonicity-like inequality for supergradients of a `C`-semiconcave function on a convex
open set: `⟪p₂ - p₁, x₂ - x₁⟫_ℝ ≤ C * ‖x₂ - x₁‖ ^ 2`. -/
theorem inner_sub_le_of_mem_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} {x₁ x₂ p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hp₁ : p₁ ∈ superdifferentialSet Ω u x₁) (hp₂ : p₂ ∈ superdifferentialSet Ω u x₂) :
    ⟪p₂ - p₁, x₂ - x₁⟫_ℝ ≤ C * ‖x₂ - x₁‖ ^ 2 := by
  have h1 := (mem_superdifferentialSet_iff_paraboloid hΩc hu hx₁).1 hp₁ x₂ hx₂
  have h2 := (mem_superdifferentialSet_iff_paraboloid hΩc hu hx₂).1 hp₂ x₁ hx₁
  have hneg : x₁ - x₂ = -(x₂ - x₁) := by abel
  rw [hneg, inner_neg_right, norm_neg] at h2
  rw [inner_sub_left]; linarith

end ParaboloidCharacterization

/-! ### Section 2.3: Basic Properties of the Superdifferential (Proposition 2.1) -/

section BasicFacts

variable {n : ℕ}

private noncomputable def shiftQuad (C : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (C / 2) * ‖y‖ ^ 2 - u y

private noncomputable def shiftQuadIte (C : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical
  exact if y ∈ Ω then (shiftQuad C u y : EReal) else ⊤

private lemma contDiff_half_mul_norm_sq (C : ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (C / 2) * ‖y‖ ^ 2) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

private lemma tendsto_one_div_add_const (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + c := by positivity
  have hN_le : (N : ℝ) < (k : ℝ) + c := by
    have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have h1 : 1 < ((k : ℝ) + c) * δ :=
    ((div_lt_iff₀ hδ).1 hN).trans (mul_lt_mul_of_pos_right hN_le hδ)
  exact (div_lt_iff₀ hk_pos).2 (by linarith [mul_comm ((k : ℝ) + c) δ])

private lemma mem_superdifferentialSet_iff_mem_subdifferential_shiftQuadIte
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u) (hx : x ∈ Ω) :
    p ∈ superdifferentialSet Ω u x ↔
      C • x - p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (shiftQuadIte C Ω u) x := by
  classical
  rw [mem_superdifferentialSet_iff_paraboloid hΩc hu hx]
  have hiff := TauCeti.mem_subdifferential_ite_iff
    (innerₗ (EuclideanSpace ℝ (Fin n))) (y := C • x - p) (u := shiftQuad C u) hx
  have hcongr :
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ if y ∈ Ω then (shiftQuad C u y : EReal) else ⊤) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftQuadIte C Ω u) x := rfl
  rw [← hcongr, hiff]
  simp only [innerₗ_apply_apply]
  exact forall₂_congr fun y _ ↦ by simpa only [shiftQuad] using paraboloid_iff_quad_sub C u x y p

/-- **Proposition 2.1(a)** (nonemptiness): for a `C`-semiconcave function `u` on a convex open
set `Ω`, `superdifferentialSet Ω u x` is nonempty at every `x ∈ Ω`. -/
theorem superdifferentialSet_nonempty {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : (superdifferentialSet Ω u x).Nonempty := by
  obtain ⟨q, hq⟩ := (hu.convexOn_half_mul_norm_sq_sub hΩc).exists_forall_add_inner_le hΩo hx
  refine ⟨C • x - q, (mem_superdifferentialSet_iff_paraboloid hΩc hu hx).2 fun y hy ↦ ?_⟩
  exact (paraboloid_iff_quad_sub C u x y (C • x - q)).2 (by simpa [shiftQuad] using hq y hy)

/-- **Proposition 2.1(a)** (convexity): `superdifferentialSet Ω u x` is convex. -/
theorem convex_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    Convex ℝ (superdifferentialSet Ω u x) := by
  rw [convex_iff_forall_pos]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_superdifferentialSet_iff_paraboloid hΩc hu hx] at hp₁ hp₂ ⊢
  intro y hy
  have h1 := mul_le_mul_of_nonneg_left (hp₁ y hy) ha.le
  have h2 := mul_le_mul_of_nonneg_left (hp₂ y hy) hb.le
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [show a * u y + b * u y = u y by linear_combination hab * u y,
    show a * u x + b * u x = u x by linear_combination hab * u x,
    show a * ((C / 2) * ‖y - x‖ ^ 2) + b * ((C / 2) * ‖y - x‖ ^ 2) =
      (C / 2) * ‖y - x‖ ^ 2 by linear_combination hab * ((C / 2) * ‖y - x‖ ^ 2)]

/-- Closedness of `superdifferentialSet Ω u x`. -/
theorem isClosed_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsClosed (superdifferentialSet Ω u x) := by
  rw [show superdifferentialSet Ω u x = (fun p ↦ C • x - p) ⁻¹'
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftQuadIte C Ω u) x from
    Set.ext fun _ ↦ mem_superdifferentialSet_iff_mem_subdifferential_shiftQuadIte hΩc hu hx]
  exact IsClosed.preimage (by fun_prop) (TauCeti.isClosed_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (innerₗ (EuclideanSpace ℝ (Fin n)) z).continuous_of_finiteDimensional)
    (shiftQuadIte C Ω u) x)

private lemma continuousOn_of_isSemiConcaveOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u) :
    ContinuousOn u Ω :=
  ((contDiff_half_mul_norm_sq C).continuous.continuousOn.sub
    ((hu.convexOn_half_mul_norm_sq_sub hΩc).continuousOn hΩo)).congr fun y _ ↦ by
      simp only [Pi.sub_apply]; ring

private lemma uniform_bound_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {C r M : ℝ}
    (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ Ω)
    (hM : ∀ y ∈ Metric.closedBall x₀ r, |u y| ≤ M) :
    ∃ B : ℝ, ∀ y ∈ Metric.closedBall x₀ (r / 2), ∀ p ∈ superdifferentialSet Ω u y, ‖p‖ ≤ B := by
  refine ⟨(2 * M + (|C| / 2) * (r / 2) ^ 2) / (r / 2), fun y hy p hp ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [norm_zero]
    have hM0 : 0 ≤ M := (abs_nonneg (u x₀)).trans (hM x₀ (Metric.mem_closedBall_self hr.le))
    positivity
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  set v : EuclideanSpace ℝ (Fin n) := -((r / 2) / ‖p‖) • p
  have hv_norm : ‖v‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hp_pos.ne']
  have hyv_mem : y + v ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y + v - x₀‖ = ‖(y - x₀) + v‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖v‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hy_mem : y ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hy
  have hpar := (mem_superdifferentialSet_iff_paraboloid hΩc hu (hball hy_mem)).1
    hp (y + v) (hball hyv_mem)
  rw [add_sub_cancel_left] at hpar
  have hip : ⟪p, v⟫_ℝ = -(r / 2) * ‖p‖ := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have huy := abs_le.1 (hM y hy_mem); have huyv := abs_le.1 (hM (y + v) hyv_mem)
  have hC : C ≤ |C| := le_abs_self C
  rw [hip, hv_norm] at hpar
  have hmul : (r / 2) * ‖p‖ ≤ 2 * M + (|C| / 2) * (r / 2) ^ 2 := by nlinarith [sq_nonneg (r / 2)]
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- **Proposition 2.1(a)** (compactness): `superdifferentialSet Ω u x` is compact. -/
theorem isCompact_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : IsCompact (superdifferentialSet Ω u x) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((continuousOn_of_isSemiConcaveOn hΩo hΩc hu).mono hball)
  obtain ⟨B, hB⟩ := uniform_bound_superdifferentialSet hΩc hu hr hball fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM y hy
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).of_isClosed_subset
    (isClosed_superdifferentialSet hΩc hu hx) fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hB x (Metric.mem_closedBall_self (by positivity)) p hp

/-- **Proposition 2.1(b)** (upper semicontinuity): for every `ε > 0`, for all `y` sufficiently
close to `x`, `superdifferentialSet Ω u y ⊆ Metric.thickening ε (superdifferentialSet Ω u x)`. -/
theorem upperSemicontinuous_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, superdifferentialSet Ω u y ⊆ Metric.thickening ε (superdifferentialSet Ω u x) := by
  by_contra hnot
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hx)
  have hcont_Ω := continuousOn_of_isSemiConcaveOn hΩo hΩc hu
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hcont_Ω.mono hball)
  obtain ⟨B, hB⟩ := uniform_bound_superdifferentialSet hΩc hu hr hball fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM y hy
  have hseq_ex : ∀ k : ℕ, ∃ y ∈ Metric.ball x (min (r / 2) (1 / (k + 1 : ℝ))),
      ¬(superdifferentialSet Ω u y ⊆ Metric.thickening ε (superdifferentialSet Ω u x)) := fun k ↦ by
    have hrad : 0 < min (r / 2) (1 / (k + 1 : ℝ)) := by positivity
    by_contra hk; push Not at hk
    exact hnot (Filter.eventually_of_mem (Metric.ball_mem_nhds x hrad) hk)
  choose y hy_ball hy_not using hseq_ex
  choose p hp_mem hp_not using fun k ↦ Set.not_subset.1 (hy_not k)
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hy_ball k)).le.trans (min_le_right _ _))
      (tendsto_one_div_add_const 1 zero_lt_one)
  have hp_bdd : ∀ k : ℕ, p k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB (y k)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) (hy_ball k)))
      (p k) (hp_mem k)
  obtain ⟨p₀, _, φ, hφ, hp_sub⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).tendsto_subseq hp_bdd
  have hp₀_mem : p₀ ∈ superdifferentialSet Ω u x := by
    rw [mem_superdifferentialSet_iff_paraboloid hΩc hu hx]
    intro z hz
    have hyφ := hy_lim.comp hφ.tendsto_atTop
    have hyφ_mem : ∀ k, y (φ k) ∈ Ω := fun k ↦
      hball (Metric.closedBall_subset_closedBall (show r / 2 ≤ r by linarith)
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) (hy_ball (φ k)))))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (((hcont_Ω.continuousAt (hΩo.mem_nhds hx)).tendsto.comp hyφ |>.add
        (hp_sub.inner (tendsto_const_nhds.sub hyφ))).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hyφ).norm).pow 2)))
      (Eventually.of_forall fun k ↦
        (mem_superdifferentialSet_iff_paraboloid hΩc hu (hyφ_mem k)).1 (hp_mem (φ k)) z hz)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp_sub ε hε
  exact hp_not (φ N) (Metric.mem_thickening_iff.2 ⟨p₀, hp₀_mem, hN N le_rfl⟩)

/-- **Proposition 2.1(a)** (reachable gradients inside $D^+u(x)$):
`reachableGradients Ω u x ⊆ superdifferentialSet Ω u x`. -/
theorem reachableGradients_subset_superdifferentialSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    reachableGradients Ω u x ⊆ superdifferentialSet Ω u x := by
  rintro p ⟨seq, hseq, hlim, hglim⟩
  have hcont_Ω := continuousOn_of_isSemiConcaveOn hΩo hΩc hu
  rw [mem_superdifferentialSet_iff_paraboloid hΩc hu hx]
  exact fun z hz ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
    (((hcont_Ω.continuousAt (hΩo.mem_nhds hx)).tendsto.comp hlim |>.add
      (hglim.inner (tendsto_const_nhds.sub hlim))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hlim).norm).pow 2)))
    (Eventually.of_forall fun k ↦
      (mem_superdifferentialSet_iff_paraboloid hΩc hu (hseq k).1).1
        (gradient_mem_superdifferentialSet (hseq k).2.2.hasGradientAt) z hz)

/-- Closedness of `reachableGradients Ω u x`. -/
theorem isClosed_reachableGradients {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsClosed (reachableGradients Ω u x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq_p p₀ hmem hplim
  choose seq hseq hxlim hglim using fun m ↦ mem_reachableGradients_iff.1 (hmem m)
  have hdiag : ∀ m : ℕ, ∃ k : ℕ, dist (seq m k) x < 1 / (m + 1 : ℝ) ∧
      dist (gradient u (seq m k)) (seq_p m) < 1 / (m + 1 : ℝ) := fun m ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hxlim m) _ (by positivity : 0 < 1 / (m + 1 : ℝ))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hglim m) _ (by positivity : 0 < 1 / (m + 1 : ℝ))
    exact ⟨max N₁ N₂, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  choose idx hidx_x hidx_g using hdiag
  refine ⟨fun m ↦ seq m (idx m), fun m ↦ hseq m (idx m), ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ (hidx_x m).le) (tendsto_one_div_add_const 1 zero_lt_one))
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ (dist_triangle _ (seq_p m) p₀).trans (add_le_add (hidx_g m).le le_rfl)) ?_)
    simpa using (tendsto_one_div_add_const 1 zero_lt_one).add
      (tendsto_iff_dist_tendsto_zero.1 hplim)

/-- Compactness of `reachableGradients Ω u x`. -/
theorem isCompact_reachableGradients {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsCompact (reachableGradients Ω u x) :=
  (isCompact_superdifferentialSet hΩo hΩc hu hx).of_isClosed_subset
    isClosed_reachableGradients (reachableGradients_subset_superdifferentialSet hΩo hΩc hu hx)

/-- **Proposition 2.1(a)** (boundary inclusion):
`reachableGradients Ω u x ⊆ frontier (superdifferentialSet Ω u x)`. -/
theorem reachableGradients_subset_frontier_superdifferentialSet
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    reachableGradients Ω u x ⊆ frontier (superdifferentialSet Ω u x) := by
  intro p hp
  refine ⟨(isClosed_superdifferentialSet hΩc hu hx).closure_eq.symm ▸
    reachableGradients_subset_superdifferentialSet hΩo hΩc hu hx hp, fun hp_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp_int
  obtain ⟨seq, hseq, hxlim, hglim⟩ := hp
  have hnorm_lim : Tendsto (fun k ↦ ‖seq k - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hxlim
  have hev : ∀ᶠ k in atTop,
      ‖gradient u (seq k) - p‖ < r / 4 ∧ |C| * ‖seq k - x‖ < r / 4 := by
    refine (Metric.tendsto_nhds.1 hglim (r / 4) (by positivity)).and ?_
    have hmul : Tendsto (fun k ↦ |C| * ‖seq k - x‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hnorm_lim
    exact (tendsto_order.1 hmul).2 (r / 4) (by positivity)
  obtain ⟨k, hgk, hxk⟩ := hev.exists
  have hdx_pos : 0 < ‖seq k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hseq k).2.1)
  set q : EuclideanSpace ℝ (Fin n) := p - ((r / 2) / ‖seq k - x‖) • (seq k - x)
  have hq_mem : q ∈ superdifferentialSet Ω u x := by
    apply interior_subset (hball (Metric.mem_ball.2 ?_))
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdx_pos.ne']
    linarith
  have hmono := inner_sub_le_of_mem_superdifferentialSet hΩc hu hx (hseq k).1
    hq_mem (gradient_mem_superdifferentialSet (hseq k).2.2.hasGradientAt)
  have hq_sub : gradient u (seq k) - q =
      (gradient u (seq k) - p) + ((r / 2) / ‖seq k - x‖) • (seq k - x) := by simp only [q]; abel
  rw [hq_sub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  have hcs : -‖gradient u (seq k) - p‖ * ‖seq k - x‖ ≤
      ⟪gradient u (seq k) - p, seq k - x⟫_ℝ := by
    linarith [(abs_le.1 (abs_real_inner_le_norm (gradient u (seq k) - p) (seq k - x))).1]
  have hC_le : C * ‖seq k - x‖ ^ 2 ≤ |C| * ‖seq k - x‖ ^ 2 := by
    nlinarith [le_abs_self C, sq_nonneg ‖seq k - x‖]
  have hdiv : ((r / 2) / ‖seq k - x‖) * ‖seq k - x‖ ^ 2 = (r / 2) * ‖seq k - x‖ := by field_simp
  rw [hdiv] at hmono
  have hstep : (r / 2 - ‖gradient u (seq k) - p‖) * ‖seq k - x‖ ≤
      (|C| * ‖seq k - x‖) * ‖seq k - x‖ := by
    calc (r / 2 - ‖gradient u (seq k) - p‖) * ‖seq k - x‖
        = (r / 2) * ‖seq k - x‖ - ‖gradient u (seq k) - p‖ * ‖seq k - x‖ := by ring
      _ ≤ ⟪gradient u (seq k) - p, seq k - x⟫_ℝ + (r / 2) * ‖seq k - x‖ := by linarith
      _ ≤ C * ‖seq k - x‖ ^ 2 := hmono
      _ ≤ |C| * ‖seq k - x‖ ^ 2 := hC_le
      _ = (|C| * ‖seq k - x‖) * ‖seq k - x‖ := by ring
  linarith [le_of_mul_le_mul_right hstep hdx_pos]

/-- **Proposition 2.1(c)** (first part): if `superdifferentialSet Ω u x` is a subsingleton,
then `u` is differentiable at `x`. -/
theorem differentiableAt_of_subsingleton_superdifferentialSet
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hsub : (superdifferentialSet Ω u x).Subsingleton) :
    DifferentiableAt ℝ u x := by
  obtain ⟨p, hp⟩ := superdifferentialSet_nonempty hΩo hΩc hu hx
  have heq : superdifferentialSet Ω u x = {p} :=
    Set.ext fun q ↦ ⟨fun hq ↦ hsub hq hp, fun hq ↦ hq ▸ hp⟩
  suffices hg : HasGradientAt u p x from hg.differentiableAt
  rw [hasGradientAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  have husc := upperSemicontinuous_superdifferentialSet hΩo hΩc hu hx (half_pos hε)
  set M := |C| + 1
  have hM : 0 < M := by positivity
  filter_upwards [husc, hΩo.eventually_mem hx,
    (mem_superdifferentialSet_iff.1 hp) ε hε,
    Metric.ball_mem_nhds x (show 0 < ε / M by positivity)] with y hy_usc hyΩ hy_sup hyB
  have hy_hi : u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖ := hy_sup hyΩ
  obtain ⟨q, hq⟩ := superdifferentialSet_nonempty hΩo hΩc hu hyΩ
  have hqp : dist q p < ε / 2 := by
    obtain ⟨p', hp', hqp'⟩ := Metric.mem_thickening_iff.1 (hy_usc hq)
    rw [heq, mem_singleton_iff] at hp'; rwa [hp'] at hqp'
  have hy_lo_par := (mem_superdifferentialSet_iff_paraboloid hΩc hu hyΩ).1 hq x hx
  have hneg : x - y = -(y - x) := by abel
  rw [hneg, inner_neg_right, norm_neg] at hy_lo_par
  have hcs : ⟪p - q, y - x⟫_ℝ ≤ ‖p - q‖ * ‖y - x‖ := real_inner_le_norm _ _
  have hinner_diff : ⟪p, y - x⟫_ℝ - ⟪q, y - x⟫_ℝ = ⟪p - q, y - x⟫_ℝ :=
    (inner_sub_left p q (y - x)).symm
  have hpq_norm : ‖p - q‖ ≤ ε / 2 := by rw [← dist_eq_norm, dist_comm]; exact hqp.le
  have hy_norm : ‖y - x‖ ≤ ε / M := by rw [← dist_eq_norm]; exact (mem_ball.1 hyB).le
  have hCM : C ≤ M := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hquad : (C / 2) * ‖y - x‖ ^ 2 ≤ (ε / 2) * ‖y - x‖ := by
    calc (C / 2) * ‖y - x‖ ^ 2 ≤ (M / 2) * ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
      _ = (M / 2 * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ (ε / 2) * ‖y - x‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_eq (by field_simp)
  have hy_lo : -ε * ‖y - x‖ ≤ u y - u x - ⟪p, y - x⟫_ℝ := by nlinarith [norm_nonneg (y - x)]
  rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, hy_hi⟩

/-- **Proposition 2.1(c)** (second part): if `superdifferentialSet Ω u x` is a subsingleton at
every `x ∈ Ω`, then `u` is `C¹` on `Ω`. -/
theorem contDiffOn_one_of_forall_subsingleton_superdifferentialSet
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    (hall : ∀ x ∈ Ω, (superdifferentialSet Ω u x).Subsingleton) :
    ContDiffOn ℝ 1 u Ω := by
  have hdiff_u : DifferentiableOn ℝ u Ω := fun x hx ↦
    (differentiableAt_of_subsingleton_superdifferentialSet hΩo hΩc hu hx
      (hall x hx)).differentiableWithinAt
  have hdiff_w : DifferentiableOn ℝ (shiftQuad C u) Ω :=
    ((contDiff_half_mul_norm_sq C).differentiable one_ne_zero).differentiableOn.sub hdiff_u
  have hc1_w : ContDiffOn ℝ 1 (shiftQuad C u) Ω :=
    TauCeti.contDiffOn_one_of_convexOn_of_differentiableOn hΩo hΩo Subset.rfl
      (hu.convexOn_half_mul_norm_sq_sub hΩc) hdiff_w
  exact ((contDiff_half_mul_norm_sq C).contDiffOn.sub hc1_w).congr fun y _ ↦ by
    simp only [shiftQuad]; ring

private lemma exists_mem_of_isOpen_of_ae {U : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hae : ∀ᵐ z ∂volume, P z) :
    ∃ z ∈ U, P z := by
  by_contra hnot; push Not at hnot
  exact (hUo.measure_pos volume hUne).ne'
    (measure_mono_null (fun z hz ↦ hnot z hz) (ae_iff.1 hae))

private lemma exposedPoints_subset_reachableGradients [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (superdifferentialSet Ω u x).exposedPoints ℝ ⊆ reachableGradients Ω u x := by
  intro p₀ hp₀
  obtain ⟨hp₀_mem, l, hl⟩ := hp₀
  set v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm l
  have hlv : ∀ p, l p = ⟪p, v⟫_ℝ := fun p ↦ by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hx)
  have hcont_Ω := continuousOn_of_isSemiConcaveOn hΩo hΩc hu
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hcont_Ω.mono hball)
  obtain ⟨B, hB⟩ := uniform_bound_superdifferentialSet hΩc hu hr hball fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM y hy
  have hae : ∀ᵐ z ∂volume, z ∈ Ω → DifferentiableAt ℝ u z := by
    filter_upwards [hu.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩo] with z hz hzΩ
    exact (hz hzΩ).1
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · have hsub : (superdifferentialSet Ω u x).Subsingleton := fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [(hl p₁ hp₁).2 (by simp [hlv, hv0]), (hl p₂ hp₂).2 (by simp [hlv, hv0])]
    have heq : superdifferentialSet Ω u x = {p₀} :=
      Set.ext fun q ↦ ⟨fun hq ↦ hsub hq hp₀_mem, fun hq ↦ hq ▸ hp₀_mem⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    set t : ℕ → ℝ := fun k ↦ min (r / 4) (1 / (k + 2 : ℝ))
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have hpt_ex : ∀ k : ℕ, ∃ z ∈ Metric.ball (x + t k • e₀) (t k / 2),
        DifferentiableAt ℝ u z := by
      intro k
      obtain ⟨z, hzB, hz_ae⟩ := exists_mem_of_isOpen_of_ae Metric.isOpen_ball
        (Metric.nonempty_ball.2 (by positivity : 0 < t k / 2)) hae
      have hz_cb : z ∈ Metric.closedBall x r := by
        have h1 : ‖z - (x + t k • e₀)‖ < t k / 2 := by simpa [dist_eq_norm] using hzB
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - x‖ = ‖(z - (x + t k • e₀)) + t k • e₀‖ := by congr 1; abel
          _ ≤ ‖z - (x + t k • e₀)‖ + ‖t k • e₀‖ := norm_add_le _ _
          _ ≤ t k / 2 + t k * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, he₀_norm]; linarith
          _ ≤ r := by linarith [min_le_left (r / 4) (1 / (k + 2 : ℝ))]
      exact ⟨z, hzB, hz_ae (hball hz_cb)⟩
    choose seq hseq_ball hseq_diff using hpt_ex
    have hseq_sub : ∀ k, ‖seq k - x‖ ≤ (3 / 2 : ℝ) * t k := fun k ↦ by
      have h1 : ‖seq k - (x + t k • e₀)‖ ≤ t k / 2 := by
        simpa [dist_eq_norm] using (Metric.mem_ball.1 (hseq_ball k)).le
      calc ‖seq k - x‖ = ‖(seq k - (x + t k • e₀)) + t k • e₀‖ := by congr 1; abel
        _ ≤ ‖seq k - (x + t k • e₀)‖ + ‖t k • e₀‖ := norm_add_le _ _
        _ ≤ t k / 2 + t k * 1 := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, he₀_norm]; linarith
        _ = (3 / 2 : ℝ) * t k := by ring
    have hseq_ne : ∀ k, seq k ≠ x := fun k hxeq ↦ by
      have h1 : ‖seq k - (x + t k • e₀)‖ < t k / 2 := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 (hseq_ball k)
      rw [hxeq, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (ht_pos k).le, he₀_norm, mul_one] at h1
      linarith [ht_pos k]
    have hseq_lim : Tendsto seq atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hseq_sub ?_
      have ht_lim := squeeze_zero (fun k ↦ (ht_pos k).le) (fun _ ↦ min_le_right _ _)
        (tendsto_one_div_add_const 2 zero_lt_two)
      simpa using ht_lim.const_mul (3 / 2 : ℝ)
    have hseq_mem : ∀ k, seq k ∈ Ω := fun k ↦ by
      apply hball; rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hseq_sub k, min_le_left (r / 4) (1 / (k + 2 : ℝ))]
    refine ⟨seq, fun k ↦ ⟨hseq_mem k, hseq_ne k, hseq_diff k⟩, hseq_lim, ?_⟩
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hseq_lim.eventually (upperSemicontinuous_superdifferentialSet hΩo hΩc hu hx hδ)]
      with k hk
    obtain ⟨p', hp', hdist⟩ := Metric.mem_thickening_iff.1
      (hk (gradient_mem_superdifferentialSet (hseq_diff k).hasGradientAt))
    rw [heq, mem_singleton_iff] at hp'; rwa [hp'] at hdist
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    set t : ℕ → ℝ := fun k ↦ min (r / (4 * (‖v‖ + 1))) (1 / (k + 2 : ℝ))
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have ht_le1 : ∀ k, t k ≤ 1 := fun k ↦ (min_le_right _ _).trans (by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k by positivity])
    have ht_bound : ∀ k, t k * ‖v‖ + (t k) ^ 2 * (‖v‖ / 2) ≤ r / 2 := fun k ↦ by
      have ht_sq : (t k) ^ 2 ≤ t k := by nlinarith [ht_pos k, ht_le1 k]
      have h1 : t k * (4 * (‖v‖ + 1)) ≤ r :=
        (le_div_iff₀ (by positivity : 0 < 4 * (‖v‖ + 1))).1 (min_le_left _ _)
      nlinarith [ht_pos k]
    have hpt_ex : ∀ k : ℕ, ∃ z ∈ Metric.ball (x - t k • v) ((t k) ^ 2 * (‖v‖ / 2)),
        DifferentiableAt ℝ u z := by
      intro k
      obtain ⟨z, hzB, hz_ae⟩ := exists_mem_of_isOpen_of_ae Metric.isOpen_ball
        (Metric.nonempty_ball.2 (by positivity : 0 < (t k) ^ 2 * (‖v‖ / 2))) hae
      have hz_cb : z ∈ Metric.closedBall x r := by
        have h1 : ‖z - (x - t k • v)‖ < (t k) ^ 2 * (‖v‖ / 2) := by
          simpa [dist_eq_norm] using hzB
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - x‖ = ‖(z - (x - t k • v)) - t k • v‖ := by congr 1; abel
          _ ≤ ‖z - (x - t k • v)‖ + ‖t k • v‖ := norm_sub_le _ _
          _ ≤ t k * ‖v‖ + (t k) ^ 2 * (‖v‖ / 2) := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]; linarith
          _ ≤ r := by linarith [ht_bound k]
      exact ⟨z, hzB, hz_ae (hball hz_cb)⟩
    choose seq hseq_ball hseq_diff using hpt_ex
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (ht_pos k).le) (fun _ ↦ min_le_right _ _)
        (tendsto_one_div_add_const 2 zero_lt_two)
    have hseq_sub_x : ∀ k, ‖seq k - x‖ ≤ t k * ‖v‖ + (t k) ^ 2 * (‖v‖ / 2) := fun k ↦ by
      have h1 : ‖seq k - (x - t k • v)‖ < (t k) ^ 2 * (‖v‖ / 2) := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 (hseq_ball k)
      calc ‖seq k - x‖ = ‖(seq k - (x - t k • v)) - t k • v‖ := by congr 1; abel
        _ ≤ ‖seq k - (x - t k • v)‖ + ‖t k • v‖ := norm_sub_le _ _
        _ ≤ t k * ‖v‖ + (t k) ^ 2 * (‖v‖ / 2) := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]; linarith
    have hseq_ne : ∀ k, seq k ≠ x := fun k hxeq ↦ by
      have h1 : ‖seq k - (x - t k • v)‖ < (t k) ^ 2 * (‖v‖ / 2) := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 (hseq_ball k)
      rw [hxeq, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (ht_pos k).le] at h1
      have ht_sq : (t k) ^ 2 ≤ t k := by nlinarith [ht_pos k, ht_le1 k]
      nlinarith [ht_pos k]
    have hseq_lim : Tendsto seq atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hseq_sub_x ?_
      simpa using (ht_lim.mul_const ‖v‖).add ((ht_lim.pow 2).mul_const (‖v‖ / 2))
    have hseq_cb2 : ∀ k, seq k ∈ Metric.closedBall x (r / 2) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (hseq_sub_x k).trans (ht_bound k)
    have hseq_mem : ∀ k, seq k ∈ Ω := fun k ↦
      hball (Metric.closedBall_subset_closedBall (by linarith) (hseq_cb2 k))
    have hg_bdd : ∀ k, gradient u (seq k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B :=
      fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hB (seq k) (hseq_cb2 k) (gradient u (seq k))
          (gradient_mem_superdifferentialSet (hseq_diff k).hasGradientAt)
    have hdir_lim : Tendsto (fun k ↦ (t k)⁻¹ • (x - seq k)) atTop (𝓝 v) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using ht_lim.mul_const (‖v‖ / 2))
      have hdecomp : (t k)⁻¹ • (x - seq k) - v = (t k)⁻¹ • ((x - t k • v) - seq k) := by
        calc (t k)⁻¹ • (x - seq k) - v
            = (t k)⁻¹ • x - (t k)⁻¹ • (t k • v) - (t k)⁻¹ • seq k := by
              rw [smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]; abel
          _ = (t k)⁻¹ • ((x - t k • v) - seq k) := by rw [← smul_sub, ← smul_sub]
      rw [hdecomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), norm_sub_rev]
      have h1 := (Metric.mem_ball.1 (hseq_ball k)).le; rw [dist_eq_norm] at h1
      calc (t k)⁻¹ * ‖seq k - (x - t k • v)‖
          ≤ (t k)⁻¹ * ((t k) ^ 2 * (‖v‖ / 2)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (ht_pos k).le)
        _ = t k * (‖v‖ / 2) := by field_simp
    have hsubseq_unique : ∀ {φ : ℕ → ℕ} {p : EuclideanSpace ℝ (Fin n)},
        StrictMono φ → Tendsto (fun k ↦ gradient u (seq (φ k))) atTop (𝓝 p) → p = p₀ := by
      intro φ p hφ hplim
      have hp_mem : p ∈ superdifferentialSet Ω u x := by
        rw [← (isClosed_superdifferentialSet hΩc hu hx).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        have hev_usc := (hseq_lim.comp hφ.tendsto_atTop).eventually
          (upperSemicontinuous_superdifferentialSet hΩo hΩc hu hx (half_pos hε))
        obtain ⟨k, hk_usc, hk_p⟩ :=
          (hev_usc.and (Metric.tendsto_nhds.1 hplim (ε / 2) (half_pos hε))).exists
        obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_thickening_iff.1
          (hk_usc (gradient_mem_superdifferentialSet (hseq_diff (φ k)).hasGradientAt))
        refine ⟨q, hq_mem, ?_⟩
        calc dist p q ≤ dist p (gradient u (seq (φ k))) + dist (gradient u (seq (φ k))) q :=
              dist_triangle _ _ _
          _ = dist (gradient u (seq (φ k))) p + dist (gradient u (seq (φ k))) q := by rw [dist_comm]
          _ < ε / 2 + ε / 2 := add_lt_add hk_p hq_dist
          _ = ε := add_halves ε
      have hmono_k : ∀ k,
          ⟪p₀ - gradient u (seq (φ k)), (t (φ k))⁻¹ • (x - seq (φ k))⟫_ℝ ≤
            |C| * (t (φ k))⁻¹ * ‖seq (φ k) - x‖ ^ 2 := fun k ↦ by
        have hm := inner_sub_le_of_mem_superdifferentialSet hΩc hu hx (hseq_mem (φ k))
          hp₀_mem (gradient_mem_superdifferentialSet (hseq_diff (φ k)).hasGradientAt)
        have hswap : ⟪p₀ - gradient u (seq (φ k)), x - seq (φ k)⟫_ℝ =
            ⟪gradient u (seq (φ k)) - p₀, seq (φ k) - x⟫_ℝ := by
          rw [← neg_sub (gradient u (seq (φ k))) p₀, ← neg_sub (seq (φ k)) x,
            inner_neg_left, inner_neg_right, neg_neg]
        rw [real_inner_smul_right, hswap]
        have hC_le : C * ‖seq (φ k) - x‖ ^ 2 ≤ |C| * ‖seq (φ k) - x‖ ^ 2 := by
          nlinarith [le_abs_self C, sq_nonneg ‖seq (φ k) - x‖]
        calc (t (φ k))⁻¹ * ⟪gradient u (seq (φ k)) - p₀, seq (φ k) - x⟫_ℝ
            ≤ (t (φ k))⁻¹ * (|C| * ‖seq (φ k) - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hm.trans hC_le) (inv_nonneg.2 (ht_pos (φ k)).le)
          _ = |C| * (t (φ k))⁻¹ * ‖seq (φ k) - x‖ ^ 2 := by ring
      have hrhs_lim : Tendsto (fun k ↦ |C| * (t (φ k))⁻¹ * ‖seq (φ k) - x‖ ^ 2) atTop (𝓝 0) := by
        have hrewrite : (fun k ↦ |C| * (t (φ k))⁻¹ * ‖seq (φ k) - x‖ ^ 2) =
            (fun k ↦ |C| * ‖(t (φ k))⁻¹ • (x - seq (φ k))‖ * ‖seq (φ k) - x‖) := by
          ext k
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos (φ k)).le), norm_sub_rev]; ring
        rw [hrewrite]
        simpa using
          ((tendsto_const_nhds (x := |C|)).mul ((hdir_lim.comp hφ.tendsto_atTop).norm)).mul
            (tendsto_iff_norm_sub_tendsto_zero.1 (hseq_lim.comp hφ.tendsto_atTop))
      have hinner_le : ⟪p₀ - p, v⟫_ℝ ≤ 0 := le_of_tendsto_of_tendsto
        ((tendsto_const_nhds.sub hplim).inner (hdir_lim.comp hφ.tendsto_atTop))
        hrhs_lim (Eventually.of_forall hmono_k)
      rw [inner_sub_left, ← hlv p₀, ← hlv p] at hinner_le
      exact (hl p hp_mem).2 (by linarith)
    refine ⟨seq, fun k ↦ ⟨hseq_mem k, hseq_ne k, hseq_diff k⟩, hseq_lim, ?_⟩
    rw [Metric.tendsto_atTop]
    by_contra hnot_lim; push Not at hnot_lim
    obtain ⟨ε, hε, hinf⟩ := hnot_lim
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
      (fun _ prev ↦ Classical.choose (hinf (prev + 1)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hinf (ψ k + 1))).1
    have hψ_dist : ∀ k, ε ≤ dist (gradient u (seq (ψ k))) p₀ := fun k ↦ by
      cases k with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ k => exact (Classical.choose_spec (hinf (ψ k + 1))).2
    obtain ⟨q, _, η, hη, hq_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).tendsto_subseq
        (fun k ↦ hg_bdd (ψ k))
    have hge : ε ≤ dist q p₀ :=
      ge_of_tendsto' (hq_lim.dist tendsto_const_nhds) fun k ↦ hψ_dist (η k)
    rw [hsubseq_unique (hψ_mono.comp hη) hq_lim, dist_self] at hge; linarith

/-- **Proposition 2.1(d)**: for a `C`-semiconcave function `u` on a convex open set `Ω ⊆ ℝ^n`
(`n ≥ 1`), the superdifferential at `x ∈ Ω` is the convex hull of the reachable gradients:
`superdifferentialSet Ω u x = convexHull ℝ (reachableGradients Ω u x)`. -/
theorem superdifferentialSet_eq_convexHull_reachableGradients [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    superdifferentialSet Ω u x = convexHull ℝ (reachableGradients Ω u x) := by
  set B := superdifferentialSet Ω u x
  set R := reachableGradients Ω u x
  set A := convexHull ℝ R
  have hBc : IsCompact B := isCompact_superdifferentialSet hΩo hΩc hu hx
  have hBconv : Convex ℝ B := convex_superdifferentialSet hΩc hu hx
  have hAc := (isCompact_reachableGradients hΩo hΩc hu hx).convexHull (𝕜 := ℝ)
  have hexp : B.exposedPoints ℝ ⊆ A :=
    (exposedPoints_subset_reachableGradients hΩo hΩc hu hx).trans (subset_convexHull ℝ R)
  have hext : B.extremePoints ℝ ⊆ A :=
    (hBconv.extremePoints_subset_closure_exposedPoints hBc).trans
      ((closure_mono hexp).trans hAc.isClosed.closure_eq.subset)
  refine subset_antisymm ?_
    (convexHull_min (reachableGradients_subset_superdifferentialSet hΩo hΩc hu hx) hBconv)
  rw [← closure_convexHull_extremePoints hBc hBconv]
  exact (closure_mono (convexHull_min hext (convex_convexHull ℝ R))).trans
    hAc.isClosed.closure_eq.subset

/-- Bundled **Proposition 2.1** (`basic_facts_of_superdifferential`): collects parts (a)–(d)
for a `C`-semiconcave function `u` on a convex open set `Ω ⊆ ℝ^n` (`n ≥ 1`) at `x ∈ Ω`. -/
theorem basic_facts_of_superdifferential [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : TauCeti.IsSemiConcaveOn C Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (superdifferentialSet Ω u x).Nonempty ∧
      Convex ℝ (superdifferentialSet Ω u x) ∧
      IsCompact (superdifferentialSet Ω u x) ∧
      reachableGradients Ω u x ⊆ frontier (superdifferentialSet Ω u x) ∧
      (∀ ε > 0, ∀ᶠ y in 𝓝 x,
        superdifferentialSet Ω u y ⊆ Metric.thickening ε (superdifferentialSet Ω u x)) ∧
      ((superdifferentialSet Ω u x).Subsingleton → DifferentiableAt ℝ u x) ∧
      superdifferentialSet Ω u x = convexHull ℝ (reachableGradients Ω u x) :=
  ⟨superdifferentialSet_nonempty hΩo hΩc hu hx, convex_superdifferentialSet hΩc hu hx,
   isCompact_superdifferentialSet hΩo hΩc hu hx,
   reachableGradients_subset_frontier_superdifferentialSet hΩo hΩc hu hx,
   fun _ hε ↦ upperSemicontinuous_superdifferentialSet hΩo hΩc hu hx hε,
   differentiableAt_of_subsingleton_superdifferentialSet hΩo hΩc hu hx,
   superdifferentialSet_eq_convexHull_reachableGradients hΩo hΩc hu hx⟩

end BasicFacts

/-! ### Section 2.4: Viscosity Solutions and Structure of the Superdifferential (Lemma 2.3) -/

section ViscosityStructure

variable {n : ℕ}

/-- Hypothesis **(H1)**: the Hamiltonian `H(x, p, u)` is strictly convex in `p` for all `(x, u)`. -/
def IsHamiltonianStrictConvexP
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (u : ℝ), StrictConvexOn ℝ Set.univ (fun p ↦ H (x, p, u))

/-- Definitional unfolding of `IsHamiltonianStrictConvexP`. -/
theorem isHamiltonianStrictConvexP_def
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsHamiltonianStrictConvexP H ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (u : ℝ), StrictConvexOn ℝ Set.univ (fun p ↦ H (x, p, u)) :=
  Iff.rfl

/-- Locally semiconcave viscosity solution of the stationary Hamilton–Jacobi equation
$H(x, Du(x), u(x)) = 0$ on `Ω`. -/
def IsSemiconcaveViscositySol
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen Ω ∧ IsLocallySemiConcaveOn Ω u ∧
    ∀ᵐ x ∂volume, x ∈ Ω → DifferentiableAt ℝ u x ∧ H (x, gradient u x, u x) = 0

/-- Definitional unfolding of `IsSemiconcaveViscositySol`. -/
theorem isSemiconcaveViscositySol_def
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSemiconcaveViscositySol H Ω u ↔ IsOpen Ω ∧ IsLocallySemiConcaveOn Ω u ∧
      ∀ᵐ x ∂volume, x ∈ Ω → DifferentiableAt ℝ u x ∧ H (x, gradient u x, u x) = 0 := Iff.rfl

/-- At every differentiability point `z ∈ Ω` of a locally semiconcave viscosity solution `u` of
$H(x, Du, u) = 0$ with continuous `H`, the equation $H(z, \nabla u(z), u(z)) = 0$ holds
pointwise. -/
theorem hamiltonian_eq_zero_of_differentiableAt
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHcont : Continuous H) (hu : IsSemiconcaveViscositySol H Ω u)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω) (hdiff : DifferentiableAt ℝ u z) :
    H (z, gradient u z, u z) = 0 := by
  obtain ⟨_, hloc, hae⟩ := hu
  obtain ⟨r, hr, hball, C, hsemi⟩ := hloc z hz
  have hcont_B := continuousOn_of_isSemiConcaveOn Metric.isOpen_ball (convex_ball z r) hsemi
  have hsup_z := superdifferentialSet_eq_singleton_of_hasGradientAt Metric.isOpen_ball
    (Metric.mem_ball_self hr) hdiff.hasGradientAt
  have hpt_ex : ∀ k : ℕ, ∃ y ∈ Metric.ball z (min r (1 / (k + 1 : ℝ))),
      DifferentiableAt ℝ u y ∧ H (y, gradient u y, u y) = 0 := fun k ↦ by
    obtain ⟨y, hyB, hyae⟩ := exists_mem_of_isOpen_of_ae Metric.isOpen_ball
      (Metric.nonempty_ball.2 (by positivity : 0 < min r (1 / (k + 1 : ℝ)))) hae
    exact ⟨y, hyB, hyae (hball (Metric.ball_subset_ball (min_le_left _ _) hyB))⟩
  choose y hyB hydiff hyH using hpt_ex
  have hy_lim : Tendsto y atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hyB k)).le.trans (min_le_right _ _))
      (tendsto_one_div_add_const 1 zero_lt_one)
  have hg_lim : Tendsto (fun k ↦ gradient u (y k)) atTop (𝓝 (gradient u z)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hy_lim.eventually
      (upperSemicontinuous_superdifferentialSet Metric.isOpen_ball (convex_ball z r) hsemi
        (Metric.mem_ball_self hr) hδ)] with k hk
    obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.1
      (hk (gradient_mem_superdifferentialSet (hydiff k).hasGradientAt))
    rw [hsup_z, mem_singleton_iff] at hq; rwa [hq] at hdist
  have hu_lim := (hcont_B.continuousAt (Metric.ball_mem_nhds z hr)).tendsto.comp hy_lim
  exact tendsto_nhds_unique
    (hHcont.continuousAt.tendsto.comp (hy_lim.prodMk_nhds (hg_lim.prodMk_nhds hu_lim)))
    (tendsto_const_nhds.congr fun k ↦ (hyH k).symm)

private lemma reachableGradients_ball_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball x r ⊆ Ω) :
    reachableGradients Ω u x = reachableGradients (Metric.ball x r) u x := by
  ext p; simp only [mem_reachableGradients_iff]
  refine ⟨fun ⟨s, hs, hxlim, hglim⟩ ↦ ?_,
    fun ⟨s, hs, hxlim, hglim⟩ ↦ ⟨s, fun k ↦ ⟨hball (hs k).1, (hs k).2⟩, hxlim, hglim⟩⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hxlim r hr
  exact ⟨fun k ↦ s (k + N), fun k ↦ ⟨Metric.mem_ball.2 (hN (k + N) (Nat.le_add_left N k)),
    (hs (k + N)).2⟩, hxlim.comp (tendsto_add_atTop_nat N), hglim.comp (tendsto_add_atTop_nat N)⟩

/-- **Lemma 2.3** (`structure_of_superdifferential`): for a `C¹` Hamiltonian `H` strictly convex
in `p` and a locally semiconcave viscosity solution `u` on `Ω ⊆ ℝ^n` (`n ≥ 1`), at every `x ∈ Ω`,
$$\mathrm{ext}(D^+u(x)) = D^*u(x) = \{p \in D^+u(x) : H(x, p, u(x)) = 0\}.$$ -/
theorem structure_of_superdifferential [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (superdifferentialSet Ω u x).extremePoints ℝ = reachableGradients Ω u x ∧
      reachableGradients Ω u x = {p ∈ superdifferentialSet Ω u x | H (x, p, u x) = 0} := by
  obtain ⟨r, hr, hball, C, hsemi⟩ := hu.2.1 x hx
  set B_r := Metric.ball x r
  have hsup_eq : superdifferentialSet Ω u x = superdifferentialSet B_r u x :=
    superdifferentialSet_eq_of_isOpen hu.1 hx Metric.isOpen_ball (Metric.mem_ball_self hr)
      EventuallyEq.rfl
  rw [hsup_eq, reachableGradients_ball_eq hr hball]
  set D := superdifferentialSet B_r u x
  set R := reachableGradients B_r u x
  set Z := {p ∈ D | H (x, p, u x) = 0}
  have hcont_B := continuousOn_of_isSemiConcaveOn Metric.isOpen_ball (convex_ball x r) hsemi
  have hRZ : R ⊆ Z := by
    intro p hp
    refine ⟨reachableGradients_subset_superdifferentialSet Metric.isOpen_ball
      (convex_ball x r) hsemi (Metric.mem_ball_self hr) hp, ?_⟩
    obtain ⟨s, hs, hxlim, hglim⟩ := hp
    have hu_lim := (hcont_B.continuousAt (Metric.ball_mem_nhds x hr)).tendsto.comp hxlim
    exact tendsto_nhds_unique
      (hH.continuous.continuousAt.tendsto.comp (hxlim.prodMk_nhds (hglim.prodMk_nhds hu_lim)))
      (tendsto_const_nhds.congr fun k ↦
        (hamiltonian_eq_zero_of_differentiableAt hH.continuous hu (hball (hs k).1) (hs k).2.2).symm)
  have hH_le_zero : ∀ q ∈ D, H (x, q, u x) ≤ 0 := by
    intro q hq; dsimp only [D] at hq
    rw [superdifferentialSet_eq_convexHull_reachableGradients Metric.isOpen_ball
      (convex_ball x r) hsemi (Metric.mem_ball_self hr)] at hq
    exact (convexHull_min (t := {p ∈ Set.univ | H (x, p, u x) ≤ 0})
      (fun p hp ↦ ⟨Set.mem_univ p, (hRZ hp).2.le⟩)
      ((hHconv x (u x)).convexOn.convex_le 0) hq).2
  have hZD : Z ⊆ D.extremePoints ℝ := by
    rintro p ⟨hpD, hp0⟩; rw [mem_extremePoints_iff_left]
    refine ⟨hpD, fun p₁ hp₁ p₂ hp₂ hopen ↦ ?_⟩
    by_contra hne
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hopen
    have hne12 : p₁ ≠ p₂ := fun h ↦ hne (by subst h; simp [← add_smul, hab])
    have hstrict := (hHconv x (u x)).2 (Set.mem_univ p₁) (Set.mem_univ p₂) hne12 ha hb hab
    simp only [smul_eq_mul] at hstrict
    have h1 := hH_le_zero p₁ hp₁; have h2 := hH_le_zero p₂ hp₂
    nlinarith
  have hDR : D.extremePoints ℝ ⊆ R := by
    have hBc : IsCompact D := isCompact_superdifferentialSet Metric.isOpen_ball (convex_ball x r)
      hsemi (Metric.mem_ball_self hr)
    have hBconv : Convex ℝ D :=
      convex_superdifferentialSet (convex_ball x r) hsemi (Metric.mem_ball_self hr)
    exact (hBconv.extremePoints_subset_closure_exposedPoints hBc).trans
      ((closure_mono (exposedPoints_subset_reachableGradients Metric.isOpen_ball
        (convex_ball x r) hsemi (Metric.mem_ball_self hr))).trans
        isClosed_reachableGradients.closure_eq.subset)
  exact ⟨subset_antisymm hDR (hRZ.trans hZD), subset_antisymm hRZ (hZD.trans hDR)⟩

end ViscosityStructure

/-! ### Section 2.5: Exposed Faces and Minimal Supergradient (Lemmas 2.4, 2.5, 2.6) -/

section ExposedFacesAndMinimalSupergrad

variable {n : ℕ}

/-- The exposed face $\mathrm{epf}(K, \theta) = \{x \in K : \langle x, \theta \rangle \le
\langle y, \theta \rangle,\ \forall y \in K\}$. -/
def exposedFace (K : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K | ∀ y ∈ K, ⟪x, θ⟫_ℝ ≤ ⟪y, θ⟫_ℝ}

/-- Definitional unfolding of `exposedFace`. -/
theorem exposedFace_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) :
    exposedFace K θ = {x ∈ K | ∀ y ∈ K, ⟪x, θ⟫_ℝ ≤ ⟪y, θ⟫_ℝ} := rfl

/-- Membership characterization for `exposedFace`. -/
@[simp]
theorem mem_exposedFace_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {θ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ exposedFace K θ ↔ x ∈ K ∧ ∀ y ∈ K, ⟪x, θ⟫_ℝ ≤ ⟪y, θ⟫_ℝ := Iff.rfl

/-- **Lemma 2.4(1)** (nonemptiness): for nonempty compact `K`, `exposedFace K θ` is nonempty. -/
theorem exposedFace_nonempty {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKc : IsCompact K) (θ : EuclideanSpace ℝ (Fin n)) :
    (exposedFace K θ).Nonempty := by
  obtain ⟨x, hxK, hxmin⟩ :=
    hKc.exists_isMinOn hKne (by fun_prop : ContinuousOn (fun y ↦ ⟪y, θ⟫_ℝ) K)
  exact ⟨x, hxK, fun y hy ↦ hxmin hy⟩

/-- **Lemma 2.4(1)** (convexity): for convex `K`, `exposedFace K θ` is convex. -/
theorem convex_exposedFace {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (θ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (exposedFace K θ) := by
  rw [convex_iff_forall_pos]
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hK hx₁.1 hx₂.1 ha.le hb.le hab, fun y hy ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsum : a * ⟪y, θ⟫_ℝ + b * ⟪y, θ⟫_ℝ = ⟪y, θ⟫_ℝ := by linear_combination hab * ⟪y, θ⟫_ℝ
  linarith [mul_le_mul_of_nonneg_left (hx₁.2 y hy) ha.le,
    mul_le_mul_of_nonneg_left (hx₂.2 y hy) hb.le]

/-- **Lemma 2.4(1)** (compactness): for compact `K`, `exposedFace K θ` is compact. -/
theorem isCompact_exposedFace {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (θ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (exposedFace K θ) := by
  have heq : exposedFace K θ = K ∩ ⋂ y ∈ K, {x | ⟪x, θ⟫_ℝ ≤ ⟪y, θ⟫_ℝ} := by
    ext x; simp only [mem_exposedFace_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact hKc.inter_right (isClosed_biInter fun y _ ↦ isClosed_le (by fun_prop) continuous_const)

/-- **Lemma 2.4(2)**: if `x ∈ exposedFace K θ` lies in the open segment `(x₁, x₂)` with
`x₁, x₂ ∈ K`, then `[x₁, x₂] ⊆ exposedFace K θ`. -/
theorem segment_subset_exposedFace_of_mem_openSegment {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) {θ x x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ exposedFace K θ) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hseg : x ∈ openSegment ℝ x₁ x₂) :
    segment ℝ x₁ x₂ ⊆ exposedFace K θ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hle1 : ⟪a • x₁ + b • x₂, θ⟫_ℝ ≤ ⟪x₁, θ⟫_ℝ := hx.2 x₁ hx₁
  have hle2 : ⟪a • x₁ + b • x₂, θ⟫_ℝ ≤ ⟪x₂, θ⟫_ℝ := hx.2 x₂ hx₂
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle1 hle2
  have heq1 : ⟪x₁, θ⟫_ℝ = ⟪a • x₁ + b • x₂, θ⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [show a * ⟪x₁, θ⟫_ℝ + b * ⟪x₁, θ⟫_ℝ = ⟪x₁, θ⟫_ℝ by linear_combination hab * ⟪x₁, θ⟫_ℝ]
  have heq2 : ⟪x₂, θ⟫_ℝ = ⟪a • x₁ + b • x₂, θ⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [show a * ⟪x₂, θ⟫_ℝ + b * ⟪x₂, θ⟫_ℝ = ⟪x₂, θ⟫_ℝ by linear_combination hab * ⟪x₂, θ⟫_ℝ]
  exact (convex_exposedFace hK θ).segment_subset
    ⟨hx₁, fun y hy ↦ heq1.symm ▸ hx.2 y hy⟩ ⟨hx₂, fun y hy ↦ heq2.symm ▸ hx.2 y hy⟩

/-- **Lemma 2.4(3)**: if `exposedFace K θ = {x}` is a singleton, then `x ∈ K.extremePoints ℝ`. -/
theorem mem_extremePoints_of_exposedFace_eq_singleton {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) {θ x : EuclideanSpace ℝ (Fin n)} (hface : exposedFace K θ = {x}) :
    x ∈ K.extremePoints ℝ := by
  have hx_face : x ∈ exposedFace K θ := hface ▸ mem_singleton x
  rw [mem_extremePoints_iff_left]
  refine ⟨hx_face.1, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
  have h1 := segment_subset_exposedFace_of_mem_openSegment hK hx_face hx₁ hx₂ hopen
    (left_mem_segment ℝ x₁ x₂)
  rwa [hface, mem_singleton_iff] at h1

/-- **Lemma 2.5(1)** (existence and uniqueness of minimizer): on a nonempty compact convex set `K`,
a strictly convex `C¹` function `f` attains a unique minimum. -/
theorem existsUnique_isMinOn_strictConvexOn {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hf1 : ContDiff ℝ 1 f) (hfconv : StrictConvexOn ℝ Set.univ f) :
    ∃! x ∈ K, IsMinOn f K x := by
  obtain ⟨x, hxK, hxmin⟩ := hKc.exists_isMinOn hKne hf1.continuous.continuousOn
  exact ⟨x, ⟨hxK, hxmin⟩, fun y ⟨hyK, hymin⟩ ↦
    (hfconv.subset (Set.subset_univ K) hKconv).eq_of_isMinOn hymin hxmin hyK hxK⟩

/-- **Lemma 2.5(1)–(2)** (exposed-face characterization of minimizers): for `x ∈ K` with `K`
convex and `f` strictly convex and `C¹`, `IsMinOn f K x ↔ x ∈ exposedFace K (gradient f x)`. -/
theorem isMinOn_iff_mem_exposedFace_gradient {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hKconv : Convex ℝ K) (hf1 : ContDiff ℝ 1 f) (hfconv : StrictConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    IsMinOn f K x ↔ x ∈ exposedFace K (gradient f x) := by
  refine ⟨fun hmin ↦ ⟨hx, fun y hy ↦ ?_⟩, fun hface y hy ↦ ?_⟩
  · have hgrad0 : HasGradientAt f (gradient f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using (hf1.differentiable one_ne_zero x).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad0.hasFDerivAt.comp_hasDerivAt 0 hline
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • (y - x)) - f x)) (𝓝[≠] 0)
        (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by simpa [sub_zero] using hcomp.tendsto_slope_zero
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (f (x + t • (y - x)) - f x) := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t (ht0 : 0 < t) ht1
      have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
      have hzt : x + t • (y - x) ∈ K :=
        hcomb ▸ hKconv hx hy (sub_nonneg.2 ht1.2.le) ht0.le (sub_add_cancel 1 t)
      rw [smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 ht0.le) (sub_nonneg.2 (hmin hzt))
    have hnonneg : 0 ≤ ⟪gradient f x, y - x⟫_ℝ :=
      ge_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hev
    rw [inner_sub_right] at hnonneg
    linarith [real_inner_comm x (gradient f x), real_inner_comm y (gradient f x)]
  · have hle := hfconv.convexOn.inner_gradient_sub_le (hf1.differentiable one_ne_zero x) y
    have hinner : 0 ≤ ⟪gradient f x, y - x⟫_ℝ := by
      rw [inner_sub_right]
      linarith [hface.2 y hy, real_inner_comm x (gradient f x), real_inner_comm y (gradient f x)]
    exact le_of_sub_nonneg (hinner.trans hle)

/-- The partial gradient $H_p(x, p, u) = \nabla_p H(x, p, u)$. -/
noncomputable def partialGradP (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (u : ℝ) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun q ↦ H (x, q, u)) p

/-- Definitional unfolding of `partialGradP`. -/
theorem partialGradP_def (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    partialGradP H x p u = gradient (fun q ↦ H (x, q, u)) p := rfl

/-- Continuity of `(x, p, u) ↦ partialGradP H x p u` when `H` is `C¹`. -/
theorem continuous_partialGradP {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) :
    Continuous (fun t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      partialGradP H t.1 t.2.1 t.2.2) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ :=
    (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hfderiv : ∀ (x p : EuclideanSpace ℝ (Fin n)) (u : ℝ),
      fderiv ℝ (fun q ↦ H (x, q, u)) p = (fderiv ℝ H (x, p, u)).comp L := fun x p u ↦
    ((hH.differentiable one_ne_zero (x, p, u)).hasFDerivAt.comp p
      ((hasFDerivAt_const x p).prodMk ((hasFDerivAt_id p).prodMk (hasFDerivAt_const u p)))).fderiv
  rw [show (fun t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      partialGradP H t.1 t.2.1 t.2.2) = fun t ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ((fderiv ℝ H t).comp L) by
    ext t; simp only [partialGradP, gradient, hfderiv]]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    ((hH.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- Uniqueness of minimizer for any strictly convex function on a nonempty compact convex set in
`EuclideanSpace ℝ (Fin n)` (using automatic continuity of finite-dimensional convex functions). -/
theorem existsUnique_isMinOn_strictConvexOn_univ {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hfconv : StrictConvexOn ℝ Set.univ f) :
    ∃! x ∈ K, IsMinOn f K x := by
  obtain ⟨x, hxK, hxmin⟩ := hKc.exists_isMinOn hKne
    ((hfconv.convexOn.continuousOn isOpen_univ).mono (Set.subset_univ K))
  exact ⟨x, ⟨hxK, hxmin⟩, fun y ⟨hyK, hymin⟩ ↦
    (hfconv.subset (Set.subset_univ K) hKconv).eq_of_isMinOn hymin hxmin hyK hxK⟩

/-- The minimal supergradient $p^\#(x) = \arg\min_{p \in D^+u(x)} H(x, p, u(x))$ when $D^+u(x)$
is nonempty, compact, and convex and $H$ satisfies (H1), and `0` otherwise. -/
noncomputable def minimalSupergrad (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : (superdifferentialSet Ω u x).Nonempty ∧ IsCompact (superdifferentialSet Ω u x) ∧
      Convex ℝ (superdifferentialSet Ω u x) ∧ IsHamiltonianStrictConvexP H then
    Classical.choose
      (existsUnique_isMinOn_strictConvexOn_univ h.1 h.2.1 h.2.2.1 (h.2.2.2 x (u x))).exists
  else 0

/-- Definitional unfolding of `minimalSupergrad`. -/
theorem minimalSupergrad_def (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minimalSupergrad H Ω u x = by
      classical
      exact if h : (superdifferentialSet Ω u x).Nonempty ∧ IsCompact (superdifferentialSet Ω u x) ∧
          Convex ℝ (superdifferentialSet Ω u x) ∧ IsHamiltonianStrictConvexP H then
        Classical.choose
          (existsUnique_isMinOn_strictConvexOn_univ h.1 h.2.1 h.2.2.1 (h.2.2.2 x (u x))).exists
      else 0 := rfl

/-- The minimal characteristic velocity $v^\#(x) = H_p(x, p^\#(x), u(x))$. -/
noncomputable def minimalCharVel (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  partialGradP H x (minimalSupergrad H Ω u x) (u x)

/-- Definitional unfolding of `minimalCharVel`. -/
theorem minimalCharVel_def (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minimalCharVel H Ω u x = partialGradP H x (minimalSupergrad H Ω u x) (u x) := rfl

private lemma convex_superdifferentialSet_of_isLocallySemiConcaveOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩo : IsOpen Ω) (hloc : IsLocallySemiConcaveOn Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : Convex ℝ (superdifferentialSet Ω u x) := by
  obtain ⟨r, hr, _, C, hsemi⟩ := hloc x hx
  rw [superdifferentialSet_eq_of_isOpen hΩo hx Metric.isOpen_ball (Metric.mem_ball_self hr)
    EventuallyEq.rfl]
  exact convex_superdifferentialSet (convex_ball x r) hsemi (Metric.mem_ball_self hr)

private lemma minimalSupergrad_spec_of_isLocallySemiConcaveOn
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) (hΩo : IsOpen Ω)
    (hloc : IsLocallySemiConcaveOn Ω u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    minimalSupergrad H Ω u x ∈ superdifferentialSet Ω u x ∧
      IsMinOn (fun p ↦ H (x, p, u x)) (superdifferentialSet Ω u x) (minimalSupergrad H Ω u x) := by
  classical
  obtain ⟨r, hr, _, C, hsemi⟩ := hloc x hx
  have hsup_eq : superdifferentialSet Ω u x = superdifferentialSet (Metric.ball x r) u x :=
    superdifferentialSet_eq_of_isOpen hΩo hx Metric.isOpen_ball (Metric.mem_ball_self hr)
      EventuallyEq.rfl
  have hcond : (superdifferentialSet Ω u x).Nonempty ∧ IsCompact (superdifferentialSet Ω u x) ∧
      Convex ℝ (superdifferentialSet Ω u x) ∧ IsHamiltonianStrictConvexP H := by
    rw [hsup_eq]
    exact ⟨superdifferentialSet_nonempty Metric.isOpen_ball (convex_ball x r) hsemi
        (Metric.mem_ball_self hr),
      isCompact_superdifferentialSet Metric.isOpen_ball (convex_ball x r) hsemi
        (Metric.mem_ball_self hr),
      convex_superdifferentialSet (convex_ball x r) hsemi (Metric.mem_ball_self hr), hHconv⟩
  simp only [minimalSupergrad_def, hcond]
  exact Classical.choose_spec
    (existsUnique_isMinOn_strictConvexOn_univ hcond.1 hcond.2.1 hcond.2.2.1
      (hcond.2.2.2 x (u x))).exists

/-- **Lemma 2.6(1)** (membership): $p^\#(x) \in D^+u(x)$ at every $x \in \Omega$. -/
theorem minimalSupergrad_mem {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) (hu : IsSemiconcaveViscositySol H Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    minimalSupergrad H Ω u x ∈ superdifferentialSet Ω u x :=
  (minimalSupergrad_spec_of_isLocallySemiConcaveOn hHconv hu.1 hu.2.1 hx).1

/-- **Lemma 2.6(1)** (minimality): $H(x, p^\#(x), u(x)) \le H(x, p, u(x))$ for all
$p \in D^+u(x)$. -/
theorem minimalSupergrad_isMinOn {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) (hu : IsSemiconcaveViscositySol H Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsMinOn (fun p ↦ H (x, p, u x)) (superdifferentialSet Ω u x) (minimalSupergrad H Ω u x) :=
  (minimalSupergrad_spec_of_isLocallySemiConcaveOn hHconv hu.1 hu.2.1 hx).2

/-- **Lemma 2.6(1)** (uniqueness): any minimizer of $p \mapsto H(x, p, u(x))$ on $D^+u(x)$
coincides with $p^\#(x)$. -/
theorem minimalSupergrad_eq_of_isMinOn
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) (hu : IsSemiconcaveViscositySol H Ω u)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hp : p ∈ superdifferentialSet Ω u x)
    (hmin : IsMinOn (fun q ↦ H (x, q, u x)) (superdifferentialSet Ω u x) p) :
    minimalSupergrad H Ω u x = p :=
  ((hHconv x (u x)).subset (Set.subset_univ _)
      (convex_superdifferentialSet_of_isLocallySemiConcaveOn hu.1 hu.2.1 hx)).eq_of_isMinOn
    (minimalSupergrad_isMinOn hHconv hu hx) hmin (minimalSupergrad_mem hHconv hu hx) hp

/-- **Lemma 2.6(2)**: $p^\#(x) \in \mathrm{epf}(D^+u(x), v^\#(x))$. -/
theorem minimalSupergrad_mem_exposedFace
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    minimalSupergrad H Ω u x ∈
      exposedFace (superdifferentialSet Ω u x) (minimalCharVel H Ω u x) := by
  rw [minimalCharVel_def, partialGradP_def]
  exact (isMinOn_iff_mem_exposedFace_gradient
    (convex_superdifferentialSet_of_isLocallySemiConcaveOn hu.1 hu.2.1 hx)
    (hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
    (hHconv x (u x)) (minimalSupergrad_mem hHconv hu hx)).1 (minimalSupergrad_isMinOn hHconv hu hx)

/-- **Lemma 2.6(3)**: if $p \in \mathrm{epf}(D^+u(x), H_p(x, p, u(x)))$, then $p = p^\#(x)$. -/
theorem eq_minimalSupergrad_of_mem_exposedFace
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hp : p ∈ exposedFace (superdifferentialSet Ω u x) (partialGradP H x p (u x))) :
    p = minimalSupergrad H Ω u x :=
  (minimalSupergrad_eq_of_isMinOn hHconv hu hx hp.1 ((isMinOn_iff_mem_exposedFace_gradient
    (convex_superdifferentialSet_of_isLocallySemiConcaveOn hu.1 hu.2.1 hx)
    (hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
    (hHconv x (u x)) hp.1).2 hp)).symm

/-- **Lemma 2.6(4)** (strict negativity at singular points): if $x \in \Sigma(u)$, then
$H(x, p^\#(x), u(x)) < 0$. -/
theorem hamiltonian_minimalSupergrad_lt_zero [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ singularSet Ω u) : H (x, minimalSupergrad H Ω u x, u x) < 0 := by
  obtain ⟨hxΩ, hnot_sub⟩ := hx
  obtain ⟨r, hr, hball, C, hsemi⟩ := hu.2.1 x hxΩ
  have hH_le_zero : ∀ p ∈ superdifferentialSet Ω u x, H (x, p, u x) ≤ 0 := fun p hp ↦ by
    have hstruct := (structure_of_superdifferential hH hHconv hu hxΩ).2
    rw [superdifferentialSet_eq_of_isOpen hu.1 hxΩ Metric.isOpen_ball (Metric.mem_ball_self hr)
      EventuallyEq.rfl, superdifferentialSet_eq_convexHull_reachableGradients Metric.isOpen_ball
      (convex_ball x r) hsemi (Metric.mem_ball_self hr),
      ← reachableGradients_ball_eq hr hball] at hp
    exact (convexHull_min (t := {q ∈ Set.univ | H (x, q, u x) ≤ 0})
      (fun q hq ↦ ⟨Set.mem_univ q, by rw [hstruct] at hq; exact hq.2.le⟩)
      ((hHconv x (u x)).convexOn.convex_le 0) hp).2
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Set.not_subsingleton_iff.1 hnot_sub
  set q : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hq_mem : q ∈ superdifferentialSet Ω u x :=
    convex_superdifferentialSet_of_isLocallySemiConcaveOn hu.1 hu.2.1 hxΩ hp₁ hp₂
      (by positivity) (by positivity) (by norm_num)
  have hstrict := (hHconv x (u x)).2 (Set.mem_univ p₁) (Set.mem_univ p₂) hne
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have h1 := hH_le_zero p₁ hp₁; have h2 := hH_le_zero p₂ hp₂
  have hmin : H (x, minimalSupergrad H Ω u x, u x) ≤ H (x, q, u x) :=
    minimalSupergrad_isMinOn hHconv hu hxΩ hq_mem
  change H (x, q, u x) < _ at hstrict
  linarith

/-- **Lemma 2.6(4)** (non-reachability at singular points): if $x \in \Sigma(u)$, then
$p^\#(x) \in D^+u(x) \setminus D^*u(x)$. -/
theorem minimalSupergrad_notMem_reachableGradients [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ singularSet Ω u) : minimalSupergrad H Ω u x ∉ reachableGradients Ω u x := by
  intro hmem
  rw [(structure_of_superdifferential hH hHconv hu hx.1).2] at hmem
  exact (hamiltonian_minimalSupergrad_lt_zero hH hHconv hu hx).ne hmem.2

end ExposedFacesAndMinimalSupergrad

end Papers.arxiv_2202_13629
