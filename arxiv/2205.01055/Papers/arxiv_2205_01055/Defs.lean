module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.ConeLifespan
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Classical Solutions, Lifespan Cones, and Blowup Invariants for Cosmological Wave Equations

Foundational definitions, coordinate-scaling equivalences, explicit blowup profiles,
counterexamples, and elliptic/characteristic integral invariants for the $(1 + 1)$-dimensional
nonlinear cosmological effective-field-theory wave equation
$$\partial_t^2 u(t, x) = \alpha (\partial_x u(t, x))^2 + \beta \partial_x^2 u(t, x)$$
studied by Eckmann, Hassani, and Zaag (`main.tex`). Consistent with
`TauCeti.PDE`, space-time fields `u : ℝ → ℝ → ℝ` take time first (`u t x`) so that `u t` is the
spatial profile at time `t`.

## Main declarations

- **Classical solution predicates and cone-lifespan geometry**:
  `Papers.arxiv_2205_01055.IsCosmologicalWaveSolBefore`,
  `Papers.arxiv_2205_01055.IsGlobalCosmologicalWaveSol`,
  `Papers.arxiv_2205_01055.lifespanDomain`, `Papers.arxiv_2205_01055.lifespanInterior`,
  `Papers.arxiv_2205_01055.IsConeLifespanWaveSol`,
  `Papers.arxiv_2205_01055.IsGlobalCosmologicalWaveSol.toBefore`,
  `Papers.arxiv_2205_01055.IsCosmologicalWaveSolBefore.mono`,
  `Papers.arxiv_2205_01055.IsCosmologicalWaveSolBefore.timeShift`,
  `Papers.arxiv_2205_01055.IsGlobalCosmologicalWaveSol.timeShift`,
  `Papers.arxiv_2205_01055.IsConeLifespanWaveSol.toBefore_of_le`,
  `Papers.arxiv_2205_01055.lipschitzWith_iff_sqrt_mul_abs_sub_le`,
  `Papers.arxiv_2205_01055.isOpen_lifespanInterior`,
  `Papers.arxiv_2205_01055.sqrt_mul_abs_sub_le_iff_backward_cone`,
  `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_affine`,
  `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_linear_add_quad_time`,
  `Papers.arxiv_2205_01055.isConeLifespanWaveSol_linear_add_quad_time`,
  `Papers.arxiv_2205_01055.not_isGlobalCosmologicalWaveSol_sq_time`.
- **Rescaling equivalence and Appendix B rescaling disproof**:
  `Papers.arxiv_2205_01055.rescaleCosmologicalWave`,
  `Papers.arxiv_2205_01055.unscaleNormalizedWave`,
  `Papers.arxiv_2205_01055.sourceClaimedRescale`,
  `Papers.arxiv_2205_01055.unscaleNormalizedWave_rescaleCosmologicalWave`,
  `Papers.arxiv_2205_01055.rescaleCosmologicalWave_unscaleNormalizedWave`,
  `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_rescale_iff`,
  `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_rescale_iff`,
  `Papers.arxiv_2205_01055.isConeLifespanWaveSol_rescale_iff`,
  `Papers.arxiv_2205_01055.erratum_appendixB_rescaling_disproof`.
- **Explicit quadratic V-type blowup wave and initial-velocity disproof**:
  `Papers.arxiv_2205_01055.quadraticBlowupCoeff`,
  `Papers.arxiv_2205_01055.quadraticBlowupWave`,
  `Papers.arxiv_2205_01055.quadraticBlowupCoeff_zero`,
  `Papers.arxiv_2205_01055.deriv_quadraticBlowupCoeff_zero`,
  `Papers.arxiv_2205_01055.deriv_deriv_quadraticBlowupCoeff`,
  `Papers.arxiv_2205_01055.tendsto_quadraticBlowupCoeff_atTop`,
  `Papers.arxiv_2205_01055.contDiffOn_quadraticBlowupWave`,
  `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_quadraticBlowupWave`,
  `Papers.arxiv_2205_01055.erratum_eq1_2_initial_velocity_disproof`,
  `Papers.arxiv_2205_01055.erratum_eq1_2_initial_velocity_disproof_one`.
- **Section 2 and Appendix B analytic quantities**:
  `Papers.arxiv_2205_01055.vTypeEnergy`,
  `Papers.arxiv_2205_01055.vTypeTurningCurvature`,
  `Papers.arxiv_2205_01055.two_thirds_mul_pow_three_vTypeTurningCurvature`,
  `Papers.arxiv_2205_01055.vTypeTurningCurvature_eq_zero_iff`,
  `Papers.arxiv_2205_01055.vTypeEnergy_turningCurvature_zero`,
  `Papers.arxiv_2205_01055.vTypeBlowupTime`,
  `Papers.arxiv_2205_01055.vTypeBlowupTime_eq_expanded`,
  `Papers.arxiv_2205_01055.vTypeTurningTime`,
  `Papers.arxiv_2205_01055.vTypeScalingConst`,
  `Papers.arxiv_2205_01055.edgeWaveMoment`,
  `Papers.arxiv_2205_01055.waveNonlinearSlice`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- `\label{eq:pidd}` (lines 266–268), `\label{eq:ab}` (lines 300–304), lines 311–317, and lines
  728–766: `IsCosmologicalWaveSolBefore`,
  `IsGlobalCosmologicalWaveSol`, `IsCosmologicalWaveSolBefore.timeShift`,
  `IsGlobalCosmologicalWaveSol.timeShift`, `lifespanDomain`, `lifespanInterior`,
  `IsConeLifespanWaveSol`, `lipschitzWith_iff_sqrt_mul_abs_sub_le`, `isOpen_lifespanInterior`,
  `sqrt_mul_abs_sub_le_iff_backward_cone`.
- Lines 731–733: `rescaleCosmologicalWave`, `unscaleNormalizedWave`,
  `sourceClaimedRescale`, `isGlobalCosmologicalWaveSol_rescale_iff`,
  `isCosmologicalWaveSolBefore_rescale_iff`, `isConeLifespanWaveSol_rescale_iff`,
  `erratum_appendixB_rescaling_disproof`.
- `\label{eq:aaprime}` (lines 278–285): `quadraticBlowupCoeff`, `quadraticBlowupWave`,
  `quadraticBlowupCoeff_zero`, `deriv_quadraticBlowupCoeff_zero`,
  `deriv_deriv_quadraticBlowupCoeff`, `tendsto_quadraticBlowupCoeff_atTop`,
  `contDiffOn_quadraticBlowupWave`, `isCosmologicalWaveSolBefore_quadraticBlowupWave`,
  `erratum_eq1_2_initial_velocity_disproof`, `erratum_eq1_2_initial_velocity_disproof_one`.
- `\label{eq:smallc}`, `\label{rem2d2}`
  (lines 405–444): `vTypeEnergy`,
  `vTypeTurningCurvature`, `vTypeEnergy_turningCurvature_zero`, `vTypeBlowupTime`,
  `vTypeBlowupTime_eq_expanded`, `vTypeTurningTime`, `vTypeScalingConst`.
- Lines 770–772, 839, 993: `edgeWaveMoment`,
  `waveNonlinearSlice`.

## Formalization notes

1. **Initial velocity of the explicit quadratic blowup profile (`main.tex` line 281)**: For
$f(t) = \frac{3}{2\alpha (t_0 - t)^2}$, $f'(0) =
   \frac{3}{\alpha t_0^3}$ (`deriv_quadraticBlowupCoeff_zero`), whereas line 281 writes
   $\frac{9}{\alpha t_0^4}$, failing for all $\alpha > 0$, $t_0 > 0$ with $t_0 \ne 3$
   (`erratum_eq1_2_initial_velocity_disproof`, `erratum_eq1_2_initial_velocity_disproof_one`).
2. **Inverted rescaling formula in Appendix B (`main.tex` line 732)**: Mapping
   $v_{tt} = \alpha v_x^2 + \beta v_{xx}$ ($\alpha, \beta > 0$) to $u_{tt} - u_{xx} = u_x^2$
   requires $u(t, x) = \frac{\alpha}{\beta} v(t, \sqrt{\beta}\, x)$ (`rescaleCosmologicalWave`),
   whereas line 732 writes $u(x, t) = \frac{\beta}{\alpha} v(\beta^{-1/2} x, t)$
   (`sourceClaimedRescale`), disproved at $\alpha = 2, \beta = 4$ on $v(t, y) = y + t^2$
   (`erratum_appendixB_rescaling_disproof`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Classical Forward-Time Solution Predicates and Lifespan Cone Geometry -/

section SolutionPredicates

/-- Classical forward-time solution of $\partial_t^2 u = \alpha (\partial_x u)^2 +
\beta \partial_x^2 u$ on $[0, T) \times \mathbb{R}$ ($T > 0$) with $C^1$ regularity up to $t = 0$,
$C^2$ interior regularity on $(0, T) \times \mathbb{R}$, initial displacement $f$, and right-hand
initial velocity $g$. -/
def IsCosmologicalWaveSolBefore (α β T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ 2 (uncurry u) (Ioo 0 T ×ˢ univ) ∧ (∀ x, u 0 x = f x) ∧
    (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
      α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x

/-- Definitional unfolding of `IsCosmologicalWaveSolBefore`. -/
theorem isCosmologicalWaveSolBefore_def (α β T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsCosmologicalWaveSolBefore α β T f g u ↔
      0 < T ∧ ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 2 (uncurry u) (Ioo 0 T ×ˢ univ) ∧ (∀ x, u 0 x = f x) ∧
        (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x := by rfl

/-- Simp characterization of `IsCosmologicalWaveSolBefore`. -/
@[simp, grind =]
theorem isCosmologicalWaveSolBefore_iff {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsCosmologicalWaveSolBefore α β T f g u ↔
      0 < T ∧ ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 2 (uncurry u) (Ioo 0 T ×ˢ univ) ∧ (∀ x, u 0 x = f x) ∧
        (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x := by rfl

/-- Classical global forward-time solution of $\partial_t^2 u = \alpha (\partial_x u)^2 +
\beta \partial_x^2 u$ on $[0, \infty) \times \mathbb{R}$ with $C^1$ regularity up to $t = 0$, $C^2$
interior regularity on $(0, \infty) \times \mathbb{R}$, initial displacement $f$, and right-hand
initial velocity $g$. -/
def IsGlobalCosmologicalWaveSol (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (uncurry u) (Ici 0 ×ˢ univ) ∧ ContDiffOn ℝ 2 (uncurry u) (Ioi 0 ×ˢ univ) ∧
    (∀ x, u 0 x = f x) ∧ (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
    ∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
      α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x

/-- Definitional unfolding of `IsGlobalCosmologicalWaveSol`. -/
theorem isGlobalCosmologicalWaveSol_def (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGlobalCosmologicalWaveSol α β f g u ↔
      ContDiffOn ℝ 1 (uncurry u) (Ici 0 ×ˢ univ) ∧ ContDiffOn ℝ 2 (uncurry u) (Ioi 0 ×ˢ univ) ∧
        (∀ x, u 0 x = f x) ∧ (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x := by rfl

/-- Simp characterization of `IsGlobalCosmologicalWaveSol`. -/
@[simp, grind =]
theorem isGlobalCosmologicalWaveSol_iff {α β : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsGlobalCosmologicalWaveSol α β f g u ↔
      ContDiffOn ℝ 1 (uncurry u) (Ici 0 ×ˢ univ) ∧ ContDiffOn ℝ 2 (uncurry u) (Ioi 0 ×ˢ univ) ∧
        (∀ x, u 0 x = f x) ∧ (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          α * (deriv (u t) x) ^ 2 + β * deriv (deriv (u t)) x := by rfl

/-- Forward-time subgraph domain $\{(t, x) \in \mathbb{R}^2 \mid 0 \le t < T(x)\}$ of a spatially
dependent lifespan profile $T : \mathbb{R} \to \mathbb{R}$ (reusing
`Wave1D.coneLifespanDomain`). -/
abbrev lifespanDomain (T : ℝ → ℝ) : Set (ℝ × ℝ) := Wave1D.coneLifespanDomain T

/-- Definitional formula for `lifespanDomain`. -/
theorem lifespanDomain_def (T : ℝ → ℝ) : lifespanDomain T = {p | 0 ≤ p.1 ∧ p.1 < T p.2} := by rfl

/-- Membership characterization for `lifespanDomain`. -/
@[grind =] theorem mem_lifespanDomain_iff {T : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ lifespanDomain T ↔ 0 ≤ p.1 ∧ p.1 < T p.2 := by rfl

/-- Interior forward-time domain $\{(t, x) \in \mathbb{R}^2 \mid 0 < t < T(x)\}$ of a spatially
dependent lifespan profile $T : \mathbb{R} \to \mathbb{R}$. -/
def lifespanInterior (T : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < T p.2}

/-- Definitional formula for `lifespanInterior`. -/
theorem lifespanInterior_def (T : ℝ → ℝ) :
    lifespanInterior T = {p | 0 < p.1 ∧ p.1 < T p.2} := by rfl

/-- Membership characterization for `lifespanInterior`. -/
@[simp, grind =] theorem mem_lifespanInterior_iff {T : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ lifespanInterior T ↔ 0 < p.1 ∧ p.1 < T p.2 := by rfl

/-- Every point of `lifespanInterior T` lies in `lifespanDomain T`. -/
theorem lifespanInterior_subset_lifespanDomain (T : ℝ → ℝ) :
    lifespanInterior T ⊆ lifespanDomain T := fun _ hp ↦ ⟨hp.1.le, hp.2⟩

/-- Classical forward-time solution of $\partial_t^2 u = \alpha (\partial_x u)^2 +
\beta \partial_x^2 u$ on `lifespanDomain T` associated with a strictly positive
$(1 / \sqrt{\beta})$-Lipschitz local blowup-time profile $T : \mathbb{R} \to \mathbb{R}$. -/
def IsConeLifespanWaveSol (α β : ℝ) (T : ℝ → ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
    ContDiffOn ℝ 1 (uncurry u) (lifespanDomain T) ∧
    ContDiffOn ℝ 2 (uncurry u) (lifespanInterior T) ∧ (∀ x, u 0 x = f x) ∧
    (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
    ∀ p ∈ lifespanInterior T, deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
      α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2

/-- Definitional unfolding of `IsConeLifespanWaveSol`. -/
theorem isConeLifespanWaveSol_def (α β : ℝ) (T : ℝ → ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsConeLifespanWaveSol α β T f g u ↔
      (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
        ContDiffOn ℝ 1 (uncurry u) (lifespanDomain T) ∧
        ContDiffOn ℝ 2 (uncurry u) (lifespanInterior T) ∧ (∀ x, u 0 x = f x) ∧
        (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ p ∈ lifespanInterior T, deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
          α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2 := by rfl

/-- Simp characterization of `IsConeLifespanWaveSol`. -/
@[simp, grind =]
theorem isConeLifespanWaveSol_iff {α β : ℝ} {T : ℝ → ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsConeLifespanWaveSol α β T f g u ↔
      (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
        ContDiffOn ℝ 1 (uncurry u) (lifespanDomain T) ∧
        ContDiffOn ℝ 2 (uncurry u) (lifespanInterior T) ∧ (∀ x, u 0 x = f x) ∧
        (∀ x, HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ p ∈ lifespanInterior T, deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
          α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2 := by rfl

/-- Restricting a global forward-time classical solution to any positive finite horizon $T > 0$
yields a classical solution on $[0, T) \times \mathbb{R}$. -/
theorem IsGlobalCosmologicalWaveSol.toBefore {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (h : IsGlobalCosmologicalWaveSol α β f g u) :
    IsCosmologicalWaveSolBefore α β T f g u := by
  rcases h with ⟨hc1, hc2, hf, hg, hpde⟩
  exact ⟨hT, hc1.mono (prod_mono Ico_subset_Ici_self Subset.rfl),
    hc2.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl), hf, hg, fun t ht x ↦ hpde t ht.1 x⟩

/-- Restricting a finite-horizon classical solution from $[0, T)$ to $[0, T')$ with
$0 < T' \le T$. -/
theorem IsCosmologicalWaveSolBefore.mono {α β T T' : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT' : 0 < T') (hle : T' ≤ T) (h : IsCosmologicalWaveSolBefore α β T f g u) :
    IsCosmologicalWaveSolBefore α β T' f g u := by
  rcases h with ⟨_, hc1, hc2, hf, hg, hpde⟩
  exact ⟨hT', hc1.mono (prod_mono (Ico_subset_Ico_right hle) Subset.rfl),
    hc2.mono (prod_mono (Ioo_subset_Ioo_right hle) Subset.rfl), hf, hg,
    fun t ht x ↦ hpde t ⟨ht.1, ht.2.trans_le hle⟩ x⟩

private lemma hasDerivWithinAt_timeShift {u : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hc : ContDiffOn ℝ 2 (uncurry u) D) {t₀ x : ℝ} (ht₀ : (t₀, x) ∈ D) :
    HasDerivWithinAt (fun s ↦ u (t₀ + s) x) (deriv (fun r ↦ u r x) t₀) (Ici 0) 0 := by
  have hdiff_at : DifferentiableAt ℝ (uncurry u) (t₀, x) :=
    (hc.differentiableOn (by simp)).differentiableAt (hD.mem_nhds ht₀)
  have hdiff_t : DifferentiableAt ℝ (fun r ↦ u r x) t₀ :=
    show DifferentiableAt ℝ (uncurry u ∘ fun r : ℝ ↦ (r, x)) t₀ from
      hdiff_at.comp t₀ (differentiableAt_id.prodMk (differentiableAt_const x))
  have hd : HasDerivAt (fun s ↦ u (t₀ + s) x) (deriv (fun r ↦ u r x) t₀ * 1) 0 :=
    hdiff_t.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add t₀) (add_zero t₀).symm
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt

private lemma deriv_deriv_timeShift (u : ℝ → ℝ → ℝ) (t₀ s x : ℝ) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ u (t₀ + r₂) x) r₁) s =
      deriv (fun r₁ ↦ deriv (fun r ↦ u r x) r₁) (t₀ + s) := by
  have ht1 : (fun r₁ ↦ deriv (fun r₂ ↦ u (t₀ + r₂) x) r₁) =
      fun r₁ ↦ deriv (fun r ↦ u r x) (t₀ + r₁) :=
    funext fun r₁ ↦ deriv_comp_const_add (fun r ↦ u r x) t₀ r₁
  rw [ht1, deriv_comp_const_add (fun r₁ ↦ deriv (fun r ↦ u r x) r₁) t₀ s]

/-- Time-shift invariance of finite-horizon classical solutions: if $u$ solves
$\partial_t^2 u = \alpha (\partial_x u)^2 + \beta \partial_x^2 u$ on $[0, T) \times \mathbb{R}$
and $0 < t_0 < T$, then $(s, x) \mapsto u(t_0 + s, x)$ solves the same equation on
$[0, T - t_0) \times \mathbb{R}$ with initial data $(u(t_0, \cdot), \partial_t u(t_0, \cdot))$. -/
theorem IsCosmologicalWaveSolBefore.timeShift {α β T t₀ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ht₀ : t₀ ∈ Ioo 0 T) (h : IsCosmologicalWaveSolBefore α β T f g u) :
    IsCosmologicalWaveSolBefore α β (T - t₀) (u t₀) (fun x ↦ deriv (fun r ↦ u r x) t₀)
      (fun s x ↦ u (t₀ + s) x) := by
  rcases h with ⟨_, hc1, hc2, _, _, hpde⟩
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  refine ⟨sub_pos.2 ht₀.2,
    hc1.comp (hφ.of_le (by simp)).contDiffOn
      fun p hp ↦ ⟨⟨by linarith [ht₀.1, hp.1.1], by linarith [hp.1.2]⟩, trivial⟩,
    hc2.comp (hφ.of_le (by simp)).contDiffOn
      fun p hp ↦ ⟨⟨by linarith [ht₀.1, hp.1.1], by linarith [hp.1.2]⟩, trivial⟩,
    fun x ↦ by simp,
    fun x ↦ hasDerivWithinAt_timeShift (isOpen_Ioo.prod isOpen_univ) hc2 ⟨ht₀, trivial⟩,
    fun s hs x ↦ ?_⟩
  rw [deriv_deriv_timeShift]
  exact hpde (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩ x

/-- Time-shift invariance of global forward-time classical solutions: if $u$ solves
$\partial_t^2 u = \alpha (\partial_x u)^2 + \beta \partial_x^2 u$ on $[0, \infty) \times \mathbb{R}$
and $t_0 > 0$, then $(s, x) \mapsto u(t_0 + s, x)$ solves the same equation on
$[0, \infty) \times \mathbb{R}$ with initial data $(u(t_0, \cdot), \partial_t u(t_0, \cdot))$. -/
theorem IsGlobalCosmologicalWaveSol.timeShift {α β t₀ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ht₀ : 0 < t₀) (h : IsGlobalCosmologicalWaveSol α β f g u) :
    IsGlobalCosmologicalWaveSol α β (u t₀) (fun x ↦ deriv (fun r ↦ u r x) t₀)
      (fun s x ↦ u (t₀ + s) x) := by
  rcases h with ⟨hc1, hc2, _, _, hpde⟩
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  refine ⟨hc1.comp (hφ.of_le (by simp)).contDiffOn
      fun p hp ↦ ⟨add_nonneg ht₀.le hp.1, trivial⟩,
    hc2.comp (hφ.of_le (by simp)).contDiffOn
      fun p hp ↦ ⟨add_pos ht₀ hp.1, trivial⟩,
    fun x ↦ by simp,
    fun x ↦ hasDerivWithinAt_timeShift (isOpen_Ioi.prod isOpen_univ) hc2 ⟨ht₀, trivial⟩,
    fun s hs x ↦ ?_⟩
  rw [deriv_deriv_timeShift]
  exact hpde (t₀ + s) (add_pos ht₀ hs) x

/-- If a cone-lifespan classical solution has lifespan profile bounded below uniformly by $T_0 > 0$,
then it restricts to a classical slab solution on $[0, T_0) \times \mathbb{R}$. -/
theorem IsConeLifespanWaveSol.toBefore_of_le {α β T₀ : ℝ} {T : ℝ → ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT₀ : 0 < T₀) (hle : ∀ x, T₀ ≤ T x)
    (h : IsConeLifespanWaveSol α β T f g u) :
    IsCosmologicalWaveSolBefore α β T₀ f g u := by
  rcases h with ⟨_, _, hc1, hc2, hf, hg, hpde⟩
  refine ⟨hT₀, hc1.mono ?_, hc2.mono ?_, hf, hg,
    fun t ht x ↦ hpde (t, x) ⟨ht.1, ht.2.trans_le (hle x)⟩⟩
  · rintro ⟨t, x⟩ ⟨ht, _⟩; exact ⟨ht.1, ht.2.trans_le (hle x)⟩
  · rintro ⟨t, x⟩ ⟨ht, _⟩; exact ⟨ht.1, ht.2.trans_le (hle x)⟩

/-- For $\beta > 0$, the wave-cone slope bound $\sqrt{\beta}\,|T(x) - T(y)| \le |x - y|$ is
equivalent to `LipschitzWith (Real.toNNReal (1 / Real.sqrt β)) T`. -/
theorem lipschitzWith_iff_sqrt_mul_abs_sub_le {β : ℝ} {T : ℝ → ℝ} (hβ : 0 < β) :
    LipschitzWith (Real.toNNReal (1 / Real.sqrt β)) T ↔
      ∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y| := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  rw [lipschitzWith_iff_dist_le_mul]
  refine forall₂_congr fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [one_div, inv_mul_eq_div, le_div_iff₀' hs]⟩
  calc Real.sqrt β * |T x - T y|
      ≤ Real.sqrt β * ((1 / Real.sqrt β) * |x - y|) := mul_le_mul_of_nonneg_left h hs.le
    _ = |x - y| := by field_simp

/-- When $\beta > 0$ and $T$ satisfies $\sqrt{\beta}\,|T(x) - T(y)| \le |x - y|$, the lifespan
profile $T$ is continuous on $\mathbb{R}$. -/
theorem continuous_of_sqrt_mul_abs_sub_le {β : ℝ} {T : ℝ → ℝ} (hβ : 0 < β)
    (hLip : ∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) : Continuous T :=
  ((lipschitzWith_iff_sqrt_mul_abs_sub_le hβ).2 hLip).continuous

/-- When $\beta > 0$ and $T$ satisfies the $(1 / \sqrt{\beta})$-Lipschitz bound, the interior
lifespan domain `lifespanInterior T` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_lifespanInterior {β : ℝ} {T : ℝ → ℝ} (hβ : 0 < β)
    (hLip : ∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) : IsOpen (lifespanInterior T) := by
  have hT : Continuous T := continuous_of_sqrt_mul_abs_sub_le hβ hLip
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (hT.comp continuous_snd))

/-- **Backward-light-cone characterization of `lifespanDomain T`.** For $\beta > 0$ and a strictly
positive profile $T : \mathbb{R} \to \mathbb{R}$, $T$ satisfies $\sqrt{\beta}\,|T(x) - T(y)| \le
|x - y|$ if and only if `lifespanDomain T` is downward closed under backward light cones of speed
$\sqrt{\beta}$. -/
theorem sqrt_mul_abs_sub_le_iff_backward_cone {β : ℝ} {T : ℝ → ℝ} (hβ : 0 < β)
    (hT : ∀ x, 0 < T x) :
    (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ↔
      ∀ p ∈ lifespanDomain T, ∀ q : ℝ × ℝ,
        0 ≤ q.1 → q.1 ≤ p.1 → |q.2 - p.2| ≤ Real.sqrt β * (p.1 - q.1) →
          q ∈ lifespanDomain T := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  rw [Wave1D.lipschitz_iff_cone_downward_closed hs hT]
  refine ⟨fun h p hp q hq0 _ hcone ↦ h p q hp hq0 hcone,
    fun h p q hp hq0 hcone ↦ h p hp q hq0 ?_ hcone⟩
  nlinarith [abs_nonneg (q.2 - p.2)]

/-- Every spatially homogeneous affine-in-time profile $u(t, x) = c_0 + c_1 t$ is a global
classical solution of $\partial_t^2 u = \alpha (\partial_x u)^2 + \beta \partial_x^2 u$. -/
theorem isGlobalCosmologicalWaveSol_affine (α β c₀ c₁ : ℝ) :
    IsGlobalCosmologicalWaveSol α β (fun _ ↦ c₀) (fun _ ↦ c₁) (fun t _ ↦ c₀ + c₁ * t) := by
  have hsmooth : ContDiff ℝ ∞ (uncurry fun t (_ : ℝ) ↦ c₀ + c₁ * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_fst)
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ c₀ + c₁ * r) c₁ s := fun s ↦ by
    simpa using (hasDerivAt_const s c₀).fun_add ((hasDerivAt_id s).const_mul c₁)
  refine ⟨(hsmooth.of_le (by simp)).contDiffOn, (hsmooth.of_le (by simp)).contDiffOn,
    fun _ ↦ by ring, fun _ ↦ (hd 0).hasDerivWithinAt, fun t _ _ ↦ ?_⟩
  rw [funext fun s ↦ (hd s).deriv, deriv_const]
  simp

/-- The genuinely nonlinear spatially varying profile $u(t, x) = x + (\alpha / 2) t^2$ solves
$\partial_t^2 u = \alpha (\partial_x u)^2 + \beta \partial_x^2 u$ globally on $[0, \infty) \times
\mathbb{R}$ with initial displacement $f(x) = x$ and zero initial velocity. -/
theorem isGlobalCosmologicalWaveSol_linear_add_quad_time (α β : ℝ) :
    IsGlobalCosmologicalWaveSol α β id 0 (fun t x ↦ x + (α / 2) * t ^ 2) := by
  have hsmooth : ContDiff ℝ ∞ (uncurry fun t x : ℝ ↦ x + (α / 2) * t ^ 2) :=
    contDiff_snd.add (contDiff_const.mul (contDiff_fst.pow 2))
  have hd : ∀ x s : ℝ, HasDerivAt (fun r : ℝ ↦ x + (α / 2) * r ^ 2) (α * s) s := fun x s ↦ by
    convert (hasDerivAt_const s x).fun_add ((hasDerivAt_pow 2 s).const_mul (α / 2)) using 1
    norm_num; ring
  refine ⟨(hsmooth.of_le (by simp)).contDiffOn, (hsmooth.of_le (by simp)).contDiffOn,
    fun _ ↦ by simp, fun x ↦ by simpa using (hd x 0).hasDerivWithinAt, fun t _ x ↦ ?_⟩
  have ht1 : (fun s ↦ deriv (fun r : ℝ ↦ x + (α / 2) * r ^ 2) s) = fun s ↦ α * s :=
    funext fun s ↦ (hd x s).deriv
  have hx1 : deriv (fun y : ℝ ↦ y + (α / 2) * t ^ 2) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp
  rw [ht1, deriv_const_mul_id, hx1, deriv_const]
  ring

/-- Non-vacuity witness for `IsConeLifespanWaveSol` with a genuinely non-constant
$(1 / \sqrt{\beta})$-Lipschitz lifespan profile $T(x) = 1 + |x| / \sqrt{\beta}$: for every
$\alpha \in \mathbb{R}$ and $\beta > 0$, the nonlinear wave $u(t, x) = x + (\alpha / 2) t^2$
satisfies `IsConeLifespanWaveSol α β (fun x ↦ 1 + |x| / Real.sqrt β) id 0`. -/
theorem isConeLifespanWaveSol_linear_add_quad_time {α β : ℝ} (hβ : 0 < β) :
    IsConeLifespanWaveSol α β (fun x ↦ 1 + |x| / Real.sqrt β) id 0
      (fun t x ↦ x + (α / 2) * t ^ 2) := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  rcases isGlobalCosmologicalWaveSol_iff.1 (isGlobalCosmologicalWaveSol_linear_add_quad_time α β)
    with ⟨hc1, hc2, hf, hg, hpde⟩
  refine ⟨fun x ↦ by positivity, fun x y ↦ ?_,
    hc1.mono (fun p hp ↦ ⟨hp.1, trivial⟩), hc2.mono (fun p hp ↦ ⟨hp.1, trivial⟩),
    hf, hg, fun p hp ↦ hpde p.1 hp.1 p.2⟩
  calc Real.sqrt β * |(1 + |x| / Real.sqrt β) - (1 + |y| / Real.sqrt β)|
      = Real.sqrt β * (|(|x| - |y|)| / Real.sqrt β) := by
        rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hs]
    _ = |(|x| - |y|)| := mul_div_cancel₀ _ hs.ne'
    _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y

/-- Non-tautology witness: the smooth function $u(t, x) = t^2$ satisfies the zero Cauchy data at
$t = 0$ yet fails `IsGlobalCosmologicalWaveSol α β 0 0` and `IsCosmologicalWaveSolBefore α β T 0 0`
for every $\alpha, \beta \in \mathbb{R}$ and $T > 0$. -/
theorem not_isGlobalCosmologicalWaveSol_sq_time (α β : ℝ) :
    ¬ IsGlobalCosmologicalWaveSol α β 0 0 (fun t _ ↦ t ^ 2) ∧
      ∀ T > 0, ¬ IsCosmologicalWaveSolBefore α β T 0 0 (fun t _ ↦ t ^ 2) := by
  have hpde_false : ∀ t : ℝ, deriv (fun s ↦ deriv (fun r : ℝ ↦ r ^ 2) s) t ≠
      α * (deriv (fun _ : ℝ ↦ t ^ 2) 0) ^ 2 + β * deriv (deriv fun _ : ℝ ↦ t ^ 2) 0 := by
    intro t
    have ht1 : (fun s ↦ deriv (fun r : ℝ ↦ r ^ 2) s) = fun s ↦ 2 * s := funext fun _ ↦ by simp
    rw [ht1, deriv_const_mul_id]; simp
  exact ⟨fun h ↦ hpde_false 1 (h.2.2.2.2 1 one_pos 0),
    fun T hT h ↦ hpde_false (T / 2) (h.2.2.2.2.2 (T / 2) ⟨by linarith, by linarith⟩ 0)⟩

end SolutionPredicates

/-! ### 2. Rescaling Equivalence and Appendix B Rescaling Disproof -/

section Rescaling

/-- Rescales a function $v(t, y)$ of the general equation $v_{tt} = \alpha v_y^2 + \beta v_{yy}$
to the normalized wave profile $u(t, x) = \frac{\alpha}{\beta} v(t, \sqrt{\beta}\, x)$ solving
$u_{tt} - u_{xx} = u_x^2$. -/
def rescaleCosmologicalWave (α β : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (α / β) * v t (Real.sqrt β * x)

/-- Definitional formula for `rescaleCosmologicalWave`. -/
theorem rescaleCosmologicalWave_def (α β : ℝ) (v : ℝ → ℝ → ℝ) :
    rescaleCosmologicalWave α β v = fun t x ↦ (α / β) * v t (Real.sqrt β * x) := by rfl

/-- Pointwise evaluation of `rescaleCosmologicalWave`. -/
@[simp, grind =] theorem rescaleCosmologicalWave_apply (α β : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaleCosmologicalWave α β v t x = (α / β) * v t (Real.sqrt β * x) := by rfl

/-- Inverse rescaling restoring a solution $v(t, y) = \frac{\beta}{\alpha} u(t, y / \sqrt{\beta})$
of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ from a normalized profile $u$. -/
def unscaleNormalizedWave (α β : ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (β / α) * u t (y / Real.sqrt β)

/-- Definitional formula for `unscaleNormalizedWave`. -/
theorem unscaleNormalizedWave_def (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    unscaleNormalizedWave α β u = fun t y ↦ (β / α) * u t (y / Real.sqrt β) := by rfl

/-- Pointwise evaluation of `unscaleNormalizedWave`. -/
@[simp, grind =] theorem unscaleNormalizedWave_apply (α β : ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) :
    unscaleNormalizedWave α β u t y = (β / α) * u t (y / Real.sqrt β) := by rfl

/-- Inverted rescaling map $u(t, x) = \frac{\beta}{\alpha} v(t, x / \sqrt{\beta})$, swapping the
amplitude ratio $\alpha / \beta$ and spatial dilation $\sqrt{\beta}$ relative to
`rescaleCosmologicalWave`. -/
def sourceClaimedRescale (α β : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (β / α) * v t (x / Real.sqrt β)

/-- Definitional formula for `sourceClaimedRescale`. -/
theorem sourceClaimedRescale_def (α β : ℝ) (v : ℝ → ℝ → ℝ) :
    sourceClaimedRescale α β v = fun t x ↦ (β / α) * v t (x / Real.sqrt β) := by rfl

/-- Pointwise evaluation of `sourceClaimedRescale`. -/
@[simp, grind =] theorem sourceClaimedRescale_apply (α β : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    sourceClaimedRescale α β v t x = (β / α) * v t (x / Real.sqrt β) := by rfl

/-- `unscaleNormalizedWave α β` is the left inverse of `rescaleCosmologicalWave α β` whenever
$\alpha \ne 0$ and $\beta > 0$. -/
theorem unscaleNormalizedWave_rescaleCosmologicalWave {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (v : ℝ → ℝ → ℝ) : unscaleNormalizedWave α β (rescaleCosmologicalWave α β v) = v := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hβ' : β ≠ 0 := hβ.ne'
  ext t y
  simp only [unscaleNormalizedWave_apply, rescaleCosmologicalWave_apply, mul_div_cancel₀ y hs]
  field_simp

/-- `rescaleCosmologicalWave α β` is the right inverse of `unscaleNormalizedWave α β` whenever
$\alpha \ne 0$ and $\beta > 0$. -/
theorem rescaleCosmologicalWave_unscaleNormalizedWave {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (u : ℝ → ℝ → ℝ) : rescaleCosmologicalWave α β (unscaleNormalizedWave α β u) = u := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hβ' : β ≠ 0 := hβ.ne'
  ext t x
  simp only [rescaleCosmologicalWave_apply, unscaleNormalizedWave_apply, mul_div_cancel_left₀ x hs]
  field_simp

private lemma eq_scale_of_rescale {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (v : ℝ → ℝ → ℝ) :
    v = fun t y ↦ (β / α) * rescaleCosmologicalWave α β v t ((Real.sqrt β)⁻¹ * y) := by
  conv_lhs => rw [← unscaleNormalizedWave_rescaleCosmologicalWave hα hβ v]
  ext t y; rw [unscaleNormalizedWave_apply, inv_mul_eq_div]

private lemma contDiffOn_uncurry_scale (a s : ℝ) {w : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    {D₁ D₂ : Set (ℝ × ℝ)} (hw : ContDiffOn ℝ k (uncurry w) D₂)
    (hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, s * p.2)) D₁ D₂) :
    ContDiffOn ℝ k (uncurry fun t x ↦ a * w t (s * x)) D₁ := by
  have hφ : ContDiff ℝ k (fun p : ℝ × ℝ ↦ (p.1, s * p.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  exact contDiff_const.contDiffOn.mul (hw.comp hφ.contDiffOn hmaps)

private lemma contDiffOn_uncurry_rescale_slab_iff {α β : ℝ} {v : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    {I : Set ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    ContDiffOn ℝ k (uncurry (rescaleCosmologicalWave α β v)) (I ×ˢ univ) ↔
      ContDiffOn ℝ k (uncurry v) (I ×ˢ univ) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦
    contDiffOn_uncurry_scale (α / β) (Real.sqrt β) hc fun _ hp ↦ ⟨hp.1, trivial⟩⟩
  rw [eq_scale_of_rescale hα hβ v]
  exact contDiffOn_uncurry_scale (β / α) (Real.sqrt β)⁻¹ hc fun _ hp ↦ ⟨hp.1, trivial⟩

private lemma deriv_time_two_scale (a s : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ a * w r₂ (s * x)) r₁) t =
      a * deriv (fun r₁ ↦ deriv (fun r₂ ↦ w r₂ (s * x)) r₁) t := by
  rw [funext fun _ ↦ deriv_const_mul_field a, deriv_const_mul_field]

private lemma deriv_space_scale (a s : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun y ↦ a * w t (s * y)) x = a * s * deriv (w t) (s * x) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left (f := w t), smul_eq_mul]; ring

private lemma deriv_deriv_space_scale (a s : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (deriv fun y ↦ a * w t (s * y)) x = a * s ^ 2 * deriv (deriv (w t)) (s * x) := by
  rw [funext (deriv_space_scale a s w t), deriv_const_mul_field,
    deriv_comp_mul_left (f := deriv (w t)), smul_eq_mul]
  ring

private lemma rescale_initial_disp_iff {α β : ℝ} {f : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : α ≠ 0) (hβ : 0 < β) :
    (∀ x, rescaleCosmologicalWave α β v 0 x = (α / β) * f (Real.sqrt β * x)) ↔
      ∀ y, v 0 y = f y := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hab : α / β ≠ 0 := div_ne_zero hα hβ.ne'
  refine ⟨fun hf y ↦ ?_, fun hf x ↦ by simp [hf]⟩
  have h0 := hf (y / Real.sqrt β)
  simp only [rescaleCosmologicalWave_apply, mul_div_cancel₀ y hs] at h0
  exact mul_left_cancel₀ hab h0

private lemma rescale_initial_vel_iff {α β : ℝ} {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : α ≠ 0) (hβ : 0 < β) :
    (∀ x, HasDerivWithinAt (fun t ↦ rescaleCosmologicalWave α β v t x)
        ((α / β) * g (Real.sqrt β * x)) (Ici 0) 0) ↔
      ∀ y, HasDerivWithinAt (fun t ↦ v t y) (g y) (Ici 0) 0 := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hβ' : β ≠ 0 := hβ.ne'
  have hba : (β / α) * (α / β) = 1 := by field_simp
  refine ⟨fun hg y ↦ ?_, fun hg x ↦ (hg (Real.sqrt β * x)).const_mul (α / β)⟩
  have h1 : HasDerivWithinAt
      (fun t ↦ (β / α) * ((α / β) * v t (Real.sqrt β * (y / Real.sqrt β))))
      ((β / α) * ((α / β) * g (Real.sqrt β * (y / Real.sqrt β)))) (Ici 0) 0 :=
    (hg (y / Real.sqrt β)).const_mul (β / α)
  simpa only [← mul_assoc, hba, one_mul, mul_div_cancel₀ y hs] using h1

private lemma rescale_pde_pointwise {α β : ℝ} {v : ℝ → ℝ → ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (t x : ℝ) :
    (deriv (fun s ↦ deriv (fun r ↦ rescaleCosmologicalWave α β v r x) s) t =
      1 * (deriv (rescaleCosmologicalWave α β v t) x) ^ 2 +
        1 * deriv (deriv (rescaleCosmologicalWave α β v t)) x) ↔
      deriv (fun s ↦ deriv (fun r ↦ v r (Real.sqrt β * x)) s) t =
        α * (deriv (v t) (Real.sqrt β * x)) ^ 2 +
          β * deriv (deriv (v t)) (Real.sqrt β * x) := by
  have hβ' : β ≠ 0 := hβ.ne'
  have hab : α / β ≠ 0 := div_ne_zero hα hβ'
  rw [rescaleCosmologicalWave_def, deriv_time_two_scale, deriv_space_scale,
    deriv_deriv_space_scale]
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hrhs : 1 * (α / β * Real.sqrt β * deriv (v t) (Real.sqrt β * x)) ^ 2 +
      1 * (α / β * Real.sqrt β ^ 2 * deriv (deriv (v t)) (Real.sqrt β * x)) =
        (α / β) * (α * (deriv (v t) (Real.sqrt β * x)) ^ 2 +
          β * deriv (deriv (v t)) (Real.sqrt β * x)) := by
    calc 1 * (α / β * Real.sqrt β * deriv (v t) (Real.sqrt β * x)) ^ 2 +
          1 * (α / β * Real.sqrt β ^ 2 * deriv (deriv (v t)) (Real.sqrt β * x))
        = (α / β) ^ 2 * Real.sqrt β ^ 2 * (deriv (v t) (Real.sqrt β * x)) ^ 2 +
            (α / β) * Real.sqrt β ^ 2 * deriv (deriv (v t)) (Real.sqrt β * x) := by ring
      _ = (α / β) ^ 2 * β * (deriv (v t) (Real.sqrt β * x)) ^ 2 +
            (α / β) * β * deriv (deriv (v t)) (Real.sqrt β * x) := by rw [hsq]
      _ = (α / β) * (α * (deriv (v t) (Real.sqrt β * x)) ^ 2 +
            β * deriv (deriv (v t)) (Real.sqrt β * x)) := by field_simp
  rw [hrhs, mul_right_inj' hab]

/-- **Global rescaling equivalence.** For $\alpha > 0$ and $\beta > 0$, $v$ is a global classical
solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ with Cauchy data $(f, g)$ if and only if
`rescaleCosmologicalWave α β v` is a global classical solution of $u_{tt} = u_x^2 + u_{xx}$ with
rescaled Cauchy data $(x \mapsto \frac{\alpha}{\beta} f(\sqrt{\beta}\, x),
x \mapsto \frac{\alpha}{\beta} g(\sqrt{\beta}\, x))$. -/
theorem isGlobalCosmologicalWaveSol_rescale_iff {α β : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsGlobalCosmologicalWaveSol 1 1 (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (rescaleCosmologicalWave α β v) ↔
      IsGlobalCosmologicalWaveSol α β f g v := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  rw [isGlobalCosmologicalWaveSol_iff, isGlobalCosmologicalWaveSol_iff,
    contDiffOn_uncurry_rescale_slab_iff hα.ne' hβ, contDiffOn_uncurry_rescale_slab_iff hα.ne' hβ,
    rescale_initial_disp_iff hα.ne' hβ, rescale_initial_vel_iff hα.ne' hβ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ⟨fun hp y ↦ ?_, fun hp x ↦
      (rescale_pde_pointwise hα.ne' hβ t x).2 (hp (Real.sqrt β * x))⟩
  simpa [mul_div_cancel₀ y hs] using (rescale_pde_pointwise hα.ne' hβ t (y / Real.sqrt β)).1
    (hp (y / Real.sqrt β))

/-- **Finite-slab rescaling equivalence.** For $\alpha > 0$ and $\beta > 0$, $v$ solves
$v_{tt} = \alpha v_y^2 + \beta v_{yy}$ on $[0, T) \times \mathbb{R}$ if and only if
`rescaleCosmologicalWave α β v` solves $u_{tt} = u_x^2 + u_{xx}$ on $[0, T) \times \mathbb{R}$ with
rescaled initial data. -/
theorem isCosmologicalWaveSolBefore_rescale_iff {α β T : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsCosmologicalWaveSolBefore 1 1 T (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (rescaleCosmologicalWave α β v) ↔
      IsCosmologicalWaveSolBefore α β T f g v := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  rw [isCosmologicalWaveSolBefore_iff, isCosmologicalWaveSolBefore_iff,
    contDiffOn_uncurry_rescale_slab_iff hα.ne' hβ, contDiffOn_uncurry_rescale_slab_iff hα.ne' hβ,
    rescale_initial_disp_iff hα.ne' hβ, rescale_initial_vel_iff hα.ne' hβ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦
      ⟨fun hp y ↦ ?_, fun hp x ↦ (rescale_pde_pointwise hα.ne' hβ t x).2 (hp (Real.sqrt β * x))⟩
  simpa [mul_div_cancel₀ y hs] using (rescale_pde_pointwise hα.ne' hβ t (y / Real.sqrt β)).1
    (hp (y / Real.sqrt β))

/-- **Cone-lifespan rescaling equivalence.** For $\alpha > 0$ and $\beta > 0$, $v$ is a
cone-lifespan classical solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ on `lifespanDomain T`
(with $(1 / \sqrt{\beta})$-Lipschitz lifespan $T$) if and only if `rescaleCosmologicalWave α β v`
is a cone-lifespan classical solution of $u_{tt} = u_x^2 + u_{xx}$ on
`lifespanDomain (fun x ↦ T (Real.sqrt β * x))` (with $1$-Lipschitz rescaled lifespan). -/
theorem isConeLifespanWaveSol_rescale_iff {α β : ℝ} {T f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsConeLifespanWaveSol 1 1 (fun x ↦ T (Real.sqrt β * x))
        (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (rescaleCosmologicalWave α β v) ↔
      IsConeLifespanWaveSol α β T f g v := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  constructor
  · rintro ⟨hTpos, hLip, hc1, hc2, hf, hg, hpde⟩
    have hv := eq_scale_of_rescale hα.ne' hβ v
    refine ⟨fun y ↦ by simpa [mul_div_cancel₀ y hs] using hTpos (y / Real.sqrt β), ?_, ?_, ?_,
      (rescale_initial_disp_iff hα.ne' hβ).1 hf, (rescale_initial_vel_iff hα.ne' hβ).1 hg, ?_⟩
    · intro y₁ y₂
      have hL := hLip (y₁ / Real.sqrt β) (y₂ / Real.sqrt β)
      simp only [Real.sqrt_one, one_mul, mul_div_cancel₀ _ hs] at hL
      calc Real.sqrt β * |T y₁ - T y₂|
          ≤ Real.sqrt β * |y₁ / Real.sqrt β - y₂ / Real.sqrt β| :=
            mul_le_mul_of_nonneg_left hL hs_pos.le
        _ = Real.sqrt β * (|y₁ - y₂| / Real.sqrt β) := by rw [← sub_div, abs_div, abs_of_pos hs_pos]
        _ = |y₁ - y₂| := mul_div_cancel₀ _ hs
    · rw [hv]; refine contDiffOn_uncurry_scale (β / α) (Real.sqrt β)⁻¹ hc1 ?_
      rintro ⟨t, y⟩ ⟨ht0, htT⟩; exact ⟨ht0, by simpa [← mul_assoc, mul_inv_cancel₀ hs] using htT⟩
    · rw [hv]; refine contDiffOn_uncurry_scale (β / α) (Real.sqrt β)⁻¹ hc2 ?_
      rintro ⟨t, y⟩ ⟨ht0, htT⟩; exact ⟨ht0, by simpa [← mul_assoc, mul_inv_cancel₀ hs] using htT⟩
    · rintro ⟨t, y⟩ ⟨ht0, htT⟩
      have hmem : (t, y / Real.sqrt β) ∈ lifespanInterior (fun x ↦ T (Real.sqrt β * x)) :=
        ⟨ht0, by simpa [mul_div_cancel₀ y hs] using htT⟩
      simpa [mul_div_cancel₀ y hs] using (rescale_pde_pointwise hα.ne' hβ t (y / Real.sqrt β)).1
        (hpde (t, y / Real.sqrt β) hmem)
  · rintro ⟨hTpos, hLip, hc1, hc2, hf, hg, hpde⟩
    refine ⟨fun x ↦ hTpos (Real.sqrt β * x), ?_,
      contDiffOn_uncurry_scale (α / β) (Real.sqrt β) hc1 fun _ hp ↦ ⟨hp.1, hp.2⟩,
      contDiffOn_uncurry_scale (α / β) (Real.sqrt β) hc2 fun _ hp ↦ ⟨hp.1, hp.2⟩,
      (rescale_initial_disp_iff hα.ne' hβ).2 hf, (rescale_initial_vel_iff hα.ne' hβ).2 hg, ?_⟩
    · intro x₁ x₂
      rw [Real.sqrt_one, one_mul]
      have hL := hLip (Real.sqrt β * x₁) (Real.sqrt β * x₂)
      rw [← mul_sub, abs_mul, abs_of_pos hs_pos] at hL
      exact le_of_mul_le_mul_left hL hs_pos
    · rintro ⟨t, x⟩ ⟨ht0, htT⟩
      exact (rescale_pde_pointwise hα.ne' hβ t x).2 (hpde (t, Real.sqrt β * x) ⟨ht0, htT⟩)

/-- **Disproof of the inverted rescaling formula.** At $\alpha = 2$, $\beta = 4$, the smooth
profile $v(t, y) = y + t^2$ solves $v_{tt} = 2 v_y^2 + 4 v_{yy}$ globally on
$[0, \infty) \times \mathbb{R}$, whereas $u := \mathrm{sourceClaimedRescale}\,2\,4\,v$ satisfies
$u(t, x) = x + 2 t^2$, so $\partial_t^2 u - \partial_x^2 u = 4 \ne 1 = (\partial_x u)^2$ at every
point $(t, x) \in \mathbb{R}^2$ (in particular at $(1, 0)$) and $u$ fails
`IsGlobalCosmologicalWaveSol 1 1`. -/
theorem erratum_appendixB_rescaling_disproof :
    let v : ℝ → ℝ → ℝ := fun t y ↦ y + t ^ 2
    let u : ℝ → ℝ → ℝ := sourceClaimedRescale 2 4 v
    IsGlobalCosmologicalWaveSol 2 4 id 0 v ∧
      (∀ t x : ℝ,
        deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - deriv (deriv (u t)) x ≠
          (deriv (u t) x) ^ 2) ∧
      deriv (fun s ↦ deriv (fun r ↦ u r 0) s) 1 - deriv (deriv (u 1)) 0 ≠
        (deriv (u 1) 0) ^ 2 ∧
      ¬ IsGlobalCosmologicalWaveSol 1 1 (u 0) (fun x ↦ deriv (fun s ↦ u s x) 0) u := by
  intro v u
  have hv : IsGlobalCosmologicalWaveSol 2 4 id 0 v := by
    have heq : (fun t y : ℝ ↦ y + (2 / 2 : ℝ) * t ^ 2) = v := funext₂ fun _ _ ↦ by dsimp [v]; ring
    simpa only [heq] using isGlobalCosmologicalWaveSol_linear_add_quad_time 2 4
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_eq : ∀ t x : ℝ, u t x = x + 2 * t ^ 2 := fun t x ↦ by
    simp only [u, sourceClaimedRescale_apply, v, hsqrt4]; ring
  have hfail : ∀ t x : ℝ, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - deriv (deriv (u t)) x ≠
      (deriv (u t) x) ^ 2 := by
    intro t x
    have ht : (fun s ↦ deriv (fun r ↦ u r x) s) = fun s ↦ 4 * s := by
      ext s; simp only [hu_eq]
      have hd : HasDerivAt (fun r : ℝ ↦ x + 2 * r ^ 2) (4 * s) s := by
        convert (hasDerivAt_const s x).fun_add ((hasDerivAt_pow 2 s).const_mul 2) using 1
        norm_num; ring
      exact hd.deriv
    have hx : deriv (u t) = fun _ ↦ (1 : ℝ) := by
      ext y; rw [funext (hu_eq t)]; simp
    rw [ht, deriv_const_mul_id, hx, deriv_const]; norm_num
  refine ⟨hv, hfail, hfail 1 0, fun hsol ↦ hfail 1 0 (by linarith [hsol.2.2.2.2 1 one_pos 0])⟩

end Rescaling

/-! ### 3. Explicit Quadratic V-Type Blowup Wave and Initial-Velocity Disproof -/

section QuadraticBlowup

/-- Time-dependent quadratic curvature coefficient
$f(t) = \frac{3}{2 \alpha (t_0 - t)^2}$ of the explicit V-type blowup solution to
$\partial_t^2 u = \alpha (\partial_x u)^2$. -/
def quadraticBlowupCoeff (α t₀ t : ℝ) : ℝ := 3 / (2 * α * (t₀ - t) ^ 2)

/-- Definitional formula for `quadraticBlowupCoeff`. -/
theorem quadraticBlowupCoeff_def (α t₀ t : ℝ) :
    quadraticBlowupCoeff α t₀ t = 3 / (2 * α * (t₀ - t) ^ 2) := by rfl

/-- Explicit spatially quadratic V-type blowup profile
$u(t, x) = \frac{3}{2 \alpha (t_0 - t)^2} x^2$ for $\partial_t^2 u = \alpha (\partial_x u)^2$. -/
def quadraticBlowupWave (α t₀ t x : ℝ) : ℝ := quadraticBlowupCoeff α t₀ t * x ^ 2

/-- Definitional formula for `quadraticBlowupWave`. -/
theorem quadraticBlowupWave_def (α t₀ t x : ℝ) :
    quadraticBlowupWave α t₀ t x = quadraticBlowupCoeff α t₀ t * x ^ 2 := by rfl

/-- Value of `quadraticBlowupCoeff` at initial time $t = 0$. -/
@[simp, grind =] theorem quadraticBlowupCoeff_zero (α t₀ : ℝ) :
    quadraticBlowupCoeff α t₀ 0 = 3 / (2 * α * t₀ ^ 2) := by simp [quadraticBlowupCoeff_def]

/-- Value of `quadraticBlowupWave` at initial time $t = 0$. -/
@[simp, grind =] theorem quadraticBlowupWave_zero (α t₀ x : ℝ) :
    quadraticBlowupWave α t₀ 0 x = 3 / (2 * α * t₀ ^ 2) * x ^ 2 := by simp [quadraticBlowupWave_def]

/-- Pointwise derivative of `quadraticBlowupCoeff α t₀` at any $t \ne t_0$ when $\alpha \ne 0$:
$f'(t) = \frac{3}{\alpha (t_0 - t)^3}$. -/
theorem hasDerivAt_quadraticBlowupCoeff {α t₀ t : ℝ} (hα : α ≠ 0) (ht : t ≠ t₀) :
    HasDerivAt (quadraticBlowupCoeff α t₀) (3 / (α * (t₀ - t) ^ 3)) t := by
  have hsub : t₀ - t ≠ 0 := sub_ne_zero.2 ht.symm
  have hden_ne : 2 * α * (t₀ - t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hα) (pow_ne_zero 2 hsub)
  have hd_sub : HasDerivAt (fun s ↦ t₀ - s) (-1) t := by
    simpa using (hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t)
  have hd_den : HasDerivAt (fun s ↦ 2 * α * (t₀ - s) ^ 2)
      (2 * α * (2 * (t₀ - t) ^ 1 * (-1))) t := (hd_sub.fun_pow 2).const_mul (2 * α)
  have hd : HasDerivAt (fun s ↦ 3 / (2 * α * (t₀ - s) ^ 2)) (3 / (α * (t₀ - t) ^ 3)) t := by
    convert (hasDerivAt_const t (3 : ℝ)).fun_div hd_den hden_ne using 1; field_simp; ring
  rwa [funext (quadraticBlowupCoeff_def α t₀)]

/-- Derivative formula for `quadraticBlowupCoeff α t₀` at any $t \ne t_0$ when $\alpha \ne 0$. -/
theorem deriv_quadraticBlowupCoeff {α t₀ t : ℝ} (hα : α ≠ 0) (ht : t ≠ t₀) :
    deriv (quadraticBlowupCoeff α t₀) t = 3 / (α * (t₀ - t) ^ 3) :=
  (hasDerivAt_quadraticBlowupCoeff hα ht).deriv

/-- For $\alpha > 0$ and $t_0 > 0$, the initial derivative of `quadraticBlowupCoeff α t₀` at
$t = 0$ is $\frac{3}{\alpha t_0^3}$. -/
theorem deriv_quadraticBlowupCoeff_zero {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀) :
    deriv (quadraticBlowupCoeff α t₀) 0 = 3 / (α * t₀ ^ 3) := by
  simpa using deriv_quadraticBlowupCoeff hα.ne' ht₀.ne

/-- For $\alpha > 0$ and $t < t_0$, `quadraticBlowupCoeff α t₀` satisfies the second-order ODE
$f''(t) = 4 \alpha f(t)^2$. -/
theorem deriv_deriv_quadraticBlowupCoeff {α t₀ : ℝ} (hα : 0 < α) {t : ℝ} (ht : t < t₀) :
    deriv (deriv (quadraticBlowupCoeff α t₀)) t =
      4 * α * (quadraticBlowupCoeff α t₀ t) ^ 2 := by
  have hα_ne : α ≠ 0 := hα.ne'
  have hsub : t₀ - t ≠ 0 := sub_ne_zero.2 ht.ne'
  have heq : deriv (quadraticBlowupCoeff α t₀) =ᶠ[𝓝 t] fun s ↦ 3 / (α * (t₀ - s) ^ 3) := by
    filter_upwards [Iio_mem_nhds ht] with s hs using deriv_quadraticBlowupCoeff hα_ne hs.ne
  rw [heq.deriv_eq]
  have hd_sub : HasDerivAt (fun s ↦ t₀ - s) (-1) t := by
    simpa using (hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t)
  have hd_den : HasDerivAt (fun s ↦ α * (t₀ - s) ^ 3) (α * (3 * (t₀ - t) ^ 2 * (-1))) t :=
    (hd_sub.fun_pow 3).const_mul α
  have hden_ne : α * (t₀ - t) ^ 3 ≠ 0 := mul_ne_zero hα_ne (pow_ne_zero 3 hsub)
  have hd2 : HasDerivAt (fun s ↦ 3 / (α * (t₀ - s) ^ 3))
      (4 * α * (quadraticBlowupCoeff α t₀ t) ^ 2) t := by
    convert (hasDerivAt_const t (3 : ℝ)).fun_div hd_den hden_ne using 1
    rw [quadraticBlowupCoeff_def]; field_simp; ring
  exact hd2.deriv

/-- As $t \to t_0^-$, `quadraticBlowupCoeff α t₀ t` diverges to $+\infty$ for every $\alpha > 0$. -/
theorem tendsto_quadraticBlowupCoeff_atTop {α t₀ : ℝ} (hα : 0 < α) :
    Tendsto (quadraticBlowupCoeff α t₀) (𝓝[<] t₀) atTop := by
  have hsq_cont : Continuous fun t : ℝ ↦ (t₀ - t) ^ 2 :=
    (continuous_const.sub continuous_id).pow 2
  have hsq_zero : Tendsto (fun t : ℝ ↦ (t₀ - t) ^ 2) (𝓝[<] t₀) (𝓝 0) := by
    have h := (hsq_cont.continuousAt (x := t₀)).tendsto
    rw [sub_self, zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsq_pos : Tendsto (fun t : ℝ ↦ (t₀ - t) ^ 2) (𝓝[<] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hsq_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
      using mem_Ioi.2 (sq_pos_of_pos (sub_pos.2 ht))
  have hmul : Tendsto (fun t : ℝ ↦ (3 / (2 * α)) * ((t₀ - t) ^ 2)⁻¹) (𝓝[<] t₀) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hsq_pos)
  refine hmul.congr fun t ↦ ?_
  rw [quadraticBlowupCoeff_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- For $\alpha > 0$, `quadraticBlowupWave α t₀` is $C^\infty$ on $[0, t_0) \times \mathbb{R}$. -/
theorem contDiffOn_quadraticBlowupWave {α t₀ : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ ∞ (uncurry (quadraticBlowupWave α t₀)) (Ico 0 t₀ ×ˢ univ) := by
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * α * (t₀ - p.1) ^ 2) (Ico 0 t₀ ×ˢ univ) :=
    contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_fst).pow 2)
  have hne : ∀ p ∈ (Ico 0 t₀ ×ˢ (univ : Set ℝ)), 2 * α * (t₀ - p.1) ^ 2 ≠ 0 := by
    rintro ⟨t, _⟩ ⟨ht, _⟩; have hpos : 0 < t₀ - t := sub_pos.2 ht.2; positivity
  exact (contDiffOn_const.div hden hne).mul (contDiffOn_snd.pow 2)

/-- For $\alpha > 0$ and $t_0 > 0$, `quadraticBlowupWave α t₀` is a classical solution of the
$\beta = 0$ cosmological wave equation $\partial_t^2 u = \alpha (\partial_x u)^2$ on
$[0, t_0) \times \mathbb{R}$ with initial displacement $\frac{3}{2 \alpha t_0^2} x^2$ and initial
velocity $\frac{3}{\alpha t_0^3} x^2$. -/
theorem isCosmologicalWaveSolBefore_quadraticBlowupWave {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀) :
    IsCosmologicalWaveSolBefore α 0 t₀ (fun x ↦ 3 / (2 * α * t₀ ^ 2) * x ^ 2)
      (fun x ↦ 3 / (α * t₀ ^ 3) * x ^ 2) (quadraticBlowupWave α t₀) := by
  have hsmooth := contDiffOn_quadraticBlowupWave (t₀ := t₀) hα
  refine ⟨ht₀, hsmooth.of_le (by simp),
    (hsmooth.of_le (by simp)).mono (prod_mono Ioo_subset_Ico_self Subset.rfl),
    fun x ↦ quadraticBlowupWave_zero α t₀ x, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (fun t ↦ quadraticBlowupCoeff α t₀ t * x ^ 2)
        (3 / (α * t₀ ^ 3) * x ^ 2) 0 := by
      simpa using (hasDerivAt_quadraticBlowupCoeff hα.ne' ht₀.ne).mul_const (x ^ 2)
    exact hd.hasDerivWithinAt
  · intro t ht x
    have ht1 : deriv (fun r ↦ quadraticBlowupWave α t₀ r x) =
        fun s ↦ deriv (quadraticBlowupCoeff α t₀) s * x ^ 2 := by
      ext s; simp only [quadraticBlowupWave_def, mul_comm _ (x ^ 2), deriv_const_mul_field]
    have hx1 : deriv (quadraticBlowupWave α t₀ t) x = quadraticBlowupCoeff α t₀ t * (2 * x) := by
      have hd : HasDerivAt (fun y : ℝ ↦ quadraticBlowupCoeff α t₀ t * y ^ 2)
          (quadraticBlowupCoeff α t₀ t * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (quadraticBlowupCoeff α t₀ t) using 1; norm_num
      rw [funext (quadraticBlowupWave_def α t₀ t)]; exact hd.deriv
    have ht2 : deriv (fun s ↦ deriv (quadraticBlowupCoeff α t₀) s * x ^ 2) t =
        deriv (deriv (quadraticBlowupCoeff α t₀)) t * x ^ 2 := by
      simp only [mul_comm _ (x ^ 2), deriv_const_mul_field]
    rw [ht1, ht2, deriv_deriv_quadraticBlowupCoeff hα ht.2, hx1, zero_mul, add_zero]; ring

/-- **Disproof of the claimed initial velocity $\frac{9}{\alpha t_0^4}$.** For all $\alpha > 0$
and $t_0 > 0$ with $t_0 \ne 3$, `deriv (quadraticBlowupCoeff α t₀) 0 ≠ 9 / (α * t₀ ^ 4)` (in
particular at $\alpha = 1$, $t_0 = 1$, where $3 \ne 9$). -/
theorem erratum_eq1_2_initial_velocity_disproof {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀)
    (ht3 : t₀ ≠ 3) : deriv (quadraticBlowupCoeff α t₀) 0 ≠ 9 / (α * t₀ ^ 4) := by
  rw [deriv_quadraticBlowupCoeff_zero hα ht₀]
  intro heq
  have hα' : α ≠ 0 := hα.ne'
  have ht₀' : t₀ ≠ 0 := ht₀.ne'
  field_simp at heq
  exact ht3 (by linarith)

/-- Concrete specialization at $\alpha = 1$, $t_0 = 1$: `deriv (quadraticBlowupCoeff 1 1) 0 ≠ 9`,
and `quadraticBlowupWave 1 1` fails `IsCosmologicalWaveSolBefore` with initial velocity $9 x^2$. -/
theorem erratum_eq1_2_initial_velocity_disproof_one :
    deriv (quadraticBlowupCoeff 1 1) 0 ≠ 9 / (1 * (1 : ℝ) ^ 4) ∧
      ¬ IsCosmologicalWaveSolBefore 1 0 1 (fun x ↦ 3 / (2 * 1 * 1 ^ 2) * x ^ 2)
          (fun x ↦ 9 / (1 * 1 ^ 4) * x ^ 2) (quadraticBlowupWave 1 1) := by
  refine ⟨erratum_eq1_2_initial_velocity_disproof one_pos one_pos (by norm_num), fun h ↦ ?_⟩
  have hclaim := h.2.2.2.2.1 1
  have htrue := (isCosmologicalWaveSolBefore_quadraticBlowupWave one_pos one_pos).2.2.2.2.1 1
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hclaim htrue
  norm_num at heq

end QuadraticBlowup

/-! ### 4. Section 2 and Appendix B Analytic Quantities -/

section AnalyticQuantities

/-- Conserved curvature-ODE energy $c = \frac{1}{2} g_2^2 - \frac{2}{3} \alpha f_2^3$ associated
with $b(t) = u_{xx}(t, 0)$ for a critical-point V-type solution ($f_2 = f''(0)$, $g_2 = g''(0)$). -/
def vTypeEnergy (α f₂ g₂ : ℝ) : ℝ := (1 / 2) * g₂ ^ 2 - (2 / 3) * α * f₂ ^ 3

/-- Definitional formula for `vTypeEnergy`. -/
theorem vTypeEnergy_def (α f₂ g₂ : ℝ) :
    vTypeEnergy α f₂ g₂ = (1 / 2) * g₂ ^ 2 - (2 / 3) * α * f₂ ^ 3 := by rfl

/-- Evaluation of `vTypeEnergy`. -/
@[simp, grind =] theorem vTypeEnergy_apply (α f₂ g₂ : ℝ) :
    vTypeEnergy α f₂ g₂ = (1 / 2) * g₂ ^ 2 - (2 / 3) * α * f₂ ^ 3 := by rfl

/-- Turning curvature $b_* = (-3 c / (2 \alpha))^{1/3}$ at which $\dot{b}(t_-) = 0$ along a
decreasing V-type curvature trajectory ($\frac{2}{3} \alpha b_*^3 = -c$). -/
def vTypeTurningCurvature (α c : ℝ) : ℝ := Real.signedCbrt (-3 * c / (2 * α))

/-- Definitional formula for `vTypeTurningCurvature`. -/
theorem vTypeTurningCurvature_def (α c : ℝ) :
    vTypeTurningCurvature α c = Real.signedCbrt (-3 * c / (2 * α)) := by rfl

/-- Defining cubic relation $\frac{2}{3} \alpha b_*^3 = -c$ for `vTypeTurningCurvature α c` when
$\alpha \ne 0$. -/
theorem two_thirds_mul_pow_three_vTypeTurningCurvature {α c : ℝ} (hα : α ≠ 0) :
    (2 / 3) * α * (vTypeTurningCurvature α c) ^ 3 = -c := by
  rw [vTypeTurningCurvature_def, Real.signedCbrt_pow_three]; field_simp

/-- For $\alpha \ne 0$, `vTypeTurningCurvature α c` vanishes if and only if $c = 0$. -/
theorem vTypeTurningCurvature_eq_zero_iff {α c : ℝ} (hα : α ≠ 0) :
    vTypeTurningCurvature α c = 0 ↔ c = 0 := by
  rw [vTypeTurningCurvature_def, Real.signedCbrt_eq_zero_iff, div_eq_zero_iff]
  simp [mul_ne_zero two_ne_zero hα]

/-- Evaluating `vTypeEnergy` at the turning curvature $b_* = (-3 c / (2 \alpha))^{1/3}$ and zero
curvature velocity recovers the energy $c$. -/
theorem vTypeEnergy_turningCurvature_zero {α c : ℝ} (hα : α ≠ 0) :
    vTypeEnergy α (vTypeTurningCurvature α c) 0 = c := by
  rw [vTypeEnergy_def]
  linarith [two_thirds_mul_pow_three_vTypeTurningCurvature (c := c) hα]

/-- Elliptic-integral blowup time $t_+ = \int_{f_2}^\infty (\frac{4}{3} \alpha b^3 + 2 c)^{-1/2}\,
\mathrm{d}b$ for the V-type divergence of $u_{xx}(t, 0)$ when $\beta = 0$. -/
def vTypeBlowupTime (α f₂ g₂ : ℝ) : ℝ :=
  ∫ b in Ioi f₂, 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂)

/-- Definitional formula for `vTypeBlowupTime`. -/
theorem vTypeBlowupTime_def (α f₂ g₂ : ℝ) :
    vTypeBlowupTime α f₂ g₂ =
      ∫ b in Ioi f₂, 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂) := by rfl

/-- Expanded form of `vTypeBlowupTime` eliminating `vTypeEnergy`:
$t_+ = \int_{f_2}^\infty (\frac{4}{3} \alpha (b^3 - f_2^3) + g_2^2)^{-1/2}\,\mathrm{d}b$. -/
theorem vTypeBlowupTime_eq_expanded (α f₂ g₂ : ℝ) :
    vTypeBlowupTime α f₂ g₂ =
      ∫ b in Ioi f₂, 1 / Real.sqrt ((4 / 3) * α * (b ^ 3 - f₂ ^ 3) + g₂ ^ 2) := by
  rw [vTypeBlowupTime_def]; congr 1; ext b; rw [vTypeEnergy_def]; congr 2; ring

/-- Elliptic-integral turning time $t_- = \int_{b_*}^{f_2} (\frac{4}{3} \alpha b^3 + 2 c)^{-1/2}\,
\mathrm{d}b$ taken by a curvature trajectory with $g_2 < 0$ to reach $b_*$. -/
def vTypeTurningTime (α f₂ g₂ : ℝ) : ℝ :=
  ∫ b in vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)..f₂,
    1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂)

/-- Definitional formula for `vTypeTurningTime`. -/
theorem vTypeTurningTime_def (α f₂ g₂ : ℝ) :
    vTypeTurningTime α f₂ g₂ =
      ∫ b in vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)..f₂,
        1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂) := by rfl

/-- Expanded form of `vTypeTurningTime` eliminating `vTypeEnergy` inside the radicand. -/
theorem vTypeTurningTime_eq_expanded (α f₂ g₂ : ℝ) :
    vTypeTurningTime α f₂ g₂ =
      ∫ b in vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)..f₂,
        1 / Real.sqrt ((4 / 3) * α * (b ^ 3 - f₂ ^ 3) + g₂ ^ 2) := by
  rw [vTypeTurningTime_def]; congr 1; ext b; rw [vTypeEnergy_def]; congr 2; ring

/-- Universal dimensionless elliptic-integral constant $A = \int_0^\infty (\frac{4}{3} u^3 +
1)^{-1/2}\,\mathrm{d}u$ governing $t_+(\alpha, g_2) = A / (\alpha^{1/3} g_2^{1/3})$ at $f_2 = 0$. -/
def vTypeScalingConst : ℝ := ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)

/-- Definitional formula for `vTypeScalingConst`. -/
theorem vTypeScalingConst_def :
    vTypeScalingConst = ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1) := by rfl

/-- Edge-wave initial data functional $M(x) = \frac{1}{2} f(x) + \frac{1}{2} \int_x^X g(\xi)\,
\mathrm{d}\xi$ controlling finite-time M-type blowup near the right support edge $X$ of the
normalized wave equation $u_{tt} - u_{xx} = u_x^2$. -/
def edgeWaveMoment (f g : ℝ → ℝ) (X x : ℝ) : ℝ :=
  (1 / 2) * f x + (1 / 2) * ∫ ξ in x..X, g ξ

/-- Definitional formula for `edgeWaveMoment`. -/
theorem edgeWaveMoment_def (f g : ℝ → ℝ) (X x : ℝ) :
    edgeWaveMoment f g X x = (1 / 2) * f x + (1 / 2) * ∫ ξ in x..X, g ξ := by rfl

/-- Evaluation of `edgeWaveMoment`. -/
@[simp, grind =] theorem edgeWaveMoment_apply (f g : ℝ → ℝ) (X x : ℝ) :
    edgeWaveMoment f g X x = (1 / 2) * f x + (1 / 2) * ∫ ξ in x..X, g ξ := by rfl

/-- Triple characteristic slice integral
$G_1(t) = \int_{t + X_0}^{t + X} \int_0^t \int_{x - t + \tau}^{x + t - \tau} (\partial_x u(\tau,
\xi))^2\,\mathrm{d}\xi\,\mathrm{d}\tau\,\mathrm{d}x$ arising from the Duhamel nonlinearity along
the advancing forward wave cone $[t + X_0, t + X]$. -/
def waveNonlinearSlice (u : ℝ → ℝ → ℝ) (X₀ X t : ℝ) : ℝ :=
  ∫ x in (t + X₀)..(t + X), ∫ τ in (0 : ℝ)..t,
    ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2

/-- Definitional formula for `waveNonlinearSlice`. -/
theorem waveNonlinearSlice_def (u : ℝ → ℝ → ℝ) (X₀ X t : ℝ) :
    waveNonlinearSlice u X₀ X t =
      ∫ x in (t + X₀)..(t + X), ∫ τ in (0 : ℝ)..t,
        ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2 := by rfl

/-- `waveNonlinearSlice` vanishes at initial time $t = 0$. -/
@[simp, grind =] theorem waveNonlinearSlice_zero (u : ℝ → ℝ → ℝ) (X₀ X : ℝ) :
    waveNonlinearSlice u X₀ X 0 = 0 := by simp [waveNonlinearSlice_def]

/-- `waveNonlinearSlice` vanishes on a degenerate slice $X_0 = X$. -/
@[simp, grind =] theorem waveNonlinearSlice_same (u : ℝ → ℝ → ℝ) (X t : ℝ) :
    waveNonlinearSlice u X X t = 0 := by simp [waveNonlinearSlice_def]

end AnalyticQuantities

end Papers.arxiv_2205_01055
