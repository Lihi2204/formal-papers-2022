module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.EulerSystem

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Gradient Evolution and Integral Riccati Identities (`arXiv:2212.11072v2`)

Weighted characteristic gradient quantities $Y(t)$ and $Q(t)$, differentiation of spatial Riemann
invariant gradients $(r_x, s_x)$ along forward and backward characteristics for $C^1_b$ solutions
without $C^2$ assumptions, repaired integral Riccati equations via characteristic integration by
parts, a smooth stationary counterexample to omitting the factor $1/2$ in the integration-by-parts
integral, and exact closed-form inviscid Riccati solutions at $\gamma = 3$, $a = 0$ for
`arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.riccatiY`, `Papers.arxiv_2212_11072.riccatiQ`,
  `Papers.arxiv_2212_11072.riccatiY_zero`, `Papers.arxiv_2212_11072.riccatiQ_zero`: weighted
  characteristic gradient quantities along $x_-(\cdot; 0, x_0)$ and $x_+(\cdot; 0, x_0)$.
- `Papers.arxiv_2212_11072.hasDerivWithinAt_deriv_riemannR_charCurveMinus`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_deriv_riemannS_charCurvePlus`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_riccatiY`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_riccatiQ`: characteristic derivative laws for
  $(r_x, s_x)$ and $(Y, Q)$ proved directly from $C^1_b$ Duhamel variational differentiation.
- `Papers.arxiv_2212_11072.hasDerivWithinAt_dampingFactorMinus_mul_damping`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_dampingFactorPlus_mul_damping`,
  `Papers.arxiv_2212_11072.riccatiY_eq`, `Papers.arxiv_2212_11072.riccatiQ_eq`: characteristic
  damping-weight derivatives and sharp repaired integral Riccati identities.
- `Papers.arxiv_2212_11072.isSeparatedVacuumEulerSolOn_const`,
  `Papers.arxiv_2212_11072.not_riccati_without_half_factor`: smooth stationary counterexample
  showing that omitting the factor $1/2$ on the first integral of the Riccati identities fails.
- `Papers.arxiv_2212_11072.riccatiY_three_zero_eq`,
  `Papers.arxiv_2212_11072.riccatiQ_three_zero_eq`,
  `Papers.arxiv_2212_11072.riccatiY_three_zero_closedForm`,
  `Papers.arxiv_2212_11072.riccatiQ_three_zero_closedForm`: decoupled integral equations and
  exact rational formulas in the inviscid $\gamma = 3$ regime.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 592–597 (`\eqref{rsx}`): `hasDerivWithinAt_deriv_riemannR_charCurveMinus`,
  `hasDerivWithinAt_deriv_riemannS_charCurvePlus`.
- Lines 616–620 (`Y(t)`, `Q(t)`): `riccatiY`, `riccatiQ`, `riccatiY_zero`, `riccatiQ_zero`,
  `hasDerivWithinAt_riccatiY`, `hasDerivWithinAt_riccatiQ`.
- Lines 626–638 (`\eqref{eq1x}`, `\eqref{eq2x}`):
  `hasDerivWithinAt_dampingFactorMinus_mul_damping`,
  `hasDerivWithinAt_dampingFactorPlus_mul_damping`, `riccatiY_eq`, `riccatiQ_eq`,
  `not_riccati_without_half_factor`, `riccatiY_three_zero_closedForm`,
  `riccatiQ_three_zero_closedForm`.

## Formalization notes

- Statement discrepancies in `\eqref{rsx}` and `\eqref{eq1x}`–`\eqref{eq2x}`
  (`main.tex`, `v2` lines 592–597 and 626–638):
  1. In `\eqref{rsx}`, substituting $u_x = (r_x - s_x) / (2c)$ into $\partial_- r_x = c' u_x r_x
     - \dots$ and $\partial_+ s_x = -c' u_x s_x - \dots$ gives quadratic terms
     $\frac{c'}{2c} r_x (r_x - s_x)$ and $\frac{c'}{2c} s_x (s_x - r_x)$ rather than
     $\frac{c'}{2c} r_x (s_x - r_x)$ and $\frac{c'}{2c} r_x (r_x - s_x)$ (the subsequent Riccati
     quadratic signs $-\frac{\gamma + 1}{4} u^{(\gamma - 3)/4} Y^2$ and
     $-\frac{\gamma + 1}{4} u^{(\gamma - 3)/4} Q^2$ in `\eqref{eq1x}`–`\eqref{eq2x}` correspond to
     the repaired signs).
  2. In `\eqref{eq1x}`–`\eqref{eq2x}`, integrating $-\frac{1}{2} \int_0^t A_\mp(\tau, 0, x_0)
     a(\tau, x_\mp(\tau)) \frac{\mathrm{d}}{\mathrm{d}\tau}\theta_\gamma(u(\tau, x_\mp(\tau)))
     \,\mathrm{d}\tau$ by parts requires a factor $\frac{1}{2}$ in front of the first integral
     $\int_0^t \frac{\mathrm{d}}{\mathrm{d}\tau}(A_\mp(\tau, 0, x_0) a(\tau, x_\mp(\tau)))
     \theta_\gamma(u(\tau, x_\mp(\tau)))\,\mathrm{d}\tau$ (along with evaluating $a$ at $\tau$
     rather than $t$). Without the $\frac{1}{2}$ factor, both identities fail on the stationary
     solution $(u, v) = (2, 0)$ with $\gamma = 2$ and `canonicalDamping`
     (`not_riccati_without_half_factor`). The sharp repaired identities are proved in `riccatiY_eq`
     and `riccatiQ_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Weighted Characteristic Gradient Quantities $Y(t)$ and $Q(t)$ -/

section RiccatiDefs

/-- Weighted spatial derivative of the backward Riemann invariant $r$ along the backward
characteristic $x_-(\cdot; 0, x_0)$:
$Y(t) = A_-(t, 0, x_0) \sqrt{c(u(t, x_-(t; 0, x_0)))} \, r_x(t, x_-(t; 0, x_0))$. -/
def riccatiY (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  dampingFactorMinus γ a u t 0 x₀ *
    Real.sqrt (lagrangianSoundSpeed γ (u t (charCurveMinus γ u 0 x₀ t))) *
    deriv (fun y ↦ riemannR γ (u t y) (v t y)) (charCurveMinus γ u 0 x₀ t)

/-- Weighted spatial derivative of the forward Riemann invariant $s$ along the forward
characteristic $x_+(\cdot; 0, x_0)$:
$Q(t) = A_+(t, 0, x_0) \sqrt{c(u(t, x_+(t; 0, x_0)))} \, s_x(t, x_+(t; 0, x_0))$. -/
def riccatiQ (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  dampingFactorPlus γ a u t 0 x₀ *
    Real.sqrt (lagrangianSoundSpeed γ (u t (charCurvePlus γ u 0 x₀ t))) *
    deriv (fun y ↦ riemannS γ (u t y) (v t y)) (charCurvePlus γ u 0 x₀ t)

/-- Defining equation for `riccatiY`. -/
theorem riccatiY_def (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    riccatiY γ a u v x₀ t = dampingFactorMinus γ a u t 0 x₀ *
      Real.sqrt (lagrangianSoundSpeed γ (u t (charCurveMinus γ u 0 x₀ t))) *
      deriv (fun y ↦ riemannR γ (u t y) (v t y)) (charCurveMinus γ u 0 x₀ t) := by rfl

/-- Defining equation for `riccatiQ`. -/
theorem riccatiQ_def (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    riccatiQ γ a u v x₀ t = dampingFactorPlus γ a u t 0 x₀ *
      Real.sqrt (lagrangianSoundSpeed γ (u t (charCurvePlus γ u 0 x₀ t))) *
      deriv (fun y ↦ riemannS γ (u t y) (v t y)) (charCurvePlus γ u 0 x₀ t) := by rfl

/-- Initial value of `riccatiY` at $t = 0$: $Y(0) = \sqrt{c(u(0, x_0))} \, r_x(0, x_0)$. -/
@[simp, grind =] theorem riccatiY_zero (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    riccatiY γ a u v x₀ 0 =
      Real.sqrt (lagrangianSoundSpeed γ (u 0 x₀)) *
        deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) x₀ := by
  rw [riccatiY_def, dampingFactorMinus_zero, charCurveMinus_self γ u le_rfl x₀, one_mul]

/-- Initial value of `riccatiQ` at $t = 0$: $Q(0) = \sqrt{c(u(0, x_0))} \, s_x(0, x_0)$. -/
@[simp, grind =] theorem riccatiQ_zero (γ : ℝ) (a u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    riccatiQ γ a u v x₀ 0 =
      Real.sqrt (lagrangianSoundSpeed γ (u 0 x₀)) *
        deriv (fun y ↦ riemannS γ (u 0 y) (v 0 y)) x₀ := by
  rw [riccatiQ_def, dampingFactorPlus_zero, charCurvePlus_self γ u le_rfl x₀, one_mul]

end RiccatiDefs

/-! ### 2. Characteristic Differentiation of $(r_x, s_x)$ and $(Y, Q)$ Without $C^2$ Assumptions -/

section CharacteristicGradientEvolution

private lemma continuousOn_deriv_space_slab {F : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F p.1 y) p.2) (Icc 0 T ×ˢ univ) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hF0 : ContDiff ℝ 1 (F 0) := hF.comp_contDiff (contDiff_const.prodMk contDiff_id)
      fun y ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨le_rfl, le_rfl⟩
    refine ((contDiff_one_iff_deriv.mp hF0).2.comp continuous_snd).continuousOn.congr fun p hp ↦ ?_
    simp [le_antisymm hp.1.2 hp.1.1]
  · rw [DiagonalHyperbolic.spaceTimeSlab_def] at hF
    have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Icc hT_pos).prod uniqueDiffOn_univ
    refine ((hF.continuousOn_fderivWithin huniq le_rfl).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
    have hdf := (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    have hmap : MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
      fun _ _ ↦ ⟨hp.1, mem_univ _⟩
    have hslice := hdf.comp_hasDerivWithinAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
    change HasDerivWithinAt (fun y ↦ F p.1 y) _ univ p.2 at hslice
    exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma hasDerivAt_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y ↦ a t y) (deriv (fun y ↦ a t y) x) x := by
  have hdf := (ha.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ (t, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a t y) _ univ x at hslice
  have hd := hasDerivWithinAt_univ.mp hslice
  rwa [← hd.deriv] at hd

private lemma continuousOn_deriv_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ a p.1 y) p.2) (Ici 0 ×ˢ univ) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ((ha.continuousOn_fderivWithin huniq le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨hp.1, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma continuousOn_derivWithin_halfSpace_time {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ a s p.2) (Ici 0) p.1) (Ici 0 ×ˢ univ) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ((ha.continuousOn_fderivWithin huniq le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun s : ℝ ↦ (s, p.2)) (Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt p.1
    ((hasDerivWithinAt_id p.1 (Ici (0 : ℝ))).prodMk
      (hasDerivWithinAt_const p.1 (Ici (0 : ℝ)) p.2)) hmap
  change HasDerivWithinAt (fun s ↦ a s p.2) _ (Ici 0) p.1 at hslice
  exact hslice.derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)

private lemma hasDerivWithinAt_halfSpace_along_curve {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) {Φ : ℝ → ℝ} {T τ c : ℝ}
    (hτ : τ ∈ Icc 0 T) (hΦ : HasDerivWithinAt Φ c (Icc 0 T) τ) :
    HasDerivWithinAt (fun s ↦ a s (Φ s))
      (derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ + c * deriv (fun z ↦ a τ z) (Φ τ))
      (Icc 0 T) τ := by
  have hdf := (ha.differentiableOn one_ne_zero (τ, Φ τ) ⟨hτ.1, mem_univ _⟩).hasFDerivWithinAt
  have hm1 : MapsTo (fun s : ℝ ↦ (s, Φ τ)) (Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have h1 := hdf.comp_hasDerivWithinAt τ
    ((hasDerivWithinAt_id τ (Ici (0 : ℝ))).prodMk
      (hasDerivWithinAt_const τ (Ici (0 : ℝ)) (Φ τ))) hm1
  change HasDerivWithinAt (fun s ↦ a s (Φ τ)) _ (Ici 0) τ at h1
  have hm2 : MapsTo (fun z : ℝ ↦ (τ, z)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨hτ.1, mem_univ _⟩
  have h2 := hdf.comp_hasDerivWithinAt (Φ τ)
    ((hasDerivAt_const (Φ τ) τ).prodMk (hasDerivAt_id (Φ τ))).hasDerivWithinAt hm2
  change HasDerivWithinAt (fun z ↦ a τ z) _ univ (Φ τ) at h2
  have hm3 : MapsTo (fun s : ℝ ↦ (s, Φ s)) (Icc 0 T) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨hs.1, mem_univ _⟩
  have hchain := hdf.comp_hasDerivWithinAt τ ((hasDerivWithinAt_id τ (Icc 0 T)).prodMk hΦ) hm3
  refine hchain.congr_deriv ?_
  rw [show ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul,
    ← h1.derivWithin (uniqueDiffOn_Ici 0 τ hτ.1), ← (hasDerivWithinAt_univ.mp h2).deriv]

private lemma hasDerivWithinAt_integral_of_continuousOn {g : ℝ → ℝ} {T τ : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ σ in (0 : ℝ)..r, g σ) (g τ) (Icc 0 T) τ := by
  have hT_nn : 0 ≤ T := hτ.1.trans hτ.2
  let g_ext : ℝ → ℝ := fun r ↦ g (Set.projIcc 0 T hT_nn r)
  have hg_ext : Continuous g_ext :=
    hg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT_nn)))
      fun r ↦ (Set.projIcc 0 T hT_nn r).2
  have h_eq : ∀ r ∈ Icc 0 T, (∫ σ in (0 : ℝ)..r, g_ext σ) = ∫ σ in (0 : ℝ)..r, g σ :=
    fun r hr ↦ integral_congr fun σ hσ ↦ by
      simp [g_ext, Set.projIcc_of_mem hT_nn (uIcc_subset_Icc ⟨le_rfl, hT_nn⟩ hr hσ)]
  have hd := (hg_ext.integral_hasStrictDerivAt 0 τ).hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  simpa only [g_ext, Set.projIcc_of_mem hT_nn hτ] using
    hd.congr (fun r hr ↦ (h_eq r hr).symm) (h_eq τ hτ).symm

/-- Variational differentiation of a $C^1$ transport solution $w(\tau, x)$ in $x$ along a
characteristic trajectory $\gamma(s) = \Phi(0, x_0, s)$ without $C^2$ assumptions on $w$. -/
private lemma hasDerivWithinAt_spaceDeriv_along_nonautFlow {w Λ Λₓ H Hₓ : ℝ → ℝ → ℝ}
    {T KΛ KH τ : ℝ} (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hΛ_cont : ContinuousOn (Function.uncurry Λ) (Icc 0 T ×ˢ univ))
    (hΛₓ_cont : ContinuousOn (Function.uncurry Λₓ) (Icc 0 T ×ˢ univ))
    (hΛ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (Λ s) (Λₓ s y) y)
    (hΛₓ_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |Λₓ s y| ≤ KΛ)
    (hH_cont : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hHₓ_cont : ContinuousOn (Function.uncurry Hₓ) (Icc 0 T ×ˢ univ))
    (hH_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (H s) (Hₓ s y) y)
    (hHₓ_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |Hₓ s y| ≤ KH)
    (hw_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (w s) y)
    (hw_duhamel : ∀ s ∈ Icc 0 T, ∀ x : ℝ,
      w s x = w 0 (ODE.nonautFlow Λ 0 T s x 0) +
        ∫ σ in (0 : ℝ)..s, H σ (ODE.nonautFlow Λ 0 T s x σ))
    (x₀ : ℝ) :
    HasDerivWithinAt (fun s ↦ deriv (w s) (ODE.nonautFlow Λ 0 T 0 x₀ s))
      (-Λₓ τ (ODE.nonautFlow Λ 0 T 0 x₀ τ) * deriv (w τ) (ODE.nonautFlow Λ 0 T 0 x₀ τ) +
        Hₓ τ (ODE.nonautFlow Λ 0 T 0 x₀ τ))
      (Icc 0 T) τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hKΛ0 : 0 ≤ KΛ := (abs_nonneg _).trans (hΛₓ_bound 0 h0 0)
  have hKH0 : 0 ≤ KH := (abs_nonneg _).trans (hHₓ_bound 0 h0 0)
  have hΛ_lip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, ‖Λ s y₁ - Λ s y₂‖ ≤ KΛ * ‖y₁ - y₂‖ :=
    fun s hs y₁ y₂ ↦ convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hΛ_deriv s hs y).hasDerivWithinAt)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hΛₓ_bound s hs y)
      (mem_univ y₂) (mem_univ y₁)
  let γc : ℝ → ℝ := ODE.nonautFlow Λ 0 T 0 x₀
  have hγ_cont : ContinuousOn γc (Icc 0 T) := ODE.continuousOn_nonautFlow h0 hΛ_cont hΛ_lip x₀
  let q : ℝ → ℝ := fun s ↦ Λₓ s (γc s)
  let p : ℝ → ℝ := fun s ↦ Hₓ s (γc s)
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    hΛₓ_cont.comp (continuousOn_id.prodMk hγ_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    hHₓ_cont.comp (continuousOn_id.prodMk hγ_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, q r)
  let Einv : ℝ → ℝ := fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, q r))
  have hE_cont : ContinuousOn E (Icc 0 T) := fun s hs ↦
    ((hasDerivWithinAt_integral_of_continuousOn hq_cont hs).exp).continuousWithinAt
  have hwx_formula : ∀ s ∈ Icc 0 T,
      deriv (w s) (γc s) = Einv s * (deriv (w 0) x₀ + ∫ σ in (0 : ℝ)..s, E σ * p σ) := by
    intro s hs
    let x := γc s
    let J : ℝ → ℝ → ℝ := fun y σ ↦ Real.exp (∫ r in s..σ, Λₓ r (ODE.nonautFlow Λ 0 T s y r))
    have hflow_d (y σ : ℝ) (hσ : σ ∈ Icc 0 T) :
        HasDerivAt (fun z ↦ ODE.nonautFlow Λ 0 T s z σ) (J y σ) y :=
      DiagonalHyperbolic.hasDerivAt_nonautFlow_space_scalar
        hs hσ hΛ_cont hΛₓ_cont hΛ_deriv hΛₓ_bound y
    have hJ_le (y σ : ℝ) (hσ : σ ∈ Icc 0 T) : |J y σ| ≤ Real.exp (KΛ * T) := by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      have hsub_r : Ι s σ ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hσ)
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := σ) (C := KΛ)
        (f := fun r ↦ Λₓ r (ODE.nonautFlow Λ 0 T s y r))
        fun r hr ↦ by simpa only [Real.norm_eq_abs] using hΛₓ_bound r (hsub_r hr) _
      rw [Real.norm_eq_abs] at hn
      exact hn.trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hσ.1, hs.2], by linarith [hσ.2, hs.1]⟩) hKΛ0)
    let Fp : ℝ → ℝ → ℝ := fun y σ ↦ H σ (ODE.nonautFlow Λ 0 T s y σ)
    let Fp' : ℝ → ℝ → ℝ := fun y σ ↦ Hₓ σ (ODE.nonautFlow Λ 0 T s y σ) * J y σ
    have hFp_int (y : ℝ) : IntervalIntegrable (Fp y) volume 0 s :=
      ((hH_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hs hΛ_cont hΛ_lip y))
        fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono (uIcc_subset_Icc h0 hs)).intervalIntegrable
    have hcomp_eq (σ : ℝ) (hσ : σ ∈ Icc 0 T) : ODE.nonautFlow Λ 0 T s x σ = γc σ :=
      ODE.nonautFlow_comp h0 hs hσ hΛ_cont hΛ_lip x₀
    have hJx_eq (σ : ℝ) (hσ : σ ∈ Icc 0 T) : J x σ = Einv s * E σ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hq_cont.mono (uIcc_subset_Icc h0 hs)).intervalIntegrable (μ := volume))
        ((hq_cont.mono (uIcc_subset_Icc hs hσ)).intervalIntegrable (μ := volume))
      have hcongr : (∫ r in s..σ, Λₓ r (ODE.nonautFlow Λ 0 T s x r)) = ∫ r in s..σ, q r :=
        integral_congr fun r hr ↦ by dsimp only [q]; rw [hcomp_eq r (uIcc_subset_Icc hs hσ hr)]
      dsimp only [J, Einv, E]; rw [hcongr, ← Real.exp_add]; congr 1; linarith
    have hFp'x_eq (σ : ℝ) (hσ : σ ∈ Icc 0 T) : Fp' x σ = Einv s * (E σ * p σ) := by
      dsimp only [Fp', p]; rw [hcomp_eq σ hσ, hJx_eq σ hσ]; ring
    have hFp'_int : IntervalIntegrable (Fp' x) volume 0 s :=
      ((continuousOn_const.mul (hE_cont.mul hp_cont)).mono
        (uIcc_subset_Icc h0 hs)).intervalIntegrable.congr fun σ hσ ↦
        (hFp'x_eq σ (uIcc_subset_Icc h0 hs (uIoc_subset_uIcc hσ))).symm
    have hsub_0s : Ι (0 : ℝ) s ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hs)
    have hint_d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Fp) (F' := Fp') (bound := fun _ ↦ KH * Real.exp (KΛ * T)) univ_mem
      (Eventually.of_forall fun y ↦ (intervalIntegrable_iff.mp (hFp_int y)).aestronglyMeasurable)
      (hFp_int x) (intervalIntegrable_iff.mp hFp'_int).aestronglyMeasurable
      (Eventually.of_forall fun σ hσ y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hHₓ_bound σ (hsub_0s hσ) _) (hJ_le y σ (hsub_0s hσ)) (abs_nonneg _) hKH0)
      intervalIntegrable_const
      (Eventually.of_forall fun σ hσ y _ ↦
        (hH_deriv σ (hsub_0s hσ) _).comp y (hflow_d y σ (hsub_0s hσ)))).2
    have hw0_d := (hw_diff 0 h0 _).hasDerivAt.comp x (hflow_d x 0 h0)
    have htot_d : HasDerivAt (w s) _ x := (hw0_d.add hint_d).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply, Fp]; exact hw_duhamel s hs z)
    rw [htot_d.deriv, hcomp_eq 0 h0, show γc 0 = x₀ from ODE.nonautFlow_init Λ h0 x₀, hJx_eq 0 h0,
      show E 0 = 1 by simp [E], mul_one,
      integral_congr fun σ hσ ↦ hFp'x_eq σ (uIcc_subset_Icc h0 hs hσ),
      intervalIntegral.integral_const_mul]
    ring
  have hEinv_d : HasDerivWithinAt Einv (-q τ * Einv τ) (Icc 0 T) τ :=
    ((hasDerivWithinAt_integral_of_continuousOn hq_cont hτ).neg.exp).congr_deriv
      (by dsimp only [Einv, Pi.neg_apply]; ring)
  have hint_Ep_d : HasDerivWithinAt (fun s ↦ deriv (w 0) x₀ + ∫ σ in (0 : ℝ)..s, E σ * p σ)
      (E τ * p τ) (Icc 0 T) τ := by
    simpa using (hasDerivWithinAt_integral_of_continuousOn (hE_cont.mul hp_cont) hτ).const_add
      (deriv (w 0) x₀)
  have hEEinv : Einv τ * E τ = 1 := by
    dsimp only [Einv, E]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ((hEinv_d.mul hint_Ep_d).congr (fun s hs ↦ hwx_formula s hs)
    (hwx_formula τ hτ)).congr_deriv ?_
  calc (-q τ * Einv τ) * (deriv (w 0) x₀ + ∫ σ in (0 : ℝ)..τ, E σ * p σ) +
        Einv τ * (E τ * p τ)
    _ = -q τ * (Einv τ * (deriv (w 0) x₀ + ∫ σ in (0 : ℝ)..τ, E σ * p σ)) +
          (Einv τ * E τ) * p τ := by ring
    _ = -q τ * deriv (w τ) (γc τ) + p τ := by rw [← hwx_formula τ hτ, hEEinv, one_mul]

private lemma soundSpeed_deriv_bundle {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ContinuousOn (Function.uncurry fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun σ y ↦
      deriv (lagrangianSoundSpeed γ) (u σ y) * deriv (fun z ↦ u σ z) y) (Icc 0 T ×ˢ univ) ∧
    (∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (fun z ↦ lagrangianSoundSpeed γ (u s z))
      (deriv (lagrangianSoundSpeed γ) (u s y) * deriv (fun z ↦ u s z) y) y) ∧
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      |deriv (lagrangianSoundSpeed γ) (u s y) * deriv (fun z ↦ u s z) y| ≤ K := by
  have hcl := hu.isClassicalEulerDampedSolOn
  obtain ⟨δ₁, hδ₁, hlo⟩ := hu.exists_lower_bound
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hcl.exists_bound
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have hu_maps : MapsTo (Function.uncurry u) (Icc 0 T ×ˢ univ) (Ioi 0) :=
    fun p hp ↦ hcl.u_pos hp.1 p.2
  have hdc_on : ContinuousOn (deriv (lagrangianSoundSpeed γ)) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hξ ↦ Or.inl (ne_of_gt hξ))).congr
      fun _ hξ ↦ deriv_lagrangianSoundSpeed hξ
  let B : ℝ := max (|γ + 1| / 2 * δ₁ ^ (-(γ + 3) / 2))
    (|γ + 1| / 2 * (max δ₁ M₀) ^ (-(γ + 3) / 2))
  have hB_nn : 0 ≤ B := (mul_nonneg (div_nonneg (abs_nonneg _) two_pos.le)
    (Real.rpow_nonneg hδ₁.le _)).trans (le_max_left _ _)
  refine ⟨(contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_cont hu_maps,
    (hdc_on.comp hu_cont hu_maps).mul (continuousOn_deriv_space_slab hcl.nonneg hcl.contDiffOn_u),
    fun s hs y ↦ ?_, B * M₀, mul_nonneg hB_nn hM₀_nn, fun s hs y ↦ ?_⟩
  · have hu_pos := hcl.u_pos hs y
    rw [deriv_lagrangianSoundSpeed hu_pos]
    exact (hasDerivAt_lagrangianSoundSpeed hu_pos).comp y (hcl.hasDerivAt_u_space hs y)
  · have hu_pos := hcl.u_pos hs y
    obtain ⟨hu_b, _, _, hux_b, _, _⟩ := hM₀ s hs y
    rw [abs_mul, deriv_lagrangianSoundSpeed hu_pos, abs_mul, abs_div, abs_neg,
      show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hrpow_le : |γ + 1| / 2 * (u s y) ^ (-(γ + 3) / 2) ≤ B := by
      rcases le_or_gt 0 (-(γ + 3) / 2) with hexp | hexp
      · exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hu_pos.le ((le_abs_self _).trans (hu_b.trans (le_max_right _ _))) hexp)
          (div_nonneg (abs_nonneg _) two_pos.le)).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₁ (hlo s hs y) hexp.le)
          (div_nonneg (abs_nonneg _) two_pos.le)).trans (le_max_left _ _)
    exact mul_le_mul hrpow_le hux_b (abs_nonneg _) hB_nn

private lemma source_deriv_bundle {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : IsBoundedC1HalfSpace a) :
    ContinuousOn (Function.uncurry fun σ y ↦ -a σ y * v σ y) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun σ y ↦
      -deriv (fun z ↦ a σ z) y * v σ y - a σ y * deriv (fun z ↦ v σ z) y) (Icc 0 T ×ˢ univ) ∧
    (∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (fun z ↦ -a s z * v s z)
      (-deriv (fun z ↦ a s z) y * v s y - a s y * deriv (fun z ↦ v s z) y) y) ∧
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      |-deriv (fun z ↦ a s z) y * v s y - a s y * deriv (fun z ↦ v s z) y| ≤ K := by
  have hcl := hu.isClassicalEulerDampedSolOn
  obtain ⟨ha_c1, Ma, hMa0, hMa⟩ := isBoundedC1HalfSpace_iff.mp ha
  obtain ⟨M₀, _, hM₀⟩ := hcl.exists_bound
  have hsub : Icc 0 T ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ := prod_mono_left Icc_subset_Ici_self
  have ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) := ha_c1.continuousOn.mono hsub
  have hax_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ a p.1 z) p.2) (Icc 0 T ×ˢ univ) :=
    (continuousOn_deriv_halfSpace_space ha_c1).mono hsub
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_v.continuousOn
  have hvx_cont := continuousOn_deriv_space_slab hcl.nonneg hcl.contDiffOn_v
  refine ⟨ha_cont.neg.mul hv_cont, (hax_cont.neg.mul hv_cont).sub (ha_cont.mul hvx_cont),
    fun s hs y ↦ ?_, 2 * Ma * M₀, by positivity, fun s hs y ↦ ?_⟩
  · exact ((hasDerivAt_halfSpace_space ha_c1 hs.1 y).neg.mul (hcl.hasDerivAt_v_space hs y))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, Pi.neg_apply, neg_mul])
      |>.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  · obtain ⟨ha_b, _, hax_b⟩ := hMa s hs.1 y
    obtain ⟨_, hv_b, _, _, _, hvx_b⟩ := hM₀ s hs y
    have h1 : |-deriv (fun z ↦ a s z) y * v s y| ≤ Ma * M₀ := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hax_b hv_b (abs_nonneg _) hMa0
    have h2 : |a s y * deriv (fun z ↦ v s z) y| ≤ Ma * M₀ := by
      rw [abs_mul]; exact mul_le_mul ha_b hvx_b (abs_nonneg _) hMa0
    exact (abs_sub _ _).trans (by linarith)

private lemma riemannField_duhamel_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : IsBoundedC1HalfSpace a) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) :
    riemannField γ u v s x i =
      riemannField γ u v 0
        (DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) i 0 T s x 0) i +
      ∫ σ in (0 : ℝ)..s,
        -a σ (DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) i 0 T s x σ) *
          v σ (DiagonalHyperbolic.diagCharFlow
            (eulerDiagSpeed γ) (riemannField γ u v) i 0 T s x σ) := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  obtain ⟨_, _, hsd, K, _, hsb⟩ := soundSpeed_deriv_bundle hu
  let dom : Set (ℝ × ℝ × (Fin 2 → ℝ)) := Icc 0 T ×ˢ univ ×ˢ riemannAdmissibleSet γ
  have hsp : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      specificVolumeOfRiemann γ (p.2.2 0) (p.2.2 1)) dom :=
    ((continuous_fst.comp_continuousOn (contDiffOn_ofRiemannMap γ).continuousOn).comp
      ((continuous_snd.comp continuous_snd).continuousOn (s := dom)) fun _ hp ↦ hp.2.2).congr
      fun p _ ↦ (ofRiemannMap_fst γ p.2.2).symm
  have hc_base := (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hsp
    fun _ hp ↦ specificVolumeOfRiemann_pos hp.2.2
  have hlam_cont : ContinuousOn
      (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ eulerDiagSpeed γ p.1 p.2.1 p.2.2 i) dom := by
    fin_cases i
    · exact hc_base.neg.congr fun p _ ↦ eulerDiagSpeed_zero γ p.1 p.2.1 p.2.2
    · exact hc_base.congr fun p _ ↦ eulerDiagSpeed_one γ p.1 p.2.1 p.2.2
  have hg_cont : ContinuousOn
      (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ eulerDiagSource a p.1 p.2.1 p.2.2 i) dom := by
    have ha_c : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ a p.1 p.2.1) dom :=
      (isBoundedC1HalfSpace_iff.mp ha).1.continuousOn.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (s := dom))
        fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩
    have hw_c : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ p.2.2 0 + p.2.2 1) dom :=
      (by fun_prop : Continuous fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ p.2.2 0 + p.2.2 1).continuousOn
    exact ((ha_c.div_const 2).neg.mul hw_c).congr fun p _ ↦ eulerDiagSource_apply _ _ _ _ i
  have hlam_lip : ∀ r ∈ Icc 0 T, ∀ y₁ y₂ : ℝ,
      |eulerDiagSpeed γ r y₁ (riemannField γ u v r y₁) i -
        eulerDiagSpeed γ r y₂ (riemannField γ u v r y₂) i| ≤ K * |y₁ - y₂| := by
    intro r hr y₁ y₂
    have hlip_pos : |lagrangianSoundSpeed γ (u r y₁) - lagrangianSoundSpeed γ (u r y₂)| ≤
        K * |y₁ - y₂| := by
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ ↦ (hsd r hr y).hasDerivWithinAt)
        (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hsb r hr y) (mem_univ y₂) (mem_univ y₁)
    fin_cases i
    · simp only [Fin.zero_eta, eulerDiagSpeed_zero, riemannField_zero, riemannField_one,
        specificVolumeOfRiemann_riemann hγ (hcl.u_pos hr _) _]
      rwa [show -lagrangianSoundSpeed γ (u r y₁) - -lagrangianSoundSpeed γ (u r y₂) =
        -(lagrangianSoundSpeed γ (u r y₁) - lagrangianSoundSpeed γ (u r y₂)) by ring, abs_neg]
    · simp only [Fin.mk_one, eulerDiagSpeed_one, riemannField_zero, riemannField_one,
        specificVolumeOfRiemann_riemann hγ (hcl.u_pos hr _) _]
      exact hlip_pos
  have hdu := hdiag.eq_u₀_add_charIntegral i hlam_cont hg_cont hlam_lip hs x
  rw [hdu, riemannField_def, hcl.init_u, hcl.init_v]
  exact congrArg _ (integral_congr fun σ _ ↦ by
    rw [eulerDiagSource_apply, riemannField_zero, riemannField_one, riemannR_add_riemannS]; ring)

private lemma riccati_coeff_rpow {γ ξ : ℝ} (hξ : 0 < ξ) :
    deriv (lagrangianSoundSpeed γ) ξ /
        (2 * lagrangianSoundSpeed γ ξ * Real.sqrt (lagrangianSoundSpeed γ ξ)) =
      -((γ + 1) / 4) * ξ ^ ((γ - 3) / 4) := by
  rw [sqrt_lagrangianSoundSpeed hξ, deriv_lagrangianSoundSpeed hξ, lagrangianSoundSpeed_def]
  have hmul : 2 * ξ ^ (-(γ + 1) / 2) * ξ ^ (-(γ + 1) / 4) = 2 * ξ ^ (-(3 * γ + 3) / 4) := by
    rw [mul_assoc, ← Real.rpow_add hξ]; congr 2; ring
  rw [hmul, div_eq_iff (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hξ _).ne')]
  calc -(γ + 1) / 2 * ξ ^ (-(γ + 3) / 2)
    _ = -((γ + 1) / 4) * 2 * (ξ ^ ((γ - 3) / 4) * ξ ^ (-(3 * γ + 3) / 4)) := by
        rw [← Real.rpow_add hξ, show (γ - 3) / 4 + -(3 * γ + 3) / 4 = -(γ + 3) / 2 by ring]; ring
    _ = -((γ + 1) / 4) * ξ ^ ((γ - 3) / 4) * (2 * ξ ^ (-(3 * γ + 3) / 4)) := by ring

private lemma hasDerivWithinAt_sqrt_soundSpeed_along {γ T τ c du : ℝ} {u : ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ} (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hu_pos : 0 < u τ (Φ τ)) (hΦ : HasDerivWithinAt Φ c (Icc 0 T) τ)
    (hdu : derivWithin (fun s ↦ u s (Φ τ)) (Icc 0 T) τ + c * deriv (fun y ↦ u τ y) (Φ τ) = du) :
    HasDerivWithinAt (fun s ↦ Real.sqrt (lagrangianSoundSpeed γ (u s (Φ s))))
      ((deriv (lagrangianSoundSpeed γ) (u τ (Φ τ)) /
          (2 * Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))))) * du) (Icc 0 T) τ := by
  have hdf := (hu_c1.differentiableOn one_ne_zero (τ, Φ τ)
    (DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ)).hasFDerivWithinAt
  have hm1 : MapsTo (fun s ↦ (s, Φ τ)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have h1 := hdf.comp_hasDerivWithinAt τ
    ((hasDerivWithinAt_id τ (Icc 0 T)).prodMk (hasDerivWithinAt_const τ (Icc 0 T) (Φ τ))) hm1
  change HasDerivWithinAt (fun s ↦ u s (Φ τ)) _ (Icc 0 T) τ at h1
  have hm2 : MapsTo (fun y ↦ (τ, y)) univ (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
  have h2 := hdf.comp_hasDerivWithinAt (Φ τ)
    ((hasDerivAt_const (Φ τ) τ).prodMk (hasDerivAt_id (Φ τ))).hasDerivWithinAt hm2
  change HasDerivWithinAt (fun y ↦ u τ y) _ univ (Φ τ) at h2
  have hm3 : MapsTo (fun s ↦ (s, Φ s)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have hu_along : HasDerivWithinAt (fun s ↦ u s (Φ s)) du (Icc 0 T) τ := by
    refine (hdf.comp_hasDerivWithinAt τ ((hasDerivWithinAt_id τ (Icc 0 T)).prodMk hΦ) hm3)
      |>.congr_deriv ?_
    rw [show ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      smul_eq_mul, ← h1.derivWithin (uniqueDiffOn_Icc hT τ hτ),
      ← (hasDerivWithinAt_univ.mp h2).deriv, hdu]
  have hc_pos : 0 < lagrangianSoundSpeed γ (u τ (Φ τ)) := lagrangianSoundSpeed_pos hu_pos
  have hc_sqrt : HasDerivAt (fun ξ ↦ Real.sqrt (lagrangianSoundSpeed γ ξ))
      (deriv (lagrangianSoundSpeed γ) (u τ (Φ τ)) /
        (2 * Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))))) (u τ (Φ τ)) := by
    have hd := (Real.hasDerivAt_sqrt hc_pos.ne').comp (u τ (Φ τ))
      (hasDerivAt_lagrangianSoundSpeed hu_pos)
    refine hd.congr_deriv ?_
    rw [deriv_lagrangianSoundSpeed hu_pos]; ring
  exact HasDerivAt.comp_hasDerivWithinAt
    (h₂ := fun ξ ↦ Real.sqrt (lagrangianSoundSpeed γ ξ)) τ hc_sqrt hu_along

private lemma riccati_prod_algebra {A a ax c sc dc p q rs : ℝ} (hA : A ≠ 0) (hc : c ≠ 0)
    (hsc : sc ≠ 0) (hsq : sc ^ 2 = c) :
    (A * (a / 2) * sc + A * (dc / (2 * sc) * q)) * p +
      (A * sc) * (dc / (2 * c) * p * (p - q) - a / 2 * (p + q) - ax / 2 * rs) =
    -(1 / 2) * A * a * sc * q - A * (ax / 2) * sc * rs +
      (dc / (2 * c * sc)) * A⁻¹ * (A * sc * p) ^ 2 := by
  field_simp [hA, hc, hsc]
  rw [hsq]; ring

section GradientEvolutionPublic

variable {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T τ : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Continuity of $\tau \mapsto r_x(\tau, x_-(\tau; 0, x_0))$ on $[0, T]$ for $1 < \gamma$. -/
theorem continuousOn_deriv_riemannR_charCurveMinus (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    ContinuousOn
      (fun s ↦ deriv (fun y ↦ riemannR γ (u s y) (v s y)) (charCurveMinus γ u 0 x₀ s))
      (Icc 0 T) := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  have hr_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ riemannR γ (u s y) (v s y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hdiag.contDiffOn).congr fun p _ ↦ (riemannField_zero γ u v p.1 p.2).symm
  exact (continuousOn_deriv_space_slab hcl.nonneg hr_c1).comp
    (continuousOn_id.prodMk (continuousOn_charCurveMinus hu ⟨le_rfl, hcl.nonneg⟩ x₀))
    fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- Continuity of $\tau \mapsto s_x(\tau, x_+(\tau; 0, x_0))$ on $[0, T]$ for $1 < \gamma$. -/
theorem continuousOn_deriv_riemannS_charCurvePlus (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    ContinuousOn
      (fun s ↦ deriv (fun y ↦ riemannS γ (u s y) (v s y)) (charCurvePlus γ u 0 x₀ s))
      (Icc 0 T) := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  have hs_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ riemannS γ (u s y) (v s y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
      hdiag.contDiffOn).congr fun p _ ↦ (riemannField_one γ u v p.1 p.2).symm
  exact (continuousOn_deriv_space_slab hcl.nonneg hs_c1).comp
    (continuousOn_id.prodMk (continuousOn_charCurvePlus hu ⟨le_rfl, hcl.nonneg⟩ x₀))
    fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- Continuity of `riccatiY γ a u v x₀` on $[0, T]$ for $1 < \gamma$ and continuous damping $a$
on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_riccatiY (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ)) (x₀ : ℝ) :
    ContinuousOn (riccatiY γ a u v x₀) (Icc 0 T) := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hA : ContinuousOn (fun s ↦ dampingFactorMinus γ a u s 0 x₀) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_dampingFactorMinus hu ha h0 hs x₀).continuousWithinAt
  have hu_on : ContinuousOn (fun s ↦ u s (charCurveMinus γ u 0 x₀ s)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_charCurveMinus hu h0 x₀))
      fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have hsqrt : ContinuousOn
      (fun s ↦ Real.sqrt (lagrangianSoundSpeed γ (u s (charCurveMinus γ u 0 x₀ s)))) (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn
      ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on fun s hs ↦ hcl.u_pos hs _)
  exact ((hA.mul hsqrt).mul (continuousOn_deriv_riemannR_charCurveMinus hγ hu x₀)).congr
    fun s _ ↦ riccatiY_def γ a u v x₀ s

/-- Continuity of `riccatiQ γ a u v x₀` on $[0, T]$ for $1 < \gamma$ and continuous damping $a$
on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_riccatiQ (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ)) (x₀ : ℝ) :
    ContinuousOn (riccatiQ γ a u v x₀) (Icc 0 T) := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hA : ContinuousOn (fun s ↦ dampingFactorPlus γ a u s 0 x₀) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_dampingFactorPlus hu ha h0 hs x₀).continuousWithinAt
  have hu_on : ContinuousOn (fun s ↦ u s (charCurvePlus γ u 0 x₀ s)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_charCurvePlus hu h0 x₀))
      fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have hsqrt : ContinuousOn
      (fun s ↦ Real.sqrt (lagrangianSoundSpeed γ (u s (charCurvePlus γ u 0 x₀ s)))) (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn
      ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on fun s hs ↦ hcl.u_pos hs _)
  exact ((hA.mul hsqrt).mul (continuousOn_deriv_riemannS_charCurvePlus hγ hu x₀)).congr
    fun s _ ↦ riccatiQ_def γ a u v x₀ s

/-- Repaired characteristic transport ODE for $r_x(\tau, x_-(\tau; 0, x_0))$ on $[0, T]$ ($0 < T$),
established for $C^1_b$ vacuum-separated solutions without $C^2$ assumptions. -/
theorem hasDerivWithinAt_deriv_riemannR_charCurveMinus (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt
      (fun s ↦ deriv (fun y ↦ riemannR γ (u s y) (v s y)) (charCurveMinus γ u 0 x₀ s))
      ((deriv (lagrangianSoundSpeed γ) (u τ (charCurveMinus γ u 0 x₀ τ)) /
          (2 * lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ)))) *
        deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ) *
        (deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ) -
          deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ)) -
        (a τ (charCurveMinus γ u 0 x₀ τ) / 2) *
          (deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ) +
            deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ)) -
        (deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ) / 2) *
          (riemannR γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ))))
      (Icc 0 T) τ := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨hsc, hsxc, hsd, _, _, hsb⟩ := soundSpeed_deriv_bundle hu
  obtain ⟨hHc, hHxc, hHd, _, _, hHb⟩ := source_deriv_bundle hu ha
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  have hr_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      DifferentiableAt ℝ (fun z ↦ riemannR γ (u s z) (v s z)) y := fun s hs y ↦ by
    simpa only [riemannField_zero] using (hdiag.hasDerivAt_space hs y 0).differentiableAt
  have hduhamel : ∀ s ∈ Icc 0 T, ∀ x : ℝ, riemannR γ (u s x) (v s x) =
      riemannR γ (u 0 (ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 T s x 0))
        (v 0 (ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 T s x 0)) +
      ∫ σ in (0 : ℝ)..s,
        -a σ (ODE.nonautFlow (fun r y ↦ -lagrangianSoundSpeed γ (u r y)) 0 T s x σ) *
          v σ (ODE.nonautFlow (fun r y ↦ -lagrangianSoundSpeed γ (u r y)) 0 T s x σ) := by
    intro s hs x
    have hd := riemannField_duhamel_slab hγ hu ha 0 hs x
    have hf (σ : ℝ) (hσ : σ ∈ Icc 0 T) :
        DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) 0 0 T s x σ =
          ODE.nonautFlow (fun r y ↦ -lagrangianSoundSpeed γ (u r y)) 0 T s x σ := by
      rw [← charCurveMinus_eq_diagCharFlow hγ hu hs hσ x,
        charCurveMinus_eq_nonautFlow_slab hu hs hσ]
    simpa only [riemannField_zero, hf 0 h0] using hd.trans (congrArg _ (integral_congr fun σ hσ ↦ by
      rw [hf σ (uIcc_subset_Icc h0 hs hσ)]))
  have hd := hasDerivWithinAt_spaceDeriv_along_nonautFlow
    (Λ := fun σ y ↦ -lagrangianSoundSpeed γ (u σ y))
    (Λₓ := fun σ y ↦ -(deriv (lagrangianSoundSpeed γ) (u σ y) * deriv (fun z ↦ u σ z) y))
    hT.le hτ hsc.neg hsxc.neg
    (fun s hs y ↦ (hsd s hs y).neg) (fun s hs y ↦ by rw [abs_neg]; exact hsb s hs y)
    hHc hHxc hHd hHb hr_diff hduhamel x₀
  have hflow_eq : ∀ s ∈ Icc 0 T,
      ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 T 0 x₀ s =
        charCurveMinus γ u 0 x₀ s :=
    fun s hs ↦ (charCurveMinus_eq_nonautFlow_slab hu h0 hs x₀).symm
  let xm := charCurveMinus γ u 0 x₀ τ
  have hc_ne : lagrangianSoundSpeed γ (u τ xm) ≠ 0 :=
    (lagrangianSoundSpeed_pos (hcl.u_pos hτ xm)).ne'
  refine (hd.congr (fun s hs ↦ by rw [hflow_eq s hs]) (by rw [hflow_eq τ hτ])).congr_deriv ?_
  rw [hflow_eq τ hτ, deriv_u_space_eq_sub_div_soundSpeed hγ hcl hT hτ xm,
    deriv_v_space_eq_add_div hγ hcl hT hτ xm, riemannR_add_riemannS γ (u τ xm) (v τ xm)]
  dsimp only [xm] at hc_ne ⊢; field_simp [hc_ne]; ring

/-- Repaired characteristic transport ODE for $s_x(\tau, x_+(\tau; 0, x_0))$ on $[0, T]$ ($0 < T$),
established for $C^1_b$ vacuum-separated solutions without $C^2$ assumptions. -/
theorem hasDerivWithinAt_deriv_riemannS_charCurvePlus (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt
      (fun s ↦ deriv (fun y ↦ riemannS γ (u s y) (v s y)) (charCurvePlus γ u 0 x₀ s))
      ((deriv (lagrangianSoundSpeed γ) (u τ (charCurvePlus γ u 0 x₀ τ)) /
          (2 * lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ)))) *
        deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ) *
        (deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ) -
          deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ)) -
        (a τ (charCurvePlus γ u 0 x₀ τ) / 2) *
          (deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ) +
            deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ)) -
        (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ) / 2) *
          (riemannR γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ))))
      (Icc 0 T) τ := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨hsc, hsxc, hsd, _, _, hsb⟩ := soundSpeed_deriv_bundle hu
  obtain ⟨hHc, hHxc, hHd, _, _, hHb⟩ := source_deriv_bundle hu ha
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  have hs_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      DifferentiableAt ℝ (fun z ↦ riemannS γ (u s z) (v s z)) y := fun s hs y ↦ by
    simpa only [riemannField_one] using (hdiag.hasDerivAt_space hs y 1).differentiableAt
  have hduhamel : ∀ s ∈ Icc 0 T, ∀ x : ℝ, riemannS γ (u s x) (v s x) =
      riemannS γ (u 0 (ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 T s x 0))
        (v 0 (ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 T s x 0)) +
      ∫ σ in (0 : ℝ)..s,
        -a σ (ODE.nonautFlow (fun r y ↦ lagrangianSoundSpeed γ (u r y)) 0 T s x σ) *
          v σ (ODE.nonautFlow (fun r y ↦ lagrangianSoundSpeed γ (u r y)) 0 T s x σ) := by
    intro s hs x
    have hd := riemannField_duhamel_slab hγ hu ha 1 hs x
    have hf (σ : ℝ) (hσ : σ ∈ Icc 0 T) :
        DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) 1 0 T s x σ =
          ODE.nonautFlow (fun r y ↦ lagrangianSoundSpeed γ (u r y)) 0 T s x σ := by
      rw [← charCurvePlus_eq_diagCharFlow hγ hu hs hσ x, charCurvePlus_eq_nonautFlow_slab hu hs hσ]
    simpa only [riemannField_one, hf 0 h0] using hd.trans (congrArg _ (integral_congr fun σ hσ ↦ by
      rw [hf σ (uIcc_subset_Icc h0 hs hσ)]))
  have hd := hasDerivWithinAt_spaceDeriv_along_nonautFlow hT.le hτ hsc hsxc hsd hsb
    hHc hHxc hHd hHb hs_diff hduhamel x₀
  have hflow_eq : ∀ s ∈ Icc 0 T,
      ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 T 0 x₀ s =
        charCurvePlus γ u 0 x₀ s :=
    fun s hs ↦ (charCurvePlus_eq_nonautFlow_slab hu h0 hs x₀).symm
  let xp := charCurvePlus γ u 0 x₀ τ
  have hc_ne : lagrangianSoundSpeed γ (u τ xp) ≠ 0 :=
    (lagrangianSoundSpeed_pos (hcl.u_pos hτ xp)).ne'
  refine (hd.congr (fun s hs ↦ by rw [hflow_eq s hs]) (by rw [hflow_eq τ hτ])).congr_deriv ?_
  rw [hflow_eq τ hτ, deriv_u_space_eq_sub_div_soundSpeed hγ hcl hT hτ xp,
    deriv_v_space_eq_add_div hγ hcl hT hτ xp, riemannR_add_riemannS γ (u τ xp) (v τ xp)]
  dsimp only [xp] at hc_ne ⊢; field_simp [hc_ne]; ring

/-- Characteristic Riccati ODE for `riccatiY γ a u v x₀` on $[0, T]$ ($0 < T$), cancelling both the
$r_x s_x$ cross term (via Lax's $\sqrt{c}$ weight) and the linear damping term $-\frac{a}{2} r_x$
(via $A_-$). -/
theorem hasDerivWithinAt_riccatiY (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt (riccatiY γ a u v x₀)
      (-(1 / 2) * dampingFactorMinus γ a u τ 0 x₀ * a τ (charCurveMinus γ u 0 x₀ τ) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ))) *
          deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) (charCurveMinus γ u 0 x₀ τ) -
        dampingFactorMinus γ a u τ 0 x₀ *
          (deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ))) *
          (riemannR γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ))) -
        (dampingFactorMinus γ a u τ 0 x₀)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurveMinus γ u 0 x₀ τ)) ^ ((γ - 3) / 4) * (riccatiY γ a u v x₀ τ) ^ 2)
      (Icc 0 T) τ := by
  have hcl := hu.isClassicalEulerDampedSolOn
  let xm := charCurveMinus γ u 0 x₀ τ
  have hu_pos : 0 < u τ xm := hcl.u_pos hτ xm
  have hc_pos : 0 < lagrangianSoundSpeed γ (u τ xm) := lagrangianSoundSpeed_pos hu_pos
  have hA_d := hasDerivWithinAt_dampingFactorMinus hu
    (isBoundedC1HalfSpace_iff.mp ha).1.continuousOn ⟨le_rfl, hT.le⟩ hτ x₀
  have hsqrt_d := hasDerivWithinAt_sqrt_soundSpeed_along (γ := γ)
    (du := deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) xm) hT hτ hcl.contDiffOn_u hu_pos
    (hasDerivWithinAt_charCurveMinus hu ⟨le_rfl, hT.le⟩ hτ x₀)
    (by linarith [deriv_riemannS_space hγ hcl hT hτ xm])
  have hprod := (hA_d.mul hsqrt_d).mul
    (hasDerivWithinAt_deriv_riemannR_charCurveMinus hγ hu ha hT hτ x₀)
  refine (hprod.congr (fun s _ ↦ (riccatiY_def γ a u v x₀ s).symm)
    (riccatiY_def γ a u v x₀ τ).symm).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [riccatiY_def, riccati_prod_algebra (dampingFactorMinus_pos γ a u τ 0 x₀).ne' hc_pos.ne'
    (Real.sqrt_pos.mpr hc_pos).ne' (Real.sq_sqrt hc_pos.le), riccati_coeff_rpow hu_pos]
  ring

/-- Characteristic Riccati ODE for `riccatiQ γ a u v x₀` on $[0, T]$ ($0 < T$), cancelling both the
$r_x s_x$ cross term (via Lax's $\sqrt{c}$ weight) and the linear damping term $-\frac{a}{2} s_x$
(via $A_+$). -/
theorem hasDerivWithinAt_riccatiQ (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt (riccatiQ γ a u v x₀)
      (-(1 / 2) * dampingFactorPlus γ a u τ 0 x₀ * a τ (charCurvePlus γ u 0 x₀ τ) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ))) *
          deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) (charCurvePlus γ u 0 x₀ τ) -
        dampingFactorPlus γ a u τ 0 x₀ *
          (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ))) *
          (riemannR γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ))) -
        (dampingFactorPlus γ a u τ 0 x₀)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurvePlus γ u 0 x₀ τ)) ^ ((γ - 3) / 4) * (riccatiQ γ a u v x₀ τ) ^ 2)
      (Icc 0 T) τ := by
  have hcl := hu.isClassicalEulerDampedSolOn
  let xp := charCurvePlus γ u 0 x₀ τ
  have hu_pos : 0 < u τ xp := hcl.u_pos hτ xp
  have hc_pos : 0 < lagrangianSoundSpeed γ (u τ xp) := lagrangianSoundSpeed_pos hu_pos
  have hA_d := hasDerivWithinAt_dampingFactorPlus hu
    (isBoundedC1HalfSpace_iff.mp ha).1.continuousOn ⟨le_rfl, hT.le⟩ hτ x₀
  have hsqrt_d := hasDerivWithinAt_sqrt_soundSpeed_along (γ := γ) hT hτ hcl.contDiffOn_u hu_pos
    (hasDerivWithinAt_charCurvePlus hu ⟨le_rfl, hT.le⟩ hτ x₀)
    (deriv_riemannR_space hγ hcl hT hτ xp).symm
  have hprod := (hA_d.mul hsqrt_d).mul
    (hasDerivWithinAt_deriv_riemannS_charCurvePlus hγ hu ha hT hτ x₀)
  refine (hprod.congr (fun s _ ↦ (riccatiQ_def γ a u v x₀ s).symm)
    (riccatiQ_def γ a u v x₀ τ).symm).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hcomm : deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) xp +
      deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) xp =
      deriv (fun y ↦ riemannS γ (u τ y) (v τ y)) xp +
      deriv (fun y ↦ riemannR γ (u τ y) (v τ y)) xp := add_comm _ _
  rw [hcomm, riccatiQ_def, riccati_prod_algebra (dampingFactorPlus_pos γ a u τ 0 x₀).ne' hc_pos.ne'
    (Real.sqrt_pos.mpr hc_pos).ne' (Real.sq_sqrt hc_pos.le), riccati_coeff_rpow hu_pos]
  ring

end GradientEvolutionPublic

end CharacteristicGradientEvolution

/-! ### 3. Characteristic Integration by Parts and Repaired Integral Riccati Equations -/

section IntegralRiccati

private lemma riccati_ibp_integral {γ T t x₀ : ℝ} {a u v : ℝ → ℝ → ℝ} {W A Φ : ℝ → ℝ}
    (hcl : 0 ≤ T ∧ ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
      ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
      ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 < u s y)
    (ha : IsBoundedC1HalfSpace a) (ht : t ∈ Icc 0 T)
    (hA0 : A 0 = 1) (hΦ0 : Φ 0 = x₀) (hA_pos : ∀ s, 0 < A s)
    (hΦ_on : ContinuousOn Φ (Icc 0 T)) (hA_on : ContinuousOn A (Icc 0 T))
    (hW_on : ContinuousOn W (Icc 0 T))
    (hB'_on : 0 < T → ContinuousOn (fun τ ↦ derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ)
      (Icc 0 T))
    (hB_d : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun s ↦ A s * a s (Φ s))
      (derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ) τ)
    {DΘ : ℝ → ℝ}
    (hΘ_d : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun s ↦ thetaAux γ (u s (Φ s))) (DΘ τ) τ)
    (hW_d : ∀ τ ∈ Ioo 0 T, HasDerivAt W
      (-(1 / 2) * A τ * a τ (Φ τ) * DΘ τ -
        A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
          (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ))) -
        (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (W τ) ^ 2) τ) :
    W t = W 0 +
      (1 / 2) * (∫ τ in (0 : ℝ)..t,
        derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ * thetaAux γ (u τ (Φ τ))) -
      (1 / 2) * (A t * a t (Φ t) * thetaAux γ (u t (Φ t)) - a 0 x₀ * thetaAux γ (u 0 x₀)) -
      (∫ τ in (0 : ℝ)..t, A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
        (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))) -
      ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (W τ) ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hA0, hΦ0]
  have hT : 0 < T := ht_pos.trans_le ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha).1
  have hpath_half : MapsTo (fun s : ℝ ↦ (s, Φ s)) (Icc 0 T) (Ici 0 ×ˢ univ) :=
    fun _ hs ↦ ⟨hs.1, mem_univ _⟩
  have hpath_slab : MapsTo (fun s : ℝ ↦ (s, Φ s)) (Icc 0 T)
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have hu_on : ContinuousOn (fun s ↦ u s (Φ s)) (Icc 0 T) :=
    hcl.2.1.continuousOn.comp (continuousOn_id.prodMk hΦ_on) hpath_slab
  have hv_on : ContinuousOn (fun s ↦ v s (Φ s)) (Icc 0 T) :=
    hcl.2.2.1.continuousOn.comp (continuousOn_id.prodMk hΦ_on) hpath_slab
  have hc_on : ContinuousOn (fun s ↦ lagrangianSoundSpeed γ (u s (Φ s))) (Icc 0 T) :=
    (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on fun s hs ↦ hcl.2.2.2 s hs _
  have ha_on : ContinuousOn (fun s ↦ a s (Φ s)) (Icc 0 T) :=
    ha_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_on) hpath_half
  have hax_on : ContinuousOn (fun s ↦ deriv (fun z ↦ a s z) (Φ s)) (Icc 0 T) :=
    (continuousOn_deriv_halfSpace_space ha_c1).comp (continuousOn_id.prodMk hΦ_on) hpath_half
  have hΘ_on : ContinuousOn (fun s ↦ thetaAux γ (u s (Φ s))) (Icc 0 T) :=
    (contDiffOn_thetaAux γ).continuousOn.comp hu_on fun s hs ↦ hcl.2.2.2 s hs _
  have hrs_on : ContinuousOn
      (fun τ ↦ riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))
      (Icc 0 T) :=
    (continuousOn_const.mul hv_on).congr fun τ _ ↦ riemannR_add_riemannS γ _ _
  let B : ℝ → ℝ := fun s ↦ A s * a s (Φ s)
  let Θ : ℝ → ℝ := fun s ↦ thetaAux γ (u s (Φ s))
  let F : ℝ → ℝ := fun s ↦ W s + (1 / 2) * (B s * Θ s)
  let I₁ : ℝ → ℝ := fun τ ↦ derivWithin B (Icc 0 T) τ * Θ τ
  let I₂ : ℝ → ℝ := fun τ ↦ A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
    Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
    (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))
  let I₃ : ℝ → ℝ := fun τ ↦ (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (W τ) ^ 2
  have hI₁_on : ContinuousOn (fun τ ↦ (1 / 2 : ℝ) * I₁ τ) (Icc 0 T) :=
    continuousOn_const.mul ((hB'_on hT).mul hΘ_on)
  have hI₂_on : ContinuousOn I₂ (Icc 0 T) :=
    ((hA_on.mul (hax_on.div_const 2)).mul (Real.continuous_sqrt.comp_continuousOn hc_on)).mul hrs_on
  have hI₃_on : ContinuousOn I₃ (Icc 0 T) :=
    (((hA_on.inv₀ fun τ _ ↦ (hA_pos τ).ne').mul continuousOn_const).mul
      (hu_on.rpow_const fun τ hτ ↦ Or.inl (hcl.2.2.2 τ hτ _).ne')).mul (hW_on.pow 2)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (hW_on.add (continuousOn_const.mul ((hA_on.mul ha_on).mul hΘ_on))).mono
      (Icc_subset_Icc_right ht.2)
  have hF_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt F ((1 / 2) * I₁ τ - I₂ τ - I₃ τ) τ := fun τ hτ ↦ by
    have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
    refine ((hW_d τ hτT).add (((hB_d τ hτT).mul (hΘ_d τ hτT)).const_mul (1 / 2))).congr_deriv ?_
    dsimp only [I₁, I₂, I₃, B, Θ]; ring
  have hi1 := (hI₁_on.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume)
  have hi2 := (hI₂_on.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume)
  have hi3 := (hI₃_on.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv ((hi1.sub hi2).sub hi3)
  rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul] at hftc
  have hB0 : B 0 * Θ 0 = a 0 x₀ * thetaAux γ (u 0 x₀) := by simp [B, Θ, hA0, hΦ0]
  dsimp only [F] at hftc; rw [hB0] at hftc
  dsimp only [I₁, I₂, I₃, B, Θ] at hftc ⊢
  linarith

variable {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T t τ : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Explicit derivative of $s \mapsto A_-(s, 0, x_0) a(s, x_-(s; 0, x_0))$ within $[0, T]$. -/
theorem hasDerivWithinAt_dampingFactorMinus_mul_damping
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt
      (fun s ↦ dampingFactorMinus γ a u s 0 x₀ * a s (charCurveMinus γ u 0 x₀ s))
      (dampingFactorMinus γ a u τ 0 x₀ *
        (a τ (charCurveMinus γ u 0 x₀ τ) ^ 2 / 2 +
          derivWithin (fun s ↦ a s (charCurveMinus γ u 0 x₀ τ)) (Ici 0) τ -
          lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ)) *
            deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ)))
      (Icc 0 T) τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hu.isClassicalEulerDampedSolOn.nonneg⟩
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha).1
  exact ((hasDerivWithinAt_dampingFactorMinus hu ha_c1.continuousOn h0 hτ x₀).mul
    (hasDerivWithinAt_halfSpace_along_curve ha_c1 hτ
      (hasDerivWithinAt_charCurveMinus hu h0 hτ x₀))).congr_deriv (by ring)

/-- Pointwise `derivWithin` formula on $[0, T]$ ($0 < T$) for
$s \mapsto A_-(s, 0, x_0) a(s, x_-(s; 0, x_0))$. -/
theorem derivWithin_dampingFactorMinus_mul_damping
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    derivWithin (fun s ↦ dampingFactorMinus γ a u s 0 x₀ * a s (charCurveMinus γ u 0 x₀ s))
        (Icc 0 T) τ =
      dampingFactorMinus γ a u τ 0 x₀ *
        (a τ (charCurveMinus γ u 0 x₀ τ) ^ 2 / 2 +
          derivWithin (fun s ↦ a s (charCurveMinus γ u 0 x₀ τ)) (Ici 0) τ -
          lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ)) *
            deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ)) :=
  (hasDerivWithinAt_dampingFactorMinus_mul_damping hu ha hτ x₀).derivWithin
    (uniqueDiffOn_Icc hT τ hτ)

/-- Explicit derivative of $s \mapsto A_+(s, 0, x_0) a(s, x_+(s; 0, x_0))$ within $[0, T]$. -/
theorem hasDerivWithinAt_dampingFactorPlus_mul_damping
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt
      (fun s ↦ dampingFactorPlus γ a u s 0 x₀ * a s (charCurvePlus γ u 0 x₀ s))
      (dampingFactorPlus γ a u τ 0 x₀ *
        (a τ (charCurvePlus γ u 0 x₀ τ) ^ 2 / 2 +
          derivWithin (fun s ↦ a s (charCurvePlus γ u 0 x₀ τ)) (Ici 0) τ +
          lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ)) *
            deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ)))
      (Icc 0 T) τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hu.isClassicalEulerDampedSolOn.nonneg⟩
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha).1
  exact ((hasDerivWithinAt_dampingFactorPlus hu ha_c1.continuousOn h0 hτ x₀).mul
    (hasDerivWithinAt_halfSpace_along_curve ha_c1 hτ
      (hasDerivWithinAt_charCurvePlus hu h0 hτ x₀))).congr_deriv (by ring)

/-- Pointwise `derivWithin` formula on $[0, T]$ ($0 < T$) for
$s \mapsto A_+(s, 0, x_0) a(s, x_+(s; 0, x_0))$. -/
theorem derivWithin_dampingFactorPlus_mul_damping
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (x₀ : ℝ) :
    derivWithin (fun s ↦ dampingFactorPlus γ a u s 0 x₀ * a s (charCurvePlus γ u 0 x₀ s))
        (Icc 0 T) τ =
      dampingFactorPlus γ a u τ 0 x₀ *
        (a τ (charCurvePlus γ u 0 x₀ τ) ^ 2 / 2 +
          derivWithin (fun s ↦ a s (charCurvePlus γ u 0 x₀ τ)) (Ici 0) τ +
          lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ)) *
            deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ)) :=
  (hasDerivWithinAt_dampingFactorPlus_mul_damping hu ha hτ x₀).derivWithin
    (uniqueDiffOn_Icc hT τ hτ)

/-- Sharp repaired integral Riccati identity for $Y(t)$ along the backward characteristic
$x_-(\cdot; 0, x_0)$ on $[0, T]$ (valid for all $T \ge 0$ and $t \in [0, T]$). -/
theorem riccatiY_eq (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    riccatiY γ a u v x₀ t =
      riccatiY γ a u v x₀ 0 +
      (1 / 2) * (∫ τ in (0 : ℝ)..t,
        derivWithin (fun s ↦ dampingFactorMinus γ a u s 0 x₀ * a s (charCurveMinus γ u 0 x₀ s))
          (Icc 0 T) τ * thetaAux γ (u τ (charCurveMinus γ u 0 x₀ τ))) -
      (1 / 2) * (dampingFactorMinus γ a u t 0 x₀ * a t (charCurveMinus γ u 0 x₀ t) *
        thetaAux γ (u t (charCurveMinus γ u 0 x₀ t)) - a 0 x₀ * thetaAux γ (u 0 x₀)) -
      (∫ τ in (0 : ℝ)..t,
        dampingFactorMinus γ a u τ 0 x₀ *
          (deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 x₀ τ))) *
          (riemannR γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurveMinus γ u 0 x₀ τ)) (v τ (charCurveMinus γ u 0 x₀ τ)))) -
      ∫ τ in (0 : ℝ)..t,
        (dampingFactorMinus γ a u τ 0 x₀)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurveMinus γ u 0 x₀ τ)) ^ ((γ - 3) / 4) * (riccatiY γ a u v x₀ τ) ^ 2 := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha).1
  have hxm := continuousOn_charCurveMinus hu h0 x₀
  have hA : ContinuousOn (fun s ↦ dampingFactorMinus γ a u s 0 x₀) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_dampingFactorMinus hu ha_c1.continuousOn h0 hs x₀).continuousWithinAt
  have hp_half : MapsTo (fun s : ℝ ↦ (s, charCurveMinus γ u 0 x₀ s)) (Icc 0 T) (Ici 0 ×ˢ univ) :=
    fun _ hs ↦ ⟨hs.1, mem_univ _⟩
  have hu_on : ContinuousOn (fun s ↦ u s (charCurveMinus γ u 0 x₀ s)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp (continuousOn_id.prodMk hxm)
      fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  refine riccati_ibp_integral
    ⟨hcl.nonneg, hcl.contDiffOn_u, hcl.contDiffOn_v, fun _ hs y ↦ hcl.u_pos hs y⟩ ha ht
    (dampingFactorMinus_zero γ a u 0 x₀) (charCurveMinus_self γ u le_rfl x₀)
    (fun s ↦ dampingFactorMinus_pos γ a u s 0 x₀) hxm hA
    (continuousOn_riccatiY hγ hu ha_c1.continuousOn x₀)
    (fun hT ↦ (hA.mul (((((ha_c1.continuousOn.comp (continuousOn_id.prodMk hxm) hp_half).pow 2)
        |>.div_const 2).add ((continuousOn_derivWithin_halfSpace_time ha_c1).comp
          (continuousOn_id.prodMk hxm) hp_half)).sub
        (((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on
          fun s hs ↦ hcl.u_pos hs _).mul ((continuousOn_deriv_halfSpace_space ha_c1).comp
            (continuousOn_id.prodMk hxm) hp_half)))).congr
      fun τ hτ ↦ derivWithin_dampingFactorMinus_mul_damping hu ha hT hτ x₀)
    (fun τ hτ ↦ by
      rw [derivWithin_dampingFactorMinus_mul_damping hu ha (hτ.1.trans hτ.2)
        (Ioo_subset_Icc_self hτ) x₀]
      exact (hasDerivWithinAt_dampingFactorMinus_mul_damping hu ha (Ioo_subset_Icc_self hτ) x₀)
        |>.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ (hasDerivWithinAt_thetaAux_charCurveMinus hγ hu (hτ.1.trans hτ.2)
      (Ioo_subset_Icc_self hτ) x₀).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ ((hasDerivWithinAt_riccatiY hγ hu ha (hτ.1.trans hτ.2)
      (Ioo_subset_Icc_self hτ) x₀).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by ring))

/-- Sharp repaired integral Riccati identity for $Q(t)$ along the forward characteristic
$x_+(\cdot; 0, x_0)$ on $[0, T]$ (valid for all $T \ge 0$ and $t \in [0, T]$). -/
theorem riccatiQ_eq (hγ : 1 < γ)
    (hu : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ha : IsBoundedC1HalfSpace a)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    riccatiQ γ a u v x₀ t =
      riccatiQ γ a u v x₀ 0 +
      (1 / 2) * (∫ τ in (0 : ℝ)..t,
        derivWithin (fun s ↦ dampingFactorPlus γ a u s 0 x₀ * a s (charCurvePlus γ u 0 x₀ s))
          (Icc 0 T) τ * thetaAux γ (u τ (charCurvePlus γ u 0 x₀ τ))) -
      (1 / 2) * (dampingFactorPlus γ a u t 0 x₀ * a t (charCurvePlus γ u 0 x₀ t) *
        thetaAux γ (u t (charCurvePlus γ u 0 x₀ t)) - a 0 x₀ * thetaAux γ (u 0 x₀)) -
      (∫ τ in (0 : ℝ)..t,
        dampingFactorPlus γ a u τ 0 x₀ *
          (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 x₀ τ))) *
          (riemannR γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ)) +
            riemannS γ (u τ (charCurvePlus γ u 0 x₀ τ)) (v τ (charCurvePlus γ u 0 x₀ τ)))) -
      ∫ τ in (0 : ℝ)..t,
        (dampingFactorPlus γ a u τ 0 x₀)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurvePlus γ u 0 x₀ τ)) ^ ((γ - 3) / 4) * (riccatiQ γ a u v x₀ τ) ^ 2 := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha).1
  have hxp := continuousOn_charCurvePlus hu h0 x₀
  have hA : ContinuousOn (fun s ↦ dampingFactorPlus γ a u s 0 x₀) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_dampingFactorPlus hu ha_c1.continuousOn h0 hs x₀).continuousWithinAt
  have hp_half : MapsTo (fun s : ℝ ↦ (s, charCurvePlus γ u 0 x₀ s)) (Icc 0 T) (Ici 0 ×ˢ univ) :=
    fun _ hs ↦ ⟨hs.1, mem_univ _⟩
  have hu_on : ContinuousOn (fun s ↦ u s (charCurvePlus γ u 0 x₀ s)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp (continuousOn_id.prodMk hxp)
      fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  refine riccati_ibp_integral
    ⟨hcl.nonneg, hcl.contDiffOn_u, hcl.contDiffOn_v, fun _ hs y ↦ hcl.u_pos hs y⟩ ha ht
    (dampingFactorPlus_zero γ a u 0 x₀) (charCurvePlus_self γ u le_rfl x₀)
    (fun s ↦ dampingFactorPlus_pos γ a u s 0 x₀) hxp hA
    (continuousOn_riccatiQ hγ hu ha_c1.continuousOn x₀)
    (fun hT ↦ (hA.mul (((((ha_c1.continuousOn.comp (continuousOn_id.prodMk hxp) hp_half).pow 2)
        |>.div_const 2).add ((continuousOn_derivWithin_halfSpace_time ha_c1).comp
          (continuousOn_id.prodMk hxp) hp_half)).add
        (((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on
          fun s hs ↦ hcl.u_pos hs _).mul ((continuousOn_deriv_halfSpace_space ha_c1).comp
            (continuousOn_id.prodMk hxp) hp_half)))).congr
      fun τ hτ ↦ derivWithin_dampingFactorPlus_mul_damping hu ha hT hτ x₀)
    (fun τ hτ ↦ by
      rw [derivWithin_dampingFactorPlus_mul_damping hu ha (hτ.1.trans hτ.2)
        (Ioo_subset_Icc_self hτ) x₀]
      exact (hasDerivWithinAt_dampingFactorPlus_mul_damping hu ha (Ioo_subset_Icc_self hτ) x₀)
        |>.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ (hasDerivWithinAt_thetaAux_charCurvePlus hγ hu (hτ.1.trans hτ.2)
      (Ioo_subset_Icc_self hτ) x₀).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ ((hasDerivWithinAt_riccatiQ hγ hu ha (hτ.1.trans hτ.2)
      (Ioo_subset_Icc_self hτ) x₀).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by ring))

end IntegralRiccati

/-! ### 4. Smooth Stationary Disproof of Omitting the $1 / 2$ Factor -/

section HalfFactorCounterexample

/-- Every constant positive density $u \equiv c_u > 0$ at rest ($v \equiv 0$) is a classical
vacuum-separated solution of the damped Euler system on $[0, T]$ ($T \ge 0$) for any damping
coefficient $a$. -/
theorem isSeparatedVacuumEulerSolOn_const (γ : ℝ) (a : ℝ → ℝ → ℝ) {c_u T : ℝ}
    (hc_u : 0 < c_u) (hT : 0 ≤ T) :
    IsSeparatedVacuumEulerSolOn γ a (fun _ ↦ c_u) 0 T (fun _ _ ↦ c_u) (fun _ _ ↦ 0) := by
  rw [isSeparatedVacuumEulerSolOn_iff, isClassicalEulerDampedSolOn_iff]
  have huncurry_u : Function.uncurry (fun (_ _ : ℝ) ↦ c_u) = fun _ ↦ c_u := by rfl
  have huncurry_v : Function.uncurry (fun (_ _ : ℝ) ↦ (0 : ℝ)) = fun _ ↦ 0 := by rfl
  refine ⟨⟨hT, huncurry_u ▸ contDiffOn_const, huncurry_v ▸ contDiffOn_const,
      ⟨c_u, hc_u.le, fun t ht x ↦ ?_⟩, fun _ _ _ ↦ hc_u, fun _ ↦ ⟨rfl, rfl⟩,
      fun t _ x ↦ ⟨0, 0, 0, 0, hasDerivWithinAt_const t (Icc 0 T) c_u, hasDerivAt_const x c_u,
        hasDerivWithinAt_const t (Icc 0 T) 0, hasDerivAt_const x 0, by ring, by ring⟩⟩,
    c_u, hc_u, fun _ _ _ ↦ le_rfl⟩
  have hdw (c : ℝ) : derivWithin (fun _ : ℝ ↦ c) (Icc 0 T) t = 0 := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Icc_self]
      exact derivWithin_zero_of_not_accPt fun h ↦ (accPt_iff_frequently.mp h)
        (Eventually.of_forall fun _ ⟨hne, hy⟩ ↦ hne (mem_singleton_iff.mp hy))
    · exact (hasDerivWithinAt_const t (Icc 0 T) c).derivWithin (uniqueDiffOn_Icc hT_pos t ht)
  rw [abs_of_pos hc_u, hdw c_u, hdw 0, deriv_const, deriv_const, abs_zero]
  exact ⟨le_rfl, hc_u.le, hc_u.le, hc_u.le, hc_u.le, hc_u.le⟩

private lemma canonicalDamping_stationary_factor_gt_two {c : ℝ} (hc_sq : c ^ 2 = 1 / 8)
    {Φ : ℝ → ℝ} (hΦ : ∀ σ ∈ Icc (0 : ℝ) 1, Φ σ = c * σ) :
    2 < Real.exp (∫ σ in (0 : ℝ)..1, canonicalDamping σ (Φ σ) / 2) *
      canonicalDamping 1 (Φ 1) := by
  have hΦ1_sq : (Φ 1) ^ 2 = 1 / 8 := by rw [hΦ 1 ⟨zero_le_one, le_rfl⟩, mul_one, hc_sq]
  have ha1 : canonicalDamping 1 (Φ 1) = 41 / 36 := by
    rw [canonicalDamping_def, hΦ1_sq]; norm_num
  have hlo_integrand : ∀ σ ∈ Icc (0 : ℝ) 1,
      ((1 + σ)⁻¹ ^ 2 + 8 / 9) / 2 ≤ canonicalDamping σ (Φ σ) / 2 := fun σ hσ ↦ by
    have hσ_sq : (Φ σ) ^ 2 ≤ 1 / 8 := by
      rw [hΦ σ hσ, mul_pow, hc_sq]; nlinarith [hσ.1, hσ.2]
    have hinv : (8 : ℝ) / 9 ≤ (1 + (Φ σ) ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]; linarith
    rw [canonicalDamping_def]; linarith
  have hcont_lhs : ContinuousOn (fun σ : ℝ ↦ ((1 + σ)⁻¹ ^ 2 + 8 / 9) / 2) (Icc 0 1) :=
    ((((continuousOn_const.add (continuousOn_id' (Icc 0 1))).inv₀
      fun σ hσ ↦ by simp only [Pi.add_apply]; linarith [hσ.1]).pow 2).add
      continuousOn_const).div_const 2
  have hcont_rhs : ContinuousOn (fun σ : ℝ ↦ canonicalDamping σ (Φ σ) / 2) (Icc 0 1) := by
    have hΦ_c : ContinuousOn Φ (Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).congr fun σ hσ ↦ hΦ σ hσ
    have ha_c := (isBoundedC1HalfSpace_iff.mp
      isSeparatedDampingBound_canonicalDamping.boundedC1HalfSpace).1.continuousOn
    exact (ha_c.comp (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩).div_const 2
  have hint_eval : (∫ σ in (0 : ℝ)..1, ((1 + σ)⁻¹ ^ 2 + 8 / 9) / 2) = 25 / 36 := by
    let G : ℝ → ℝ := fun σ ↦ (-(1 + σ)⁻¹ + 8 / 9 * σ) / 2
    have hGd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt G (((1 + σ)⁻¹ ^ 2 + 8 / 9) / 2) σ := by
      intro σ hσ; rw [uIcc_of_le zero_le_one] at hσ
      have h1σ : 1 + σ ≠ 0 := by linarith [hσ.1]
      have hi : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + σ) ^ 2) σ :=
        ((hasDerivAt_id σ).const_add 1).inv h1σ
      refine ((hi.neg.add ((hasDerivAt_id σ).const_mul (8 / 9))).div_const 2).congr_deriv ?_
      field_simp [h1σ]
    rw [integral_eq_sub_of_hasDerivAt hGd
      (hcont_lhs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
    dsimp only [G]; norm_num
  have hint_ge : (25 : ℝ) / 36 ≤ ∫ σ in (0 : ℝ)..1, canonicalDamping σ (Φ σ) / 2 := by
    rw [← hint_eval]
    exact integral_mono_on zero_le_one
      (hcont_lhs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      (hcont_rhs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable hlo_integrand
  have hexp_ge : 5017 / 2592 ≤ Real.exp (∫ σ in (0 : ℝ)..1, canonicalDamping σ (Φ σ) / 2) :=
    calc (5017 : ℝ) / 2592
      _ = 1 + (25 / 36) + (25 / 36) ^ 2 / 2 := by norm_num
      _ ≤ Real.exp (25 / 36) := Real.quadratic_le_exp_of_nonneg (by positivity)
      _ ≤ Real.exp (∫ σ in (0 : ℝ)..1, canonicalDamping σ (Φ σ) / 2) :=
          Real.exp_le_exp.mpr hint_ge
  rw [ha1]; linarith

/-- Smooth stationary counterexample showing that omitting the factor $1 / 2$ on the first integral
in the characteristic Riccati identities fails for **both** $Y(t)$ and $Q(t)$: for $\gamma = 2$,
`canonicalDamping` (`IsSeparatedDamping`), $T = 1$, $x_0 = 0$, and the stationary classical
solution $(u, v) = (2, 0)$, one has $Y \equiv 0$ and $Q \equiv 0$ on $[0, 1]$, whereas omitting
$1 / 2$ on the first integral produces strictly positive right-hand sides at $t = 1$. -/
theorem not_riccati_without_half_factor :
    let γ : ℝ := 2
    let a : ℝ → ℝ → ℝ := canonicalDamping
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    1 < γ ∧
    IsSeparatedDamping a ∧
    IsBoundedC1HalfSpace a ∧
    IsSeparatedVacuumEulerSolOn γ a (fun _ ↦ 2) 0 1 u v ∧
    (∀ t ∈ Icc (0 : ℝ) 1, riccatiY γ a u v 0 t = 0 ∧ riccatiQ γ a u v 0 t = 0) ∧
    riccatiY γ a u v 0 1 ≠
      riccatiY γ a u v 0 0 +
      (∫ τ in (0 : ℝ)..1,
        derivWithin (fun s ↦ dampingFactorMinus γ a u s 0 0 * a s (charCurveMinus γ u 0 0 s))
          (Icc 0 1) τ * thetaAux γ (u τ (charCurveMinus γ u 0 0 τ))) -
      (1 / 2) * (dampingFactorMinus γ a u 1 0 0 * a 1 (charCurveMinus γ u 0 0 1) *
        thetaAux γ (u 1 (charCurveMinus γ u 0 0 1)) - a 0 0 * thetaAux γ (u 0 0)) -
      (∫ τ in (0 : ℝ)..1,
        dampingFactorMinus γ a u τ 0 0 *
          (deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 0 τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 0 τ))) *
          (riemannR γ (u τ (charCurveMinus γ u 0 0 τ)) (v τ (charCurveMinus γ u 0 0 τ)) +
            riemannS γ (u τ (charCurveMinus γ u 0 0 τ)) (v τ (charCurveMinus γ u 0 0 τ)))) -
      (∫ τ in (0 : ℝ)..1,
        (dampingFactorMinus γ a u τ 0 0)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurveMinus γ u 0 0 τ)) ^ ((γ - 3) / 4) * (riccatiY γ a u v 0 τ) ^ 2) ∧
    riccatiQ γ a u v 0 1 ≠
      riccatiQ γ a u v 0 0 +
      (∫ τ in (0 : ℝ)..1,
        derivWithin (fun s ↦ dampingFactorPlus γ a u s 0 0 * a s (charCurvePlus γ u 0 0 s))
          (Icc 0 1) τ * thetaAux γ (u τ (charCurvePlus γ u 0 0 τ))) -
      (1 / 2) * (dampingFactorPlus γ a u 1 0 0 * a 1 (charCurvePlus γ u 0 0 1) *
        thetaAux γ (u 1 (charCurvePlus γ u 0 0 1)) - a 0 0 * thetaAux γ (u 0 0)) -
      (∫ τ in (0 : ℝ)..1,
        dampingFactorPlus γ a u τ 0 0 *
          (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 0 τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 0 τ))) *
          (riemannR γ (u τ (charCurvePlus γ u 0 0 τ)) (v τ (charCurvePlus γ u 0 0 τ)) +
            riemannS γ (u τ (charCurvePlus γ u 0 0 τ)) (v τ (charCurvePlus γ u 0 0 τ)))) -
      (∫ τ in (0 : ℝ)..1,
        (dampingFactorPlus γ a u τ 0 0)⁻¹ * ((γ + 1) / 4) *
          (u τ (charCurvePlus γ u 0 0 τ)) ^ ((γ - 3) / 4) * (riccatiQ γ a u v 0 τ) ^ 2) := by
  dsimp only
  have hγ : (1 : ℝ) < 2 := one_lt_two
  have ha_c1 := isSeparatedDampingBound_canonicalDamping.boundedC1HalfSpace
  have hsol := isSeparatedVacuumEulerSolOn_const 2 canonicalDamping two_pos zero_le_one
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
  let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hY_zero (t : ℝ) : riccatiY 2 canonicalDamping u v 0 t = 0 := by
    rw [riccatiY_def, show (fun y ↦ riemannR 2 (u t y) (v t y)) = fun _ ↦ riemannR 2 2 0 from rfl,
      deriv_const, mul_zero]
  have hQ_zero (t : ℝ) : riccatiQ 2 canonicalDamping u v 0 t = 0 := by
    rw [riccatiQ_def, show (fun y ↦ riemannS 2 (u t y) (v t y)) = fun _ ↦ riemannS 2 2 0 from rfl,
      deriv_const, mul_zero]
  have hθ_pos : 0 < thetaAux 2 2 := by
    rw [thetaAux_of_ne_three (by norm_num : (2 : ℝ) ≠ 3)]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((3 - (2 : ℝ)) / 4) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (0 : ℝ) < (3 - 2) / 4)
    linarith
  have hc_sq : lagrangianSoundSpeed 2 2 ^ 2 = 1 / 8 := by
    rw [lagrangianSoundSpeed_def, sq, ← Real.rpow_add two_pos,
      show -((2 : ℝ) + 1) / 2 + -((2 : ℝ) + 1) / 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg two_pos.le, Real.rpow_natCast]
    norm_num
  have hxm_eq (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
      charCurveMinus 2 u 0 0 σ = -lagrangianSoundSpeed 2 2 * σ := by
    rw [charCurveMinus_eq_integral hsol ⟨le_rfl, zero_le_one⟩ hσ 0]; simp [mul_comm]
  have hxp_eq (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
      charCurvePlus 2 u 0 0 σ = lagrangianSoundSpeed 2 2 * σ := by
    rw [charCurvePlus_eq_integral hsol ⟨le_rfl, zero_le_one⟩ hσ 0]; simp [mul_comm]
  have ha00 : canonicalDamping 0 0 = 2 := by rw [canonicalDamping_def]; norm_num
  have hrs_zero : riemannR 2 2 0 + riemannS 2 2 0 = 0 := by simpa using riemannR_add_riemannS 2 2 0
  refine ⟨hγ, isSeparatedDamping_canonicalDamping, ha_c1, hsol,
    fun t _ ↦ ⟨hY_zero t, hQ_zero t⟩, ?_, ?_⟩
  · intro h_unhalved
    have h_true := riccatiY_eq hγ hsol ha_c1 ⟨zero_le_one, le_rfl⟩ 0
    have h_gt : canonicalDamping 0 0 < dampingFactorMinus 2 canonicalDamping u 1 0 0 *
        canonicalDamping 1 (charCurveMinus 2 u 0 0 1) := by
      rw [ha00, dampingFactorMinus_def]
      exact canonicalDamping_stationary_factor_gt_two (by rw [neg_sq]; exact hc_sq) hxm_eq
    have hI_zero : (∫ τ in (0 : ℝ)..1,
        derivWithin (fun s ↦ dampingFactorMinus 2 canonicalDamping u s 0 0 *
            canonicalDamping s (charCurveMinus 2 u 0 0 s))
          (Icc 0 1) τ * thetaAux 2 (u τ (charCurveMinus 2 u 0 0 τ))) = 0 := by
      dsimp only [u, v] at h_true h_unhalved ⊢; linarith
    have h2 : (∫ τ in (0 : ℝ)..1, dampingFactorMinus 2 canonicalDamping u τ 0 0 *
        (deriv (fun z ↦ canonicalDamping τ z) (charCurveMinus 2 u 0 0 τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed 2 2) * (riemannR 2 2 0 + riemannS 2 2 0)) = 0 := by
      simp [hrs_zero]
    have h3 : (∫ τ in (0 : ℝ)..1, (dampingFactorMinus 2 canonicalDamping u τ 0 0)⁻¹ *
        ((2 + 1) / 4) * (2 : ℝ) ^ (((2 : ℝ) - 3) / 4) *
        (riccatiY 2 canonicalDamping u v 0 τ) ^ 2) = 0 := by simp [hY_zero]
    dsimp only [u, v] at h_true hI_zero h2 h3
    rw [hY_zero 1, hY_zero 0, hI_zero, h2, h3] at h_true
    nlinarith [mul_pos (sub_pos.mpr h_gt) hθ_pos]
  · intro h_unhalved
    have h_true := riccatiQ_eq hγ hsol ha_c1 ⟨zero_le_one, le_rfl⟩ 0
    have h_gt : canonicalDamping 0 0 < dampingFactorPlus 2 canonicalDamping u 1 0 0 *
        canonicalDamping 1 (charCurvePlus 2 u 0 0 1) := by
      rw [ha00, dampingFactorPlus_def]
      exact canonicalDamping_stationary_factor_gt_two hc_sq hxp_eq
    have hI_zero : (∫ τ in (0 : ℝ)..1,
        derivWithin (fun s ↦ dampingFactorPlus 2 canonicalDamping u s 0 0 *
            canonicalDamping s (charCurvePlus 2 u 0 0 s))
          (Icc 0 1) τ * thetaAux 2 (u τ (charCurvePlus 2 u 0 0 τ))) = 0 := by
      dsimp only [u, v] at h_true h_unhalved ⊢; linarith
    have h2 : (∫ τ in (0 : ℝ)..1, dampingFactorPlus 2 canonicalDamping u τ 0 0 *
        (deriv (fun z ↦ canonicalDamping τ z) (charCurvePlus 2 u 0 0 τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed 2 2) * (riemannR 2 2 0 + riemannS 2 2 0)) = 0 := by
      simp [hrs_zero]
    have h3 : (∫ τ in (0 : ℝ)..1, (dampingFactorPlus 2 canonicalDamping u τ 0 0)⁻¹ *
        ((2 + 1) / 4) * (2 : ℝ) ^ (((2 : ℝ) - 3) / 4) *
        (riccatiQ 2 canonicalDamping u v 0 τ) ^ 2) = 0 := by simp [hQ_zero]
    dsimp only [u, v] at h_true hI_zero h2 h3
    rw [hQ_zero 1, hQ_zero 0, hI_zero, h2, h3] at h_true
    nlinarith [mul_pos (sub_pos.mpr h_gt) hθ_pos]

end HalfFactorCounterexample

/-! ### 5. Closed-Form Inviscid Decoupled Riccati Solutions at $\gamma = 3, a = 0$ -/

section InviscidGammaThree

private lemma scalar_riccati_closedForm {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_eq : ∀ t ∈ Icc 0 T, f t = f 0 - ∫ τ in (0 : ℝ)..t, (f τ) ^ 2) :
    ∀ t ∈ Icc 0 T, 0 < 1 + f 0 * t ∧ f t = f 0 / (1 + f 0 * t) := by
  have h_uniq : ∀ S ∈ Icc 0 T, (∀ s ∈ Icc 0 S, 0 < 1 + f 0 * s) →
      ∀ s ∈ Icc 0 S, f s = f 0 / (1 + f 0 * s) := by
    intro S hS hpos
    let q : ℝ → ℝ := fun s ↦ f 0 / (1 + f 0 * s)
    have hq_cont : ContinuousOn q (Icc 0 S) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ (hpos s hs).ne'
    have hq_eq : ∀ s ∈ Icc 0 S, q s = f 0 - ∫ τ in (0 : ℝ)..s, (q τ) ^ 2 := by
      intro s hs
      have hqd : ∀ τ ∈ uIcc (0 : ℝ) s, HasDerivAt q (-(q τ ^ 2)) τ := by
        intro τ hτ; rw [uIcc_of_le hs.1] at hτ
        have hden : 1 + f 0 * τ ≠ 0 := (hpos τ ⟨hτ.1, hτ.2.trans hs.2⟩).ne'
        have hd := ((((hasDerivAt_id τ).const_mul (f 0)).const_add 1).inv hden).const_mul (f 0)
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          simp [q, div_eq_mul_inv])).congr_deriv ?_
        dsimp only [q, id]; field_simp [hden]
      have hq_int : IntervalIntegrable (fun τ ↦ -(q τ ^ 2)) volume 0 s :=
        ((hq_cont.pow 2).neg.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
          |>.intervalIntegrable
      have hftc := integral_eq_sub_of_hasDerivAt hqd hq_int
      rw [intervalIntegral.integral_neg] at hftc
      have hq0 : q 0 = f 0 := by simp [q]
      linarith
    have hf_sub : ContinuousOn f (Icc 0 S) := hf_cont.mono (Icc_subset_Icc_right hS.2)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_sub.add hq_cont)
    let L : ℝ := max M 0
    let d : ℝ → ℝ := fun s ↦ |f s - q s|
    have hd_cont : ContinuousOn d (Icc 0 S) := (hf_sub.sub hq_cont).abs
    have hd_le : ∀ s ∈ Icc 0 S, d s ≤ 0 + ∫ τ in (0 : ℝ)..s, L * d τ := by
      intro s hs
      have hsub_s : uIcc 0 s ⊆ Icc 0 S := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
      have hdiff : f s - q s = ∫ τ in (0 : ℝ)..s, ((q τ) ^ 2 - (f τ) ^ 2) := by
        have h1 := hf_eq s ⟨hs.1, hs.2.trans hS.2⟩
        have h2 := hq_eq s hs
        rw [intervalIntegral.integral_sub (f := fun τ ↦ (q τ) ^ 2) (g := fun τ ↦ (f τ) ^ 2)
          (((hq_cont.pow 2).mono hsub_s).intervalIntegrable)
          (((hf_sub.pow 2).mono hsub_s).intervalIntegrable)]
        linarith
      dsimp only [d]; rw [hdiff, zero_add]
      refine (abs_integral_le_integral_abs hs.1).trans
        (integral_mono_on hs.1 ((((hq_cont.pow 2).sub (hf_sub.pow 2)).abs.mono
          hsub_s).intervalIntegrable) (((continuousOn_const.mul hd_cont).mono
            hsub_s).intervalIntegrable) fun τ hτ ↦ ?_)
      have hsum_le : |f τ + q τ| ≤ L := by
        have hb := hM τ ⟨hτ.1, hτ.2.trans hs.2⟩
        simp only [Pi.add_apply, Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M 0)
      calc |(q τ) ^ 2 - (f τ) ^ 2|
        _ = |(f τ + q τ) * (q τ - f τ)| := by congr 1; ring
        _ = |f τ + q τ| * |f τ - q τ| := by rw [abs_mul, abs_sub_comm]
        _ ≤ L * d τ := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    have hk_int : IntegrableOn (fun _ : ℝ ↦ L) (Icc 0 S) := continuousOn_const.integrableOn_Icc
    have hk_nn : ∀ᵐ _ ∂volume.restrict (Icc 0 S), (0 : ℝ) ≤ L :=
      Eventually.of_forall fun _ ↦ le_max_right M 0
    intro s hs
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hd_cont hk_int hk_nn hd_le s hs
    rw [zero_mul] at hgr
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hgr)
  have hT_pos_denom : 0 < 1 + f 0 * T := by
    by_contra hle; push Not at hle
    have hf0_neg : f 0 < 0 := by by_contra hge; push Not at hge; nlinarith
    let tStar : ℝ := (-f 0)⁻¹
    have hneg_pos : 0 < -f 0 := neg_pos.mpr hf0_neg
    have htStar_pos : 0 < tStar := inv_pos.mpr hneg_pos
    have htStar_mul : (-f 0) * tStar = 1 := mul_inv_cancel₀ hneg_pos.ne'
    have htStar_le_T : tStar ≤ T := by
      have h1 : 1 ≤ (-f 0) * T := by linarith
      calc tStar = tStar * 1 := (mul_one _).symm
        _ ≤ tStar * ((-f 0) * T) := mul_le_mul_of_nonneg_left h1 htStar_pos.le
        _ = T := by dsimp only [tStar]; field_simp [hf0_neg.ne]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    let B' : ℝ := max B 0
    have hB'_nn : 0 ≤ B' := le_max_right B 0
    let δ : ℝ := min (tStar / 2) ((2 * (B' + 1))⁻¹)
    have hδ_pos : 0 < δ := lt_min (half_pos htStar_pos) (inv_pos.mpr (by positivity))
    have hδ_le_half : δ ≤ tStar / 2 := min_le_left _ _
    have hδ_le_inv : δ ≤ (2 * (B' + 1))⁻¹ := min_le_right _ _
    let S : ℝ := tStar - δ
    have hS_mem : S ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have hS_denom : ∀ s ∈ Icc 0 S, 0 < 1 + f 0 * s := fun s hs ↦ by
      have hlt : s < tStar := by linarith [hs.2]
      have hmul_lt : (-f 0) * s < 1 :=
        (mul_lt_mul_of_pos_left hlt hneg_pos).trans_eq htStar_mul
      linarith
    have hfS_eq := h_uniq S hS_mem hS_denom S ⟨hS_mem.1, le_rfl⟩
    have hfS_val : f S = -δ⁻¹ := by
      have hden : 1 + f 0 * S = (-f 0) * δ := by dsimp only [S]; linarith
      rw [hfS_eq, hden]; field_simp [hf0_neg.ne, hδ_pos.ne']
    have hfS_bound : |f S| ≤ B' := by
      have hb := hB S hS_mem; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left B 0)
    have hinv_ge : 2 * (B' + 1) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ_pos]; exact hδ_le_inv
    rw [hfS_val, abs_neg, abs_of_pos (inv_pos.mpr hδ_pos)] at hfS_bound
    linarith
  have hall_pos : ∀ s ∈ Icc 0 T, 0 < 1 + f 0 * s := fun s hs ↦ by
    rcases le_or_gt 0 (f 0) with hf0 | hf0 <;> nlinarith [hs.1, hs.2]
  exact fun t ht ↦ ⟨hall_pos t ht, h_uniq T ⟨hT, le_rfl⟩ hall_pos t ht⟩

variable {u₀ v₀ : ℝ → ℝ} {T t : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Inviscid decoupled integral Riccati equation for $Y(t)$ when $\gamma = 3$ and $a = 0$. -/
theorem riccatiY_three_zero_eq (hu : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    riccatiY 3 0 u v x₀ t =
      riccatiY 3 0 u v x₀ 0 - ∫ τ in (0 : ℝ)..t, (riccatiY 3 0 u v x₀ τ) ^ 2 := by
  have heq := riccatiY_eq (by norm_num : (1 : ℝ) < 3) hu
    isSeparatedDampingBound_zero.boundedC1HalfSpace ht x₀
  have hA1 (τ : ℝ) : dampingFactorMinus 3 0 u τ 0 x₀ = 1 := by simp [dampingFactorMinus_def]
  simpa [hA1, show ((3 : ℝ) + 1) / 4 = 1 by norm_num,
    show ((3 : ℝ) - 3) / 4 = 0 by norm_num] using heq

/-- Inviscid decoupled integral Riccati equation for $Q(t)$ when $\gamma = 3$ and $a = 0$. -/
theorem riccatiQ_three_zero_eq (hu : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    riccatiQ 3 0 u v x₀ t =
      riccatiQ 3 0 u v x₀ 0 - ∫ τ in (0 : ℝ)..t, (riccatiQ 3 0 u v x₀ τ) ^ 2 := by
  have heq := riccatiQ_eq (by norm_num : (1 : ℝ) < 3) hu
    isSeparatedDampingBound_zero.boundedC1HalfSpace ht x₀
  have hA1 (τ : ℝ) : dampingFactorPlus 3 0 u τ 0 x₀ = 1 := by simp [dampingFactorPlus_def]
  simpa [hA1, show ((3 : ℝ) + 1) / 4 = 1 by norm_num,
    show ((3 : ℝ) - 3) / 4 = 0 by norm_num] using heq

/-- Exact closed-form inviscid Riccati formula for $Y(t)$ at $\gamma = 3$, $a = 0$ on $[0, T]$:
$1 + Y(0) t > 0$ and $Y(t) = \frac{Y(0)}{1 + Y(0) t}$. -/
theorem riccatiY_three_zero_closedForm (hu : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    0 < 1 + riccatiY 3 0 u v x₀ 0 * t ∧
      riccatiY 3 0 u v x₀ t = riccatiY 3 0 u v x₀ 0 / (1 + riccatiY 3 0 u v x₀ 0 * t) :=
  scalar_riccati_closedForm hu.isClassicalEulerDampedSolOn.nonneg
    (continuousOn_riccatiY (by norm_num : (1 : ℝ) < 3) hu
      (isBoundedC1HalfSpace_iff.mp isSeparatedDampingBound_zero.boundedC1HalfSpace).1.continuousOn
      x₀)
    (fun s hs ↦ riccatiY_three_zero_eq hu hs x₀) t ht

/-- Exact closed-form inviscid Riccati formula for $Q(t)$ at $\gamma = 3$, $a = 0$ on $[0, T]$:
$1 + Q(0) t > 0$ and $Q(t) = \frac{Q(0)}{1 + Q(0) t}$. -/
theorem riccatiQ_three_zero_closedForm (hu : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    0 < 1 + riccatiQ 3 0 u v x₀ 0 * t ∧
      riccatiQ 3 0 u v x₀ t = riccatiQ 3 0 u v x₀ 0 / (1 + riccatiQ 3 0 u v x₀ 0 * t) :=
  scalar_riccati_closedForm hu.isClassicalEulerDampedSolOn.nonneg
    (continuousOn_riccatiQ (by norm_num : (1 : ℝ) < 3) hu
      (isBoundedC1HalfSpace_iff.mp isSeparatedDampingBound_zero.boundedC1HalfSpace).1.continuousOn
      x₀)
    (fun s hs ↦ riccatiQ_three_zero_eq hu hs x₀) t ht

end InviscidGammaThree

end Papers.arxiv_2212_11072
