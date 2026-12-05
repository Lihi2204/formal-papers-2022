module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Isaiah Meyers, "Harmonic
   Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", arXiv:2206.09561,
   https://arxiv.org/abs/2206.09561, DOI: https://doi.org/10.1080/0025570X.2022.2055424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.QuasiFejer
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Harmonic Oscillators, Omega-Limit Lyapunov Theory, and Lotka-Volterra Lyapunov Functions

Formalization of Sections 2–4 (together with the extinction-regime Lyapunov function used in
Section 6) of Sergiy Koshkin and Isaiah Meyers, *"Harmonic Oscillators of Mathematical Biology:
Many Faces of a Predator-Prey Model"* (`arXiv:2206.09561`):

1. **Damped and undamped harmonic oscillators**: the planar vector field `harmonicOscField`, the
   energy `harmonicEnergy`, global existence and uniqueness, exact dissipation identity
   $\dot{V} = -2 a x^2$, conservation when $a = 0$, sublevel positive invariance and compactness,
   and global asymptotic stability via LaSalle's invariance principle when $a, b > 0$.
2. **Omega-limit sets and Lyapunov theorem**: compactness and nonemptiness of
   `ODE.omegaLimitSet` for compactly trapped curves, forward and local flow-invariance of
   `ODE.omegaLimitSet`, and Lyapunov's $\omega$-limit zero-dissipation theorem without compactness
   hypotheses on the trapping set $U$.
3. **Lotka–Volterra first integral, vector-field splitting, and coercivity**: the classical
   Lotka–Volterra vector field `lvField`, residual field `lvResidualField`, first-integral ansatz
   `lvLyapunov`, exact derivative splitting for the damped predator-prey system, 1D convexity and
   coercivity for $c u - d \ln u$, sublevel compactness in the open first quadrant, and the
   extinction-regime Lyapunov function `extinctLyapunov` with its sublevel compactness.

## Main declarations

* `harmonicOscField`, `harmonicEnergy`, `existsUnique_globalForwardODESol_harmonicOsc`,
  `hasDerivWithinAt_harmonicEnergy_along`, `harmonicEnergy_eq_const_of_undamped`,
  `harmonicOsc_isPositivelyInvariant_sublevel`, `isCompact_harmonicEnergy_sublevel`,
  `harmonicOsc_isGloballyAsymptoticallyStableIn`.
* `omegaLimitSet_isCompact_nonempty_of_isCompact_range`,
  `exists_globalForwardODESol_in_omegaLimitSet_of_isCompact`,
  `omegaLimitSet_mem_of_isLocalForwardODESol`,
  `lyapunov_omegaLimit_subset`, `lyapunov_omegaLimit_subset_open`.
* `lvField`, `lvResidualField`, `dampedPP_eq_lv_add_residual`, `lvLyapunov`,
  `hasFDerivAt_lvLyapunov`, `continuousOn_lvLyapunov`, `lvLyapunov_fderiv_lvField_eq_zero`,
  `lvLyapunov_fderiv_dampedPP_general`, `lvLyapunov_fderiv_dampedPP`,
  `linearSubLogMin_le`, `linearSubLog_strictAntiOn`, `linearSubLog_strictMonoOn`,
  `exists_compactBox_of_linearSubLog_le`, `isCompact_lvLyapunov_sublevel`,
  `extinctLyapunov`, `hasFDerivAt_extinctLyapunov`, `extinctLyapunov_fderiv_lvField_eq_zero`,
  `extinctLyapunov_eq_const_along_lvField`, `extinctLyapunov_fderiv_dampedPP`,
  `isCompact_extinctLyapunov_sublevel`.
* Witnesses: `harmonicOsc_damped_witness`, `harmonicOsc_undamped_witness`,
  `lv_first_integral_and_damping_witness`.

## Source correspondence

* `main.tex` (arXiv:2206.09561):
  * Section 2, `\eqref{undampedOsc}`: `harmonicOscField`, `harmonicEnergy`, energy conservation
    for $a = 0$, dissipation $-2 a x^2$, and global asymptotic stability.
  * Section 3, Theorem 1: `omegaLimitSet_isCompact_nonempty_of_isCompact_range`,
    flow-invariance of `ODE.omegaLimitSet`, `lyapunov_omegaLimit_subset`, and
    `lyapunov_omegaLimit_subset_open`.
  * Section 4, `\eqref{Vsys}`–`\eqref{LyapunovDer1}`: `lvField`, `lvResidualField`,
    `dampedPP_eq_lv_add_residual`, `lvLyapunov`, derivative splitting, 1D coercivity, and
    `isCompact_lvLyapunov_sublevel`.
  * Section 6 (Lyapunov ansatz and degenerate Lotka–Volterra first integral): `extinctLyapunov`,
    `hasFDerivAt_extinctLyapunov`, `extinctLyapunov_fderiv_lvField_eq_zero`,
    `extinctLyapunov_eq_const_along_lvField`, `extinctLyapunov_fderiv_dampedPP`, and
    `isCompact_extinctLyapunov_sublevel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2206_09561

/-! ## Section 2: Harmonic Oscillator, Damped and Undamped -/

section HarmonicOscillator

/-- The planar vector field `(x, y) ↦ (-a * x - b * y, x)` representing the harmonic oscillator
$\ddot{y} + a \dot{y} + b y = 0$ with $x = \dot{y}$. -/
def harmonicOscField (a b : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-a * p.1 - b * p.2, p.1)

/-- Defining equality for `harmonicOscField`. -/
theorem harmonicOscField_def (a b : ℝ) :
    harmonicOscField a b = fun p ↦ (-a * p.1 - b * p.2, p.1) := rfl

/-- Pointwise evaluation of `harmonicOscField`. -/
@[simp, grind =]
theorem harmonicOscField_apply (a b : ℝ) (p : ℝ × ℝ) :
    harmonicOscField a b p = (-a * p.1 - b * p.2, p.1) := rfl

/-- The harmonic oscillator vector field `harmonicOscField a b` is globally Lipschitz on
`ℝ × ℝ` with constant `|a| + |b| + 1`. -/
theorem lipschitzWith_harmonicOscField (a b : ℝ) :
    LipschitzWith ⟨|a| + |b| + 1, by positivity⟩ (harmonicOscField a b) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  change max |(-a * p.1 - b * p.2) - (-a * q.1 - b * q.2)| |p.1 - q.1| ≤
    (|a| + |b| + 1) * max |p.1 - q.1| |p.2 - q.2|
  have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hfst : |(-a * p.1 - b * p.2) - (-a * q.1 - b * q.2)| ≤
      (|a| + |b| + 1) * max |p.1 - q.1| |p.2 - q.2| := by
    rw [show (-a * p.1 - b * p.2) - (-a * q.1 - b * q.2) =
      (-a) * (p.1 - q.1) + (-b) * (p.2 - q.2) by ring]
    calc |(-a) * (p.1 - q.1) + (-b) * (p.2 - q.2)|
        ≤ |(-a) * (p.1 - q.1)| + |(-b) * (p.2 - q.2)| := abs_add_le _ _
      _ = |a| * |p.1 - q.1| + |b| * |p.2 - q.2| := by simp [abs_mul]
      _ ≤ |a| * max |p.1 - q.1| |p.2 - q.2| + |b| * max |p.1 - q.1| |p.2 - q.2| := by gcongr
      _ ≤ (|a| + |b| + 1) * max |p.1 - q.1| |p.2 - q.2| := by
          nlinarith [le_max_of_le_left (c := |p.2 - q.2|) (abs_nonneg (p.1 - q.1))]
  have hsnd : |p.1 - q.1| ≤ (|a| + |b| + 1) * max |p.1 - q.1| |p.2 - q.2| := by
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg (p.1 - q.1)]
  exact max_le hfst hsnd

/-- On any subset `s ⊆ ℝ × ℝ`, `harmonicOscField a b` is locally Lipschitz. -/
theorem locallyLipschitzOn_harmonicOscField (a b : ℝ) (s : Set (ℝ × ℝ)) :
    LocallyLipschitzOn s (harmonicOscField a b) :=
  (lipschitzWith_harmonicOscField a b).locallyLipschitz.locallyLipschitzOn

/-- Continuity of `harmonicOscField a b`. -/
theorem continuous_harmonicOscField (a b : ℝ) : Continuous (harmonicOscField a b) :=
  (lipschitzWith_harmonicOscField a b).continuous

/-- Total energy function `V(x, y) = x ^ 2 + b * y ^ 2` for the harmonic oscillator. -/
def harmonicEnergy (b : ℝ) : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + b * p.2 ^ 2

/-- Defining equality for `harmonicEnergy`. -/
theorem harmonicEnergy_def (b : ℝ) : harmonicEnergy b = fun p ↦ p.1 ^ 2 + b * p.2 ^ 2 := rfl

/-- Pointwise evaluation of `harmonicEnergy`. -/
@[simp, grind =]
theorem harmonicEnergy_apply (b : ℝ) (p : ℝ × ℝ) : harmonicEnergy b p = p.1 ^ 2 + b * p.2 ^ 2 := rfl

/-- Continuity of `harmonicEnergy b`. -/
theorem continuous_harmonicEnergy (b : ℝ) : Continuous (harmonicEnergy b) := by
  unfold harmonicEnergy; fun_prop

/-- Exact Fréchet derivative of `harmonicEnergy b` at `p : ℝ × ℝ`. -/
theorem hasFDerivAt_harmonicEnergy (b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (harmonicEnergy b)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * b * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    refine (hf.pow 2).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ b * q.2 ^ 2)
      ((2 * b * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    refine ((hg.pow 2).const_mul b).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp; ring
  exact h1.add h2

/-- Global existence and uniqueness of forward trajectories on `[0, ∞)` for the harmonic
oscillator system `harmonicOscField a b` from every initial state `p₀ : ℝ × ℝ`. -/
theorem existsUnique_globalForwardODESol_harmonicOsc (a b : ℝ) (p₀ : ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (harmonicOscField a b) univ p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (harmonicOscField a b) univ p₀ q →
        Set.EqOn q p (Set.Ici 0) := by
  have hLip := lipschitzWith_harmonicOscField a b
  let p : ℝ → ℝ × ℝ := fun t ↦ TauCeti.flowOfLipschitz (harmonicOscField a b) hLip t p₀
  have hp : ODE.IsGlobalForwardODESol (harmonicOscField a b) univ p₀ p :=
    ⟨by simp [p], fun _ _ ↦ trivial,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip p₀ t).hasDerivWithinAt⟩
  exact ⟨p, hp, fun q hq ↦
    ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_harmonicOscField a b univ) hq hp⟩

/-- Time derivative of `harmonicEnergy b` along any curve differentiable within `s` with velocity
`harmonicOscField a b (p t)` equals `-2 * a * (p t).1 ^ 2`. -/
theorem hasDerivWithinAt_harmonicEnergy_along {a b : ℝ} {p : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (harmonicOscField a b (p t)) s t) :
    HasDerivWithinAt (harmonicEnergy b ∘ p) (-2 * a * (p t).1 ^ 2) s t := by
  refine ((hasFDerivAt_harmonicEnergy b (p t)).comp_hasDerivWithinAt t hp).congr_deriv ?_
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, harmonicOscField_apply]
  ring

/-- When `0 ≤ a`, `harmonicEnergy b ∘ p` is antitone on `[0, ∞)` along any global forward
trajectory `p` of `harmonicOscField a b`. -/
theorem antitoneOn_harmonicEnergy_along {a b : ℝ} (ha : 0 ≤ a) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (harmonicOscField a b) univ p₀ p) :
    AntitoneOn (harmonicEnergy b ∘ p) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    ((continuous_harmonicEnergy b).continuousOn.comp hp.continuousOn (mapsTo_univ _ _))
    (fun t ht ↦ (hasDerivWithinAt_harmonicEnergy_along
      (hp.hasDerivWithinAt (interior_subset ht))).mono interior_subset)
    (fun t _ ↦ by nlinarith [sq_nonneg (p t).1])

/-- When `a = 0` (undamped harmonic oscillator), `harmonicEnergy b` is constant along every
global forward solution on `[0, ∞)`. -/
theorem harmonicEnergy_eq_const_of_undamped {b : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (harmonicOscField 0 b) univ p₀ p) :
    ∀ t ≥ 0, harmonicEnergy b (p t) = harmonicEnergy b p₀ := by
  have hanti : AntitoneOn (harmonicEnergy b ∘ p) (Set.Ici 0) :=
    antitoneOn_harmonicEnergy_along le_rfl hp
  have hmono : AntitoneOn (fun t ↦ -(harmonicEnergy b (p t))) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((continuous_harmonicEnergy b).continuousOn.comp hp.continuousOn (mapsTo_univ _ _)).neg
      (fun t ht ↦ by
        have hd := ((hasDerivWithinAt_harmonicEnergy_along
          (hp.hasDerivWithinAt (interior_subset ht))).mono interior_subset).neg
        have hzero : -(-2 * (0 : ℝ) * (p t).1 ^ 2) = 0 := by ring
        change HasDerivWithinAt (-(harmonicEnergy b ∘ p)) 0 (interior (Ici 0)) t
        rwa [hzero] at hd)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have hle : harmonicEnergy b (p t) ≤ harmonicEnergy b (p 0) := hanti le_rfl ht ht
  have hge : -(harmonicEnergy b (p t)) ≤ -(harmonicEnergy b (p 0)) := hmono le_rfl ht ht
  rw [hp.apply_zero] at hle hge
  linarith

/-- When `0 ≤ a`, every energy sublevel `{p | harmonicEnergy b p ≤ C}` is positively invariant
for `harmonicOscField a b`. -/
theorem harmonicOsc_isPositivelyInvariant_sublevel {a : ℝ} (ha : 0 ≤ a) (b C : ℝ) :
    ODE.IsPositivelyInvariant (harmonicOscField a b) {p : ℝ × ℝ | harmonicEnergy b p ≤ C} :=
  fun _ hp hp0 _ ht ↦ (antitoneOn_harmonicEnergy_along ha hp le_rfl ht ht).trans hp0

/-- When `0 < b`, every energy sublevel `{p : ℝ × ℝ | harmonicEnergy b p ≤ C}` is compact. -/
theorem isCompact_harmonicEnergy_sublevel {b : ℝ} (hb : 0 < b) (C : ℝ) :
    IsCompact {p : ℝ × ℝ | harmonicEnergy b p ≤ C} := by
  let c : ℝ := min 1 b
  have hc : 0 < c := lt_min zero_lt_one hb
  let R : ℝ := Real.sqrt (max C 0 / c)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = max C 0 / c := Real.sq_sqrt (div_nonneg (le_max_right C 0) hc.le)
  have hbox : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_le (continuous_harmonicEnergy b) continuous_const)
    fun p hp ↦ ?_
  have hpC : p.1 ^ 2 + b * p.2 ^ 2 ≤ max C 0 := (show p.1 ^ 2 + b * p.2 ^ 2 ≤ C from hp).trans
    (le_max_left C 0)
  have h1sq : p.1 ^ 2 ≤ R ^ 2 := by
    rw [hR_sq, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) b) (sq_nonneg p.1),
      mul_nonneg hb.le (sq_nonneg p.2)]
  have h2sq : p.2 ^ 2 ≤ R ^ 2 := by
    rw [hR_sq, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) b) (sq_nonneg p.2),
      sq_nonneg p.1]
  have h1 : |p.1| ≤ R := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hR_nn] using Real.sqrt_le_sqrt h1sq
  have h2 : |p.2| ≤ R := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hR_nn] using Real.sqrt_le_sqrt h2sq
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma mul_norm_sq_le_harmonicEnergy {b : ℝ} (hb : 0 < b) (p : ℝ × ℝ) :
    min 1 b * ‖p‖ ^ 2 ≤ harmonicEnergy b p := by
  change min 1 b * (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + b * p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) b) (sq_nonneg p.1),
      mul_nonneg hb.le (sq_nonneg p.2)]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) b) (sq_nonneg p.2),
      sq_nonneg p.1]

private lemma harmonicEnergy_le_mul_norm_sq {b : ℝ} (hb : 0 < b) (p : ℝ × ℝ) :
    harmonicEnergy b p ≤ (1 + b) * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
  have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  have hs1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1, norm_nonneg p]
  have hs2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2, norm_nonneg p]
  change p.1 ^ 2 + b * p.2 ^ 2 ≤ (1 + b) * ‖p‖ ^ 2
  nlinarith

/-- When `0 < a` and `0 < b`, the origin `(0, 0)` is globally asymptotically stable in `Set.univ`
for the damped harmonic oscillator `harmonicOscField a b`, proved via energy Lyapunov stability
and LaSalle's invariance principle (`ODE.tendsto_of_lasalle`). -/
theorem harmonicOsc_isGloballyAsymptoticallyStableIn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ODE.IsGloballyAsymptoticallyStableIn (harmonicOscField a b) univ (0, 0) := by
  let c : ℝ := min 1 b
  have hc : 0 < c := lt_min zero_lt_one hb
  have hstab : ODE.IsLyapunovStable (harmonicOscField a b) (0, 0) := by
    refine ⟨by simp, fun ε hε ↦ ?_⟩
    let δ : ℝ := Real.sqrt (c / (1 + b)) * ε
    have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hε
    refine ⟨δ, hδ, fun T hT x hx hinit t ht ↦ ?_⟩
    have hanti : AntitoneOn (harmonicEnergy b ∘ x) (Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        ((continuous_harmonicEnergy b).continuousOn.comp hx.continuousOn (mapsTo_univ _ _))
        (fun s hs ↦ (hasDerivWithinAt_harmonicEnergy_along
          (hx.hasDerivWithinAt (interior_subset hs))).mono interior_subset)
        (fun s _ ↦ by nlinarith [sq_nonneg (x s).1])
    have hEt : harmonicEnergy b (x t) ≤ harmonicEnergy b (x 0) :=
      hanti ⟨le_rfl, hT⟩ ht ht.1
    have h0sq : ‖x 0‖ ^ 2 < δ ^ 2 := by
      have h0' : ‖x 0‖ < δ := by rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero] at hinit
      exact sq_lt_sq' (by linarith [norm_nonneg (x 0)]) h0'
    have hδ_sq : (1 + b) * δ ^ 2 = c * ε ^ 2 := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [show 1 + b ≠ 0 by linarith]
    have hE0 : harmonicEnergy b (x 0) < c * ε ^ 2 := by
      calc harmonicEnergy b (x 0) ≤ (1 + b) * ‖x 0‖ ^ 2 := harmonicEnergy_le_mul_norm_sq hb (x 0)
        _ < (1 + b) * δ ^ 2 := mul_lt_mul_of_pos_left h0sq (by linarith)
        _ = c * ε ^ 2 := hδ_sq
    have htsq : c * ‖x t‖ ^ 2 < c * ε ^ 2 :=
      (mul_norm_sq_le_harmonicEnergy hb (x t)).trans_lt (hEt.trans_lt hE0)
    have htsq' : ‖x t‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hc).mp htsq
    have hxt : ‖x t‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le htsq'
    rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
  refine ⟨mem_univ _, hstab, fun p hp _ ↦ ?_⟩
  have hLip := lipschitzWith_harmonicOscField a b
  let q : ℝ → ℝ × ℝ := fun t ↦ TauCeti.flowOfLipschitz (harmonicOscField a b) hLip t (p 0)
  have hq_sol : ODE.IsGlobalForwardODESol (harmonicOscField a b) univ (p 0) q :=
    ⟨by simp [q], fun _ _ ↦ trivial,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip (p 0) t).hasDerivWithinAt⟩
  have heq : EqOn p q (Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_harmonicOscField a b univ) hp hq_sol
  have hq_deriv : ∀ t ≥ 0, HasDerivAt q (harmonicOscField a b (q t)) t := fun t _ ↦
    TauCeti.hasDerivAt_flowOfLipschitz hLip (p 0) t
  let W : ℝ × ℝ → ℝ := fun u ↦ 2 * a * u.1 ^ 2
  have hW_cont : Continuous W := by dsimp [W]; fun_prop
  have hq_lim : Tendsto q atTop (𝓝 (0, 0)) := ODE.tendsto_of_lasalle
    (continuous_harmonicOscField a b) hq_deriv (continuous_harmonicEnergy b)
    (isCompact_harmonicEnergy_sublevel hb _) hW_cont (fun u ↦ by dsimp [W]; positivity)
    (fun t ht ↦ hasDerivWithinAt_harmonicEnergy_along (hq_deriv t ht).hasDerivWithinAt)
    (fun t _ ↦ by dsimp [W]; linarith)
    (fun z hz_d hz_in t ht ↦ by
      have hz1 : ∀ s ≥ 0, (z s).1 = 0 := fun s hs ↦ by
        have hWs : 2 * a * (z s).1 ^ 2 = 0 := (hz_in s hs).2
        have hsq : (z s).1 ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hsq
      have hz1_d : HasDerivWithinAt (fun s ↦ (z s).1) (harmonicOscField a b (z t)).1 (Ici 0) t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hz_d t ht).hasDerivWithinAt
      have hz1_zero : HasDerivWithinAt (fun s ↦ (z s).1) 0 (Ici 0) t :=
        (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hz1 s hs) (hz1 t ht)
      have hderiv_eq : (harmonicOscField a b (z t)).1 = 0 :=
        (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hz1_d hz1_zero
      have hy0 : (z t).2 = 0 := by
        simp only [harmonicOscField_apply, hz1 t ht, mul_zero, zero_sub, neg_eq_zero,
          mul_eq_zero] at hderiv_eq
        exact hderiv_eq.resolve_left hb.ne'
      exact Prod.ext (hz1 t ht) hy0)
  exact hq_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq ht).symm)

end HarmonicOscillator

/-! ## Section 3: Omega-Limit Sets, Flow-Invariance, and Lyapunov Theorem -/

section OmegaLimitLyapunov

/-- If a curve `p : ℝ → X` stays in a compact set `K` for all `t ≥ 0` in a Hausdorff space `X`,
then `ODE.omegaLimitSet p` is nonempty, compact, and contained in `K`. -/
theorem omegaLimitSet_isCompact_nonempty_of_isCompact_range
    {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} {p : ℝ → X}
    (hK : IsCompact K) (hp : ∀ t ≥ 0, p t ∈ K) :
    (ODE.omegaLimitSet p).Nonempty ∧ IsCompact (ODE.omegaLimitSet p) ∧
      ODE.omegaLimitSet p ⊆ K := by
  have hsub_K : ODE.omegaLimitSet p ⊆ K := by
    intro q hq
    rw [ODE.omegaLimitSet_eq_iInter_closure] at hq
    exact hK.isClosed.closure_eq ▸ closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hp t ht)
      (mem_iInter.mp hq 0)
  have hne : (ODE.omegaLimitSet p).Nonempty := by
    have hle : Filter.map p atTop ≤ 𝓟 K := Filter.le_principal_iff.mpr <|
      Filter.mem_map.mpr (eventually_atTop.mpr ⟨0, fun t ht ↦ hp t ht⟩)
    obtain ⟨q, -, hcl⟩ := hK hle
    exact ⟨q, hcl⟩
  exact ⟨hne, hK.of_isClosed_subset (ODE.isClosed_omegaLimitSet p) hsub_K, hsub_K⟩

/-- **Forward flow-invariance of `ODE.omegaLimitSet` via Arzelà–Ascoli**: if `p` stays in a
compact set `K` and solves $\dot{p} = f(p)$ within `[0, ∞)` where `f` is continuous on `K`, then
through every `q ∈ ODE.omegaLimitSet p` there exists a two-sided forward ODE solution `z` on
`[0, ∞)` staying inside `ODE.omegaLimitSet p ∩ K`. -/
theorem exists_globalForwardODESol_in_omegaLimitSet_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E → E} {p : ℝ → E} {q : E}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hp : ∀ t ≥ 0, p t ∈ K)
    (hp_deriv : ∀ t ≥ 0, HasDerivWithinAt p (f (p t)) (Set.Ici 0) t)
    (hq : q ∈ ODE.omegaLimitSet p) :
    ∃ z : ℝ → E, z 0 = q ∧ (∀ t ≥ 0, z t ∈ ODE.omegaLimitSet p ∧ z t ∈ K) ∧
      ∀ t ≥ 0, HasDerivAt z (f (z t)) t := by
  obtain ⟨t, ht0, ht_top, hpt_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hq
  obtain ⟨M, hFK⟩ := (hK.image_of_continuousOn hf).isBounded.exists_norm_le
  have hpLip : ∀ s ≥ 0, ∀ u ≥ 0, ‖p u - p s‖ ≤ M * |u - s| := fun s hs u hu ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hp_deriv (fun r hr ↦ hFK (f (p r)) ⟨p r, hp r hr, rfl⟩) hs hu
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ fun r : {r : ℚ // 0 ≤ (r : ℝ)} ↦
      (⟨p (t n + (r : ℝ)), hp _ (add_nonneg (ht0 n) r.2)⟩ : K))
  let τ : ℕ → ℝ := t ∘ φ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ ht0 (φ k)
  have hτ_top : Tendsto τ atTop atTop := ht_top.comp hφ.tendsto_atTop
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hconv : ∀ s ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ p (τ k + s)) atTop (𝓝 y) := fun s hs ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete
      (fun k ↦ hp _ (add_nonneg (hτ0 k) hs)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hgap_pos : 0 < ε / ((3 : ℝ) * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨r, hsr, _⟩ := exists_rat_btwn (lt_add_of_pos_right s hgap_pos)
    have hr0 : 0 ≤ (r : ℝ) := hs.trans hsr.le
    have hstep : ∀ k, dist (p (τ k + s)) (p (τ k + (r : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖p (τ k + s) - p (τ k + (r : ℝ))‖ ≤ M * |s - (r : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hpLip (τ k + (r : ℝ)) (add_nonneg (hτ0 k) hr0) (τ k + s) (add_nonneg (hτ0 k) hs)
        _ ≤ max M 1 * |s - (r : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsr)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    have hrat :=
      continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) ⟨r, hr0⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : dist (p (τ m + s)) (p (τ m + (r : ℝ))) < ε / 3 := hstep m
    have h2 : dist (p (τ m + (r : ℝ))) (p (τ n + (r : ℝ))) < ε / 3 := hN m hm n hn
    have h3 : dist (p (τ n + (r : ℝ))) (p (τ n + s)) < ε / 3 := by
      rw [dist_comm]; exact hstep n
    linarith [dist_triangle4 (p (τ m + s)) (p (τ m + (r : ℝ))) (p (τ n + (r : ℝ))) (p (τ n + s))]
  let z : ℝ → E := Dynamics.shiftedLimitCurve p τ (f q)
  have hq_lim : Tendsto (fun k ↦ p (τ k)) atTop (𝓝 q) := hpt_lim.comp hφ.tendsto_atTop
  have hz0 : z 0 = q := Dynamics.shiftedLimitCurve_zero_eq_of_tendsto (f q) hq_lim
  have hzt : ∀ s ≥ 0, z s ∈ K ∧ Tendsto (fun k ↦ p (τ k + s)) atTop (𝓝 (z s)) := fun s hs ↦ by
    obtain ⟨y, hyK, hy⟩ := hconv s hs
    have heq : z s = y := Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (f q) hs hy
    exact ⟨heq.symm ▸ hyK, heq.symm ▸ hy⟩
  refine ⟨z, hz0, fun s hs ↦ ⟨?_, (hzt s hs).1⟩, fun s hs ↦ ?_⟩
  · exact (ODE.mem_omegaLimitSet_iff_exists_seq).mpr
      ⟨fun k ↦ τ k + s, tendsto_atTop_add_const_right atTop s hτ_top, (hzt s hs).2⟩
  · exact Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hp hτ0 hf hp_deriv hz0
      (fun u hu ↦ (hzt u hu).2) hs

private lemma exists_tube_lipschitz_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {Ω K₀ : Set E} {f : E → E} (hf : LocallyLipschitzOn Ω f)
    (hK₀ : IsCompact K₀) (hK₀_ne : K₀.Nonempty) (hK₀Ω : K₀ ⊆ Ω) :
    ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0, ∀ u ∈ K₀, ∀ v ∈ Ω, ‖v - u‖ < r₀ →
      ‖f v - f u‖ ≤ (L : ℝ) * ‖v - u‖ := by
  classical
  choose L_y s_y hs_y hlip_y using fun y : K₀ ↦ hf (hK₀Ω y.2)
  have hr_ex : ∀ y : K₀, ∃ r > (0 : ℝ), ball y.1 (2 * r) ∩ Ω ⊆ s_y y := fun y ↦ by
    obtain ⟨u, hu, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hs_y y)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨ρ / 2, half_pos hρ, (inter_subset_inter_left Ω
      (by rw [show 2 * (ρ / 2) = ρ by ring]; exact hρ_sub)).trans hu_sub⟩
  choose r_y hr_y hsub_y using hr_ex
  obtain ⟨F, hF_cov⟩ := hK₀.elim_finite_subcover (fun y : K₀ ↦ ball y.1 (r_y y))
    (fun _ ↦ isOpen_ball) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_y ⟨y, hy⟩)⟩)
  obtain ⟨y₀, hy₀⟩ := hK₀_ne
  have hF_ne : F.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hF_cov hy₀); exact ⟨z, hz⟩
  refine ⟨F.inf' hF_ne r_y, (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr_y z,
    F.sup' hF_ne L_y, fun u hu v hvΩ hvu ↦ ?_⟩
  obtain ⟨z, hz, huz⟩ := mem_iUnion₂.mp (hF_cov hu)
  have hrz : F.inf' hF_ne r_y ≤ r_y z := Finset.inf'_le r_y hz
  have hvz : v ∈ ball z.1 (2 * r_y z) := by
    rw [mem_ball, dist_eq_norm] at huz ⊢
    calc ‖v - z.1‖ ≤ ‖v - u‖ + ‖u - z.1‖ := norm_sub_le_norm_sub_add_norm_sub v u z.1
      _ < F.inf' hF_ne r_y + r_y z := add_lt_add hvu huz
      _ ≤ 2 * r_y z := by linarith
  have huz2 : u ∈ ball z.1 (2 * r_y z) :=
    ball_subset_ball (by linarith [hr_y z]) huz
  have hdist := (hlip_y z).dist_le_mul v (hsub_y z ⟨hvz, hvΩ⟩) u (hsub_y z ⟨huz2, hK₀Ω hu⟩)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.le_sup' L_y hz)) (norm_nonneg _))

/-- **Local forward invariance of `ODE.omegaLimitSet` under local Lipschitz continuity**: if `f` is
locally Lipschitz on `Ω`, `p` stays in `Ω` solving $\dot{p} = f(p)$ on `[0, ∞)`, `q ∈ ω(p) ∩ Ω`,
and `γ` is a local forward solution on `[0, T]` inside `Ω` starting at `q`, then `γ t ∈ ω(p)` for
every `t ∈ [0, T]`. -/
theorem omegaLimitSet_mem_of_isLocalForwardODESol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → E} {p γ : ℝ → E} {q : E} {T : ℝ}
    (hf : LocallyLipschitzOn Ω f)
    (hp : ∀ t ≥ 0, p t ∈ Ω ∧ HasDerivWithinAt p (f (p t)) (Set.Ici 0) t)
    (hq : q ∈ ODE.omegaLimitSet p ∩ Ω) (hγ : ODE.IsLocalForwardODESol f Ω q T γ) :
    ∀ t ∈ Set.Icc 0 T, γ t ∈ ODE.omegaLimitSet p := by
  obtain ⟨t_seq, ht0, ht_top, hpt_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hq.1
  let K₀ : Set E := γ '' Icc 0 T
  have hK₀ : IsCompact K₀ := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hK₀_ne : K₀.Nonempty := ⟨q, hγ.apply_zero ▸ ⟨0, ⟨le_rfl, hγ.nonneg⟩, rfl⟩⟩
  have hK₀Ω : K₀ ⊆ Ω := by rintro _ ⟨s, hs, rfl⟩; exact hγ.mem_domain hs
  obtain ⟨r₀, hr₀, L, htube⟩ := exists_tube_lipschitz_of_isCompact hf hK₀ hK₀_ne hK₀Ω
  let M : ℝ := Real.exp ((L : ℝ) * T)
  have hM : 0 < M := Real.exp_pos _
  have hK₀_gron : ∀ k : ℕ, ‖p (t_seq k) - q‖ ≤ r₀ / (2 * M) →
      ∀ s ∈ Icc 0 T, ‖p (t_seq k + s) - γ s‖ ≤ ‖p (t_seq k) - q‖ * Real.exp ((L : ℝ) * s) := by
    intro k hk0
    have hcont : ContinuousOn (fun s ↦ p (t_seq k + s) - γ s) (Icc 0 T) := by
      have hp_cont : ContinuousOn (fun s ↦ p (t_seq k + s)) (Icc 0 T) := fun s hs ↦ by
        have hmaps : MapsTo (fun u : ℝ ↦ t_seq k + u) (Icc 0 T) (Ici 0) :=
          fun u hu ↦ add_nonneg (ht0 k) hu.1
        exact (((hp _ (hmaps hs)).2.scomp s
          ((hasDerivAt_id' s).const_add (t_seq k)).hasDerivWithinAt hmaps).continuousWithinAt)
      exact hp_cont.sub hγ.continuousOn
    have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ p (t_seq k + u) - γ u)
        (f (p (t_seq k + s)) - f (γ s)) (Ici s) s := fun s hs ↦ by
      have hmaps : MapsTo (fun u : ℝ ↦ t_seq k + u) (Ici s) (Ici 0) :=
        fun u hu ↦ add_nonneg (ht0 k) (hs.1.trans hu)
      have hp_d : HasDerivWithinAt (fun u ↦ p (t_seq k + u)) (f (p (t_seq k + s))) (Ici s) s := by
        simpa only [one_smul, Function.comp_def] using ((hp _ (hmaps le_rfl)).2.scomp s
          ((hasDerivAt_id' s).const_add (t_seq k)).hasDerivWithinAt hmaps)
      exact hp_d.sub (hγ.hasDerivWithinAt_Ici hs)
    have hinit : ‖p (t_seq k + 0) - γ 0‖ ≤ ‖p (t_seq k) - q‖ := by
      rw [add_zero, hγ.apply_zero]
    have hno_exit : ∀ s ∈ Icc 0 T, ‖p (t_seq k + s) - γ s‖ < r₀ := by
      let S : Set ℝ := {s ∈ Icc 0 T | r₀ ≤ ‖p (t_seq k + s) - γ s‖}
      have hS_closed : IsClosed S :=
        (continuous_norm.comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Ici
      by_contra hnot
      push Not at hnot
      obtain ⟨s₁, hs₁, hs₁_ge⟩ := hnot
      have hmem : sInf S ∈ S := hS_closed.csInf_mem ⟨s₁, hs₁, hs₁_ge⟩ ⟨0, fun _ hr ↦ hr.1.1⟩
      have hs_pos : 0 < sInf S := lt_of_le_of_ne hmem.1.1 (fun h0 ↦ by
        have h0' : r₀ ≤ ‖p (t_seq k + 0) - γ 0‖ := h0 ▸ hmem.2
        have hexp_ge : (1 : ℝ) ≤ M := Real.one_le_exp (mul_nonneg L.2 hγ.nonneg)
        have : ‖p (t_seq k) - q‖ ≤ r₀ / 2 := hk0.trans (div_le_div_of_nonneg_left hr₀.le
          (by positivity) (by linarith))
        rw [add_zero, hγ.apply_zero] at h0'
        linarith)
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0)
        (hcont.mono (Icc_subset_Icc_right hmem.1.2))
        (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩) hinit
        (fun s hs ↦ by
          have hlt : ‖p (t_seq k + s) - γ s‖ < r₀ := by
            by_contra hge; push Not at hge
            exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
              ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
          simpa only [add_zero] using htube (γ s) ⟨s, ⟨hs.1, hs.2.le.trans hmem.1.2⟩, rfl⟩
            (p (t_seq k + s)) (hp _ (add_nonneg (ht0 k) hs.1)).1 hlt)
        (sInf S) ⟨hs_pos.le, le_rfl⟩
      rw [gronwallBound_ε0, sub_zero] at hgron
      have hle_M : Real.exp ((L : ℝ) * sInf S) ≤ M :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.1.2 L.2)
      have hbd : ‖p (t_seq k + sInf S) - γ (sInf S)‖ ≤ r₀ / 2 := calc
        ‖p (t_seq k + sInf S) - γ (sInf S)‖ ≤ ‖p (t_seq k) - q‖ * Real.exp ((L : ℝ) * sInf S) :=
          hgron
        _ ≤ (r₀ / (2 * M)) * M := mul_le_mul hk0 hle_M (Real.exp_pos _).le
            (div_nonneg hr₀.le (by positivity))
        _ = r₀ / 2 := by field_simp [hM.ne']
      linarith [hmem.2]
    intro s hs
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) hcont hderiv hinit
      (fun u hu ↦ by
        simpa only [add_zero] using htube (γ u) ⟨u, Ico_subset_Icc_self hu, rfl⟩
          (p (t_seq k + u)) (hp _ (add_nonneg (ht0 k) hu.1)).1
          (hno_exit u (Ico_subset_Icc_self hu))) s hs
    simpa only [gronwallBound_ε0, sub_zero] using hgron
  intro t ht
  rw [ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨fun k ↦ t_seq k + t, tendsto_atTop_add_const_right atTop t ht_top, ?_⟩
  rw [Metric.tendsto_atTop] at hpt_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hpt_lim (min (r₀ / (2 * M)) (ε / M)) (lt_min (by positivity) (div_pos hε hM))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hkd := hK k hk
  rw [dist_eq_norm] at hkd ⊢
  have hk0 : ‖p (t_seq k) - q‖ ≤ r₀ / (2 * M) := hkd.le.trans (min_le_left _ _)
  have hgr := hK₀_gron k hk0 t ht
  have hexp_le : Real.exp ((L : ℝ) * t) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.2)
  calc ‖p (t_seq k + t) - γ t‖ ≤ ‖p (t_seq k) - q‖ * Real.exp ((L : ℝ) * t) := hgr
    _ ≤ ‖p (t_seq k) - q‖ * M := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right (hkd.trans_le (min_le_right _ _)) hM
    _ = ε := by field_simp [hM.ne']

/-- **Lyapunov $\omega$-limit zero-dissipation theorem**: if $p$ stays inside $U$ solving
$\dot{p} = f(p)$ on `[0, ∞)` and $V$ is continuously Fréchet differentiable on $U$ with
$V'(x)(f(x)) \le 0$ for all $x \in U$ (with no compactness assumption on $U$), then
$V'(q)(f(q)) = 0$ for every $q \in \omega(p) \cap U$. -/
theorem lyapunov_omegaLimit_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {U : Set E} {p : ℝ → E}
    (hf : ContinuousOn f U) (hV : ∀ x ∈ U, HasFDerivAt V (V' x) x)
    (hV' : ContinuousOn V' U) (hdec : ∀ x ∈ U, V' x (f x) ≤ 0)
    (hp_mem : ∀ t ≥ 0, p t ∈ U)
    (hp_deriv : ∀ t ≥ 0, HasDerivWithinAt p (f (p t)) (Set.Ici 0) t) :
    ∀ q ∈ ODE.omegaLimitSet p ∩ U, V' q (f q) = 0 := by
  intro q ⟨hq_lim, hqU⟩
  have hVp_deriv : ∀ t ≥ 0, HasDerivWithinAt (V ∘ p) (V' (p t) (f (p t))) (Ici 0) t := fun t ht ↦
    (hV (p t) (hp_mem t ht)).comp_hasDerivWithinAt t (hp_deriv t ht)
  have hVp_cont : ContinuousOn (V ∘ p) (Ici 0) := fun t ht ↦
    (hVp_deriv t ht).continuousWithinAt
  have hVp_anti : AntitoneOn (V ∘ p) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hVp_cont
      (fun t ht ↦ (hVp_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hdec (p t) (hp_mem t (interior_subset ht)))
  obtain ⟨t_seq, ht0, ht_top, hpt_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hq_lim
  have hVpt_lim : Tendsto (fun k ↦ V (p (t_seq k))) atTop (𝓝 (V q)) :=
    (hV q hqU).continuousAt.tendsto.comp hpt_lim
  have hVp_lim : Tendsto (V ∘ p) atTop (𝓝 (V q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hVpt_lim ε hε
    refine ⟨t_seq K, fun t ht ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := (ht0 K).trans ht
    have h_upper : V (p t) < V q + ε := by
      have h1 : V (p t) ≤ V (p (t_seq K)) := hVp_anti (ht0 K) ht_nonneg ht
      have h2 := hK K le_rfl
      rw [Real.dist_eq] at h2
      linarith [(abs_lt.mp h2).2]
    have h_lower : V q ≤ V (p t) := by
      refine le_of_tendsto hVpt_lim ?_
      filter_upwards [ht_top.eventually_ge_atTop t] with m hm
      exact hVp_anti ht_nonneg (ht0 m) hm
    rw [Real.dist_eq, abs_lt]
    change -ε < V (p t) - V q ∧ V (p t) - V q < ε
    exact ⟨by linarith, by linarith⟩
  by_contra hne
  have hq_neg : V' q (f q) < 0 := lt_of_le_of_ne (hdec q hqU) hne
  let c : ℝ := -(V' q (f q)) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hVf_cont : ContinuousOn (fun z ↦ V' z (f z)) U := hV'.clm_apply hf
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hVf_cont q hqU) c hc
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp (hf q hqU) 1 zero_lt_one
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let M : ℝ := ‖f q‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := r / (4 * M)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hball_ctrl : ∀ z ∈ U, ‖z - q‖ < r → V' z (f z) ≤ -c ∧ ‖f z‖ ≤ M := fun z hzU hzq ↦ by
    have hd1 : dist z q < r₁ := (dist_eq_norm z q).symm ▸ hzq.trans_le (min_le_left _ _)
    have hd2 : dist z q < r₂ := (dist_eq_norm z q).symm ▸ hzq.trans_le (min_le_right _ _)
    have h1 := hball₁ hzU hd1
    rw [Real.dist_eq] at h1
    have h2 : ‖f z - f q‖ < 1 := (dist_eq_norm (f z) (f q)) ▸ hball₂ hzU hd2
    have hnorm : ‖f z‖ ≤ M := by
      calc ‖f z‖ ≤ ‖f z - f q‖ + ‖f q‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖f q‖ := by linarith
        _ = M := by dsimp [M]; ring
    exact ⟨by dsimp [c] at h1 ⊢; linarith [(abs_lt.mp h1).2], hnorm⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpt_lim (r / 4) (by positivity)
  have hdrop : ∀ k ≥ K, V (p (t_seq k + δ)) - V (p (t_seq k)) ≤ -c * δ := fun k hk ↦ by
    have hp_cont : ContinuousOn p (Icc (t_seq k) (t_seq k + δ)) := fun s hs ↦
      (hp_deriv s ((ht0 k).trans hs.1)).continuousWithinAt.mono
        (fun u hu ↦ (ht0 k).trans hu.1)
    have hstay : ∀ s ∈ Icc (t_seq k) (t_seq k + δ), ‖p s - q‖ < 3 * r / 4 := by
      let S : Set ℝ := {s ∈ Icc (t_seq k) (t_seq k + δ) | 3 * r / 4 ≤ ‖p s - q‖}
      have hS_closed : IsClosed S :=
        ((continuous_norm.comp_continuousOn
          (hp_cont.sub continuousOn_const)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici)
      by_contra hnot
      push Not at hnot
      obtain ⟨s₁, hs₁, hs₁_ge⟩ := hnot
      have hmem : sInf S ∈ S :=
        hS_closed.csInf_mem ⟨s₁, hs₁, hs₁_ge⟩ ⟨t_seq k, fun _ hu ↦ hu.1.1⟩
      have htk_lt : ‖p (t_seq k) - q‖ < r / 4 := by
        simpa [dist_eq_norm] using hK k hk
      have hs_gt : t_seq k < sInf S := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
        have := heq ▸ hmem.2
        linarith
      have hs_Ico : ∀ u ∈ Ico (t_seq k) (sInf S), ‖p u - q‖ < 3 * r / 4 := fun u hu ↦ by
        by_contra hge; push Not at hge
        exact not_le_of_gt hu.2 (csInf_le ⟨t_seq k, fun _ hr ↦ hr.1.1⟩
          ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hge⟩)
      have hs_le : ‖p (sInf S) - q‖ ≤ 3 * r / 4 := by
        have hcont_norm : ContinuousWithinAt (fun u ↦ ‖p u - q‖) (Ico (t_seq k) (sInf S))
            (sInf S) := by
          have hc : ContinuousWithinAt (fun u ↦ p u - q) (Icc (t_seq k) (t_seq k + δ)) (sInf S) :=
            (hp_cont.sub (continuousOn_const (c := q))) (sInf S) hmem.1
          exact (continuous_norm.continuousAt.comp_continuousWithinAt hc).mono
            (fun _ hu ↦ ⟨hu.1, hu.2.le.trans hmem.1.2⟩)
        have : (𝓝[Ico (t_seq k) (sInf S)] (sInf S)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hs_gt]; infer_instance
        exact le_of_tendsto hcont_norm
          (eventually_nhdsWithin_of_forall fun u hu ↦ (hs_Ico u hu).le)
      have hnorm_deriv : ∀ u ∈ Icc (t_seq k) (sInf S), ‖f (p u)‖ ≤ M := fun u hu ↦ by
        have hu0 : 0 ≤ u := (ht0 k).trans hu.1
        have hu_r : ‖p u - q‖ < r := by
          rcases hu.2.eq_or_lt with rfl | hlt
          · linarith
          · linarith [hs_Ico u ⟨hu.1, hlt⟩]
        exact (hball_ctrl (p u) (hp_mem u hu0) hu_r).2
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (t_seq k) (sInf S)) (f := p) (f' := fun u ↦ f (p u))
        (fun u hu ↦ (hp_deriv u ((ht0 k).trans hu.1)).mono
          (fun _ hw ↦ (ht0 k).trans hw.1))
        hnorm_deriv (convex_Icc _ _) (left_mem_Icc.mpr hs_gt.le) (right_mem_Icc.mpr hs_gt.le)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs_gt.le)] at hmvt
      have hMδ : M * (sInf S - t_seq k) ≤ r / 4 := calc
        M * (sInf S - t_seq k) ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith [hmem.1.2]) hM.le
        _ = r / 4 := by dsimp [δ]; field_simp [hM.ne']
      have htri : ‖p (sInf S) - q‖ ≤ ‖p (sInf S) - p (t_seq k)‖ + ‖p (t_seq k) - q‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [hmem.2]
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ V (p s) + c * s) (V' := fun s ↦ V' (p s) (f (p s)) + c) (lam := 0)
      ((hVp_cont.mono (fun _ (hs : _ ∈ Icc (t_seq k) (t_seq k + δ)) ↦ (ht0 k).trans hs.1)).add
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ((hVp_deriv s ((ht0 k).trans hs.1)).mono
        (fun w (hw : w ∈ Ici s) ↦ (ht0 k).trans (hs.1.trans hw))).add
          (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt))
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := (ht0 k).trans hs.1
        have hlt : ‖p s - q‖ < r := by linarith [hstay s (Ico_subset_Icc_self hs)]
        have hctrl := (hball_ctrl (p s) (hp_mem s hs0) hlt).1
        have hctrl' : V' (p s) (f (p s)) + c ≤ 0 := by linarith
        simpa using hctrl')
      ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgr
    linarith
  have hdiff_lim : Tendsto (fun k ↦ V (p (t_seq k + δ)) - V (p (t_seq k))) atTop (𝓝 0) := by
    have h1 := hVp_lim.comp (tendsto_atTop_add_const_right atTop δ ht_top)
    have h2 := hVp_lim.comp ht_top
    simpa only [Function.comp_def, sub_self] using h1.sub h2
  have hle0 : (0 : ℝ) ≤ -c * δ :=
    le_of_tendsto hdiff_lim (eventually_atTop.mpr ⟨K, hdrop⟩)
  nlinarith

/-- Specialization of `lyapunov_omegaLimit_subset` to an open domain `U` and a $C^1$ function
`V` on `U` with `V' = fderiv ℝ V`. -/
theorem lyapunov_omegaLimit_subset_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} {U : Set E} {p : ℝ → E}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hV : ContDiffOn ℝ 1 V U)
    (hdec : ∀ x ∈ U, fderiv ℝ V x (f x) ≤ 0) (hp_mem : ∀ t ≥ 0, p t ∈ U)
    (hp_deriv : ∀ t ≥ 0, HasDerivWithinAt p (f (p t)) (Set.Ici 0) t) :
    ∀ q ∈ ODE.omegaLimitSet p ∩ U, fderiv ℝ V q (f q) = 0 :=
  lyapunov_omegaLimit_subset hf
    (fun _ hx ↦ ((hV.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl) hdec hp_mem hp_deriv

end OmegaLimitLyapunov

/-! ## Section 4: Lotka–Volterra First Integral, Derivative Splitting, and Coercivity -/

section LotkaVolterra

/-- Classical Lotka–Volterra vector field `(x, y) ↦ (a * x - β * x * y, γ * x * y - σ * y)`. -/
def lvField (a β γ σ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (a * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2)

/-- Defining equality for `lvField`. -/
theorem lvField_def (a β γ σ : ℝ) :
    lvField a β γ σ = fun p ↦ (a * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) := rfl

/-- Pointwise evaluation of `lvField`. -/
@[simp, grind =]
theorem lvField_apply (a β γ σ : ℝ) (p : ℝ × ℝ) :
    lvField a β γ σ p = (a * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) := rfl

/-- Smoothness (`C^1`) of `lvField a β γ σ` on `ℝ × ℝ`. -/
theorem contDiff_lvField (a β γ σ : ℝ) : ContDiff ℝ 1 (lvField a β γ σ) :=
  ((contDiff_const.mul contDiff_fst).sub
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).prodMk
    (((contDiff_const.mul contDiff_fst).mul contDiff_snd).sub (contDiff_const.mul contDiff_snd))

/-- Local Lipschitz continuity of `lvField a β γ σ` on any subset `s ⊆ ℝ × ℝ`. -/
theorem locallyLipschitzOn_lvField (a β γ σ : ℝ) (s : Set (ℝ × ℝ)) :
    LocallyLipschitzOn s (lvField a β γ σ) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_lvField a β γ σ).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Residual vector field `(x, y) ↦ (δ - α * x - a * x, 0)` separating the damped
predator-prey field from the Lotka–Volterra field `lvField a β γ σ`. -/
def lvResidualField (α δ a : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p ↦ (δ - α * p.1 - a * p.1, 0)

/-- Defining equality for `lvResidualField`. -/
theorem lvResidualField_def (α δ a : ℝ) :
    lvResidualField α δ a = fun p ↦ (δ - α * p.1 - a * p.1, 0) := rfl

/-- Pointwise evaluation of `lvResidualField`. -/
@[simp, grind =]
theorem lvResidualField_apply (α δ a : ℝ) (p : ℝ × ℝ) :
    lvResidualField α δ a p = (δ - α * p.1 - a * p.1, 0) := rfl

/-- Exact vector-field splitting of the damped predator-prey right-hand side into
`lvField a β γ σ + lvResidualField α δ a`. -/
theorem dampedPP_eq_lv_add_residual (α β γ δ σ a : ℝ) (p : ℝ × ℝ) :
    (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) =
      lvField a β γ σ p + lvResidualField α δ a p := by
  ext <;> simp

/-- Lotka–Volterra first-integral Lyapunov ansatz
`V(x, y) = γ * x - σ * log x + β * y - a * log y` on the open first quadrant. -/
noncomputable def lvLyapunov (β γ σ a : ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ γ * p.1 - σ * Real.log p.1 + β * p.2 - a * Real.log p.2

/-- Defining equality for `lvLyapunov`. -/
theorem lvLyapunov_def (β γ σ a : ℝ) :
    lvLyapunov β γ σ a = fun p ↦ γ * p.1 - σ * Real.log p.1 + β * p.2 - a * Real.log p.2 := rfl

/-- Pointwise evaluation of `lvLyapunov`. -/
@[simp, grind =]
theorem lvLyapunov_apply (β γ σ a : ℝ) (p : ℝ × ℝ) :
    lvLyapunov β γ σ a p = γ * p.1 - σ * Real.log p.1 + β * p.2 - a * Real.log p.2 := rfl

/-- Exact Fréchet derivative of `lvLyapunov β γ σ a` at every point `(x, y)` with `x > 0`
and `y > 0`. -/
theorem hasFDerivAt_lvLyapunov (β γ σ a : ℝ) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    HasFDerivAt (lvLyapunov β γ σ a)
      ((γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β - a / p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hlogx : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.1)
      ((p.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_log hx.ne').hasFDerivAt.comp p hf).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [mul_comm]
  have hlogy : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.2)
      ((p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_log hy.ne').hasFDerivAt.comp p hg).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [mul_comm]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ * q.1 - σ * Real.log q.1)
      ((γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((hf.const_mul γ).sub (hlogx.const_mul σ)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [div_eq_mul_inv]; ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ β * q.2 - a * Real.log q.2)
      ((β - a / p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hg.const_mul β).sub (hlogy.const_mul a)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [div_eq_mul_inv]; ring
  refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  change γ * q.1 - σ * Real.log q.1 + β * q.2 - a * Real.log q.2 =
    (γ * q.1 - σ * Real.log q.1) + (β * q.2 - a * Real.log q.2)
  ring

/-- Formula for `fderiv ℝ (lvLyapunov β γ σ a) p` on the open first quadrant `0 < p.1 ∧ 0 < p.2`. -/
theorem fderiv_lvLyapunov (β γ σ a : ℝ) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    fderiv ℝ (lvLyapunov β γ σ a) p =
      (γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β - a / p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_lvLyapunov β γ σ a hx hy).fderiv

/-- Continuity of `lvLyapunov β γ σ a` on the open first quadrant
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
theorem continuousOn_lvLyapunov (β γ σ a : ℝ) :
    ContinuousOn (lvLyapunov β γ σ a) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  fun _ hp ↦ (hasFDerivAt_lvLyapunov β γ σ a hp.1 hp.2).continuousAt.continuousWithinAt

/-- Continuity of `fderiv ℝ (lvLyapunov β γ σ a)` on the open first quadrant. -/
theorem continuousOn_fderiv_lvLyapunov (β γ σ a : ℝ) :
    ContinuousOn (fderiv ℝ (lvLyapunov β γ σ a)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β - a / p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ γ - σ / p.1) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      continuousOn_const.sub
        (continuousOn_const.div continuous_fst.continuousOn fun _ hp ↦ hp.1.ne')
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ β - a / p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      continuousOn_const.sub
        (continuousOn_const.div continuous_snd.continuousOn fun _ hp ↦ hp.2.ne')
    exact (h1.smul continuousOn_const).add (h2.smul continuousOn_const)
  exact hcont.congr fun _ hp ↦ fderiv_lvLyapunov β γ σ a hp.1 hp.2

/-- First-integral annihilation: at every point in the open first quadrant, the Fréchet derivative
of `lvLyapunov β γ σ a` applied to `lvField a β γ σ p` is zero. -/
theorem lvLyapunov_fderiv_lvField_eq_zero (a β γ σ : ℝ) {p : ℝ × ℝ}
    (hx : 0 < p.1) (hy : 0 < p.2) :
    fderiv ℝ (lvLyapunov β γ σ a) p (lvField a β γ σ p) = 0 := by
  rw [fderiv_lvLyapunov β γ σ a hx hy]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, lvField_apply]
  field_simp [hx.ne', hy.ne']
  ring

/-- Constancy of `lvLyapunov β γ σ a` along any global forward trajectory of `lvField a β γ σ`
in the open first quadrant `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
theorem lvLyapunov_eq_const_along_lvField {a β γ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (lvField a β γ σ) {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} p₀ p) :
    ∀ t ≥ 0, lvLyapunov β γ σ a (p t) = lvLyapunov β γ σ a p₀ := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (lvLyapunov β γ σ a ∘ p) 0 (Ici 0) t := fun t ht ↦ by
    have hmem := hp.mem_domain ht
    have hf := (hasFDerivAt_lvLyapunov β γ σ a hmem.1 hmem.2).comp_hasDerivWithinAt t
      (hp.hasDerivWithinAt ht)
    rwa [← (hasFDerivAt_lvLyapunov β γ σ a hmem.1 hmem.2).fderiv,
      lvLyapunov_fderiv_lvField_eq_zero a β γ σ hmem.1 hmem.2] at hf
  have hcont : ContinuousOn (lvLyapunov β γ σ a ∘ p) (Ici 0) := fun t ht ↦
    (hd t ht).continuousWithinAt
  have hanti : AntitoneOn (lvLyapunov β γ σ a ∘ p) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono : AntitoneOn (fun t ↦ -(lvLyapunov β γ σ a (p t))) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont.neg
      (fun t ht ↦ by
        have hneg := ((hd t (interior_subset ht)).mono interior_subset).neg
        change HasDerivWithinAt (-(lvLyapunov β γ σ a ∘ p)) 0 (interior (Ici 0)) t
        simpa only [neg_zero] using hneg)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have hle : lvLyapunov β γ σ a (p t) ≤ lvLyapunov β γ σ a (p 0) := hanti le_rfl ht ht
  have hge : -(lvLyapunov β γ σ a (p t)) ≤ -(lvLyapunov β γ σ a (p 0)) := hmono le_rfl ht ht
  rw [hp.apply_zero] at hle hge
  linarith

/-- General derivative formula for the Lotka–Volterra Lyapunov ansatz `lvLyapunov β γ σ a`
along the damped predator-prey vector field `(δ - α x - β x y, γ x y - σ y)` in the open
first quadrant when `γ ≠ 0` and `a + α ≠ 0`. -/
theorem lvLyapunov_fderiv_dampedPP_general {α β γ δ σ a : ℝ}
    (hγ : γ ≠ 0) (haα : a + α ≠ 0) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    fderiv ℝ (lvLyapunov β γ σ a) p (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) =
      -(γ * (a + α) / p.1) * (p.1 - σ / γ) * (p.1 - δ / (a + α)) := by
  rw [dampedPP_eq_lv_add_residual α β γ δ σ a p, map_add,
    lvLyapunov_fderiv_lvField_eq_zero a β γ σ hx hy, zero_add,
    fderiv_lvLyapunov β γ σ a hx hy]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, lvResidualField_apply]
  field_simp [hx.ne', hγ, haα]
  ring

/-- Specializing `a = γ * δ / σ - α`, the derivative of `lvLyapunov β γ σ a` along the damped
predator-prey field simplifies to `-(γ ^ 2 * δ / (σ * x)) * (x - σ / γ) ^ 2`. -/
theorem lvLyapunov_fderiv_dampedPP {α β γ δ σ : ℝ} (hγ : γ ≠ 0) (hσ : 0 < σ)
    {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    fderiv ℝ (lvLyapunov β γ σ (γ * δ / σ - α)) p
        (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) =
      -(γ ^ 2 * δ / (σ * p.1)) * (p.1 - σ / γ) ^ 2 := by
  rw [dampedPP_eq_lv_add_residual α β γ δ σ (γ * δ / σ - α) p, map_add,
    lvLyapunov_fderiv_lvField_eq_zero (γ * δ / σ - α) β γ σ hx hy, zero_add,
    fderiv_lvLyapunov β γ σ (γ * δ / σ - α) hx hy]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, lvResidualField_apply]
  field_simp [hx.ne', hγ, hσ.ne']
  ring

/-- Nonpositivity of the damped predator-prey Lyapunov derivative on the open first quadrant
when `γ ≠ 0`, `0 ≤ δ`, and `0 < σ`. -/
theorem lvLyapunov_fderiv_dampedPP_nonpos {α β γ δ σ : ℝ} (hγ : γ ≠ 0) (hδ : 0 ≤ δ) (hσ : 0 < σ)
    {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    fderiv ℝ (lvLyapunov β γ σ (γ * δ / σ - α)) p
        (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) ≤ 0 := by
  rw [lvLyapunov_fderiv_dampedPP hγ hσ hx hy]
  have h1 : 0 ≤ γ ^ 2 * δ / (σ * p.1) := by positivity
  have h2 : 0 ≤ (p.1 - σ / γ) ^ 2 := sq_nonneg _
  nlinarith

/-! ### 1D Convexity and Coercivity for `c * u - d * Real.log u` -/

/-- Global lower bound for `u ↦ c * u - d * Real.log u` on `(0, ∞)` when `0 < c` and `0 < d`:
its minimum `d * (1 - Real.log (d / c))` is attained at `u = d / c`. -/
theorem linearSubLogMin_le {c d u : ℝ} (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) :
    d * (1 - Real.log (d / c)) ≤ c * u - d * Real.log u := by
  have hratio : 0 < c * u / d := by positivity
  have hexp := Real.add_one_le_exp (Real.log (c * u / d))
  rw [Real.exp_log hratio] at hexp
  have hlog : Real.log (c * u / d) = Real.log u - Real.log (d / c) := by
    rw [show c * u / d = u / (d / c) by field_simp [hc.ne', hd.ne'],
      Real.log_div hu.ne' (div_pos hd hc).ne']
  rw [hlog] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp hd.le
  rw [show d * (c * u / d) = c * u by field_simp [hd.ne']] at hmul
  linarith

/-- Strict inequality `d * (1 - Real.log (d / c)) < c * u - d * Real.log u` for `u > 0`
whenever `u ≠ d / c`. -/
theorem linearSubLogMin_lt_of_ne {c d u : ℝ} (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hne : u ≠ d / c) :
    d * (1 - Real.log (d / c)) < c * u - d * Real.log u := by
  have hratio : 0 < c * u / d := by positivity
  have hne1 : c * u / d ≠ 1 := fun h1 ↦ hne <| by
    have : c * u = d := by field_simp [hd.ne'] at h1; linarith
    field_simp [hc.ne']; linarith
  have hlog_ne0 : Real.log (c * u / d) ≠ 0 :=
    fun hz ↦ hne1 ((Real.log_eq_zero.mp hz).elim (fun h ↦ by linarith)
      (fun h ↦ (id h).elim (fun h0 ↦ h0) (fun hm ↦ by linarith)))
  have hexp := Real.add_one_lt_exp hlog_ne0
  rw [Real.exp_log hratio] at hexp
  have hlog : Real.log (c * u / d) = Real.log u - Real.log (d / c) := by
    rw [show c * u / d = u / (d / c) by field_simp [hc.ne', hd.ne'],
      Real.log_div hu.ne' (div_pos hd hc).ne']
  rw [hlog] at hexp
  have hmul := mul_lt_mul_of_pos_left hexp hd
  rw [show d * (c * u / d) = c * u by field_simp [hd.ne']] at hmul
  linarith

/-- Characterization of the unique global minimizer `u = d / c` of `u ↦ c * u - d * Real.log u`
on `(0, ∞)`. -/
theorem linearSubLogMin_eq_iff {c d u : ℝ} (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) :
    c * u - d * Real.log u = d * (1 - Real.log (d / c)) ↔ u = d / c := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact absurd heq (linearSubLogMin_lt_of_ne hc hd hu hne).ne'
  · rw [h, show c * (d / c) = d by field_simp [hc.ne']]; ring

private lemma hasDerivAt_linearSubLog (c d : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c * x - d * Real.log x) (c - d / u) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ c * x) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  have hd2 : HasDerivAt (fun x : ℝ ↦ d * Real.log x) (d / u) u := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu).const_mul d
  exact hd1.sub hd2

/-- `u ↦ c * u - d * Real.log u` is strictly decreasing on `(0, d / c]`. -/
theorem linearSubLog_strictAntiOn {c d : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun u : ℝ ↦ c * u - d * Real.log u) (Set.Ioc 0 (d / c)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (d / c))
  · intro u hu
    exact (hasDerivAt_linearSubLog c d hu.1.ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    exact (hasDerivAt_linearSubLog c d hu.1.ne').hasDerivWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    have hcu : c * u < d := (lt_div_iff₀' hc).mp hu.2
    have hdu : c < d / u := (lt_div_iff₀ hu.1).mpr hcu
    linarith

/-- `u ↦ c * u - d * Real.log u` is strictly increasing on `[d / c, ∞)`. -/
theorem linearSubLog_strictMonoOn {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (fun u : ℝ ↦ c * u - d * Real.log u) (Set.Ici (d / c)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (d / c))
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hd hc) hu
    exact (hasDerivAt_linearSubLog c d hu_pos.ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := (div_pos hd hc).trans hu
    exact (hasDerivAt_linearSubLog c d hu_pos.ne').hasDerivWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := (div_pos hd hc).trans hu
    have hdu : d < c * u := (div_lt_iff₀' hc).mp hu
    have hdc : d / u < c := (div_lt_iff₀ hu_pos).mpr hdu
    linarith

/-- Coercivity / compact box bound for 1D sublevels `{u > 0 | c * u - d * Real.log u ≤ M}`
when `0 < c` and `0 < d`. -/
theorem exists_compactBox_of_linearSubLog_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (M : ℝ) :
    ∃ umin umax : ℝ, 0 < umin ∧ umin ≤ umax ∧
      ∀ u > 0, c * u - d * Real.log u ≤ M → u ∈ Set.Icc umin umax := by
  let m : ℝ := d * (1 - Real.log (d / (c / 2)))
  let umin : ℝ := min (Real.exp (-M / d)) (d / c)
  let umax : ℝ := max (d / c) ((M - m) / (c / 2)) + 1
  refine ⟨umin, umax, lt_min (Real.exp_pos _) (div_pos hd hc), ?_, fun u hu hle ↦ ⟨?_, ?_⟩⟩
  · have hle_max : d / c ≤ max (d / c) ((M - m) / (c / 2)) := le_max_left _ _
    have hmin_le : umin ≤ d / c := min_le_right _ _
    change umin ≤ max (d / c) ((M - m) / (c / 2)) + 1
    linarith
  · have hcu : 0 < c * u := mul_pos hc hu
    have hlog_ge : -M / d ≤ Real.log u := by
      rw [div_le_iff₀ hd]
      linarith
    have hexp_le : Real.exp (-M / d) ≤ u := by
      simpa only [Real.exp_log hu] using Real.exp_le_exp.mpr hlog_ge
    exact (min_le_left _ _).trans hexp_le
  · have hm_le := linearSubLogMin_le (half_pos hc) hd hu
    have hcu : (c / 2) * u ≤ M - m := by
      dsimp [m] at hm_le ⊢
      linarith
    have hu_le : u ≤ (M - m) / (c / 2) := (le_div_iff₀' (half_pos hc)).mpr hcu
    have hle_max : (M - m) / (c / 2) ≤ max (d / c) ((M - m) / (c / 2)) := le_max_right _ _
    change u ≤ max (d / c) ((M - m) / (c / 2)) + 1
    linarith

/-! ### Sublevel Compactness for `lvLyapunov` and `extinctLyapunov` -/

/-- Sublevel compactness of `lvLyapunov β γ σ a` in the open first quadrant `{0 < x ∧ 0 < y}`
for `β, γ, σ, a > 0`. -/
theorem isCompact_lvLyapunov_sublevel {β γ σ a : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (ha : 0 < a) (C : ℝ) :
    IsCompact {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov β γ σ a p ≤ C} := by
  let mx : ℝ := σ * (1 - Real.log (σ / γ))
  let my : ℝ := a * (1 - Real.log (a / β))
  obtain ⟨xmin, xmax, hxmin, hxle, hbox_x⟩ := exists_compactBox_of_linearSubLog_le hγ hσ (C - my)
  obtain ⟨ymin, ymax, hymin, hyle, hbox_y⟩ := exists_compactBox_of_linearSubLog_le hβ ha (C - mx)
  let K : Set (ℝ × ℝ) := Icc xmin xmax ×ˢ Icc ymin ymax
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_pos : K ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := fun p hp ↦
    ⟨lt_of_lt_of_le hxmin hp.1.1, lt_of_lt_of_le hymin hp.2.1⟩
  have hS_sub : {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov β γ σ a p ≤ C} ⊆ K := by
    rintro p ⟨⟨hx, hy⟩, hpC⟩
    have hmx := linearSubLogMin_le hγ hσ hx
    have hmy := linearSubLogMin_le hβ ha hy
    have hsum : (γ * p.1 - σ * Real.log p.1) + (β * p.2 - a * Real.log p.2) ≤ C := by
      simpa only [lvLyapunov_apply, add_sub_assoc] using hpC
    exact ⟨hbox_x p.1 hx (by dsimp [my] at hmy ⊢; linarith),
      hbox_y p.2 hy (by dsimp [mx] at hmx ⊢; linarith)⟩
  have hS_eq : {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov β γ σ a p ≤ C} =
      {p ∈ K | lvLyapunov β γ σ a p ≤ C} := by
    ext p
    refine ⟨fun hp ↦ ⟨hS_sub hp, hp.2⟩, fun ⟨hpK, hpC⟩ ↦ ⟨hK_pos hpK, hpC⟩⟩
  rw [hS_eq]
  have hclosed : IsClosed {p ∈ K | lvLyapunov β γ σ a p ≤ C} :=
    ((continuousOn_lvLyapunov β γ σ a).mono hK_pos).preimage_isClosed_of_isClosed
      hK_comp.isClosed isClosed_Iic
  exact hK_comp.of_isClosed_subset hclosed (fun _ hp ↦ hp.1)

/-- Extinction-regime Lyapunov function `V(x, y) = γ * x - b * Real.log x + β * y` used for
the predator-extinction bifurcation (`γ * δ ≤ α * σ`). -/
noncomputable def extinctLyapunov (β γ b : ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ γ * p.1 - b * Real.log p.1 + β * p.2

/-- Defining equality for `extinctLyapunov`. -/
theorem extinctLyapunov_def (β γ b : ℝ) :
    extinctLyapunov β γ b = fun p ↦ γ * p.1 - b * Real.log p.1 + β * p.2 := rfl

/-- Pointwise evaluation of `extinctLyapunov`. -/
@[simp, grind =]
theorem extinctLyapunov_apply (β γ b : ℝ) (p : ℝ × ℝ) :
    extinctLyapunov β γ b p = γ * p.1 - b * Real.log p.1 + β * p.2 := rfl

/-- Exact Fréchet derivative of `extinctLyapunov β γ b` at any point `(x, y)` with `x > 0`. -/
theorem hasFDerivAt_extinctLyapunov (β γ b : ℝ) {p : ℝ × ℝ} (hx : 0 < p.1) :
    HasFDerivAt (extinctLyapunov β γ b)
      ((γ - b / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        β • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hlogx : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.1)
      ((p.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_log hx.ne').hasFDerivAt.comp p hf).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [mul_comm]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ * q.1 - b * Real.log q.1)
      ((γ - b / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((hf.const_mul γ).sub (hlogx.const_mul b)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp [div_eq_mul_inv]; ring
  exact h1.add (hg.const_mul β)

/-- Formula for `fderiv ℝ (extinctLyapunov β γ b) p` on the right half-plane `0 < p.1`. -/
theorem fderiv_extinctLyapunov (β γ b : ℝ) {p : ℝ × ℝ} (hx : 0 < p.1) :
    fderiv ℝ (extinctLyapunov β γ b) p =
      (γ - b / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        β • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_extinctLyapunov β γ b hx).fderiv

/-- Continuity of `extinctLyapunov β γ b` on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem continuousOn_extinctLyapunov (β γ b : ℝ) :
    ContinuousOn (extinctLyapunov β γ b) {p : ℝ × ℝ | 0 < p.1} :=
  fun _ hp ↦ (hasFDerivAt_extinctLyapunov β γ b hp).continuousAt.continuousWithinAt

/-- First-integral annihilation for the extinction-regime Lyapunov function: at every point in
the right half-plane `0 < x`, the Fréchet derivative of `extinctLyapunov β γ b` applied to the
degenerate Lotka–Volterra field `lvField 0 β γ b p` (`a = 0`, `σ = b`) is zero. -/
theorem extinctLyapunov_fderiv_lvField_eq_zero (β γ b : ℝ) {p : ℝ × ℝ} (hx : 0 < p.1) :
    fderiv ℝ (extinctLyapunov β γ b) p (lvField 0 β γ b p) = 0 := by
  rw [fderiv_extinctLyapunov β γ b hx]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, lvField_apply]
  field_simp [hx.ne']
  ring

/-- Constancy of `extinctLyapunov β γ b` along any global forward trajectory of the degenerate
Lotka–Volterra field `lvField 0 β γ b` (`a = 0`, `σ = b`) in the right half-plane
`{q : ℝ × ℝ | 0 < q.1}`. -/
theorem extinctLyapunov_eq_const_along_lvField {β γ b : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (lvField 0 β γ b) {q : ℝ × ℝ | 0 < q.1} p₀ p) :
    ∀ t ≥ 0, extinctLyapunov β γ b (p t) = extinctLyapunov β γ b p₀ := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (extinctLyapunov β γ b ∘ p) 0 (Ici 0) t := fun t ht ↦ by
    have hmem : 0 < (p t).1 := hp.mem_domain ht
    have hf := (hasFDerivAt_extinctLyapunov β γ b hmem).comp_hasDerivWithinAt t
      (hp.hasDerivWithinAt ht)
    rwa [← (hasFDerivAt_extinctLyapunov β γ b hmem).fderiv,
      extinctLyapunov_fderiv_lvField_eq_zero β γ b hmem] at hf
  have hcont : ContinuousOn (extinctLyapunov β γ b ∘ p) (Ici 0) := fun t ht ↦
    (hd t ht).continuousWithinAt
  have hanti : AntitoneOn (extinctLyapunov β γ b ∘ p) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono : AntitoneOn (fun t ↦ -(extinctLyapunov β γ b (p t))) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont.neg
      (fun t ht ↦ by
        have hneg := ((hd t (interior_subset ht)).mono interior_subset).neg
        change HasDerivWithinAt (-(extinctLyapunov β γ b ∘ p)) 0 (interior (Ici 0)) t
        simpa only [neg_zero] using hneg)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have hle : extinctLyapunov β γ b (p t) ≤ extinctLyapunov β γ b (p 0) := hanti le_rfl ht ht
  have hge : -(extinctLyapunov β γ b (p t)) ≤ -(extinctLyapunov β γ b (p 0)) := hmono le_rfl ht ht
  rw [hp.apply_zero] at hle hge
  linarith

/-- Derivative of `extinctLyapunov β γ (δ / α * γ)` along the damped predator-prey vector
field in the right half-plane `0 < x` when `α ≠ 0`. -/
theorem extinctLyapunov_fderiv_dampedPP {α β γ δ σ : ℝ} (hα : α ≠ 0)
    {p : ℝ × ℝ} (hx : 0 < p.1) :
    fderiv ℝ (extinctLyapunov β γ (δ / α * γ)) p
        (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) =
      -(α * γ / p.1) * (p.1 - δ / α) ^ 2 - β * (σ - δ * γ / α) * p.2 := by
  rw [fderiv_extinctLyapunov β γ (δ / α * γ) hx]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul]
  field_simp [hx.ne', hα]
  ring

/-- Nonpositivity of the extinction-regime Lyapunov derivative on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}`
when `0 < α`, `0 ≤ β`, `0 ≤ γ`, and `γ * δ ≤ α * σ`. -/
theorem extinctLyapunov_fderiv_dampedPP_nonpos {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsub : γ * δ ≤ α * σ)
    {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 ≤ p.2) :
    fderiv ℝ (extinctLyapunov β γ (δ / α * γ)) p
        (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) ≤ 0 := by
  rw [extinctLyapunov_fderiv_dampedPP hα.ne' hx]
  have h1 : 0 ≤ α * γ / p.1 * (p.1 - δ / α) ^ 2 := by positivity
  have h2 : 0 ≤ σ - δ * γ / α := by
    rw [sub_nonneg, div_le_iff₀ hα]; linarith
  have h3 : 0 ≤ β * (σ - δ * γ / α) * p.2 := by positivity
  linarith

/-- Sublevel compactness of `extinctLyapunov β γ b` on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}` for
`0 < β`, `0 < γ`, and `0 < b`. -/
theorem isCompact_extinctLyapunov_sublevel {β γ b : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hb : 0 < b) (C : ℝ) :
    IsCompact {p : ℝ × ℝ | (0 < p.1 ∧ 0 ≤ p.2) ∧ extinctLyapunov β γ b p ≤ C} := by
  let mx : ℝ := b * (1 - Real.log (b / γ))
  obtain ⟨xmin, xmax, hxmin, _, hbox_x⟩ := exists_compactBox_of_linearSubLog_le hγ hb C
  let ymax : ℝ := max 0 ((C - mx) / β) + 1
  let K : Set (ℝ × ℝ) := Icc xmin xmax ×ˢ Icc 0 ymax
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_dom : K ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} := fun p hp ↦
    ⟨lt_of_lt_of_le hxmin hp.1.1, hp.2.1⟩
  have hS_sub : {p : ℝ × ℝ | (0 < p.1 ∧ 0 ≤ p.2) ∧ extinctLyapunov β γ b p ≤ C} ⊆ K := by
    rintro p ⟨⟨hx, hy⟩, hpC⟩
    have hx_le : γ * p.1 - b * Real.log p.1 ≤ C := by
      have : 0 ≤ β * p.2 := mul_nonneg hβ.le hy
      dsimp [extinctLyapunov] at hpC
      linarith
    have hmx := linearSubLogMin_le hγ hb hx
    have hy_le : p.2 ≤ (C - mx) / β := by
      rw [le_div_iff₀ hβ]
      dsimp [extinctLyapunov] at hpC
      dsimp [mx] at hmx ⊢
      linarith
    exact ⟨hbox_x p.1 hx hx_le, hy, hy_le.trans (by linarith [le_max_right 0 ((C - mx) / β)])⟩
  have hS_eq : {p : ℝ × ℝ | (0 < p.1 ∧ 0 ≤ p.2) ∧ extinctLyapunov β γ b p ≤ C} =
      {p ∈ K | extinctLyapunov β γ b p ≤ C} := by
    ext p
    refine ⟨fun hp ↦ ⟨hS_sub hp, hp.2⟩, fun ⟨hpK, hpC⟩ ↦ ⟨hK_dom hpK, hpC⟩⟩
  rw [hS_eq]
  have hclosed : IsClosed {p ∈ K | extinctLyapunov β γ b p ≤ C} :=
    ((continuousOn_extinctLyapunov β γ b).mono fun _ hp ↦
      (hK_dom hp).1).preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Iic
  exact hK_comp.of_isClosed_subset hclosed (fun _ hp ↦ hp.1)

end LotkaVolterra

/-! ## Concrete Witnesses -/

section Witnesses

/-- Concrete damped harmonic oscillator witness (`a = 1`, `b = 1`): `(0, 0)` is globally
asymptotically stable in `Set.univ`, and the unique trajectory from `(1, 0)` stays in the
energy sublevel `{p | harmonicEnergy 1 p ≤ 1}` and converges to `(0, 0)`. -/
theorem harmonicOsc_damped_witness :
    ODE.IsGloballyAsymptoticallyStableIn (harmonicOscField 1 1) univ (0, 0) ∧
      ∃ p : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (harmonicOscField 1 1) univ (1, 0) p ∧
        (∀ t ≥ 0, harmonicEnergy 1 (p t) ≤ 1) ∧ Tendsto p atTop (𝓝 (0, 0)) := by
  have hgas := harmonicOsc_isGloballyAsymptoticallyStableIn zero_lt_one zero_lt_one
  obtain ⟨p, hp, _⟩ := existsUnique_globalForwardODESol_harmonicOsc 1 1 (1, 0)
  have hinv := harmonicOsc_isPositivelyInvariant_sublevel zero_le_one 1 1 p
    (by rw [hp.apply_zero]; exact hp) (by rw [hp.apply_zero]; simp [harmonicEnergy_apply])
  refine ⟨hgas, p, hp, hinv, hgas.2.2 p (by rw [hp.apply_zero]; exact hp) (mem_univ _)⟩

/-- Concrete undamped harmonic oscillator witness (`a = 0`, `b = 2`): the unique trajectory from
`(1, 0)` conserves `harmonicEnergy 2 (p t) = 1` for all `t ≥ 0` and therefore does not converge
to `(0, 0)`. -/
theorem harmonicOsc_undamped_witness :
    ∃ p : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (harmonicOscField 0 2) univ (1, 0) p ∧
      (∀ t ≥ 0, harmonicEnergy 2 (p t) = 1) ∧ ¬ Tendsto p atTop (𝓝 (0, 0)) := by
  obtain ⟨p, hp, _⟩ := existsUnique_globalForwardODESol_harmonicOsc 0 2 (1, 0)
  have hconst := harmonicEnergy_eq_const_of_undamped hp
  have heq1 : ∀ t ≥ 0, harmonicEnergy 2 (p t) = 1 := fun t ht ↦ by
    simpa [harmonicEnergy_apply] using hconst t ht
  refine ⟨p, hp, heq1, fun hlim ↦ ?_⟩
  have hlimE : Tendsto (fun t ↦ harmonicEnergy 2 (p t)) atTop (𝓝 (harmonicEnergy 2 (0, 0))) :=
    (continuous_harmonicEnergy 2).continuousAt.tendsto.comp hlim
  have h0 : Tendsto (fun t ↦ harmonicEnergy 2 (p t)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq1 t ht).symm)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h0 (by simpa [harmonicEnergy_apply] using hlimE)
  norm_num at h10

/-- Explicit Lotka–Volterra first integral and damped predator-prey Lyapunov witness (`α = 1`,
`β = 1`, `γ = 1`, `δ = 2`, `σ = 1`, `a = 1`): at `(2, 1)`, `lvLyapunov` annihilates `lvField`,
has strictly negative derivative `-1` along the damped predator-prey field, and has a nonempty
compact sublevel `{p | 0 < p.1 ∧ 0 < p.2 ∧ lvLyapunov 1 1 1 1 p ≤ 4}`. -/
theorem lv_first_integral_and_damping_witness :
    fderiv ℝ (lvLyapunov 1 1 1 1) (2, 1) (lvField 1 1 1 1 (2, 1)) = 0 ∧
      fderiv ℝ (lvLyapunov 1 1 1 1) (2, 1) (2 - 1 * 2 - 1 * 2 * 1, 1 * 2 * 1 - 1 * 1) = -1 ∧
      IsCompact {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov 1 1 1 1 p ≤ 4} ∧
      ((1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov 1 1 1 1 p ≤ 4} := by
  have hlv := lvLyapunov_fderiv_lvField_eq_zero 1 1 1 1 (p := (2, 1)) zero_lt_two zero_lt_one
  have hd := lvLyapunov_fderiv_dampedPP (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_ne_zero zero_lt_one (p := (2, 1)) zero_lt_two zero_lt_one
  have ha : (1 : ℝ) * 2 / 1 - 1 = 1 := by norm_num
  rw [ha] at hd
  have hd_val : fderiv ℝ (lvLyapunov 1 1 1 1) (2, 1)
      (2 - 1 * 2 - 1 * 2 * 1, 1 * 2 * 1 - 1 * 1) = -1 := by
    rw [hd]; norm_num
  have hcomp := isCompact_lvLyapunov_sublevel (β := 1) (γ := 1) (σ := 1) (a := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one 4
  have hmem : ((1 : ℝ), (1 : ℝ)) ∈
      {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ lvLyapunov 1 1 1 1 p ≤ 4} := by
    simp [lvLyapunov_apply]; norm_num
  exact ⟨hlv, hd_val, hcomp, hmem⟩

end Witnesses

end Papers.arxiv_2206_09561

end
