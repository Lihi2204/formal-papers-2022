module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen,
   Jann-Long Chern, "Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
   Time-Dependent Models", arXiv:2209.02880 (v1), https://arxiv.org/abs/2209.02880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic SAIVRD Epidemic Model (`arXiv:2209.02880`)

Formalization of the six-compartment deterministic SAIVRD differential equation system
(`\label{eq:1}`), global forward existence and uniqueness, positive invariance of the living-
population region (`\label{thm2.1}`), and exact closed-form witnesses from Section 2 of
Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, and Jann-Long Chern, *"Data Forecasts of the
Epidemic COVID-19 by Deterministic and Stochastic Time-Dependent Models"*
(`arXiv:2209.02880v1`, CC BY 4.0), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.02880».saivrdInvariantSet` — positively invariant region
  `\Omega \subseteq \mathbb{R}^6`.
- `Papers.«arxiv-2209.02880».IsSAIVRDSolution` — six-compartment SAIVRD ODE solution predicate.
- `Papers.«arxiv-2209.02880».saivrd_hasDerivAt_total` &
  `Papers.«arxiv-2209.02880».saivrd_hasDerivAt_living` — derivatives of the total and living
  populations along any SAIVRD trajectory.
- `Papers.«arxiv-2209.02880».saivrd_living_population_le`,
  `Papers.«arxiv-2209.02880».saivrd_positively_invariant`, &
  `Papers.«arxiv-2209.02880».saivrd_A_lower_bound` — positive invariance of the living-
  population bound `[0, B / \mu + N_0]`, strict positivity and exponential lower bounds of
  `S(t)` and `A(t)`, and non-negativity of `I(t), V(t), R(t), D(t)` (`\label{thm2.1}`).
- `Papers.«arxiv-2209.02880».saivrd_positively_invariant_of_rho_zero` — exact invariance of
  `\Omega` when `\rho = 0`.
- `Papers.«arxiv-2209.02880».exists_saivrdReducedSolution`,
  `Papers.«arxiv-2209.02880».exists_saivrdSolution`, &
  `Papers.«arxiv-2209.02880».saivrdSolution_eqOn` — global forward existence and uniqueness of
  SAIVRD solutions on `[0, \infty)`.
- `Papers.«arxiv-2209.02880».exists_saivrdSolution_witness` — closed-form strictly-positive-
  parameter non-vacuity witness.
- `Papers.«arxiv-2209.02880».erratum_total_population_deriv_counterexample`,
  `Papers.«arxiv-2209.02880».erratum_thm2_1_invariantSet_counterexample`, &
  `Papers.«arxiv-2209.02880».thm2_1_not_invariantSet` — counterexamples and disproof refuting
  `N'(t) = B - \mu N(t)` and `N(t) \le B / \mu + N_0` in `\label{thm2.1}` when `\rho > 0`.

## Source correspondence

- Section 2 (`\label{secder}`): ODE system (`\label{eq:1}`) and invariant region
  (`\label{thm2.1}`). Equilibrium and stability theorems (`\label{char}`, `\label{r0}`,
  `\label{thm3.1}`, `\label{thm3.3}`) are formalized in
  `Papers.«arxiv-2209.02880».DeterministicStability`.
-/

public section

namespace Papers.arxiv_2209_02880

/-- The positively invariant region
`\Omega = \{ (S, A, I, V, R, D) \in \mathbb{R}^6 : 0 \le S + A + I + V + R + D \le B / \mu + N_0 \}`
stated in `\label{thm2.1}` (which holds whenever `D = 0`, while the living population
`S + A + I + V + R` always remains in `[0, B / \mu + N_0]`). -/
def saivrdInvariantSet (B μ N₀ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {x | let (S, A, I, V, R, D) := x
       0 ≤ S + A + I + V + R + D ∧ S + A + I + V + R + D ≤ B / μ + N₀}

/-- Membership characterization for `saivrdInvariantSet`. -/
@[simp]
theorem mem_saivrdInvariantSet_iff {B μ N₀ S A I V R D : ℝ} :
    (S, A, I, V, R, D) ∈ saivrdInvariantSet B μ N₀ ↔
      0 ≤ S + A + I + V + R + D ∧ S + A + I + V + R + D ≤ B / μ + N₀ :=
  Iff.rfl

/-- A sextuple of differentiable trajectories `(S, A, I, V, R, D)` satisfies the deterministic
SAIVRD ODE system on `[0, \infty)` with initial values `(S₀, A₀, 0, 0, 0, 0)`. -/
def IsSAIVRDSolution (B μ β v w ρ γ N₀ S₀ A₀ : ℝ)
    (S A I V R D : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ A 0 = A₀ ∧ I 0 = 0 ∧ V 0 = 0 ∧ R 0 = 0 ∧ D 0 = 0 ∧
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt S (B - v * S t - (β / N₀) * A t * S t - μ * S t) t ∧
    HasDerivAt A ((β / N₀) * A t * S t - (w + μ) * A t) t ∧
    HasDerivAt I (w * A t - (ρ + γ + μ) * I t) t ∧
    HasDerivAt V (v * S t - μ * V t) t ∧
    HasDerivAt R (γ * I t - μ * R t) t ∧
    HasDerivAt D (ρ * I t) t

/-- Unfolding characterization for `IsSAIVRDSolution`. -/
theorem isSAIVRDSolution_iff {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    {S A I V R D : ℝ → ℝ} :
    IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D ↔
      S 0 = S₀ ∧ A 0 = A₀ ∧ I 0 = 0 ∧ V 0 = 0 ∧ R 0 = 0 ∧ D 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt S (B - v * S t - (β / N₀) * A t * S t - μ * S t) t ∧
        HasDerivAt A ((β / N₀) * A t * S t - (w + μ) * A t) t ∧
        HasDerivAt I (w * A t - (ρ + γ + μ) * I t) t ∧
        HasDerivAt V (v * S t - μ * V t) t ∧
        HasDerivAt R (γ * I t - μ * R t) t ∧
        HasDerivAt D (ρ * I t) t :=
  Iff.rfl

namespace IsSAIVRDSolution

variable {B μ β v w ρ γ N₀ S₀ A₀ : ℝ} {S A I V R D : ℝ → ℝ}

theorem apply_zero_S (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : S 0 = S₀ := h.1
theorem apply_zero_A (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : A 0 = A₀ := h.2.1
theorem apply_zero_I (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : I 0 = 0 := h.2.2.1
theorem apply_zero_V (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : V 0 = 0 :=
  h.2.2.2.1
theorem apply_zero_R (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : R 0 = 0 :=
  h.2.2.2.2.1
theorem apply_zero_D (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D) : D 0 = 0 :=
  h.2.2.2.2.2.1

theorem hasDerivAt_S (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt S (B - v * S t - (β / N₀) * A t * S t - μ * S t) t :=
  (h.2.2.2.2.2.2 t ht).1

theorem hasDerivAt_A (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt A ((β / N₀) * A t * S t - (w + μ) * A t) t :=
  (h.2.2.2.2.2.2 t ht).2.1

theorem hasDerivAt_I (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt I (w * A t - (ρ + γ + μ) * I t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.1

theorem hasDerivAt_V (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt V (v * S t - μ * V t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.1

theorem hasDerivAt_R (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt R (γ * I t - μ * R t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.2.1

theorem hasDerivAt_D (h : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt D (ρ * I t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.2.2

end IsSAIVRDSolution

/-- Along any SAIVRD solution, the total population `N(t) = S(t) + A(t) + I(t) + V(t) + R(t) + D(t)`
satisfies `N'(t) = B - \mu (S(t) + A(t) + I(t) + V(t) + R(t))` (since cumulative deaths `D` have
no `-\mu D` natural decay term in `\label{eq:1}`). -/
theorem saivrd_hasDerivAt_total {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ S s + A s + I s + V s + R s + D s)
      (B - μ * (S t + A t + I t + V t + R t)) t := by
  have hsum := (((((hsol.hasDerivAt_S ht).add (hsol.hasDerivAt_A ht)).add
    (hsol.hasDerivAt_I ht)).add (hsol.hasDerivAt_V ht)).add
    (hsol.hasDerivAt_R ht)).add (hsol.hasDerivAt_D ht)
  exact hsum.congr_deriv (by ring)

/-- Along any SAIVRD solution, the living population `L(t) = S(t) + A(t) + I(t) + V(t) + R(t)`
satisfies `L'(t) = B - \mu L(t) - \rho I(t)`. -/
theorem saivrd_hasDerivAt_living {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ S s + A s + I s + V s + R s)
      (B - μ * (S t + A t + I t + V t + R t) - ρ * I t) t := by
  have hsum := ((((hsol.hasDerivAt_S ht).add (hsol.hasDerivAt_A ht)).add
    (hsol.hasDerivAt_I ht)).add (hsol.hasDerivAt_V ht)).add (hsol.hasDerivAt_R ht)
  exact hsum.congr_deriv (by ring)

/-- Upper bound for the living population:
`S(t) + A(t) + I(t) + V(t) + R(t) \le B / \mu + (N_0 - B / \mu) e^{-\mu t}`
when `N_0 = S_0 + A_0`, `\mu > 0`, `\rho \ge 0`, and `I(s) \ge 0` on `[0, t]`. -/
theorem saivrd_living_population_le {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hN₀ : N₀ = S₀ + A₀)
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) (hI_nn : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ I s) :
    S t + A t + I t + V t + R t ≤ B / μ + (N₀ - B / μ) * Real.exp (-μ * t) := by
  let L : ℝ → ℝ := fun s ↦ S s + A s + I s + V s + R s
  let g : ℝ → ℝ := fun s ↦ (L s - B / μ) * Real.exp (μ * s)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g
      (-ρ * I s * Real.exp (μ * s)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * s) * μ) s := by
      simpa using ((hasDerivAt_id s).const_mul μ).exp
    refine ((saivrd_hasDerivAt_living hsol hs.1).sub_const (B / μ) |>.mul hexp).congr_deriv ?_
    field_simp [ne_of_gt hμ]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg0 : g 0 = N₀ - B / μ := by
    simp [g, L, hsol.apply_zero_S, hsol.apply_zero_A, hsol.apply_zero_I,
      hsol.apply_zero_V, hsol.apply_zero_R, hN₀]
  have hle : g t ≤ (fun _ : ℝ ↦ N₀ - B / μ) t := by
    refine image_le_of_deriv_right_le_deriv_boundary hg_cont
      (fun s hs ↦ (hg_deriv s ⟨hs.1, le_of_lt hs.2⟩).hasDerivWithinAt)
      (le_of_eq hg0) continuousOn_const
      (fun s _ ↦ (hasDerivAt_const s (N₀ - B / μ)).hasDerivWithinAt)
      (fun s hs ↦ ?_)
      (Set.right_mem_Icc.mpr ht)
    have h2 : 0 ≤ (ρ * I s) * Real.exp (μ * s) :=
      mul_nonneg (mul_nonneg hρ (hI_nn s ⟨hs.1, le_of_lt hs.2⟩)) (Real.exp_nonneg _)
    linarith
  dsimp only [g] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-μ * t))
  have hexp_eq : μ * t + -μ * t = 0 := by ring
  rw [mul_assoc, ← Real.exp_add, hexp_eq, Real.exp_zero, mul_one] at hmul
  linarith

private lemma nonneg_of_linear_nonneg_deriv_on {f : ℝ → ℝ} {c b : ℝ} (hb : 0 ≤ b)
    (_hf0 : 0 ≤ f 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) b, ∃ d : ℝ, HasDerivAt f d s ∧ 0 ≤ d + c * f s) :
    f 0 * Real.exp (-c * b) ≤ f b := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (c * s)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) b, ∃ d' : ℝ, HasDerivAt g d' s ∧ 0 ≤ d' := fun s hs ↦ by
    obtain ⟨d, hfd, hd⟩ := hderiv s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    refine ⟨d * Real.exp (c * s) + f s * (Real.exp (c * s) * c), hfd.mul hexp, ?_⟩
    have hfac : d * Real.exp (c * s) + f s * (Real.exp (c * s) * c) =
        (d + c * f s) * Real.exp (c * s) := by ring
    rw [hfac]
    exact mul_nonneg hd (Real.exp_nonneg _)
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := fun s hs ↦ by
    obtain ⟨d', hd', _⟩ := hg_deriv s hs
    exact hd'.continuousAt.continuousWithinAt
  classical
  let g' : ℝ → ℝ :=
    fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) b then Classical.choose (hg_deriv s hs) else 0
  have hle : (fun _ : ℝ ↦ f 0) b ≤ g b := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ : ℝ ↦ f 0) (f' := fun _ ↦ 0) (B := g) (B' := g')
      continuousOn_const
      (fun s _ ↦ (hasDerivAt_const s (f 0)).hasDerivWithinAt)
      (by simp [g]) hg_cont
      (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
      (Set.right_mem_Icc.mpr hb)
    · have hs' : s ∈ Set.Icc (0 : ℝ) b := ⟨hs.1, le_of_lt hs.2⟩
      simp only [g', dite_eq_left hs']
      exact (Classical.choose_spec (hg_deriv s hs')).1.hasDerivWithinAt
    · have hs' : s ∈ Set.Icc (0 : ℝ) b := ⟨hs.1, le_of_lt hs.2⟩
      simp only [g', dite_eq_left hs']
      exact (Classical.choose_spec (hg_deriv s hs')).2
  dsimp only [g] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-c * b))
  have hexp_eq : c * b + -c * b = 0 := by ring
  rw [mul_assoc, ← Real.exp_add, hexp_eq, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma pos_of_linear_subsolution {f g h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : 0 < f 0) (hg_cont : ContinuousOn g (Set.Icc 0 t))
    (hh_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ h s)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (g s * f s + h s) s) :
    0 < f t := by
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hg_cont
  by_contra hnot
  push Not at hnot
  let T : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | f s ≤ 0}
  have hT_ne : T.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  have hT_closed : IsClosed T := by
    refine isSeqClosed_iff_isClosed.mp fun u s hu hu_lim ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) t :=
      isClosed_Icc.mem_of_tendsto hu_lim (Filter.Eventually.of_forall fun n ↦ (hu n).1)
    have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin s (Set.Icc (0 : ℝ) t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)
    have hfu_lim : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f s)) :=
      (hf_cont s hs_mem).tendsto.comp hu_within
    exact ⟨hs_mem, le_of_tendsto' hfu_lim fun n ↦ (hu n).2⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ hs ↦ hs.1.1⟩
  set s₀ : ℝ := sInf T
  have hs₀_mem : s₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hs₀_pos : 0 < s₀ := by
    by_contra hs₀_le
    have hs₀_eq : s₀ = 0 := le_antisymm (not_lt.mp hs₀_le) hs₀_mem.1.1
    have : f 0 ≤ 0 := hs₀_eq ▸ hs₀_mem.2
    linarith
  have hf_nonneg_on : ∀ s ∈ Set.Icc (0 : ℝ) s₀, 0 ≤ f s := by
    intro s hs
    by_cases hss₀ : s = s₀
    · rw [hss₀]
      by_contra hneg
      push Not at hneg
      have hsub : s₀ ∈ Set.Icc 0 t := hs₀_mem.1
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousOn_iff.mp hf_cont s₀ hsub (-f s₀ / 2) (by linarith)
      let u : ℝ := max 0 (s₀ - δ / 2)
      have hu_lt : u < s₀ := max_lt hs₀_pos (by linarith)
      have hu_mem : u ∈ Set.Icc 0 t := ⟨le_max_left _ _, le_trans (le_of_lt hu_lt) hsub.2⟩
      have hu_dist : dist u s₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have : s₀ - δ / 2 ≤ u := le_max_right _ _
        constructor <;> linarith
      have hfu := hδ u hu_mem hu_dist
      rw [Real.dist_eq, abs_lt] at hfu
      have : s₀ ≤ u := csInf_le hT_bdd ⟨hu_mem, by linarith⟩
      linarith
    · by_contra hneg
      push Not at hneg
      have : s₀ ≤ s := csInf_le hT_bdd ⟨⟨hs.1, le_trans hs.2 hs₀_mem.1.2⟩, le_of_lt hneg⟩
      exact hss₀ (le_antisymm hs.2 this)
  have hbound : f 0 * Real.exp (-M * s₀) ≤ f s₀ := by
    refine nonneg_of_linear_nonneg_deriv_on (le_of_lt hs₀_pos) (le_of_lt hf0) fun s hs ↦ ?_
    have hs_t : s ∈ Set.Icc 0 t := ⟨hs.1, le_trans hs.2 hs₀_mem.1.2⟩
    refine ⟨g s * f s + h s, hderiv s hs_t, ?_⟩
    have hgM : -M ≤ g s := neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hM s hs_t)
    have hfs : 0 ≤ f s := hf_nonneg_on s hs
    have hhs : 0 ≤ h s := hh_nonneg s hs_t
    nlinarith
  have hpos_rhs : 0 < f 0 * Real.exp (-M * s₀) := mul_pos hf0 (Real.exp_pos _)
  linarith [hs₀_mem.2]

/-- Positive invariance of the living-population region `[0, B / \mu + N_0]` (and of `\Omega` when
`D(t) = 0`), strict positivity of `S(t)` and `A(t)` (with explicit exponential lower bound for
`S(t)`), and non-negativity of `I(t), V(t), R(t), D(t)` for all `t \ge 0` along any SAIVRD
solution (`\label{thm2.1}`). -/
theorem saivrd_positively_invariant {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hN₀ : N₀ = S₀ + A₀) (hS₀ : 0 < S₀) (hA₀ : 0 < A₀)
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S t + A t + I t + V t + R t + D t ∧
      S t + A t + I t + V t + R t ≤ B / μ + N₀ ∧
      0 < S t ∧ 0 < A t ∧ 0 ≤ I t ∧ 0 ≤ V t ∧ 0 ≤ R t ∧ 0 ≤ D t ∧
      S₀ * Real.exp (-(v + (β / N₀) * (B / μ + N₀) + μ) * t) ≤ S t := by
  have hN₀_pos : 0 < N₀ := by linarith
  have hS_cont : ContinuousOn S (Set.Icc 0 t) :=
    fun s hs ↦ (hsol.hasDerivAt_S hs.1).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Icc 0 t) :=
    fun s hs ↦ (hsol.hasDerivAt_A hs.1).continuousAt.continuousWithinAt
  have hA_pos : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < A s := fun s hs ↦ by
    refine pos_of_linear_subsolution hs.1 (hsol.apply_zero_A ▸ hA₀)
      (((continuousOn_const (c := β / N₀)).mul
        (hS_cont.mono (Set.Icc_subset_Icc_right hs.2))).sub
        (continuousOn_const (c := w + μ)))
      (fun _ _ ↦ le_rfl) fun u hu ↦ ?_
    convert hsol.hasDerivAt_A hu.1 using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hS_pos : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < S s := fun s hs ↦ by
    refine pos_of_linear_subsolution hs.1 (hsol.apply_zero_S ▸ hS₀)
      (((continuousOn_const (c := v)).add
        ((continuousOn_const (c := β / N₀)).mul
          (hA_cont.mono (Set.Icc_subset_Icc_right hs.2)))).add
        (continuousOn_const (c := μ))).neg
      (fun _ _ ↦ hB) fun u hu ↦ ?_
    convert hsol.hasDerivAt_S hu.1 using 1
    simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have hI_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ I s := fun s hs ↦ by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := I) (c := ρ + γ + μ) hs.1
      (by simp [hsol.apply_zero_I]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_I] using hle
    · refine ⟨w * A u - (ρ + γ + μ) * I u, hsol.hasDerivAt_I hu.1, ?_⟩
      have : w * A u - (ρ + γ + μ) * I u + (ρ + γ + μ) * I u = w * A u := by ring
      rw [this]
      exact mul_nonneg hw (le_of_lt (hA_pos u ⟨hu.1, le_trans hu.2 hs.2⟩))
  have hV_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ V s := fun s hs ↦ by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := V) (c := μ) hs.1
      (by simp [hsol.apply_zero_V]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_V] using hle
    · refine ⟨v * S u - μ * V u, hsol.hasDerivAt_V hu.1, ?_⟩
      have : v * S u - μ * V u + μ * V u = v * S u := by ring
      rw [this]
      exact mul_nonneg hv (le_of_lt (hS_pos u ⟨hu.1, le_trans hu.2 hs.2⟩))
  have hR_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ R s := fun s hs ↦ by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := R) (c := μ) hs.1
      (by simp [hsol.apply_zero_R]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_R] using hle
    · refine ⟨γ * I u - μ * R u, hsol.hasDerivAt_R hu.1, ?_⟩
      have : γ * I u - μ * R u + μ * R u = γ * I u := by ring
      rw [this]
      exact mul_nonneg hγ (hI_nonneg u ⟨hu.1, le_trans hu.2 hs.2⟩)
  have hD_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ D s := fun s hs ↦ by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := D) (c := 0) hs.1
      (by simp [hsol.apply_zero_D]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_D] using hle
    · refine ⟨ρ * I u, hsol.hasDerivAt_D hu.1, ?_⟩
      simpa using mul_nonneg hρ (hI_nonneg u ⟨hu.1, le_trans hu.2 hs.2⟩)
  have hL_upper : ∀ s ∈ Set.Icc (0 : ℝ) t, S s + A s + I s + V s + R s ≤ B / μ + N₀ := fun s hs ↦ by
    have hle := saivrd_living_population_le hμ hρ hN₀ hsol hs.1
      (fun u hu ↦ hI_nonneg u ⟨hu.1, le_trans hu.2 hs.2⟩)
    have hexp_pos : 0 < Real.exp (-μ * s) := Real.exp_pos _
    have hexp_le : Real.exp (-μ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hs.1]
    have hBμ : 0 ≤ B / μ := div_nonneg hB (le_of_lt hμ)
    have hrew : B / μ + (N₀ - B / μ) * Real.exp (-μ * s) =
        (B / μ) * (1 - Real.exp (-μ * s)) + N₀ * Real.exp (-μ * s) := by ring
    rw [hrew] at hle
    nlinarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hS_lower : S₀ * Real.exp (-(v + (β / N₀) * (B / μ + N₀) + μ) * t) ≤ S t := by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := S)
      (c := v + (β / N₀) * (B / μ + N₀) + μ) ht (by linarith [hsol.apply_zero_S]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_S] using hle
    · refine ⟨B - v * S u - (β / N₀) * A u * S u - μ * S u, hsol.hasDerivAt_S hu.1, ?_⟩
      have hA_le : A u ≤ B / μ + N₀ := by
        linarith [hS_pos u hu, hI_nonneg u hu, hV_nonneg u hu, hR_nonneg u hu, hL_upper u hu]
      have hfac : B - v * S u - (β / N₀) * A u * S u - μ * S u +
          (v + (β / N₀) * (B / μ + N₀) + μ) * S u =
          B + (β / N₀) * (B / μ + N₀ - A u) * S u := by ring
      rw [hfac]
      exact add_nonneg hB (mul_nonneg (mul_nonneg (div_nonneg hβ (le_of_lt hN₀_pos))
        (sub_nonneg.mpr hA_le)) (le_of_lt (hS_pos u hu)))
  have htot_nonneg : 0 ≤ S t + A t + I t + V t + R t + D t := by
    linarith [hS_pos t ht_mem, hA_pos t ht_mem, hI_nonneg t ht_mem, hV_nonneg t ht_mem,
      hR_nonneg t ht_mem, hD_nonneg t ht_mem]
  exact ⟨htot_nonneg, hL_upper t ht_mem, hS_pos t ht_mem, hA_pos t ht_mem, hI_nonneg t ht_mem,
    hV_nonneg t ht_mem, hR_nonneg t ht_mem, hD_nonneg t ht_mem, hS_lower⟩

/-- Exponential lower bound `A_0 \exp(-(w + \mu) t) \le A(t)` for all `t \ge 0` along any SAIVRD
solution (`\label{thm2.1}`). -/
theorem saivrd_A_lower_bound {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hN₀ : N₀ = S₀ + A₀) (hS₀ : 0 < S₀) (hA₀ : 0 < A₀)
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    A₀ * Real.exp (-(w + μ) * t) ≤ A t := by
  have hN₀_pos : 0 < N₀ := by linarith
  have hle := nonneg_of_linear_nonneg_deriv_on (f := A) (c := w + μ) ht
    (by linarith [hsol.apply_zero_A]) fun u hu ↦ ?_
  · simpa [hsol.apply_zero_A] using hle
  · have hinv := saivrd_positively_invariant hB hμ hβ hv hw hρ hγ hN₀ hS₀ hA₀ hsol hu.1
    refine ⟨(β / N₀) * A u * S u - (w + μ) * A u, hsol.hasDerivAt_A hu.1, ?_⟩
    have hfac : (β / N₀) * A u * S u - (w + μ) * A u + (w + μ) * A u =
        (β / N₀) * A u * S u := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (div_nonneg hβ hN₀_pos.le) hinv.2.2.2.1.le) hinv.2.2.1.le

/-- When the disease-induced death rate vanishes (`\rho = 0`), cumulative deaths stay identically
zero (`D(t) = 0`) and `(S(t), A(t), I(t), V(t), R(t), D(t))` remains inside `saivrdInvariantSet`
for all `t \ge 0` (`\label{thm2.1}`). -/
theorem saivrd_positively_invariant_of_rho_zero {B μ β v w γ N₀ S₀ A₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (hN₀ : N₀ = S₀ + A₀) (hS₀ : 0 < S₀) (hA₀ : 0 < A₀)
    {S A I V R D : ℝ → ℝ} (hsol : IsSAIVRDSolution B μ β v w 0 γ N₀ S₀ A₀ S A I V R D)
    {t : ℝ} (ht : 0 ≤ t) :
    D t = 0 ∧ (S t, A t, I t, V t, R t, D t) ∈ saivrdInvariantSet B μ N₀ := by
  have hinv := saivrd_positively_invariant hB hμ hβ hv hw le_rfl hγ hN₀ hS₀ hA₀ hsol ht
  have hD_le : D t ≤ 0 := by
    have hle := nonneg_of_linear_nonneg_deriv_on (f := fun s ↦ -D s) (c := 0) ht
      (by simp [hsol.apply_zero_D]) fun u hu ↦ ?_
    · simpa [hsol.apply_zero_D] using hle
    · refine ⟨-(0 * I u), (hsol.hasDerivAt_D hu.1).neg, by ring_nf; exact le_rfl⟩
  have hDt : D t = 0 := le_antisymm hD_le hinv.2.2.2.2.2.2.2.1
  refine ⟨hDt, mem_saivrdInvariantSet_iff.mpr ⟨hinv.1, ?_⟩⟩
  linarith [hinv.2.1]

private noncomputable def clampPos (M u : ℝ) : ℝ := max 0 (min M u)

private lemma clampPos_nonneg (M u : ℝ) : 0 ≤ clampPos M u := le_max_left 0 _

private lemma clampPos_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : clampPos M u ≤ M :=
  max_le hM (min_le_left M u)

private lemma clampPos_eq_self {M u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) : clampPos M u = u := by
  rw [clampPos, min_eq_right huM, max_eq_right hu0]

private lemma clampPos_eq_top {M u : ℝ} (hM : 0 ≤ M) (hu : M ≤ u) : clampPos M u = M := by
  rw [clampPos, min_eq_left hu, max_eq_right hM]

private lemma lipschitzWith_clampPos (M : ℝ) : LipschitzWith 1 (clampPos M) := by
  have h1 : LipschitzWith 1 (fun u : ℝ ↦ min M u) :=
    by simpa using (LipschitzWith.const M).min LipschitzWith.id
  change LipschitzWith 1 (fun u : ℝ ↦ max 0 (min M u))
  exact ((LipschitzWith.const (0 : ℝ)).max h1).weaken (by norm_num)

private noncomputable def saivrdClampedVec (B μ β v w ρ γ N₀ M : ℝ) (z : Fin 5 → ℝ)
    (i : Fin 5) : ℝ :=
  match i.1 with
  | 0 => B - v * clampPos M (z 0) - (β / N₀) * clampPos M (z 1) * clampPos M (z 0) -
      μ * clampPos M (z 0)
  | 1 => (β / N₀) * clampPos M (z 1) * clampPos M (z 0) - (w + μ) * clampPos M (z 1)
  | 2 => w * clampPos M (z 1) - (ρ + γ + μ) * clampPos M (z 2)
  | 3 => v * clampPos M (z 0) - μ * clampPos M (z 3)
  | _ => γ * clampPos M (z 2) - μ * clampPos M (z 4)

private lemma locallyLipschitzOn_saivrdClampedVec (B μ β v w ρ γ N₀ : ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    LocallyLipschitzOn Set.univ (saivrdClampedVec B μ β v w ρ γ N₀ M) := by
  let K : ℝ := |v| + |β / N₀| * (2 * M) + |μ| + |w + μ| + |w| + |ρ + γ + μ| + |γ| + 1
  have hK : 0 ≤ K := by positivity
  let Knn : NNReal := ⟨K, hK⟩
  have hlip : LipschitzWith Knn (saivrdClampedVec B μ β v w ρ γ N₀ M) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖saivrdClampedVec B μ β v w ρ γ N₀ M z₁ - saivrdClampedVec B μ β v w ρ γ N₀ M z₂‖ ≤
      K * ‖z₁ - z₂‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]
    have hc : ∀ i : Fin 5, |clampPos M (z₁ i) - clampPos M (z₂ i)| ≤ ‖z₁ - z₂‖ := fun i ↦ by
      have h1 := (lipschitzWith_clampPos M).dist_le_mul (z₁ i) (z₂ i)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (norm_le_pi_norm (z₁ - z₂) i)
    have hquad : |clampPos M (z₁ 1) * clampPos M (z₁ 0) -
        clampPos M (z₂ 1) * clampPos M (z₂ 0)| ≤ (2 * M) * ‖z₁ - z₂‖ := by
      have hsp : clampPos M (z₁ 1) * clampPos M (z₁ 0) -
          clampPos M (z₂ 1) * clampPos M (z₂ 0) =
          (clampPos M (z₁ 1) - clampPos M (z₂ 1)) * clampPos M (z₁ 0) +
            clampPos M (z₂ 1) * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) := by ring
      rw [hsp]
      have hb0 : |clampPos M (z₁ 0)| ≤ M := by
        rw [abs_of_nonneg (clampPos_nonneg M _)]
        exact clampPos_le hM _
      have hb1 : |clampPos M (z₂ 1)| ≤ M := by
        rw [abs_of_nonneg (clampPos_nonneg M _)]
        exact clampPos_le hM _
      have h0 := hc 0; have h1 := hc 1
      calc |(clampPos M (z₁ 1) - clampPos M (z₂ 1)) * clampPos M (z₁ 0) +
              clampPos M (z₂ 1) * (clampPos M (z₁ 0) - clampPos M (z₂ 0))|
        _ ≤ |clampPos M (z₁ 1) - clampPos M (z₂ 1)| * |clampPos M (z₁ 0)| +
              |clampPos M (z₂ 1)| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ ‖z₁ - z₂‖ * M + M * ‖z₁ - z₂‖ := by gcongr
        _ = (2 * M) * ‖z₁ - z₂‖ := by ring
    have hnorm : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
    have ha1 : 0 ≤ |v| := abs_nonneg _
    have ha2 : 0 ≤ |β / N₀| := abs_nonneg _
    have haM : 0 ≤ |β / N₀| * (2 * M) := mul_nonneg ha2 (by linarith)
    have ha3 : 0 ≤ |μ| := abs_nonneg _
    have ha4 : 0 ≤ |w + μ| := abs_nonneg _
    have ha5 : 0 ≤ |w| := abs_nonneg _
    have ha6 : 0 ≤ |ρ + γ + μ| := abs_nonneg _
    have ha7 : 0 ≤ |γ| := abs_nonneg _
    intro i
    fin_cases i <;> simp only [saivrdClampedVec, Pi.sub_apply, Real.norm_eq_abs]
    · have h0 := hc 0
      have hrew : B - v * clampPos M (z₁ 0) - (β / N₀) * clampPos M (z₁ 1) * clampPos M (z₁ 0) -
          μ * clampPos M (z₁ 0) -
          (B - v * clampPos M (z₂ 0) - (β / N₀) * clampPos M (z₂ 1) * clampPos M (z₂ 0) -
            μ * clampPos M (z₂ 0)) =
          (-v) * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) +
          (-(β / N₀)) * (clampPos M (z₁ 1) * clampPos M (z₁ 0) -
            clampPos M (z₂ 1) * clampPos M (z₂ 0)) +
          (-μ) * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) := by ring
      rw [hrew]
      have htri : |(-v) * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) +
            (-(β / N₀)) * (clampPos M (z₁ 1) * clampPos M (z₁ 0) -
              clampPos M (z₂ 1) * clampPos M (z₂ 0)) +
            (-μ) * (clampPos M (z₁ 0) - clampPos M (z₂ 0))| ≤
          |v| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| +
          |β / N₀| * |clampPos M (z₁ 1) * clampPos M (z₁ 0) -
            clampPos M (z₂ 1) * clampPos M (z₂ 0)| +
          |μ| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| := by
        calc _ ≤ |(-v) * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) +
              (-(β / N₀)) * (clampPos M (z₁ 1) * clampPos M (z₁ 0) -
                clampPos M (z₂ 1) * clampPos M (z₂ 0))| +
            |(-μ) * (clampPos M (z₁ 0) - clampPos M (z₂ 0))| := abs_add_le _ _
          _ ≤ |(-v) * (clampPos M (z₁ 0) - clampPos M (z₂ 0))| +
              |(-(β / N₀)) * (clampPos M (z₁ 1) * clampPos M (z₁ 0) -
                clampPos M (z₂ 1) * clampPos M (z₂ 0))| +
              |(-μ) * (clampPos M (z₁ 0) - clampPos M (z₂ 0))| := by gcongr; exact abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_neg]
      have hle1 : |v| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| +
          |β / N₀| * |clampPos M (z₁ 1) * clampPos M (z₁ 0) -
            clampPos M (z₂ 1) * clampPos M (z₂ 0)| +
          |μ| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| ≤
          |v| * ‖z₁ - z₂‖ + |β / N₀| * ((2 * M) * ‖z₁ - z₂‖) + |μ| * ‖z₁ - z₂‖ := by gcongr
      exact htri.trans (hle1.trans (by dsimp [K]; nlinarith))
    · have h1 := hc 1
      have hrew : (β / N₀) * clampPos M (z₁ 1) * clampPos M (z₁ 0) - (w + μ) * clampPos M (z₁ 1) -
          ((β / N₀) * clampPos M (z₂ 1) * clampPos M (z₂ 0) - (w + μ) * clampPos M (z₂ 1)) =
          (β / N₀) * (clampPos M (z₁ 1) * clampPos M (z₁ 0) -
            clampPos M (z₂ 1) * clampPos M (z₂ 0)) +
          (-(w + μ)) * (clampPos M (z₁ 1) - clampPos M (z₂ 1)) := by ring
      rw [hrew]
      calc _ ≤ |β / N₀| * |clampPos M (z₁ 1) * clampPos M (z₁ 0) -
              clampPos M (z₂ 1) * clampPos M (z₂ 0)| +
            |w + μ| * |clampPos M (z₁ 1) - clampPos M (z₂ 1)| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])
        _ ≤ |β / N₀| * ((2 * M) * ‖z₁ - z₂‖) + |w + μ| * ‖z₁ - z₂‖ := by gcongr
        _ ≤ K * ‖z₁ - z₂‖ := by dsimp [K]; nlinarith
    · have h1 := hc 1; have h2 := hc 2
      have hrew : w * clampPos M (z₁ 1) - (ρ + γ + μ) * clampPos M (z₁ 2) -
          (w * clampPos M (z₂ 1) - (ρ + γ + μ) * clampPos M (z₂ 2)) =
          w * (clampPos M (z₁ 1) - clampPos M (z₂ 1)) +
          (-(ρ + γ + μ)) * (clampPos M (z₁ 2) - clampPos M (z₂ 2)) := by ring
      rw [hrew]
      calc _ ≤ |w| * |clampPos M (z₁ 1) - clampPos M (z₂ 1)| +
            |ρ + γ + μ| * |clampPos M (z₁ 2) - clampPos M (z₂ 2)| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])
        _ ≤ |w| * ‖z₁ - z₂‖ + |ρ + γ + μ| * ‖z₁ - z₂‖ := by gcongr
        _ ≤ K * ‖z₁ - z₂‖ := by dsimp [K]; nlinarith
    · have h0 := hc 0; have h3 := hc 3
      have hrew : v * clampPos M (z₁ 0) - μ * clampPos M (z₁ 3) -
          (v * clampPos M (z₂ 0) - μ * clampPos M (z₂ 3)) =
          v * (clampPos M (z₁ 0) - clampPos M (z₂ 0)) +
          (-μ) * (clampPos M (z₁ 3) - clampPos M (z₂ 3)) := by ring
      rw [hrew]
      calc _ ≤ |v| * |clampPos M (z₁ 0) - clampPos M (z₂ 0)| +
            |μ| * |clampPos M (z₁ 3) - clampPos M (z₂ 3)| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])
        _ ≤ |v| * ‖z₁ - z₂‖ + |μ| * ‖z₁ - z₂‖ := by gcongr
        _ ≤ K * ‖z₁ - z₂‖ := by dsimp [K]; nlinarith
    · have h2 := hc 2; have h4 := hc 4
      have hrew : γ * clampPos M (z₁ 2) - μ * clampPos M (z₁ 4) -
          (γ * clampPos M (z₂ 2) - μ * clampPos M (z₂ 4)) =
          γ * (clampPos M (z₁ 2) - clampPos M (z₂ 2)) +
          (-μ) * (clampPos M (z₁ 4) - clampPos M (z₂ 4)) := by ring
      rw [hrew]
      calc _ ≤ |γ| * |clampPos M (z₁ 2) - clampPos M (z₂ 2)| +
            |μ| * |clampPos M (z₁ 4) - clampPos M (z₂ 4)| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])
        _ ≤ |γ| * ‖z₁ - z₂‖ + |μ| * ‖z₁ - z₂‖ := by gcongr
        _ ≤ K * ‖z₁ - z₂‖ := by dsimp [K]; nlinarith
  exact hlip.locallyLipschitz.locallyLipschitzOn

private lemma hasDerivWithinAt_min_right_trunc {f f' : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt f (f' s) (Set.Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (T + 1)) :
    HasDerivWithinAt (fun u ↦ f (min u T)) (if s < T then f' s else 0) (Set.Ici s) s := by
  by_cases hsT : s < T
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsT))]
    have hev : (fun u ↦ f (min u T)) =ᶠ[nhdsWithin s (Set.Ici s)] f := by
      filter_upwards [Ico_mem_nhdsGE hsT] with u hu
      rw [min_eq_left hu.2.le]
    have hmem : Set.Icc (0 : ℝ) T ∈ nhdsWithin s (Set.Ici s) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hsT) fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2⟩
    exact ((hf s ⟨hs.1, hsT.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      hev (by simp [min_eq_left hsT.le])
  · have hs_ge : T ≤ s := not_lt.mp hsT
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsT h))]
    have hev : (fun u ↦ f (min u T)) =ᶠ[nhdsWithin s (Set.Ici s)] (fun _ ↦ f T) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [min_eq_right (hs_ge.trans hu)]
    exact (hasDerivWithinAt_const s (Set.Ici s) (f T)).congr_of_eventuallyEq
      hev (by simp [min_eq_right hs_ge])

private lemma saivrdClampedVec_trap {B μ β v w ρ γ N₀ S₀ A₀ I₀ V₀ R₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hw : 0 ≤ w) (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hS₀ : 0 ≤ S₀) (hA₀ : 0 ≤ A₀) (hI₀ : 0 ≤ I₀) (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀)
    {T : ℝ} (hT : 0 ≤ T) {z : ℝ → Fin 5 → ℝ}
    (hz : ODE.IsLocalForwardODESol
      (saivrdClampedVec B μ β v w ρ γ N₀ (B / μ + (S₀ + A₀ + I₀ + V₀ + R₀) + 1))
      Set.univ ![S₀, A₀, I₀, V₀, R₀] T z) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, z t ∈ Set.pi Set.univ (fun _ : Fin 5 ↦
      Set.Icc (0 : ℝ) (B / μ + (S₀ + A₀ + I₀ + V₀ + R₀) + 1)) := by
  let L₀ : ℝ := S₀ + A₀ + I₀ + V₀ + R₀
  let M : ℝ := B / μ + L₀ + 1
  have hM : 0 < M := by
    have : 0 ≤ B / μ := div_nonneg hB hμ.le
    dsimp [M, L₀]; linarith
  have hmin_cont : ContinuousOn (fun u ↦ min u T) (Set.Ico 0 (T + 1)) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_maps : Set.MapsTo (fun u ↦ min u T) (Set.Ico 0 (T + 1)) (Set.Icc 0 T) :=
    fun u hu ↦ ⟨le_min hu.1 hT, min_le_right u T⟩
  have hcoord_deriv : ∀ i : Fin 5, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ z u i) (saivrdClampedVec B μ β v w ρ γ N₀ M (z s) i)
        (Set.Icc 0 T) s := fun i s hs ↦ by
    simpa only [M, L₀] using hasDerivWithinAt_pi.mp (hz.hasDerivWithinAt hs) i
  have hcoord_nonneg : ∀ i : Fin 5, (0 ≤ z 0 i) →
      (∀ s ∈ Set.Icc (0 : ℝ) T, z s i < 0 → 0 ≤ saivrdClampedVec B μ β v w ρ γ N₀ M (z s) i) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t i := fun i h0 hneg t ht ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T + 1) (B := 0)
      (y := fun u ↦ -z (min u T) i)
      (y' := fun u ↦ if u < T then -saivrdClampedVec B μ β v w ρ γ N₀ M (z u) i else 0)
      (((continuousOn_pi.mp hz.continuousOn i).comp hmin_cont hmin_maps).neg)
      (fun s hs ↦ by
        have hd := (hasDerivWithinAt_min_right_trunc hT (hcoord_deriv i) hs).neg
        refine hd.congr_deriv ?_
        split_ifs <;> simp)
      (by simpa [min_eq_left hT] using neg_nonpos.mpr h0)
      (fun s hs hpos ↦ by
        split_ifs with hsT
        · rw [min_eq_left hsT.le] at hpos
          exact neg_nonpos.mpr (hneg s ⟨hs.1, hsT.le⟩ (neg_pos.mp hpos))
        · exact le_rfl)
      t ⟨ht.1, ht.2.trans_lt (lt_add_one T)⟩
    simpa [min_eq_left ht.2] using neg_nonpos.mp hle
  have hS_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t 0 :=
    hcoord_nonneg 0 (by simpa [hz.apply_zero] using hS₀) fun s _ hs ↦ by
      have hc : clampPos M (z s 0) = 0 := max_eq_left (min_le_of_right_le hs.le)
      simp [saivrdClampedVec, hc, hB]
  have hA_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t 1 :=
    hcoord_nonneg 1 (by simpa [hz.apply_zero] using hA₀) fun s _ hs ↦ by
      have hc : clampPos M (z s 1) = 0 := max_eq_left (min_le_of_right_le hs.le)
      simp [saivrdClampedVec, hc]
  have hI_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t 2 :=
    hcoord_nonneg 2 (by simpa [hz.apply_zero] using hI₀) fun s _ hs ↦ by
      have hc : clampPos M (z s 2) = 0 := max_eq_left (min_le_of_right_le hs.le)
      simp only [saivrdClampedVec, hc, mul_zero, sub_zero]
      exact mul_nonneg hw (clampPos_nonneg M _)
  have hV_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t 3 :=
    hcoord_nonneg 3 (by simpa [hz.apply_zero] using hV₀) fun s _ hs ↦ by
      have hc : clampPos M (z s 3) = 0 := max_eq_left (min_le_of_right_le hs.le)
      simp only [saivrdClampedVec, hc, mul_zero, sub_zero]
      exact mul_nonneg hv (clampPos_nonneg M _)
  have hR_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ z t 4 :=
    hcoord_nonneg 4 (by simpa [hz.apply_zero] using hR₀) fun s _ hs ↦ by
      have hc : clampPos M (z s 4) = 0 := max_eq_left (min_le_of_right_le hs.le)
      simp only [saivrdClampedVec, hc, mul_zero, sub_zero]
      exact mul_nonneg hγ (clampPos_nonneg M _)
  let L : ℝ → ℝ := fun u ↦ z u 0 + z u 1 + z u 2 + z u 3 + z u 4
  let L' : ℝ → ℝ := fun u ↦
    B - μ * (clampPos M (z u 0) + clampPos M (z u 1) + clampPos M (z u 2) +
      clampPos M (z u 3) + clampPos M (z u 4)) - ρ * clampPos M (z u 2)
  have hL_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt L (L' s) (Set.Icc 0 T) s :=
    fun s hs ↦ by
    have h5 := ((((hcoord_deriv 0 s hs).add (hcoord_deriv 1 s hs)).add
      (hcoord_deriv 2 s hs)).add (hcoord_deriv 3 s hs)).add (hcoord_deriv 4 s hs)
    refine h5.congr_deriv ?_
    have h0 : saivrdClampedVec B μ β v w ρ γ N₀ M (z s) 0 =
        B - v * clampPos M (z s 0) - (β / N₀) * clampPos M (z s 1) * clampPos M (z s 0) -
        μ * clampPos M (z s 0) := rfl
    have h1 : saivrdClampedVec B μ β v w ρ γ N₀ M (z s) 1 =
        (β / N₀) * clampPos M (z s 1) * clampPos M (z s 0) - (w + μ) * clampPos M (z s 1) := rfl
    have h2 : saivrdClampedVec B μ β v w ρ γ N₀ M (z s) 2 =
        w * clampPos M (z s 1) - (ρ + γ + μ) * clampPos M (z s 2) := rfl
    have h3 : saivrdClampedVec B μ β v w ρ γ N₀ M (z s) 3 =
        v * clampPos M (z s 0) - μ * clampPos M (z s 3) := rfl
    have h4 : saivrdClampedVec B μ β v w ρ γ N₀ M (z s) 4 =
        γ * clampPos M (z s 2) - μ * clampPos M (z s 4) := rfl
    rw [h0, h1, h2, h3, h4]
    dsimp only [L']
    ring
  have hL_cont : ContinuousOn L (Set.Icc 0 T) :=
    ((((continuousOn_pi.mp hz.continuousOn 0).add (continuousOn_pi.mp hz.continuousOn 1)).add
      (continuousOn_pi.mp hz.continuousOn 2)).add (continuousOn_pi.mp hz.continuousOn 3)).add
      (continuousOn_pi.mp hz.continuousOn 4)
  have hL_le : ∀ t ∈ Set.Icc (0 : ℝ) T, L t ≤ B / μ + L₀ := by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T + 1) (B := B / μ + L₀)
      (y := fun u ↦ L (min u T)) (y' := fun u ↦ if u < T then L' u else 0)
      (hL_cont.comp hmin_cont hmin_maps)
      (fun s hs ↦ hasDerivWithinAt_min_right_trunc hT hL_deriv hs)
      (by
        have h0 : L 0 = L₀ := by simp [L, L₀, hz.apply_zero]
        have hBμ : 0 ≤ B / μ := div_nonneg hB hμ.le
        rw [min_eq_left hT, h0]; linarith)
      (fun s hs hgt ↦ by
        split_ifs with hsT
        · rw [min_eq_left hsT.le] at hgt
          have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hsT.le⟩
          have hρI : 0 ≤ ρ * clampPos M (z s 2) := mul_nonneg hρ (clampPos_nonneg M _)
          by_cases hall : ∀ i : Fin 5, z s i ≤ M
          · have hc0 : clampPos M (z s 0) = z s 0 := clampPos_eq_self (hS_nn s hs_mem) (hall 0)
            have hc1 : clampPos M (z s 1) = z s 1 := clampPos_eq_self (hA_nn s hs_mem) (hall 1)
            have hc2 : clampPos M (z s 2) = z s 2 := clampPos_eq_self (hI_nn s hs_mem) (hall 2)
            have hc3 : clampPos M (z s 3) = z s 3 := clampPos_eq_self (hV_nn s hs_mem) (hall 3)
            have hc4 : clampPos M (z s 4) = z s 4 := clampPos_eq_self (hR_nn s hs_mem) (hall 4)
            have hμL : B < L s * μ := (div_lt_iff₀ hμ).mp (by linarith)
            rw [hc2] at hρI
            dsimp [L', L] at hμL ⊢
            rw [hc0, hc1, hc2, hc3, hc4]
            nlinarith
          · push Not at hall
            obtain ⟨i₀, hi₀⟩ := hall
            have hci₀ : clampPos M (z s i₀) = M := clampPos_eq_top hM.le hi₀.le
            have hci : clampPos M (z s i₀) ≤ clampPos M (z s 0) + clampPos M (z s 1) +
                clampPos M (z s 2) + clampPos M (z s 3) + clampPos M (z s 4) := by
              have h0 := clampPos_nonneg M (z s 0); have h1 := clampPos_nonneg M (z s 1)
              have h2 := clampPos_nonneg M (z s 2); have h3 := clampPos_nonneg M (z s 3)
              have h4 := clampPos_nonneg M (z s 4)
              fin_cases i₀ <;> dsimp <;> linarith
            have hc_sum : M ≤ clampPos M (z s 0) + clampPos M (z s 1) + clampPos M (z s 2) +
                clampPos M (z s 3) + clampPos M (z s 4) := by
              rwa [hci₀] at hci
            have hμM : B < M * μ := (div_lt_iff₀ hμ).mp (by dsimp [M]; linarith)
            dsimp [L']
            nlinarith
        · exact le_rfl)
    intro t ht
    simpa [min_eq_left ht.2] using hle t ⟨ht.1, ht.2.trans_lt (lt_add_one T)⟩
  intro t ht i _
  have hLt : L t ≤ M := by
    have := hL_le t ht; dsimp [M]; linarith
  have h0t := hS_nn t ht; have h1t := hA_nn t ht; have h2t := hI_nn t ht
  have h3t := hV_nn t ht; have h4t := hR_nn t ht
  dsimp [L] at hLt
  fin_cases i <;> dsimp [M, L₀] at * <;> exact ⟨by assumption, by linarith⟩

/-- Global forward existence on `[0, \infty)` for the five-dimensional reduced SAIVRD ODE system
from any non-negative initial condition `(S_0, A_0, I_0, V_0, R_0)`. -/
theorem exists_saivrdReducedSolution {B μ β v w ρ γ N₀ S₀ A₀ I₀ V₀ R₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (_hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (_hN₀ : 0 < N₀)
    (hS₀ : 0 ≤ S₀) (hA₀ : 0 ≤ A₀) (hI₀ : 0 ≤ I₀) (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀) :
    ∃ S A I V R : ℝ → ℝ,
      S 0 = S₀ ∧ A 0 = A₀ ∧ I 0 = I₀ ∧ V 0 = V₀ ∧ R 0 = R₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt S (B - v * S t - (β / N₀) * A t * S t - μ * S t) t ∧
        HasDerivAt A ((β / N₀) * A t * S t - (w + μ) * A t) t ∧
        HasDerivAt I (w * A t - (ρ + γ + μ) * I t) t ∧
        HasDerivAt V (v * S t - μ * V t) t ∧
        HasDerivAt R (γ * I t - μ * R t) t := by
  let L₀ : ℝ := S₀ + A₀ + I₀ + V₀ + R₀
  have hBμ : 0 ≤ B / μ := div_nonneg hB hμ.le
  let M : ℝ := B / μ + L₀ + 1
  have hM : 0 < M := by dsimp [M, L₀]; linarith
  let K₅ : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun _ : Fin 5 ↦ Set.Icc (0 : ℝ) M)
  let z₀ : Fin 5 → ℝ := ![S₀, A₀, I₀, V₀, R₀]
  have hz₀_mem : z₀ ∈ K₅ := fun i _ ↦ by
    fin_cases i <;> dsimp [z₀] <;> exact ⟨by assumption, by dsimp [M, L₀]; linarith⟩
  obtain ⟨z, hz_sol, hz_K, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_saivrdClampedVec B μ β v w ρ γ N₀ hM.le)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) (Set.subset_univ K₅) hz₀_mem
    (fun T hT x hx ↦ saivrdClampedVec_trap hB hμ hw hv hγ hρ hS₀ hA₀ hI₀ hV₀ hR₀ hT hx)
  let v₅ := saivrdClampedVec B μ β v w ρ γ N₀ M
  let y : ℝ → Fin 5 → ℝ := fun t ↦ if 0 ≤ t then z t else z₀ + t • v₅ z₀
  have hy0 : y 0 = z₀ := by
    dsimp [y]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), hz_sol.apply_zero]
  have hy_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (v₅ (y t)) t := fun t ht ↦ by
    by_cases ht0 : t = 0
    · rw [ht0, hy0]
      have hright : HasDerivWithinAt y (v₅ z₀) (Set.Ici 0) 0 := by
        have h1 : HasDerivWithinAt z (v₅ z₀) (Set.Ici 0) 0 := by
          simpa [hz_sol.apply_zero] using hz_sol.hasDerivWithinAt le_rfl
        exact h1.congr (fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)))
          (by rw [hy0, hz_sol.apply_zero])
      have hleft : HasDerivWithinAt y (v₅ z₀) (Set.Iic 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + s • v₅ z₀) (v₅ z₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v₅ z₀)).const_add z₀
        exact hlin.hasDerivWithinAt.congr (fun s hs ↦ by
          by_cases hs0 : s = 0
          · rw [hs0, hy0]; simp
          · exact ite_eq_right_iff.mpr fun h ↦
              False.elim ((not_le.mpr (lt_of_le_of_ne hs hs0)) h))
          (by simp [hy0])
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hy_eq : y t = z t := ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))
      rw [hy_eq]
      have hev : y =ᶠ[nhds t] z := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs.le))
      exact (hz_sol.hasDerivAt ht_pos).congr_of_eventuallyEq hev
  refine ⟨fun t ↦ y t 0, fun t ↦ y t 1, fun t ↦ y t 2, fun t ↦ y t 3, fun t ↦ y t 4,
    ?_, ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · simp [hy0, z₀]
  · simp [hy0, z₀]
  · simp [hy0, z₀]
  · simp [hy0, z₀]
  · simp [hy0, z₀]
  · have hyt : y t = z t := ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))
    have hmem : z t ∈ K₅ := hz_K t ht
    have hc0 : clampPos M (y t 0) = y t 0 := by
      rw [hyt]; exact clampPos_eq_self (hmem 0 trivial).1 (hmem 0 trivial).2
    have hc1 : clampPos M (y t 1) = y t 1 := by
      rw [hyt]; exact clampPos_eq_self (hmem 1 trivial).1 (hmem 1 trivial).2
    have hc2 : clampPos M (y t 2) = y t 2 := by
      rw [hyt]; exact clampPos_eq_self (hmem 2 trivial).1 (hmem 2 trivial).2
    have hc3 : clampPos M (y t 3) = y t 3 := by
      rw [hyt]; exact clampPos_eq_self (hmem 3 trivial).1 (hmem 3 trivial).2
    have hc4 : clampPos M (y t 4) = y t 4 := by
      rw [hyt]; exact clampPos_eq_self (hmem 4 trivial).1 (hmem 4 trivial).2
    have hproj : ∀ i : Fin 5, HasDerivAt (fun s ↦ y s i) (v₅ (y t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t (hy_deriv t ht)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [v₅, saivrdClampedVec, hc0, hc1] using hproj 0
    · simpa [v₅, saivrdClampedVec, hc0, hc1] using hproj 1
    · simpa [v₅, saivrdClampedVec, hc1, hc2] using hproj 2
    · simpa [v₅, saivrdClampedVec, hc0, hc3] using hproj 3
    · simpa [v₅, saivrdClampedVec, hc2, hc4] using hproj 4

/-- Global forward existence on `[0, \infty)` for the full six-compartment deterministic SAIVRD
ODE system (`\label{eq:1}`). -/
theorem exists_saivrdSolution {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : N₀ = S₀ + A₀) (hS₀ : 0 < S₀) (hA₀ : 0 < A₀) :
    ∃ S A I V R D : ℝ → ℝ, IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D := by
  have hN₀_pos : 0 < N₀ := by linarith
  obtain ⟨S, A, I, V, R, hS0, hA0, hI0, hV0, hR0, hode⟩ :=
    exists_saivrdReducedSolution hB hμ hβ hv hw hρ hγ hN₀_pos hS₀.le hA₀.le
      le_rfl le_rfl le_rfl
  let D : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ρ * I (max s 0)
  have hI_cont_Ici : ContinuousOn I (Set.Ici 0) :=
    fun t ht ↦ (hode t ht).2.2.1.continuousAt.continuousWithinAt
  have hI_max_cont : Continuous (fun s : ℝ ↦ ρ * I (max s 0)) :=
    continuous_const.mul (hI_cont_Ici.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0)
  refine ⟨S, A, I, V, R, D, hS0, hA0, hI0, hV0, hR0, intervalIntegral.integral_same,
    fun t ht ↦ ?_⟩
  have hD_deriv : HasDerivAt D (ρ * I t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hI_max_cont.intervalIntegrable 0 t)
      (hI_max_cont.stronglyMeasurableAtFilter _ _)
      hI_max_cont.continuousAt
    simpa [D, max_eq_left ht] using h1
  exact ⟨(hode t ht).1, (hode t ht).2.1, (hode t ht).2.2.1, (hode t ht).2.2.2.1,
    (hode t ht).2.2.2.2, hD_deriv⟩

/-- Forward uniqueness on `[0, \infty)` for the six-compartment deterministic SAIVRD ODE system. -/
theorem saivrdSolution_eqOn {B μ β v w ρ γ N₀ S₀ A₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : N₀ = S₀ + A₀) (hS₀ : 0 < S₀) (hA₀ : 0 < A₀)
    {S₁ A₁ I₁ V₁ R₁ D₁ S₂ A₂ I₂ V₂ R₂ D₂ : ℝ → ℝ}
    (hsol₁ : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S₁ A₁ I₁ V₁ R₁ D₁)
    (hsol₂ : IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S₂ A₂ I₂ V₂ R₂ D₂) :
    Set.EqOn S₁ S₂ (Set.Ici 0) ∧ Set.EqOn A₁ A₂ (Set.Ici 0) ∧
      Set.EqOn I₁ I₂ (Set.Ici 0) ∧ Set.EqOn V₁ V₂ (Set.Ici 0) ∧
      Set.EqOn R₁ R₂ (Set.Ici 0) ∧ Set.EqOn D₁ D₂ (Set.Ici 0) := by
  have hN₀_pos : 0 < N₀ := by linarith
  let M : ℝ := B / μ + N₀ + 1
  have hM : 0 < M := by
    have : 0 ≤ B / μ := div_nonneg hB hμ.le
    dsimp [M]; linarith
  let v₅ := saivrdClampedVec B μ β v w ρ γ N₀ M
  let z₀ : Fin 5 → ℝ := ![S₀, A₀, 0, 0, 0]
  have hglobal : ∀ (S A I V R D : ℝ → ℝ),
      IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D →
      ODE.IsGlobalForwardODESol v₅ Set.univ z₀
        (fun t ↦ ![S t, A t, I t, V t, R t]) := fun S A I V R D hsol ↦ by
    refine ⟨?_, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [z₀, hsol.apply_zero_S, hsol.apply_zero_A, hsol.apply_zero_I,
        hsol.apply_zero_V, hsol.apply_zero_R]
    · have hinv := saivrd_positively_invariant hB hμ hβ hv hw hρ hγ hN₀ hS₀ hA₀ hsol ht
      obtain ⟨_, hL_le, hS_pos, hA_pos, hI_nn, hV_nn, hR_nn, _, _⟩ := hinv
      have hc0 : clampPos M (S t) = S t := clampPos_eq_self hS_pos.le (by dsimp [M]; linarith)
      have hc1 : clampPos M (A t) = A t := clampPos_eq_self hA_pos.le (by dsimp [M]; linarith)
      have hc2 : clampPos M (I t) = I t := clampPos_eq_self hI_nn (by dsimp [M]; linarith)
      have hc3 : clampPos M (V t) = V t := clampPos_eq_self hV_nn (by dsimp [M]; linarith)
      have hc4 : clampPos M (R t) = R t := clampPos_eq_self hR_nn (by dsimp [M]; linarith)
      have hvec : HasDerivAt (fun s ↦ ![S s, A s, I s, V s, R s])
          (v₅ ![S t, A t, I t, V t, R t]) t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · change HasDerivAt S (B - v * clampPos M (S t) -
              (β / N₀) * clampPos M (A t) * clampPos M (S t) - μ * clampPos M (S t)) t
          rw [hc0, hc1]; exact hsol.hasDerivAt_S ht
        · change HasDerivAt A
              ((β / N₀) * clampPos M (A t) * clampPos M (S t) - (w + μ) * clampPos M (A t)) t
          rw [hc0, hc1]; exact hsol.hasDerivAt_A ht
        · change HasDerivAt I (w * clampPos M (A t) - (ρ + γ + μ) * clampPos M (I t)) t
          rw [hc1, hc2]; exact hsol.hasDerivAt_I ht
        · change HasDerivAt V (v * clampPos M (S t) - μ * clampPos M (V t)) t
          rw [hc0, hc3]; exact hsol.hasDerivAt_V ht
        · change HasDerivAt R (γ * clampPos M (I t) - μ * clampPos M (R t)) t
          rw [hc2, hc4]; exact hsol.hasDerivAt_R ht
      exact hvec.hasDerivWithinAt
  have heq5 := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_saivrdClampedVec B μ β v w ρ γ N₀ hM.le)
    (hglobal S₁ A₁ I₁ V₁ R₁ D₁ hsol₁) (hglobal S₂ A₂ I₂ V₂ R₂ D₂ hsol₂)
  have hS_eq : Set.EqOn S₁ S₂ (Set.Ici 0) := fun t ht ↦ congrFun (heq5 ht) 0
  have hA_eq : Set.EqOn A₁ A₂ (Set.Ici 0) := fun t ht ↦ congrFun (heq5 ht) 1
  have hI_eq : Set.EqOn I₁ I₂ (Set.Ici 0) := fun t ht ↦ congrFun (heq5 ht) 2
  have hV_eq : Set.EqOn V₁ V₂ (Set.Ici 0) := fun t ht ↦ congrFun (heq5 ht) 3
  have hR_eq : Set.EqOn R₁ R₂ (Set.Ici 0) := fun t ht ↦ congrFun (heq5 ht) 4
  have hD_eq : Set.EqOn D₁ D₂ (Set.Ici 0) := fun t ht ↦ by
    have hdiff_le : D₁ t - D₂ t ≤ 0 := by
      have hle := nonneg_of_linear_nonneg_deriv_on (f := fun s ↦ -(D₁ s - D₂ s)) (c := 0) ht
        (by simp [hsol₁.apply_zero_D, hsol₂.apply_zero_D]) fun u hu ↦ ?_
      · simpa [hsol₁.apply_zero_D, hsol₂.apply_zero_D] using hle
      · refine ⟨-(ρ * I₁ u - ρ * I₂ u),
          ((hsol₁.hasDerivAt_D hu.1).sub (hsol₂.hasDerivAt_D hu.1)).neg, ?_⟩
        rw [hI_eq hu.1]; ring_nf; exact le_rfl
    have hdiff_ge : 0 ≤ D₁ t - D₂ t := by
      have hle := nonneg_of_linear_nonneg_deriv_on (f := fun s ↦ D₁ s - D₂ s) (c := 0) ht
        (by simp [hsol₁.apply_zero_D, hsol₂.apply_zero_D]) fun u hu ↦ ?_
      · simpa [hsol₁.apply_zero_D, hsol₂.apply_zero_D] using hle
      · refine ⟨ρ * I₁ u - ρ * I₂ u,
          (hsol₁.hasDerivAt_D hu.1).sub (hsol₂.hasDerivAt_D hu.1), ?_⟩
        rw [hI_eq hu.1]; ring_nf; exact le_rfl
    linarith
  exact ⟨hS_eq, hA_eq, hI_eq, hV_eq, hR_eq, hD_eq⟩

/-- Closed-form strictly-positive-parameter non-vacuity witness for `IsSAIVRDSolution` at
`(B, μ, β, v, w, ρ, γ, N₀, S₀, A₀) = (4, 1, 4, 1, 1, 1, 1, 2, 1, 1)`. -/
theorem exists_saivrdSolution_witness :
    IsSAIVRDSolution 4 1 4 1 1 1 1 2 1 1
      (fun _ ↦ 1)
      (fun _ ↦ 1)
      (fun t ↦ (1 - Real.exp (-3 * t)) / 3)
      (fun t ↦ 1 - Real.exp (-t))
      (fun t ↦ 1 / 3 - Real.exp (-t) / 2 + Real.exp (-3 * t) / 6)
      (fun t ↦ t / 3 - (1 - Real.exp (-3 * t)) / 9) := by
  refine ⟨rfl, rfl, by simp, by simp, by simp; ring, by simp, fun t _ ↦ ?_⟩
  have hexp1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  have hexp3 : HasDerivAt (fun s ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t :=
    (((hasDerivAt_id t).const_mul (-3 : ℝ)).exp).congr_deriv (by simp; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)
  · simpa using (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)
  · refine (((hasDerivAt_const t (1 : ℝ)).sub hexp3).div_const 3).congr_deriv ?_
    ring
  · refine ((hasDerivAt_const t (1 : ℝ)).sub hexp1).congr_deriv ?_
    ring
  · refine (((hasDerivAt_const t (1 / 3 : ℝ)).sub (hexp1.div_const 2)).add
      (hexp3.div_const 6)).congr_deriv ?_
    ring
  · refine (((hasDerivAt_id t).div_const 3).sub
      (((hasDerivAt_const t (1 : ℝ)).sub hexp3).div_const 9)).congr_deriv ?_
    ring

/-- Counterexample refuting `N'(t) = B - \mu N(t)` in the proof of `\label{thm2.1}`: whenever
`\mu > 0` and `D(t) > 0`, `B - \mu(S + A + I + V + R) \neq B - \mu(S + A + I + V + R + D)`. -/
theorem erratum_total_population_deriv_counterexample {B μ S A I V R D : ℝ}
    (hμ : 0 < μ) (hD : 0 < D) :
    B - μ * (S + A + I + V + R) ≠ B - μ * (S + A + I + V + R + D) := by
  intro heq
  have : μ * D = 0 := by linarith
  exact mul_ne_zero (ne_of_gt hμ) (ne_of_gt hD) this

/-- Counterexample refuting positive invariance of `saivrdInvariantSet` in `\label{thm2.1}`
when `\rho > 0`: for `(B, μ, β, v, w, ρ, γ, N₀, S₀, A₀) = (4, 1, 4, 1, 1, 1, 1, 2, 1, 1)`, the
exact closed-form solution starts in `saivrdInvariantSet 4 1 2` (`N(0) = 2 \le 6`) but exits at
`t = 12` (`N(12) > 6 = B / \mu + N_0`). -/
theorem erratum_thm2_1_invariantSet_counterexample :
    ∃ S A I V R D : ℝ → ℝ,
      IsSAIVRDSolution 4 1 4 1 1 1 1 2 1 1 S A I V R D ∧
      (S 0, A 0, I 0, V 0, R 0, D 0) ∈ saivrdInvariantSet 4 1 2 ∧
      (S 12, A 12, I 12, V 12, R 12, D 12) ∉ saivrdInvariantSet 4 1 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun t ↦ (1 - Real.exp (-3 * t)) / 3,
    fun t ↦ 1 - Real.exp (-t),
    fun t ↦ 1 / 3 - Real.exp (-t) / 2 + Real.exp (-3 * t) / 6,
    fun t ↦ t / 3 - (1 - Real.exp (-3 * t)) / 9,
    exists_saivrdSolution_witness, ?_, ?_⟩
  · rw [mem_saivrdInvariantSet_iff]
    norm_num
  · rw [mem_saivrdInvariantSet_iff]
    push Not
    intro _
    have hexp12 : Real.exp (-12) ≤ 1 / 13 := by
      rw [Real.exp_neg]
      have h13 : (13 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hexp36 : Real.exp (-3 * 12) ≤ 1 / 37 := by
      rw [show (-3 : ℝ) * 12 = -(36 : ℝ) by norm_num, Real.exp_neg]
      have h37 : (37 : ℝ) ≤ Real.exp 36 := by linarith [Real.add_one_le_exp (36 : ℝ)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith

/-- Direct disproof of the literal universal `\Omega`-invariance claim of `\label{thm2.1}` under
all standing non-negativity and initial-positivity hypotheses, proved from
`erratum_thm2_1_invariantSet_counterexample`. -/
theorem thm2_1_not_invariantSet :
    ¬ (∀ B μ β v w ρ γ N₀ S₀ A₀ : ℝ,
      0 ≤ B → 0 < μ → 0 ≤ β → 0 ≤ v → 0 ≤ w → 0 ≤ ρ → 0 ≤ γ →
      N₀ = S₀ + A₀ → 0 < S₀ → 0 < A₀ →
      ∀ S A I V R D : ℝ → ℝ,
        IsSAIVRDSolution B μ β v w ρ γ N₀ S₀ A₀ S A I V R D →
        ∀ t : ℝ, 0 ≤ t → (S t, A t, I t, V t, R t, D t) ∈ saivrdInvariantSet B μ N₀) := by
  intro hall
  obtain ⟨S, A, I, V, R, D, hsol, _, hnot⟩ := erratum_thm2_1_invariantSet_counterexample
  exact hnot (hall 4 1 4 1 1 1 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) S A I V R D hsol 12 (by norm_num))

end Papers.arxiv_2209_02880
