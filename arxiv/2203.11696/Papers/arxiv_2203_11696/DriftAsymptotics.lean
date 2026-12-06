module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_11696.DriftFullLoop
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# $\epsilon$-Uniform Mode Bounds, Small-$\epsilon$ Full-Loop Asymptotics, and Six-Point Residuals

Proves $\epsilon$-uniform bounds on `basicTildeC` and `driftPerturbSeq ... 0`, mode-series
resummation from an arbitrary zeroth-mode bound, genuine $\mathcal{O}(\epsilon^2)$ Proposition III.2
asymptotics on $[0, \frac{1}{2\delta}]$ across both non-crossing initial-condition regimes
$y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$, $\mathcal{O}(\delta^2)$ six-point implicit residual
bounds on solutions of the drift Riccati ODE (15), and the combined
$\mathcal{O}(\delta^2) + \mathcal{O}(\epsilon^2)$ six-point implicit residual bound
`drift_first_order_implicit_law_full_loop_residual_bound` on solutions of the full drift loop
ODE (14) from `arXiv:2203.11696v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: $\epsilon$-Uniform Bounds on `basicTildeC` and Zeroth-Order Mode Decomposition -/

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith

private theorem abs_exp_sub_one_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hu_le := abs_le.mp hu
  have hexp_le : Real.exp u ≤ 2 := (Real.exp_le_exp.mpr hu_le.2).trans exp_half_le_two
  refine abs_le.mpr ⟨by linarith [Real.add_one_le_exp u, neg_le_abs u, abs_nonneg u], ?_⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [abs_of_nonneg hu0]; nlinarith
  · linarith [Real.exp_le_one_iff.mpr hu0.le, abs_nonneg u]

private theorem integral_sin_mul_period {ω : ℝ} (hω : ω ≠ 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * s) = 0 := by
  let F : ℝ → ℝ := fun s ↦ -Real.cos (ω * s) / ω
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω), HasDerivAt F (Real.sin (ω * s)) s := by
    intro s _
    have h1 := ((Real.hasDerivAt_cos (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).neg.div_const ω
    have h2 : HasDerivAt F (-(-Real.sin (ω * s) * ω) / ω) s :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x ↦ by simp [F]))
    rwa [show -(-Real.sin (ω * s) * ω) / ω = Real.sin (ω * s) by field_simp [hω]] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun s ↦ Real.sin (ω * s)).intervalIntegrable _ _)]
  dsimp [F]; rw [mul_zero, mul_div_cancel₀ _ hω, Real.cos_two_pi, Real.cos_zero, sub_self]

/-- For small $\epsilon > 0$ with $\epsilon(\frac{2\pi}{\omega} + \frac{1}{2\omega}) \le
\frac{1}{2}$, $|\tilde{C}| \le |z_{0,\mathrm{init}}| + 4(\frac{2\pi}{\omega} +
\frac{1}{2\omega})$ uniformly in $\epsilon$. -/
theorem basicTildeC_uniform_bound {ε ω : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (hε_small : ε * (2 * Real.pi / ω + 1 / (2 * ω)) ≤ 1 / 2) (z₀_init : ℝ) :
    |basicTildeC ε 1 ω z₀_init| ≤ |z₀_init| + 4 * (2 * Real.pi / ω + 1 / (2 * ω)) := by
  let T : ℝ := 2 * Real.pi / ω; let B : ℝ := T + 1 / (2 * ω)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hθ_bd := basicTheta_small_eps_bounds hε one_pos hω (by
    have : 0 < 1 / (2 * ω) := by positivity
    change 1 * T * ε ≤ 1 / 2; nlinarith)
  change 1 / 2 ≤ basicTheta ε 1 ω ∧ basicTheta ε 1 ω < 1 ∧
    1 - basicTheta ε 1 ω ≤ 1 * T * ε ∧ 1 * T * ε / 2 ≤ 1 - basicTheta ε 1 ω ∧ _ at hθ_bd
  obtain ⟨_, hθ_lt, _, h1θ_lo, _⟩ := hθ_bd
  have hint_sub : (∫ s in (0 : ℝ)..T, Real.sin (ω * s) * basicIntFactor ε 1 ω s) =
      ∫ s in (0 : ℝ)..T, Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1) := by
    have h1 : Continuous (fun s ↦ Real.sin (ω * s) * basicIntFactor ε 1 ω s) := by
      have := continuous_basicIntFactor ε 1 ω; fun_prop
    rw [show (fun s ↦ Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1)) =
      fun s ↦ Real.sin (ω * s) * basicIntFactor ε 1 ω s - Real.sin (ω * s) by ext s; ring]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 T)
      ((by fun_prop : Continuous fun s ↦ Real.sin (ω * s)).intervalIntegrable 0 T),
      integral_sin_mul_period hω.ne', sub_zero]
  have hint_bd : |∫ s in (0 : ℝ)..T, Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1)| ≤
      T * (2 * ε * B) := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) T,
        |Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1)| ≤ 2 * ε * B := fun s hs ↦ by
      have hu_abs : |-ε * 1 * s + ε * 1 / (2 * ω) * Real.sin (2 * ω * s)| ≤ ε * B := by
        have h1 : |-ε * 1 * s| ≤ ε * T := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε, abs_one, mul_one, abs_of_nonneg hs.1]
          exact mul_le_mul_of_nonneg_left hs.2 hε.le
        have h2 : |ε * 1 / (2 * ω) * Real.sin (2 * ω * s)| ≤ ε / (2 * ω) := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hε, abs_one, mul_one,
            abs_of_pos (by positivity : 0 < 2 * ω)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
            (mul_one _)
        exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [B]; ring)
      have hexp : |basicIntFactor ε 1 ω s - 1| ≤ 2 * ε * B := by
        have h1 := (abs_exp_sub_one_le_two_mul_abs (hu_abs.trans hε_small)).trans
          (mul_le_mul_of_nonneg_left hu_abs zero_le_two)
        rw [← basicIntFactor_def ε 1 ω s] at h1
        linarith [h1]
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hexp (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (C := 2 * ε * B) (fun s hs ↦ by
        rw [Set.uIoc_of_le hT_pos.le] at hs; rw [Real.norm_eq_abs]; exact hpt s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    exact hle.trans_eq (mul_comm _ _)
  rw [basicTildeC_def]
  change |z₀_init + 1 / (1 - basicTheta ε 1 ω) *
    ∫ s in (0 : ℝ)..T, Real.sin (ω * s) * basicIntFactor ε 1 ω s| ≤ |z₀_init| + 4 * B
  rw [hint_sub]
  have hinv_le : 1 / (1 - basicTheta ε 1 ω) ≤ 2 / (ε * T) := by
    calc 1 / (1 - basicTheta ε 1 ω)
      _ ≤ 1 / (1 * T * ε / 2) := one_div_le_one_div_of_le (by positivity) h1θ_lo
      _ = 2 / (ε * T) := by ring
  have hdiv_le : |1 / (1 - basicTheta ε 1 ω) *
      ∫ s in (0 : ℝ)..T, Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1)| ≤ 4 * B := by
    rw [abs_mul, abs_of_pos (div_pos one_pos (sub_pos.mpr hθ_lt))]
    calc 1 / (1 - basicTheta ε 1 ω) *
          |∫ s in (0 : ℝ)..T, Real.sin (ω * s) * (basicIntFactor ε 1 ω s - 1)|
      _ ≤ (2 / (ε * T)) * (T * (2 * ε * B)) :=
          mul_le_mul hinv_le hint_bd (abs_nonneg _) (by positivity)
      _ = 4 * B := by
          rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hε.ne' hT_pos.ne')]; ring
  exact (abs_add_le _ _).trans (add_le_add le_rfl hdiv_le)

/-- Explicit $\epsilon$-independent $O(1)$ bound on $|p_0(t)| + |p_1(t)|$ in the
periodic-exponential mode decomposition of $z_0(t)$. -/
noncomputable def driftZeroModeBound (ω z₀_init : ℝ) : ℝ :=
  (|z₀_init| + 4 * (2 * Real.pi / ω + 1 / (2 * ω))) * 2 +
    (|z₀_init| + 2 * (2 * Real.pi / ω) +
      (|z₀_init| + 4 * (2 * Real.pi / ω + 1 / (2 * ω)))) * 2

/-- Unfolding lemma for `driftZeroModeBound`. -/
theorem driftZeroModeBound_def (ω z₀_init : ℝ) :
    driftZeroModeBound ω z₀_init =
      (|z₀_init| + 4 * (2 * Real.pi / ω + 1 / (2 * ω))) * 2 +
        (|z₀_init| + 2 * (2 * Real.pi / ω) +
          (|z₀_init| + 4 * (2 * Real.pi / ω + 1 / (2 * ω)))) * 2 := by rfl

/-- Uniform $\mathcal{O}(1)$ periodic-exponential mode decomposition for
`driftPerturbSeq ε ω q₀ δ z₀_init 0`: $z_0(t) = p_0(t) + e^{\epsilon t} p_1(t)$ with $T$-periodic
continuous $p_0, p_1$ bounded uniformly by `driftZeroModeBound ω z₀_init`. -/
theorem drift_z0_uniform_mode_decomp {ε ω : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (hε_small : ε * (2 * Real.pi / ω + 1 / (2 * ω)) ≤ 1 / 2) (q₀ δ z₀_init : ℝ) :
    ∃ p₀ p₁ : ℝ → ℝ,
      Function.Periodic p₀ (2 * Real.pi / ω) ∧ Function.Periodic p₁ (2 * Real.pi / ω) ∧
      Continuous p₀ ∧ Continuous p₁ ∧
      (∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init 0 t = p₀ t + Real.exp (ε * t) * p₁ t) ∧
      (∀ t : ℝ, |p₀ t| + |p₁ t| ≤ driftZeroModeBound ω z₀_init) := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let p₁ : ℝ → ℝ := fun t ↦
    basicTildeC ε 1 ω z₀_init * Real.exp (-ε / (2 * ω) * Real.sin (2 * ω * t))
  let p₀ : ℝ → ℝ := fun t ↦ basicScaledPart ε 1 ω z₀_init t / basicIntFactor ε 1 ω t
  have hp₀_per : Function.Periodic p₀ T := fun t ↦ by
    dsimp [p₀]
    rw [basicScaledPart_add_period ε 1 hω.ne' (basicTheta_ne_one (by positivity) hω.ne') z₀_init t,
      basicIntFactor_add_period ε 1 hω.ne' t]
    exact mul_div_mul_left _ _ (basicTheta_ne_zero ε 1 ω)
  have hp₁_per : Function.Periodic p₁ T := fun t ↦ by
    dsimp [p₁, T]
    rw [show 2 * ω * (t + 2 * Real.pi / ω) = (2 * ω * t + 2 * Real.pi) + 2 * Real.pi by
      field_simp [hω.ne']; ring, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hz_eq : ∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init 0 t = p₀ t + Real.exp (ε * t) * p₁ t := by
    intro t
    have hbern : basicBernoulliZ ε 1 ω z₀_init t =
        linearDitherSolution ε ω z₀_init (fun s ↦ Real.sin (ω * s)) t := by
      have hode : ∀ s : ℝ, deriv (basicBernoulliZ ε 1 ω z₀_init) s -
          2 * ε * Real.sin (ω * s) ^ 2 * basicBernoulliZ ε 1 ω z₀_init s = Real.sin (ω * s) := by
        intro s; rw [(hasDerivAt_basicBernoulliZ ε 1 hω.ne' z₀_init s).deriv]
        have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
          rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (ω * s)]
        rw [hcos]; ring
      have heq := eq_linearDitherSolution_of_ode ε hω.ne' (by fun_prop)
        (fun s ↦ (hasDerivAt_basicBernoulliZ ε 1 hω.ne' z₀_init s).differentiableAt) hode t
      rwa [basicBernoulliZ_zero] at heq
    rw [driftPerturbSeq_zero, ← hbern, basicBernoulliZ_def, basicDenom_decomp, add_div]
    have hp1_mul : Real.exp (ε * t) * p₁ t =
        basicTildeC ε 1 ω z₀_init / basicIntFactor ε 1 ω t := by
      symm; rw [div_eq_iff (basicIntFactor_ne_zero ε 1 ω t), basicIntFactor_def]; dsimp [p₁]
      rw [mul_left_comm (Real.exp (ε * t)) (basicTildeC ε 1 ω z₀_init), mul_assoc,
        ← Real.exp_add, ← Real.exp_add,
        show ε * t + -ε / (2 * ω) * Real.sin (2 * ω * t) +
          (-ε * 1 * t + ε * 1 / (2 * ω) * Real.sin (2 * ω * t)) = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hp1_mul, add_comm]
  have hC_bd := basicTildeC_uniform_bound hω hε hε_small z₀_init
  have hεω_half : ε / (2 * ω) ≤ 1 / 2 := by
    have : 0 < ε * T := by positivity
    nlinarith [show ε * (2 * Real.pi / ω + 1 / (2 * ω)) = ε * T + ε / (2 * ω) by dsimp [T]; ring]
  have hp₁_bd : ∀ t : ℝ, |p₁ t| ≤ (|z₀_init| + 4 * (T + 1 / (2 * ω))) * 2 := fun t ↦ by
    dsimp [p₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : -ε / (2 * ω) * Real.sin (2 * ω * t) ≤ 1 / 2 := by
      have : -ε / (2 * ω) * Real.sin (2 * ω * t) = (ε / (2 * ω)) * (-Real.sin (2 * ω * t)) := by
        ring
      nlinarith [Real.neg_one_le_sin (2 * ω * t), show (0 : ℝ) ≤ ε / (2 * ω) by positivity]
    exact mul_le_mul hC_bd ((Real.exp_le_exp.mpr hle).trans exp_half_le_two)
      (Real.exp_pos _).le (by positivity)
  have hp₀_bd : ∀ t : ℝ,
      |p₀ t| ≤ (|z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω)))) * 2 := fun t ↦ by
    let k : ℤ := ⌊t / T⌋; let s : ℝ := t + ((-k : ℤ) : ℝ) * T
    have hs_mem : s ∈ Set.Icc 0 T := by
      have hs_val : s = t - (k : ℝ) * T := by dsimp [s]; push_cast; ring
      rw [hs_val]
      exact ⟨by linarith [(le_div_iff₀ hT_pos).mp (Int.floor_le (t / T))],
        by linarith [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T))]⟩
    have hfac_lo : 1 / 2 ≤ basicIntFactor ε 1 ω s := by
      rw [basicIntFactor_def]
      have harg : -(1 / 2 : ℝ) ≤ -ε * 1 * s + ε * 1 / (2 * ω) * Real.sin (2 * ω * s) := by
        have h1 : ε * s ≤ ε * T := mul_le_mul_of_nonneg_left hs_mem.2 hε.le
        have : ε * 1 / (2 * ω) * Real.sin (2 * ω * s) =
            (ε / (2 * ω)) * Real.sin (2 * ω * s) := by ring
        nlinarith [Real.neg_one_le_sin (2 * ω * s), show (0 : ℝ) ≤ ε / (2 * ω) by positivity,
          show ε * (2 * Real.pi / ω + 1 / (2 * ω)) = ε * T + ε / (2 * ω) by dsimp [T]; ring]
      exact (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] : (1 / 2 : ℝ) ≤
        Real.exp (-(1 / 2 : ℝ))).trans (Real.exp_le_exp.mpr harg)
    have hint_bd : |∫ τ in (0 : ℝ)..s, Real.sin (ω * τ) * basicIntFactor ε 1 ω τ| ≤ 2 * T := by
      have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) s,
          |Real.sin (ω * τ) * basicIntFactor ε 1 ω τ| ≤ 2 := fun τ hτ ↦ by
        rw [abs_mul, abs_of_pos (basicIntFactor_pos ε 1 ω τ)]
        have harg : -ε * 1 * τ + ε * 1 / (2 * ω) * Real.sin (2 * ω * τ) ≤ 1 / 2 := by
          have : ε * 1 / (2 * ω) * Real.sin (2 * ω * τ) =
              (ε / (2 * ω)) * Real.sin (2 * ω * τ) := by ring
          nlinarith [mul_nonneg hε.le hτ.1, Real.sin_le_one (2 * ω * τ),
            show (0 : ℝ) ≤ ε / (2 * ω) by positivity]
        have hexp : basicIntFactor ε 1 ω τ ≤ 2 := by
          rw [basicIntFactor_def]; exact (Real.exp_le_exp.mpr harg).trans exp_half_le_two
        exact (mul_le_mul (Real.abs_sin_le_one _) hexp
          (basicIntFactor_pos _ _ _ _).le zero_le_one).trans_eq (one_mul 2)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := 2) (fun τ hτ ↦ by
          rw [Set.uIoc_of_le hs_mem.1] at hτ; rw [Real.norm_eq_abs]; exact hpt τ ⟨hτ.1.le, hτ.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs_mem.1] at hle
      exact hle.trans (by nlinarith [hs_mem.2])
    have hnum_bd : |basicScaledPart ε 1 ω z₀_init s| ≤
        |z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω))) := by
      rw [basicScaledPart_def, basicDenom_def, one_mul]
      calc |(z₀_init + ∫ τ in (0 : ℝ)..s, Real.sin (ω * τ) * basicIntFactor ε 1 ω τ) -
              basicTildeC ε 1 ω z₀_init|
        _ ≤ |z₀_init + ∫ τ in (0 : ℝ)..s, Real.sin (ω * τ) * basicIntFactor ε 1 ω τ| +
              |basicTildeC ε 1 ω z₀_init| := abs_sub _ _
        _ ≤ (|z₀_init| + |∫ τ in (0 : ℝ)..s, Real.sin (ω * τ) * basicIntFactor ε 1 ω τ|) +
              |basicTildeC ε 1 ω z₀_init| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|z₀_init| + 2 * T) + (|z₀_init| + 4 * (T + 1 / (2 * ω))) :=
            add_le_add (add_le_add le_rfl hint_bd) hC_bd
        _ = |z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω))) := by ring
    rw [(hp₀_per.int_mul (-k) t).symm]; dsimp [p₀]
    rw [abs_div, abs_of_pos (basicIntFactor_pos ε 1 ω s)]
    calc |basicScaledPart ε 1 ω z₀_init s| / basicIntFactor ε 1 ω s
      _ ≤ (|z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω)))) /
            basicIntFactor ε 1 ω s := div_le_div_of_nonneg_right hnum_bd (by positivity)
      _ ≤ (|z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω)))) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) hfac_lo
      _ = (|z₀_init| + 2 * T + (|z₀_init| + 4 * (T + 1 / (2 * ω)))) * 2 := by ring
  exact ⟨p₀, p₁, hp₀_per, hp₁_per,
    (contDiff_basicScaledPart ε 1 ω z₀_init).continuous.div
      (continuous_basicIntFactor ε 1 ω) (basicIntFactor_ne_zero ε 1 ω),
    by dsimp [p₁]; fun_prop, hz_eq,
    fun t ↦ (add_le_add (hp₀_bd t) (hp₁_bd t)).trans_eq (by rw [driftZeroModeBound_def]; ring)⟩

/-! ### Part 2: Mode-Series Resummation from Arbitrary Zeroth-Mode Sup-Norm Bounds -/

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t from funext (fun _ ↦ Finset.sum_insert ha)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem periodic_finset_sum_real {α : Type*} (s : Finset α) {T : ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Function.Periodic (f i) T) :
    Function.Periodic (fun t : ℝ ↦ ∑ i ∈ s, f i t) T :=
  fun t ↦ Finset.sum_congr rfl (fun i hi ↦ hf i hi t)

private theorem sum_Icc_zero_eq_add_Icc_one (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 0 n, F j = F 0 + ∑ j ∈ Finset.Icc 1 n, F j := by
  rw [show Finset.Icc 0 n =
    insert 0 (Finset.Icc 1 n) by ext x; simp; omega, Finset.sum_insert (by simp)]

private theorem linearDitherSolution_zero_finset_sum {α : Type*} (ε ω : ℝ) (s : Finset α)
    {R : α → ℝ → ℝ} (hR : ∀ i ∈ s, Continuous (R i)) (t : ℝ) :
    linearDitherSolution ε ω 0 (fun u ↦ ∑ i ∈ s, R i u) t =
      ∑ i ∈ s, linearDitherSolution ε ω 0 (R i) t := by
  classical
  have hfac : Continuous (fun u : ℝ ↦ (linearDitherFactor ε ω u)⁻¹) :=
    (continuous_linearDitherFactor ε ω).inv₀ (fun u ↦ (linearDitherFactor_pos ε ω u).ne')
  induction s using Finset.induction_on with
  | empty => simp [linearDitherSolution_def]
  | @insert a s ha ih =>
    have hRs : ∀ i ∈ s, Continuous (R i) := fun i hi ↦ hR i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ← ih hRs]; simp only [linearDitherSolution_def, zero_add]
    have hcongr : (∫ u in (0 : ℝ)..t, (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ insert a s, R i u) =
        ∫ u in (0 : ℝ)..t, ((linearDitherFactor ε ω u)⁻¹ * R a u +
          (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ s, R i u) :=
      intervalIntegral.integral_congr (fun u _ ↦ by rw [Finset.sum_insert ha, mul_add])
    rw [hcongr, intervalIntegral.integral_add
      (f := fun u ↦ (linearDitherFactor ε ω u)⁻¹ * R a u)
      (g := fun u ↦ (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ s, R i u)
      ((hfac.mul (hR a (Finset.mem_insert_self a s))).intervalIntegrable 0 t)
      ((hfac.mul (continuous_finset_sum_real s hRs)).intervalIntegrable 0 t), mul_add]

private noncomputable def catMajorant (M₀ Kq : ℝ) (n : ℕ) : ℝ :=
    Kq ^ n * M₀ ^ (n + 1) * (catalan n : ℝ)

private theorem catMajorant_succ (M₀ Kq : ℝ) (n : ℕ) :
    catMajorant M₀ Kq (n + 1) =
      Kq * ∑ a ∈ Finset.range (n + 1), catMajorant M₀ Kq a * catMajorant M₀ Kq (n - a) := by
  have hsum : (∑ a ∈ Finset.range (n + 1), catMajorant M₀ Kq a * catMajorant M₀ Kq (n - a)) =
      Kq ^ n * M₀ ^ (n + 2) * ∑ a ∈ Finset.range (n + 1),
        (catalan a : ℝ) * (catalan (n - a) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a ha ↦ ?_)
    have ha_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    dsimp [catMajorant]
    rw [show Kq ^ a * M₀ ^ (a + 1) * (catalan a : ℝ) *
          (Kq ^ (n - a) * M₀ ^ (n - a + 1) * (catalan (n - a) : ℝ)) =
        (Kq ^ a * Kq ^ (n - a)) * (M₀ ^ (a + 1) * M₀ ^ (n - a + 1)) *
          ((catalan a : ℝ) * (catalan (n - a) : ℝ)) by ring,
      ← pow_add, Nat.add_sub_of_le ha_le, ← pow_add, show a + 1 + (n - a + 1) = n + 2 by omega]
  have hcat : (catalan (n + 1) : ℝ) =
      ∑ a ∈ Finset.range (n + 1), (catalan a : ℝ) * (catalan (n - a) : ℝ) := by
    rw [catalan_succ, Nat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun a ↦ ((catalan a * catalan (n - a) : ℕ) : ℝ))]
    exact Finset.sum_congr rfl (fun _ _ ↦ by push_cast; rfl)
  rw [hsum, ← hcat]; dsimp [catMajorant]; rw [pow_succ']; ring

private theorem catMajorant_summable {M₀ Kq δ : ℝ} (hM₀ : 0 ≤ M₀) (hKq : 0 ≤ Kq) (hδ : 0 ≤ δ)
    (hcrit : 4 * Kq * M₀ * δ ≤ 1) : Summable (fun n : ℕ ↦ catMajorant M₀ Kq n * δ ^ n) := by
  obtain ⟨C, hC⟩ := catalan_stirling_isEquivalent.isBigO.bound
  let C' : ℝ := max C 0
  have hbase : Summable (fun n : ℕ ↦ M₀ * (C' / Real.sqrt Real.pi) * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)))
    :=
    ((Real.summable_one_div_nat_rpow (p := (3 : ℝ) / 2)).mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
  rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [catMajorant]; positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast,
    abs_of_pos (div_pos (pow_pos (by norm_num) n) (by positivity))] at hn
  have hle4 : (Kq * M₀ * δ) ^ n ≤ (1 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  have h1 : catMajorant M₀ Kq n * δ ^ n = M₀ * (Kq * M₀ * δ) ^ n * (catalan n : ℝ) := by
    dsimp [catMajorant]; rw [mul_pow, mul_pow, pow_succ']; ring
  rw [h1]
  calc M₀ * (Kq * M₀ * δ) ^ n * (catalan n : ℝ)
    _ ≤ M₀ * (1 / 4 : ℝ) ^ n *
          (C' * ((4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hle4 hM₀)
          (hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          (by positivity) (by positivity)
    _ = M₀ * (C' / Real.sqrt Real.pi) * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        have h4 : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne', hn_pos.ne']
        rw [show M₀ * (1 / 4 : ℝ) ^ n * C' * 4 ^ n =
          M₀ * C' * ((1 / 4 : ℝ) ^ n * 4 ^ n) by ring, h4, mul_one]

private structure ModeRow (ε ω q₀ δ z₀_init M₀' : ℝ) (n : ℕ) where
  c : ℕ → ℕ → ℝ → ℝ
  b : ℕ → ℕ → ℝ
  per_cont : ∀ j k : ℕ, Function.Periodic (c j k) (2 * Real.pi / ω) ∧ Continuous (c j k)
  b_nonneg : ∀ j k : ℕ, 0 ≤ b j k
  abs_le : ∀ j k : ℕ, ∀ t : ℝ, |c j k t| ≤ b j k
  c00 : 1 ≤ n → c 0 0 = 0
  supp : ∀ j k : ℕ, ¬ (j ≤ n ∧ k < j + 2) → (∀ t : ℝ, c j k t = 0) ∧ b j k = 0
  tot_le : ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2), b j k ≤
    catMajorant M₀' (driftModeOpConst ε ω δ * |q₀|) n
  eq_seq : ∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init n t =
    ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
      Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * c j k t

private theorem sum_mode_collapse {n : ℕ}
    (P : Finset (ℕ × (ℕ × ℕ) × (ℕ × ℕ)))
    (hP : P = Finset.range (n + 1) ×ˢ (Finset.Icc 0 n ×ˢ Finset.range (n + 2)) ×ˢ
      (Finset.Icc 0 n ×ˢ Finset.range (n + 2)))
    (G : ℕ × (ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (hG : ∀ u ∈ P, G u ≠ 0 → u.2.1.1 ≤ u.1 ∧ u.2.1.2 < u.2.1.1 + 2 ∧
      u.2.2.1 ≤ n - u.1 ∧ u.2.2.2 < u.2.2.1 + 2) :
    (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
      ∑ u ∈ P, if u.2.1.1 + u.2.2.1 + 1 = j ∧ u.2.1.2 + u.2.2.2 = k then G u else 0) =
    ∑ u ∈ P, G u := by
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u hu ↦ ?_)
  by_cases h0 : G u = 0
  · simp [h0]
  · obtain ⟨h1, h2, h3, h4⟩ := hG u hu h0
    have hu' : u ∈ Finset.range (n + 1) ×ˢ (Finset.Icc 0 n ×ˢ Finset.range (n + 2)) ×ˢ
        (Finset.Icc 0 n ×ˢ Finset.range (n + 2)) := hP ▸ hu
    have ha_le : u.1 ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hu').1)
    rw [Finset.sum_eq_single (u.2.1.1 + u.2.2.1 + 1)]
    · rw [Finset.sum_eq_single (u.2.1.2 + u.2.2.2)]
      · simp
      · intro k _ hk; exact ite_eq_right_iff.mpr (fun h ↦ (hk h.2.symm).elim)
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro j _ hj
      exact Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right_iff.mpr (fun h ↦ (hj h.1.symm).elim))
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

private theorem sum_rect_eq {m n : ℕ} (hm : m ≤ n) (F : ℕ → ℕ → ℝ)
    (hF : ∀ j k : ℕ, ¬ (j ≤ m ∧ k < j + 2) → F j k = 0) :
    (∑ p ∈ Finset.Icc 0 n ×ˢ Finset.range (n + 2), F p.1 p.2) =
      ∑ j ∈ Finset.Icc 0 m, ∑ k ∈ Finset.range (j + 2), F j k := by
  rw [Finset.sum_product]
  symm
  calc ∑ j ∈ Finset.Icc 0 m, ∑ k ∈ Finset.range (j + 2), F j k
    _ = ∑ j ∈ Finset.Icc 0 m, ∑ k ∈ Finset.range (n + 2), F j k :=
        Finset.sum_congr rfl (fun j hj ↦ Finset.sum_subset
          (Finset.range_mono (by have := (Finset.mem_Icc.mp hj).2; omega))
          (fun k _ hk ↦ hF j k (fun h ↦ hk (Finset.mem_range.mpr h.2))))
    _ = ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (n + 2), F j k :=
        Finset.sum_subset (Finset.Icc_subset_Icc_right hm)
          (fun j _ hj ↦ Finset.sum_eq_zero (fun k _ ↦ hF j k (fun h ↦
            hj (Finset.mem_Icc.mpr ⟨Nat.zero_le j, h.1⟩))))

private theorem modeRow_step {ε ω q₀ δ z₀_init M₀' : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (hM₀' : 0 ≤ M₀') (n : ℕ)
    (prev : ∀ a < n + 1, ModeRow ε ω q₀ δ z₀_init M₀' a) :
    Nonempty (ModeRow ε ω q₀ δ z₀_init M₀' (n + 1)) := by
  let T : ℝ := 2 * Real.pi / ω; let c_op : ℝ := Real.exp (ε / ω) / (δ - ε)
  have hc_op_pos : 0 < c_op := div_pos (Real.exp_pos _) (by linarith)
  let Kq : ℝ := driftModeOpConst ε ω δ * |q₀|
  have hKq_nn : 0 ≤ Kq := by
    dsimp [Kq]; rw [driftModeOpConst_def]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (abs_nonneg q₀)
  let cp (a : ℕ) : ℕ → ℕ → ℝ → ℝ := if h : a < n + 1 then (prev a h).c else 0
  let bp (a : ℕ) : ℕ → ℕ → ℝ := if h : a < n + 1 then (prev a h).b else 0
  have hcp_eq : ∀ a (ha : a < n + 1), cp a = (prev a ha).c :=
    fun a ha ↦ by simp only [cp, ha, ↓reduceDIte]
  have hbp_eq : ∀ a (ha : a < n + 1), bp a = (prev a ha).b :=
    fun a ha ↦ by simp only [bp, ha, ↓reduceDIte]
  let rect := Finset.Icc 0 n ×ˢ Finset.range (n + 2)
  let P : Finset (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := Finset.range (n + 1) ×ˢ rect ×ˢ rect
  let q_for : ℕ → ℕ → ℝ → ℝ := fun j k t ↦ ∑ u ∈ P,
    if u.2.1.1 + u.2.2.1 + 1 = j ∧ u.2.1.2 + u.2.2.2 = k then
      -q₀ * (cp u.1 u.2.1.1 u.2.1.2 t * cp (n - u.1) u.2.2.1 u.2.2.2 t) else 0
  let B_for : ℕ → ℕ → ℝ := fun j k ↦ ∑ u ∈ P,
    if u.2.1.1 + u.2.2.1 + 1 = j ∧ u.2.1.2 + u.2.2.2 = k then
      |q₀| * (bp u.1 u.2.1.1 u.2.1.2 * bp (n - u.1) u.2.2.1 u.2.2.2) else 0
  have hP_a : ∀ u ∈ P, u.1 < n + 1 := fun u hu ↦ Finset.mem_range.mp (Finset.mem_product.mp hu).1
  have hP_na : ∀ u ∈ P, n - u.1 < n + 1 := fun u hu ↦ Nat.lt_succ_of_le (Nat.sub_le n u.1)
  have hq_per : ∀ j k : ℕ, Function.Periodic (q_for j k) T := fun j k ↦
    periodic_finset_sum_real _ (fun u hu t ↦ by
      split_ifs
      · rw [hcp_eq u.1 (hP_a u hu), hcp_eq (n - u.1) (hP_na u hu),
          ((prev u.1 (hP_a u hu)).per_cont _ _).1 t, ((prev (n -
            u.1) (hP_na u hu)).per_cont _ _).1 t]
      · rfl)
  have hq_cont : ∀ j k : ℕ, Continuous (q_for j k) := fun j k ↦
    continuous_finset_sum_real _ (fun u hu ↦ by
      split_ifs
      · rw [hcp_eq u.1 (hP_a u hu), hcp_eq (n - u.1) (hP_na u hu)]
        exact continuous_const.mul (((prev u.1 (hP_a u hu)).per_cont _ _).2.mul
          ((prev (n - u.1) (hP_na u hu)).per_cont _ _).2)
      · exact continuous_const)
  have hB_nn : ∀ j k : ℕ, 0 ≤ B_for j k := fun j k ↦
    Finset.sum_nonneg (fun u hu ↦ by
      split_ifs
      · rw [hbp_eq u.1 (hP_a u hu), hbp_eq (n - u.1) (hP_na u hu)]
        exact mul_nonneg (abs_nonneg q₀) (mul_nonneg
          ((prev u.1 (hP_a u hu)).b_nonneg _ _) ((prev (n - u.1) (hP_na u hu)).b_nonneg _ _))
      · exact le_rfl)
  have hq_abs : ∀ j k : ℕ, ∀ t : ℝ, |q_for j k t| ≤ B_for j k := fun j k t ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u hu ↦ by
      split_ifs
      · rw [hcp_eq u.1 (hP_a u hu), hcp_eq (n - u.1) (hP_na u hu),
          hbp_eq u.1 (hP_a u hu), hbp_eq (n - u.1) (hP_na u hu), abs_mul, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ((prev u.1 (hP_a u hu)).abs_le _ _ t)
          ((prev (n - u.1) (hP_na u hu)).abs_le _ _ t) (abs_nonneg _)
          ((prev u.1 (hP_a u hu)).b_nonneg _ _)) (abs_nonneg q₀)
      · simp))
  have hB_sum : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), B_for j k) =
      |q₀| * ∑ a ∈ Finset.range (n + 1),
        (∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2), bp a j₁ k₁) *
        (∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2), bp (n - a) j₂ k₂) := by
    have hcol := sum_mode_collapse P rfl
      (fun u ↦ |q₀| * (bp u.1 u.2.1.1 u.2.1.2 * bp (n - u.1) u.2.2.1 u.2.2.2)) (fun u hu hne ↦ by
        by_contra hbad
        apply hne
        have h1 := (prev u.1 (hP_a u hu)).supp u.2.1.1 u.2.1.2
        have h2 := (prev (n - u.1) (hP_na u hu)).supp u.2.2.1 u.2.2.2
        rw [hbp_eq u.1 (hP_a u hu), hbp_eq (n - u.1) (hP_na u hu)]
        by_cases hA : u.2.1.1 ≤ u.1 ∧ u.2.1.2 < u.2.1.1 + 2
        · have hB : ¬ (u.2.2.1 ≤ n - u.1 ∧ u.2.2.2 < u.2.2.1 + 2) :=
          fun hb ↦ hbad ⟨hA.1, hA.2, hb.1, hb.2⟩
          rw [(h2 hB).2, mul_zero, mul_zero]
        · rw [(h1 hA).2, zero_mul, mul_zero])
    dsimp [B_for]; rw [hcol]; dsimp [P]
    rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl (fun a ha ↦ ?_)
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.sum_product]
    change (∑ x ∈ rect, ∑ y ∈ rect, |q₀| * (bp a x.1 x.2 * bp (n - a) y.1 y.2)) = _
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul]
    have h1 := sum_rect_eq ha_le (fun j₁ k₁ ↦ bp a j₁ k₁) (fun j₁ k₁ h ↦ by
      rw [hbp_eq a (Finset.mem_range.mp ha)]; exact ((prev a _).supp j₁ k₁ h).2)
    have h2 := sum_rect_eq (Nat.sub_le n a) (fun j₂ k₂ ↦ bp (n - a) j₂ k₂) (fun j₂ k₂ h ↦ by
      rw [hbp_eq (n - a) (Nat.lt_succ_of_le (Nat.sub_le n a))]; exact ((prev (n -
        a) _).supp j₂ k₂ h).2)
    rw [h1, h2]
  have hR_eq : ∀ t : ℝ,
      -driftSignal q₀ δ t * ∑ a ∈ Finset.range (n + 1),
        driftPerturbSeq ε ω q₀ δ z₀_init a t * driftPerturbSeq ε ω q₀ δ z₀_init (n - a) t =
      ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * q_for j k t := fun t ↦ by
    let G := fun u : ℕ × (ℕ × ℕ) × (ℕ × ℕ) ↦
      Real.exp ((((u.2.1.2 + u.2.2.2 : ℕ) : ℝ) * ε - ((u.2.1.1 + u.2.2.1 + 1 : ℕ) : ℝ) * δ) * t) *
        (-q₀ * (cp u.1 u.2.1.1 u.2.1.2 t * cp (n - u.1) u.2.2.1 u.2.2.2 t))
    have hcol := sum_mode_collapse P rfl G (fun u hu hne ↦ by
      by_contra hbad; apply hne; dsimp [G]
      rw [hcp_eq u.1 (hP_a u hu), hcp_eq (n - u.1) (hP_na u hu)]
      by_cases hA : u.2.1.1 ≤ u.1 ∧ u.2.1.2 < u.2.1.1 + 2
      · rw [((prev (n - u.1) (hP_na u hu)).supp _ _ (fun hb ↦ hbad ⟨hA.1, hA.2, hb.1, hb.2⟩)).1 t,
          mul_zero, mul_zero, mul_zero]
      · rw [((prev u.1 (hP_a u hu)).supp _ _ hA).1 t, zero_mul, mul_zero, mul_zero])
    have hrhs : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * q_for j k t) = ∑ u ∈ P, G u := by
      rw [← hcol]; refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
      dsimp [q_for]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rw [mul_zero]
    rw [hrhs, Finset.mul_sum]; dsimp [P]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun a ha ↦ ?_)
    have ha1 := Finset.mem_range.mp ha; have ha2 := Nat.lt_succ_of_le (Nat.sub_le n a)
    rw [(prev a ha1).eq_seq t, (prev (n - a) ha2).eq_seq t, driftSignal_def, Finset.sum_product]
    have h1 := sum_rect_eq (Nat.lt_succ_iff.mp ha1)
      (fun j₁ k₁ ↦ Real.exp (((k₁ : ℝ) * ε - (j₁ : ℝ) * δ) * t) * (prev a ha1).c j₁ k₁ t)
      (fun j₁ k₁ h ↦ by rw [((prev a ha1).supp j₁ k₁ h).1 t, mul_zero])
    have h2 := sum_rect_eq (Nat.sub_le n a)
      (fun j₂ k₂ ↦ Real.exp (((k₂ : ℝ) * ε - (j₂ : ℝ) * δ) * t) * (prev (n - a) ha2).c j₂ k₂ t)
      (fun j₂ k₂ h ↦ by rw [((prev (n - a) ha2).supp j₂ k₂ h).1 t, mul_zero])
    rw [← h1, ← h2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₁ _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₂ _ ↦ ?_)
    dsimp [G]; push_cast
    have hexp : Real.exp (-δ * t) * Real.exp (((p₁.2 : ℝ) * ε - (p₁.1 : ℝ) * δ) * t) *
          Real.exp (((p₂.2 : ℝ) * ε - (p₂.1 : ℝ) * δ) * t) =
        Real.exp ((((p₁.2 : ℝ) + (p₂.2 : ℝ)) * ε - ((p₁.1 : ℝ) + (p₂.1 : ℝ) + 1) * δ) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp, hcp_eq a ha1, hcp_eq (n - a) ha2]; ring
  have hmode_exists : ∀ j k : ℕ, 1 ≤ j ∧ k ≤ j + 1 → ∃ pair : (ℝ → ℝ) × (ℝ → ℝ),
      Function.Periodic pair.1 T ∧ Function.Periodic pair.2 T ∧
      Continuous pair.1 ∧ Continuous pair.2 ∧
      (∀ t : ℝ, linearDitherSolution ε ω 0
        (fun s ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * q_for j k s) t =
        Real.exp (ε * t) * pair.1 t + Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * pair.2 t) ∧
      (∀ t : ℝ, |pair.1 t| ≤ c_op * B_for j k) ∧ (∀ t : ℝ, |pair.2 t| ≤ c_op * B_for j k) := by
    intro j k ⟨hj1, hk_le⟩
    have hgap : δ - ε ≤ ε - ((k : ℝ) * ε - (j : ℝ) * δ) := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk_le
      nlinarith
    obtain ⟨p₁, p₂, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hsol, hp₁_le, hp₂_le⟩ :=
      driftcalclem_zero_init_bounded hω (lt_of_lt_of_le (by linarith) hgap) (hB_nn j k)
        (hq_cont j k) (hq_per j k) (hq_abs j k)
    have hcoeff_le : Real.exp (|ε| / ω) / (ε - ((k : ℝ) * ε - (j : ℝ) * δ)) * B_for j k ≤
        c_op * B_for j k := by
      rw [abs_of_pos hε]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hgap) (hB_nn j k)
    exact ⟨(p₁, p₂), hp₁_per, hp₂_per, hp₁_c1.continuous, hp₂_c1.continuous, hsol,
      fun t ↦ (hp₁_le t).trans hcoeff_le, fun t ↦ (hp₂_le t).trans hcoeff_le⟩
  classical
  let pair_ch : ℕ → ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun j k ↦
    if h : 1 ≤ j ∧ k ≤ j + 1 then (hmode_exists j k h).choose else (0, 0)
  have hp_spec : ∀ j k : ℕ, 1 ≤ j → k ≤ j + 1 →
      Function.Periodic (pair_ch j k).1 T ∧ Function.Periodic (pair_ch j k).2 T ∧
      Continuous (pair_ch j k).1 ∧ Continuous (pair_ch j k).2 ∧
      (∀ t : ℝ, linearDitherSolution ε ω 0
        (fun s ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * q_for j k s) t =
        Real.exp (ε * t) * (pair_ch j k).1 t +
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * (pair_ch j k).2 t) ∧
      (∀ t : ℝ, |(pair_ch j k).1 t| ≤ c_op * B_for j k) ∧
      (∀ t : ℝ, |(pair_ch j k).2 t| ≤ c_op * B_for j k) := fun j k hj hk ↦ by
    have hdef : pair_ch j k = (hmode_exists j k ⟨hj, hk⟩).choose := by simp [pair_ch, hj, hk]
    rw [hdef]; exact (hmode_exists j k ⟨hj, hk⟩).choose_spec
  let coeff_next : ℕ → ℕ → ℝ → ℝ := fun j k ↦
    if j = 0 then
      if k = 1 then fun t ↦ ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2),
        (pair_ch j' k').1 t
      else 0
    else if j ≤ n + 1 ∧ k ≤ j + 1 then (pair_ch j k).2 else 0
  let bound_next : ℕ → ℕ → ℝ := fun j k ↦
    if j = 0 then
      if k = 1 then c_op * ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2), B_for j' k'
      else 0
    else if j ≤ n + 1 ∧ k ≤ j + 1 then c_op * B_for j k else 0
  refine ⟨⟨coeff_next, bound_next, ?_, ?_, ?_, fun _ ↦ by simp [coeff_next], ?_, ?_, ?_⟩⟩
  · intro j k; dsimp [coeff_next]; split_ifs with hj hk hjk
    · exact ⟨periodic_finset_sum_real _ (fun j' hj' ↦ periodic_finset_sum_real _ (fun k' hk' ↦
          (hp_spec j' k' (Finset.mem_Icc.mp hj').1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).1)),
        continuous_finset_sum_real _ (fun j' hj' ↦ continuous_finset_sum_real _ (fun k' hk' ↦
          (hp_spec j' k' (Finset.mem_Icc.mp hj').1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).2.2.1))⟩
    · exact ⟨fun _ ↦ rfl, continuous_const⟩
    · exact ⟨(hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.1,
        (hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.2.2.1⟩
    · exact ⟨fun _ ↦ rfl, continuous_const⟩
  · intro j k; dsimp [bound_next]; split_ifs
    · exact mul_nonneg hc_op_pos.le (Finset.sum_nonneg (fun j' _ ↦
        Finset.sum_nonneg (fun k' _ ↦ hB_nn j' k')))
    · exact le_rfl
    · exact mul_nonneg hc_op_pos.le (hB_nn j k)
    · exact le_rfl
  · intro j k t; dsimp [coeff_next, bound_next]; split_ifs with hj hk hjk
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j' hj' ↦ ?_))
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k' hk' ↦
        (hp_spec j' k' (Finset.mem_Icc.mp hj').1
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).2.2.2.2.2.1 t))
    · simp
    · exact (hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.2.2.2.2.2 t
    · simp
  · intro j k hnot; dsimp [coeff_next, bound_next]
    split_ifs with hj hk hjk <;> try exact ⟨fun _ ↦ rfl, rfl⟩
    all_goals omega
  · rw [sum_Icc_zero_eq_add_Icc_one, catMajorant_succ]
    have hj0 : ∑ k ∈ Finset.range (0 + 2), bound_next 0 k =
        c_op * ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2), B_for j' k' := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [bound_next]
    have hj_pos : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), bound_next j k) =
        c_op * ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), B_for j k := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun k hk ↦ ?_))
      have hj_ne : j ≠ 0 := by have := Finset.mem_Icc.mp hj; omega
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [bound_next]; rw [ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨(Finset.mem_Icc.mp hj).2, hk_le⟩).elim)]
    rw [hj0, hj_pos, ← add_mul, hB_sum]
    have hcoeff : c_op + c_op = driftModeOpConst ε ω δ := by
      dsimp [c_op]; rw [driftModeOpConst_def]; ring
    rw [hcoeff, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha ↦ ?_)) hKq_nn
    have ha1 := Finset.mem_range.mp ha; have ha2 := Nat.lt_succ_of_le (Nat.sub_le n a)
    rw [hbp_eq a ha1, hbp_eq (n - a) ha2]
    exact mul_le_mul (prev a ha1).tot_le (prev (n - a) ha2).tot_le
      (Finset.sum_nonneg (fun j₂ _ ↦ Finset.sum_nonneg (fun k₂ _ ↦ (prev (n -
        a) ha2).b_nonneg j₂ k₂)))
      (by dsimp [catMajorant]; positivity)
  · intro t; rw [driftPerturbSeq_succ, funext hR_eq]
    have hcont_j : ∀ j ∈ Finset.Icc 1 (n + 1),
        Continuous (fun u : ℝ ↦ ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) := fun j _ ↦
      continuous_finset_sum_real _ (fun k _ ↦ by have := hq_cont j k; fun_prop)
    rw [linearDitherSolution_zero_finset_sum ε ω _ hcont_j t]
    have hinner : ∀ j ∈ Finset.Icc 1 (n + 1),
        linearDitherSolution ε ω 0 (fun u ↦ ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) t =
        Real.exp (ε * t) * (∑ k ∈ Finset.range (j + 2), (pair_ch j k).1 t) +
          ∑ k ∈ Finset.range (j + 2),
            Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * (pair_ch j k).2 t := fun j hj ↦ by
      have hcont_k : ∀ k ∈ Finset.range (j + 2),
          Continuous (fun u : ℝ ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) :=
        fun k _ ↦ by have := hq_cont j k; fun_prop
      rw [linearDitherSolution_zero_finset_sum ε ω _ hcont_k t, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k hk ↦ (hp_spec j k (Finset.mem_Icc.mp hj).1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2.2.2.1 t)
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_zero_eq_add_Icc_one]
    congr 1
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [coeff_next]
    · refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun k hk ↦ ?_))
      have hj_ne : j ≠ 0 := by have := Finset.mem_Icc.mp hj; omega
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [coeff_next]; rw [ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨(Finset.mem_Icc.mp hj).2, hk_le⟩).elim)]

private noncomputable def buildModeRow {ε ω q₀ δ z₀_init M₀ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (hM₀ : 0 ≤ M₀)
    {p₀_0 p₁_0 : ℝ → ℝ}
    (hp₀_0 : Function.Periodic p₀_0 (2 * Real.pi / ω) ∧ Continuous p₀_0)
    (hp₁_0 : Function.Periodic p₁_0 (2 * Real.pi / ω) ∧ Continuous p₁_0)
    (hz0 : ∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init 0 t = p₀_0 t + Real.exp (ε * t) * p₁_0 t)
    (hp0_bd : ∀ t : ℝ, |p₀_0 t| + |p₁_0 t| ≤ M₀) :
    ∀ n : ℕ, ModeRow ε ω q₀ δ z₀_init (2 * M₀) n
  | 0 =>
    let coeff : ℕ → ℕ → ℝ → ℝ := fun j k ↦
      if j = 0 ∧ k = 0 then p₀_0 else if j = 0 ∧ k = 1 then p₁_0 else 0
    let bound : ℕ → ℕ → ℝ := fun j k ↦ if j = 0 ∧ (k = 0 ∨ k = 1) then M₀ else 0
    ⟨coeff, bound,
      fun j k ↦ by dsimp [coeff]; split_ifs; exacts [hp₀_0, hp₁_0, ⟨fun _ ↦ rfl, continuous_const⟩],
      fun j k ↦ by dsimp [bound]; split_ifs; exacts [hM₀, le_rfl],
      fun j k t ↦ by
        dsimp [coeff, bound]
        by_cases hj : j = 0
        · by_cases hk0 : k = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, hk0⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, Or.inl hk0⟩ h)]
            exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hp0_bd t)
          · by_cases hk1 : k = 1
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hk0),
                ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, hk1⟩ h),
                ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, Or.inr hk1⟩ h)]
              exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hp0_bd t)
            · simp [hj, hk0, hk1]
        · simp [hj],
      fun h ↦ by omega,
      fun j k hnot ↦ by
        dsimp [coeff, bound]; split_ifs with h0 h1 <;> simp_all,
      by rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one]
         simp [bound, catMajorant]; ring_nf; exact le_rfl,
      fun t ↦ by
        rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one]
        simp [coeff, hz0 t]⟩
  | n + 1 =>
    Classical.choice (modeRow_step hε hεδ hω (by linarith) n (fun a _ ↦
      buildModeRow hε hεδ hω hM₀ hp₀_0 hp₁_0 hz0 hp0_bd a))

/-- Mode-series resummation on $[0, \infty)$ using an arbitrary zeroth-mode periodic decomposition
$z_0(t) = p_{0,0}(t) + e^{\epsilon t} p_{1,0}(t)$ bounded by $|p_{0,0}(t)| + |p_{1,0}(t)| \le
M_0$ and $4 K(\epsilon,\omega,\delta) |q_0| M_0 \delta \le \frac{1}{2}$. -/
theorem drifttheorem_of_mode0_bound {ε ω q₀ δ z₀_init M₀ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (hM₀ : 0 ≤ M₀)
    {p₀_0 p₁_0 : ℝ → ℝ}
    (hp₀_0 : Function.Periodic p₀_0 (2 * Real.pi / ω) ∧ Continuous p₀_0)
    (hp₁_0 : Function.Periodic p₁_0 (2 * Real.pi / ω) ∧ Continuous p₁_0)
    (hz0 : ∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init 0 t = p₀_0 t + Real.exp (ε * t) * p₁_0 t)
    (hp0_bd : ∀ t : ℝ, |p₀_0 t| + |p₁_0 t| ≤ M₀)
    (hcrit : 4 * driftModeOpConst ε ω δ * |q₀| * M₀ * δ ≤ 1 / 2) :
    ∃ P : ℕ → ℕ → ℝ → ℝ,
      (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
      ∀ t : ℝ, 0 ≤ t →
        Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖) ∧
        Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * t)) ^ j *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t) ∧
        ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n =
          ∑' j : ℕ, (δ * Real.exp (-δ * t)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t := by
  have hδ : 0 < δ := hε.trans hεδ
  let M₀' : ℝ := 2 * M₀; let Kq : ℝ := driftModeOpConst ε ω δ * |q₀|
  have hKq_nn : 0 ≤ Kq := by
    dsimp [Kq]; rw [driftModeOpConst_def]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (abs_nonneg q₀)
  have hβ_sum : Summable (fun n : ℕ ↦ catMajorant M₀' Kq n * δ ^ n) :=
    catMajorant_summable (by positivity) hKq_nn hδ.le (by dsimp [M₀', Kq]; linarith)
  let rows := buildModeRow hε hεδ hω hM₀ hp₀_0 hp₁_0 hz0 hp0_bd
  let coeff : ℕ → ℕ → ℕ → ℝ → ℝ := fun n ↦ (rows n).c
  let p₀ : ℕ → ℝ → ℝ := fun n ↦ coeff n 0 1
  let P : ℕ → ℕ → ℝ → ℝ := driftResummedModeCoeff p₀_0 p₁_0 p₀ coeff δ
  have hbound_entry : ∀ n j k : ℕ, j ≤ n → k ∈ Finset.range (j + 2) → ∀ t : ℝ,
      |coeff n j k t| ≤ catMajorant M₀' Kq n := fun n j k hjn hk t ↦
    ((rows n).abs_le j k t).trans
      ((Finset.single_le_sum (fun k' _ ↦ (rows n).b_nonneg j k') hk).trans
        ((Finset.single_le_sum (f := fun j' ↦ ∑ k' ∈ Finset.range (j' + 2), (rows n).b j' k')
          (fun j' _ ↦ Finset.sum_nonneg (fun k' _ ↦ (rows n).b_nonneg j' k'))
          (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjn⟩)).trans (rows n).tot_le))
  have hshift_sum : ∀ j : ℕ,
      Summable (fun m : ℕ ↦ (δ ^ j)⁻¹ * (catMajorant M₀' Kq (j + m) * δ ^ (j + m))) := fun j ↦
    (((summable_nat_add_iff j).mpr hβ_sum).congr (fun m ↦ by rw [Nat.add_comm])).mul_left _
  have hshift_bd : ∀ j k : ℕ, k ∈ Finset.range (j + 2) → ∀ m : ℕ, ∀ t : ℝ,
      ‖δ ^ m * coeff (j + m) j k t‖ ≤
        (δ ^ j)⁻¹ * (catMajorant M₀' Kq (j + m) * δ ^ (j + m)) := fun j k hk m t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), pow_add]
    rw [show (δ ^ j)⁻¹ * (catMajorant M₀' Kq (j + m) * (δ ^ j * δ ^ m)) =
      δ ^ m * catMajorant M₀' Kq (j + m) by field_simp [(pow_pos hδ j).ne']]
    exact mul_le_mul_of_nonneg_left (hbound_entry (j + m) j k (Nat.le_add_right j m) hk t)
      (pow_nonneg hδ.le _)
  let P' : ℕ → ℕ → ℝ → ℝ := fun j k ↦ if k < j + 2 then P j k else 0
  have hP'_per_cont : ∀ j k : ℕ, Function.Periodic (P' j k) (2 * Real.pi / ω) ∧
    Continuous (P' j k) := by
    intro j k; dsimp [P']; split_ifs with hk_lt
    · refine ⟨periodic_driftResummedModeCoeff hp₀_0.1 hp₁_0.1
        (fun n ↦ ((rows n).per_cont 0 1).1) (fun n j' k' ↦ ((rows n).per_cont j' k').1) δ j k, ?_⟩
      rw [show P j k = fun t ↦ if j = 0 then
          if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑' m : ℕ, δ ^ (m + 1) * p₀ (m + 1) t
          else 0 else ∑' m : ℕ, δ ^ m * coeff (j + m) j k t from
        funext (driftResummedModeCoeff_def p₀_0 p₁_0 p₀ coeff δ j k)]
      split_ifs with hj hk0 hk1
      · exact hp₀_0.2
      · exact hp₁_0.2.add (continuous_tsum
          (fun m ↦ continuous_const.mul ((rows (m + 1)).per_cont 0 1).2)
          ((summable_nat_add_iff 1).mpr hβ_sum) (fun m t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), mul_comm]
            exact mul_le_mul_of_nonneg_right
              (hbound_entry (m + 1) 0 1 (Nat.zero_le _) (Finset.mem_range.mpr (by omega)) t)
              (pow_nonneg hδ.le _)))
      · exact continuous_const
      · exact continuous_tsum (fun m ↦ continuous_const.mul ((rows (j + m)).per_cont j k).2)
          (hshift_sum j) (hshift_bd j k (Finset.mem_range.mpr hk_lt))
    · exact ⟨fun _ ↦ rfl, continuous_const⟩
  refine ⟨P', hP'_per_cont, fun t ht ↦ ?_⟩
  have hexp_le : ∀ j k : ℕ, k ≤ j + 1 →
    Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) ≤ Real.exp (ε * t) :=
    fun j k hk_le ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
      have : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk_le
      have : 0 ≤ (j : ℝ) * (δ - ε) := mul_nonneg (Nat.cast_nonneg j) (by linarith)
      nlinarith) ht)
  have hzn_eq : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      driftPerturbSeq ε ω q₀ δ z₀_init n s = Real.exp (ε * s) * p₀ n s +
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * coeff n j k s := fun n hn s ↦ by
    have h := (rows n).eq_seq s
    rw [sum_Icc_zero_eq_add_Icc_one, Finset.sum_range_succ, Finset.sum_range_one] at h
    have h0s : coeff n 0 0 s = 0 := congrFun ((rows n).c00 hn) s
    simpa [p₀, coeff, h0s] using h
  have hz_norm_sum : Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ n), (rows n).eq_seq t]
      have hsum_le : |∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
            Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * coeff n j k t| ≤
          Real.exp (ε * t) * catMajorant M₀' Kq n := by
        calc |∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
                Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * coeff n j k t|
          _ ≤ ∑ j ∈ Finset.Icc 0 n, |∑ k ∈ Finset.range (j + 2),
                Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * coeff n j k t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
                Real.exp (ε * t) * (rows n).b j k :=
              Finset.sum_le_sum (fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum (fun k hk ↦ by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul (hexp_le j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
                    ((rows n).abs_le j k t) (abs_nonneg _) (Real.exp_pos _).le)))
          _ ≤ Real.exp (ε * t) * catMajorant M₀' Kq n := by
              simp_rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (rows n).tot_le (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hδ.le n)]) (hβ_sum.mul_left _)
  let Ψ : ℕ × ℕ → ℝ := fun rj ↦ if rj.2 ≤ rj.1 then
      (∑ k ∈ Finset.range (rj.2 + 3), Real.exp (((k : ℝ) * ε - ((rj.2 + 1 : ℕ) : ℝ) * δ) * t) *
        coeff (rj.1 + 1) (rj.2 + 1) k t) * δ ^ (rj.1 + 1)
    else 0
  have hΨ_grid : Summable Ψ := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ summable_of_ne_finset_zero (s := Finset.range (r + 1)) (fun j hj ↦ by
        simp [Ψ, show ¬ j ≤ r by rw [Finset.mem_range, not_lt] at hj; omega]),
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _)) (fun r ↦ by
        rw [tsum_eq_sum (s := Finset.range (r + 1))]
        · have h1 : (∑ j ∈ Finset.range (r + 1), ‖Ψ (r, j)‖) ≤
              ∑ j ∈ Finset.range (r + 1), Real.exp (ε * t) *
                (∑ k ∈ Finset.range (j + 3), (rows (r + 1)).b (j + 1) k) * δ ^ (r + 1) :=
            Finset.sum_le_sum (fun j hj ↦ by
              have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [Real.norm_eq_abs]; dsimp [Ψ]
              rw [ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim), abs_mul, abs_of_pos (pow_pos hδ _)]
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ.le _)
              rw [Finset.mul_sum]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul (hexp_le (j + 1) k (by have := Finset.mem_range.mp hk; omega))
                  ((rows (r + 1)).abs_le (j + 1) k t) (abs_nonneg _) (Real.exp_pos _).le)))
          have hpull : (∑ j ∈ Finset.range (r + 1), Real.exp (ε * t) *
                (∑ k ∈ Finset.range (j + 3), (rows (r + 1)).b (j + 1) k) * δ ^ (r + 1)) =
              Real.exp (ε * t) *
                ((∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range (j + 2), (rows (r + 1)).b j k) *
                  δ ^ (r + 1)) := by
            rw [show Finset.Icc 1 (r + 1) = Finset.Ico 1 (r + 2) from rfl, ← Finset.sum_Ico_add'
              (fun j ↦ ∑ k ∈ Finset.range (j + 2), (rows (r + 1)).b j k) 0 (r + 1) 1,
              Nat.Ico_zero_eq_range, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
          have hsub : (∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range (j + 2), (rows (r +
            1)).b j k) ≤
              ∑ j ∈ Finset.Icc 0 (r + 1), ∑ k ∈ Finset.range (j + 2), (rows (r + 1)).b j k := by
            rw [sum_Icc_zero_eq_add_Icc_one]
            linarith [Finset.sum_nonneg (s :=
              Finset.range (0 + 2)) (fun k _ ↦ (rows (r + 1)).b_nonneg 0 k)]
          exact h1.trans (hpull.le.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hsub.trans (rows (r + 1)).tot_le) (pow_nonneg hδ.le _))
            (Real.exp_pos _).le))
        · intro j hj; simp [Ψ, show ¬ j ≤ r by rw [Finset.mem_range, not_lt] at hj; omega])
        (((summable_nat_add_iff 1).mpr hβ_sum).mul_left _)⟩
  obtain ⟨_, hrhs_sum, hresum⟩ :=
    drifttheorem_resum ε δ (driftPerturbSeq ε ω q₀ δ z₀_init) p₀_0 p₁_0 p₀ coeff hz0 hzn_eq t
      (Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hβ_sum) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hbound_entry (m + 1) 0 1 (Nat.zero_le _) (Finset.mem_range.mpr (by omega)) t)
          (pow_nonneg hδ.le _)))
      (fun j k hk ↦ Summable.of_norm_bounded (hshift_sum (j + 1)) (fun m ↦ hshift_bd (j +
        1) k hk m t))
      hΨ_grid
  have hrhs_congr : (fun j : ℕ ↦ δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
        ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t) =
      fun j : ℕ ↦ (δ * Real.exp (-δ * t)) ^ j *
        ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P' j k t := by
    ext j
    rw [show (δ * Real.exp (-δ * t)) ^ j = δ ^ j * Real.exp (-(j : ℝ) * δ * t) by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring]
    congr 1; refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    dsimp [P']; rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mp hk)).elim)]
  rw [hrhs_congr] at hrhs_sum hresum
  exact ⟨hz_norm_sum, hrhs_sum, hresum⟩

/-! ### Part 3: Full-Loop $\mathcal{O}(\epsilon^2)$ Mode-Resummation Asymptotics -/

/-- End-to-end Proposition III.2 $\mathcal{O}(\epsilon^2)$ error
asymptotic as $\epsilon \to 0^+$ on $[0, \frac{1}{2\delta}]$ for fixed $\delta > 0$, fixed $q_0$,
and both non-crossing initial conditions $y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$ along
solutions of the full drift loop ODE (14). -/
theorem drifttheorem_full_loop_isBigO_eps_sq (L ω y₀ δ q₀ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hδ : 0 < δ)
    (hq₀_bd : |q₀| ≤ min (min |y₀⁻¹| |y₀⁻¹ + 2 / ω| /
        (2 * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2))
      (min (1 / (96 * (|y₀⁻¹| + 1 / δ))) (1 / (64 * driftZeroModeBound ω y₀⁻¹))))
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀) :
    ∃ P : ℝ → ℕ → ℕ → ℝ → ℝ, ∃ C ≥ 0,
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ j k : ℕ, Function.Periodic (P ε j k) (2 * Real.pi / ω) ∧ Continuous (P ε j k)) ∧
        ∀ s ∈ Set.Icc 0 (driftHorizon δ),
          Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s) ∧
          |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
            ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
              ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s| ≤
            C * ε ^ 2) ∧
      (fun ε : ℝ ↦ sSup ((fun s : ℝ ↦
        |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
          ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s|) ''
        Set.Icc 0 (driftHorizon δ))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2) := by
  let z₀_init : ℝ := y₀⁻¹
  let m_z : ℝ := min |z₀_init| |z₀_init + 2 / ω|
  let M : ℝ := |z₀_init| + 2 / ω + m_z / 2
  let y_min : ℝ := M⁻¹
  let M₀ : ℝ := driftZeroModeBound ω z₀_init
  have hm_z_nn : 0 ≤ m_z := le_min (abs_nonneg _) (abs_nonneg _)
  have hy_min_pos : 0 < y_min := by dsimp [y_min, M]; positivity
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]; rw [driftZeroModeBound_def]; have : 0 < 2 * Real.pi / ω := by positivity
    positivity
  let α₀_unif : ℝ := 2 * |z₀_init| + 4 * driftHorizon δ
  let C : ℝ := driftHorizon δ * (y_min⁻¹) ^ 2 *
    Real.exp ((2 + δ * |q₀| * (y_min⁻¹ + 2 * α₀_unif)) * driftHorizon δ)
  have hC_nn : 0 ≤ C := by dsimp [C]; rw [driftHorizon_def]; positivity
  obtain ⟨ε₀, hε₀_pos, hex⟩ := drift_loop_exists_unique_on_horizon L q₀ hω hy₀ hδ
    (hq₀_bd.trans (min_le_left _ _))
  let ε₁ : ℝ := min 1 (min (δ / 2) (1 / (2 * (2 * Real.pi / ω + 1 / (2 * ω)))))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (lt_min (half_pos hδ) (by positivity))
  have hpoint_ev : ∀ ε ∈ Set.Ioc 0 ε₁,
      IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀ ∧
      (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s|) →
      ∃ Pε : ℕ → ℕ → ℝ → ℝ,
        (∀ j k : ℕ, Function.Periodic (Pε j k) (2 * Real.pi / ω) ∧ Continuous (Pε j k)) ∧
        ∀ s ∈ Set.Icc 0 (driftHorizon δ),
          Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * Pε j k s) ∧
          |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
            ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
              ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * Pε j k s| ≤ C * ε ^ 2 := by
    intro ε hε_ioc ⟨hx_sol, hx0, hy_lo⟩
    have hε : 0 < ε := hε_ioc.1
    have hε1 : ε ≤ 1 := hε_ioc.2.trans (min_le_left _ _)
    have hε_half_δ : ε ≤ δ / 2 := hε_ioc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεδ : ε < δ := hε_half_δ.trans_lt (half_lt_self hδ)
    have hε_small : ε * (2 * Real.pi / ω + 1 / (2 * ω)) ≤ 1 / 2 := by
      have h := hε_ioc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hB : 0 < 2 * Real.pi / ω + 1 / (2 * ω) := by positivity
      calc ε * (2 * Real.pi / ω + 1 / (2 * ω))
        _ ≤ 1 / (2 * (2 * Real.pi / ω + 1 / (2 * ω))) * (2 * Real.pi / ω + 1 / (2 * ω)) :=
            mul_le_mul_of_nonneg_right h hB.le
        _ = 1 / 2 := by field_simp [hB.ne']
    have hεω_half : 2 * ε / ω ≤ 1 / 2 := by
      have hpi : 4 / ω ≤ 2 * Real.pi / ω + 1 / (2 * ω) := by
        have := Real.two_le_pi
        linarith [div_le_div_of_nonneg_right (by linarith : (4 : ℝ) ≤ 2 * Real.pi) hω.le,
          show (0 : ℝ) < 1 / (2 * ω) by positivity]
      have hm := mul_le_mul_of_nonneg_left hpi hε.le
      have heq : 2 * ε / ω = (ε * (4 / ω)) / 2 := by ring
      linarith
    have hε_hor : ε * driftHorizon δ ≤ 1 / 4 := by
      rw [driftHorizon_def]; calc ε * (1 / (2 * δ)) ≤ (δ / 2) * (1 / (2 * δ)) := by gcongr
        _ = 1 / 4 := by field_simp [hδ.ne']; ring
    have hexp2ω : Real.exp (2 * ε / ω) ≤ 2 := (Real.exp_le_exp.mpr hεω_half).trans exp_half_le_two
    have hexpω : Real.exp (ε / ω) ≤ 2 := (Real.exp_le_exp.mpr (by
      linarith [show ε / ω = (2 * ε / ω) / 2 by ring])).trans exp_half_le_two
    have hexp_a0 : Real.exp (ε / (2 * ω) + ε * driftHorizon δ) ≤ 2 := (Real.exp_le_exp.mpr (by
      linarith [show ε / (2 * ω) = (2 * ε / ω) / 4 by ring])).trans exp_half_le_two
    have hΓ : driftGamma ε ω q₀ δ z₀_init < 1 := by
      rw [driftGamma_def]
      have hq_le := hq₀_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hm := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 48 * (|z₀_init| + 1 / δ))
      have h48 : 48 * |q₀| * (|z₀_init| + 1 / δ) ≤ 1 / 2 := by
        have hne : |z₀_init| + 1 / δ ≠ 0 := by positivity
        calc 48 * |q₀| * (|z₀_init| + 1 / δ) = 48 * (|z₀_init| + 1 / δ) * |q₀| := by ring
          _ ≤ 48 * (|z₀_init| + 1 / δ) * (1 / (96 * (|z₀_init| + 1 / δ))) := hm
          _ = 1 / 2 := by field_simp [hne]; ring
      nlinarith [mul_le_mul_of_nonneg_right hexp2ω
        (by positivity : 0 ≤ 24 * |q₀| * (|z₀_init| + 1 / δ))]
    have hcrit : 4 * driftModeOpConst ε ω δ * |q₀| * M₀ * δ ≤ 1 / 2 := by
      have hop : driftModeOpConst ε ω δ ≤ 8 / δ := by
        rw [driftModeOpConst_def]
        calc 2 * Real.exp (ε / ω) / (δ - ε) ≤ (2 * 2) / (δ / 2) :=
              div_le_div₀ (by positivity) (by linarith) (half_pos hδ) (by linarith)
          _ = 8 / δ := by ring
      have hq_le := hq₀_bd.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 32 * M₀)
      have h32 : 32 * |q₀| * M₀ ≤ 1 / 2 := by
        calc 32 * |q₀| * M₀ = 32 * M₀ * |q₀| := by ring
          _ ≤ 32 * M₀ * (1 / (64 * M₀)) := hm
          _ = 1 / 2 := by field_simp [hM₀_pos.ne']; ring
      calc 4 * driftModeOpConst ε ω δ * |q₀| * M₀ * δ ≤ 4 * (8 / δ) * |q₀| * M₀ * δ := by gcongr
        _ = 32 * |q₀| * M₀ := by field_simp [hδ.ne']; ring
        _ ≤ 1 / 2 := h32
    obtain ⟨p₀, p₁, hp₀_per, hp₁_per, hp₀_cont, hp₁_cont, hz0_eq, hp0_bd⟩ :=
      drift_z0_uniform_mode_decomp hω hε hε_small q₀ δ z₀_init
    obtain ⟨Pε, hPε_per_cont, hPε_resum⟩ := drifttheorem_of_mode0_bound hε hεδ hω hM₀_pos.le
      ⟨hp₀_per, hp₀_cont⟩ ⟨hp₁_per, hp₁_cont⟩ hz0_eq hp0_bd hcrit
    refine ⟨Pε, hPε_per_cont, fun s hs ↦ ?_⟩
    obtain ⟨_, hsum_mode, hsum_eq⟩ := hPε_resum s hs.1
    let z : ℝ → ℝ := fun u ↦ ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n u * δ ^ n
    obtain ⟨hz0, hz_sol⟩ := drift_perturbSeries_solves_riccati hε hεδ hω hΓ
    have hhier := driftPerturbSeq_isHierarchy (ε := ε) (q₀ := q₀) (δ := δ) (z₀_init :=
      z₀_init) hω.ne'
    have hconv := suppconvergencelemma hε hεδ hω hhier hΓ
    have hα_sum := drift_alpha_summable hδ hδ.le
      ((drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le)
    have hz_hi : ∀ u ∈ Set.Icc 0 (driftHorizon δ), |z u| ≤ 2 * driftAlphaZero ε ω δ z₀_init :=
      fun u hu ↦ by
        have hnorm : Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n u * δ ^ n‖) := by
          simpa only [Real.norm_eq_abs] using (hconv.2 u hu).1
        have hle1 : |z u| ≤ ∑' n : ℕ, |driftPerturbSeq ε ω q₀ δ z₀_init n u * δ ^ n| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        refine hle1.trans ((Summable.tsum_le_tsum (fun n ↦ ?_) (hconv.2 u hu).1 hα_sum.1).trans
          hα_sum.2)
        rw [abs_mul, abs_of_pos (pow_pos hδ n)]
        exact mul_le_mul_of_nonneg_right
          ((drift_un_le_alpha hε hεδ.le hω hhier n).2 u hu) (pow_nonneg hδ.le n)
    have hinit_x : z 0 = (x ε 0 - L - q₀)⁻¹ := by
      change (fun u ↦ ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n u * δ ^ n) 0 = _
      rw [hz0, hx0]; dsimp [z₀_init]; ring_nf
    have hbd := drift_full_loop_sub_riccati_bound L ε ω q₀ δ (driftHorizon δ) y_min
      (2 * driftAlphaZero ε ω δ z₀_init) hδ.le (by rw [driftHorizon_def]; positivity) hy_min_pos
      (by rw [driftAlphaZero_def, driftHorizon_def]; positivity)
      hx_sol hz_sol hinit_x hy_lo hz_hi s hs
    have hα0_le : driftAlphaZero ε ω δ z₀_init ≤ α₀_unif := by
      rw [driftAlphaZero_def]
      dsimp [α₀_unif]
      nlinarith [abs_nonneg z₀_init,
        show (0 : ℝ) ≤ driftHorizon δ by rw [driftHorizon_def]; positivity]
    have hC_le : driftHorizon δ * (y_min⁻¹) ^ 2 * Real.exp ((2 * |ε| + δ * |q₀| *
        (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) * driftHorizon δ) * ε ^ 2 ≤ C * ε ^ 2 := by
      rw [abs_of_pos hε]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hδ.le (abs_nonneg q₀)])
          (by rw [driftHorizon_def]; positivity))) (by rw [driftHorizon_def]; positivity))
            (sq_nonneg ε)
    rw [hsum_eq] at hbd; exact ⟨hsum_mode, hbd.trans hC_le⟩
  classical
  let P : ℝ → ℕ → ℕ → ℝ → ℝ := fun ε ↦
    if h : ε ∈ Set.Ioc 0 ε₁ ∧
        (IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀ ∧
          ∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s|)
    then (hpoint_ev ε h.1 h.2).choose else fun _ _ _ ↦ 0
  have hP_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ j k : ℕ, Function.Periodic (P ε j k) (2 * Real.pi / ω) ∧ Continuous (P ε j k)) ∧
      ∀ s ∈ Set.Icc 0 (driftHorizon δ),
        Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s) ∧
        |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
          ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s| ≤ C * ε ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT hε₁_pos, Ioc_mem_nhdsGT hε₀_pos, hx] with
      ε hε_ioc hε₀_ioc hε_sol
    obtain ⟨x_ex, hx_ex_sol, _, hx_ex_lo, _, hx_ex_uniq⟩ :=
      hex ε (by rw [abs_of_pos hε₀_ioc.1]; exact hε₀_ioc.2)
    have heq_on : Set.EqOn (x ε) x_ex (Set.Icc 0 (driftHorizon δ)) :=
      hx_ex_uniq (x ε) hε_sol.1 hε_sol.2
    have hy_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s| :=
      fun s hs ↦ by rw [heq_on hs]; exact hx_ex_lo s hs
    have hε_full : IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀ ∧
        ∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s| :=
      ⟨hε_sol.1, hε_sol.2, hy_lo⟩
    have hP_eq : P ε = (hpoint_ev ε hε_ioc hε_full).choose := by
      dsimp [P]; exact dite_eq_left ⟨hε_ioc, hε_full⟩
    rw [hP_eq]; exact (hpoint_ev ε hε_ioc hε_full).choose_spec
  refine ⟨P, C, hC_nn, hP_ev, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [hP_ev] with ε hε
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (driftHorizon δ) :=
    ⟨le_rfl, by rw [driftHorizon_def]; positivity⟩
  let err := fun s : ℝ ↦ |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
    ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
      ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s|
  have hbdd : ∀ y ∈ err '' Set.Icc 0 (driftHorizon δ), y ≤ C * ε ^ 2 := by
    rintro _ ⟨s, hs, rfl⟩; exact (hε.2 s hs).2
  have hsup_le : sSup (err '' Set.Icc 0 (driftHorizon δ)) ≤ C * ε ^ 2 :=
    csSup_le ⟨_, 0, h0_mem, rfl⟩ hbdd
  have hsup_nn : 0 ≤ sSup (err '' Set.Icc 0 (driftHorizon δ)) :=
    (abs_nonneg _).trans (le_csSup ⟨C * ε ^ 2, hbdd⟩ ⟨0, h0_mem, rfl⟩)
  change ‖sSup (err '' Set.Icc 0 (driftHorizon δ))‖ ≤ C * ‖ε ^ 2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nn, abs_of_nonneg (sq_nonneg ε)]
  exact hsup_le

/-- Unconditional existence, uniqueness, and $\mathcal{O}(\epsilon^2)$ Proposition III.2 error
asymptotic on $[0, \frac{1}{2\delta}]$ for any $L \in \mathbb{R}$, $\omega, \delta > 0$,
$y_0 > 0$ or $-\frac{\omega}{2} < y_0 < 0$, and any drift amplitude $|q_0| \le Q_{\max}$
(including nonzero $q_0 = Q_{\max}$). -/
theorem drifttheorem_full_loop_exists_isBigO_eps_sq (L ω y₀ δ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hδ : 0 < δ) :
    let m_z : ℝ := min |y₀⁻¹| |y₀⁻¹ + 2 / ω|
    let M : ℝ := |y₀⁻¹| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ Qmax > 0, ∀ q₀ : ℝ, |q₀| ≤ Qmax →
      ∃ x : ℝ → ℝ → ℝ,
        (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀ ∧
          (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s|) ∧
          ∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x' → x' 0 = L + q₀ + y₀ →
            Set.EqOn x' (x ε) (Set.Icc 0 (driftHorizon δ))) ∧
        ∃ P : ℝ → ℕ → ℕ → ℝ → ℝ, ∃ C ≥ 0,
          (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            (∀ j k : ℕ, Function.Periodic (P ε j k) (2 * Real.pi / ω) ∧ Continuous (P ε j k)) ∧
            ∀ s ∈ Set.Icc 0 (driftHorizon δ),
              Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
                ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s) ∧
              |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
                ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
                  ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s| ≤
                C * ε ^ 2) ∧
          (fun ε : ℝ ↦ sSup ((fun s : ℝ ↦
            |(x ε s - L - driftSignal q₀ δ s)⁻¹ -
              ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
                ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P ε j k s|) ''
            Set.Icc 0 (driftHorizon δ))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2) := by
  intro m_z M y_min
  let M₀ : ℝ := driftZeroModeBound ω y₀⁻¹
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]; rw [driftZeroModeBound_def]; have : 0 < 2 * Real.pi / ω := by positivity
    positivity
  have hy₀_ne : y₀ ≠ 0 := by rcases hy₀ with h | ⟨_, h⟩ <;> linarith
  have hm_z_pos : 0 < m_z := by
    have h2ω : 0 < 2 / ω := by positivity
    have hc₀_sign : 0 < y₀⁻¹ ∨ y₀⁻¹ + 2 / ω < 0 := by
      rcases hy₀ with h | ⟨h1, h2⟩
      · exact Or.inl (inv_pos.mpr h)
      · refine Or.inr ?_
        have hlt : (ω / 2)⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ (neg_pos.mpr h2) (by linarith)
        rw [inv_div, inv_neg] at hlt
        linarith
    have h1 : y₀⁻¹ ≠ 0 := inv_ne_zero hy₀_ne
    have h2 : y₀⁻¹ + 2 / ω ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
    exact lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let Qmax : ℝ := min (m_z / (2 * M ^ 2))
    (min (1 / (96 * (|y₀⁻¹| + 1 / δ))) (1 / (64 * M₀)))
  refine ⟨Qmax, lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun q₀ hq₀ ↦ ?_⟩
  obtain ⟨ε₀, hε₀_pos, hex⟩ := drift_loop_exists_unique_on_horizon L q₀ hω hy₀ hδ
    (hq₀.trans (min_le_left _ _))
  classical
  let x : ℝ → ℝ → ℝ := fun ε ↦
    if h : ∃ f : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) f ∧ f 0 = L + q₀ + y₀ ∧
        (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |f s - L - driftSignal q₀ δ s|) ∧
        (∀ s ∈ Set.Icc 0 (driftHorizon δ), m_z / 2 ≤ |(f s - L - driftSignal q₀ δ s)⁻¹| ∧
          |(f s - L - driftSignal q₀ δ s)⁻¹| ≤ M) ∧
        ∀ f' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) f' → f' 0 = L + q₀ + y₀ →
          Set.EqOn f' f (Set.Icc 0 (driftHorizon δ))
    then h.choose else fun _ ↦ L + q₀ + y₀
  have hx_prop : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) (x ε) ∧ x ε 0 = L + q₀ + y₀ ∧
      (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x ε s - L - driftSignal q₀ δ s|) ∧
      ∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x' → x' 0 = L + q₀ + y₀ →
        Set.EqOn x' (x ε) (Set.Icc 0 (driftHorizon δ)) := by
    filter_upwards [Ioc_mem_nhdsGT hε₀_pos] with ε hε_ioc
    have hε := hex ε (by rw [abs_of_pos hε_ioc.1]; exact hε_ioc.2)
    have hx_eq : x ε = hε.choose := by dsimp [x]; exact dite_eq_left hε
    rw [hx_eq]; exact ⟨hε.choose_spec.1, hε.choose_spec.2.1, hε.choose_spec.2.2.1,
      hε.choose_spec.2.2.2.2⟩
  exact ⟨x, hx_prop, drifttheorem_full_loop_isBigO_eps_sq L ω y₀ δ q₀ hω hy₀ hδ hq₀
    (hx_prop.mono (fun _ h ↦ ⟨h.1, h.2.1⟩))⟩

/-! ### Part 4: Six-Point Implicit Extraction Law Residual Bounds on Riccati and Loop Solutions -/

/-- Quantitative $\mathcal{O}(\delta^2)$ six-point implicit polynomial residual bound directly on
reciprocals $(z(t + jT))^{-1}$ of any solution $z$ to the drift Riccati ODE (15) on
$[0, \frac{1}{2\delta}]$ with $|z| \ge z_{\min} > 0$ under $\Gamma < 1$. -/
theorem drift_first_order_implicit_law_riccati_residual_bound
    {ε ω q₀ δ z₀_init z_min : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hz_min : 0 < z_min)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit : z 0 = z₀_init)
    (hz_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), z_min ≤ |z s|)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t + 5 * (2 * Real.pi / ω) ≤ driftHorizon δ) :
    let T := 2 * Real.pi / ω
    let A := Real.exp (ε * T)
    let B := Real.exp (-δ * T)
    let C := driftRecursionConst ε ω q₀ δ
    let α₀ := driftAlphaZero ε ω δ z₀_init
    |∑ i : Fin 6, driftFirstOrderMu A B i *
        ∏ j ∈ Finset.univ.erase i, (z (t + (j : ℕ) * T))⁻¹| ≤
      (z_min⁻¹) ^ 6 * ((∑ i : Fin 6,
        |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2) := by
  intro T A B C α₀
  have hδ : 0 < δ := hε.trans hεδ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hC_nn : 0 ≤ C := by dsimp [C]; rw [driftRecursionConst_def]; positivity
  have hα₀_nn : 0 ≤ α₀ := by dsimp [α₀]; rw [driftAlphaZero_def, driftHorizon_def]; positivity
  have hz_sample_lo : ∀ i : Fin 6, z_min ≤ |z (t + (i : ℕ) * T)| := fun i ↦ by
    have hi : ((i : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hmul : ((i : ℕ) : ℝ) * T ≤ 5 * T := mul_le_mul_of_nonneg_right hi hT_pos.le
    exact hz_lo _ ⟨by positivity, by linarith⟩
  have hz_ne : ∀ i : Fin 6, z (t + (i : ℕ) * T) ≠ 0 :=
    fun i ↦ abs_pos.mp (lt_of_lt_of_le hz_min (hz_sample_lo i))
  have hprod_id : ∀ i : Fin 6,
      (∏ j ∈ Finset.univ.erase i, (z (t + (j : ℕ) * T))⁻¹) =
        z (t + (i : ℕ) * T) * ∏ j : Fin 6, (z (t + (j : ℕ) * T))⁻¹ := fun i ↦ by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 6))
      (fun j ↦ (z (t + (j : ℕ) * T))⁻¹) (Finset.mem_univ i),
      ← mul_assoc, mul_inv_cancel₀ (hz_ne i), one_mul]
  have hsum_eq : (∑ i : Fin 6, driftFirstOrderMu A B i *
        ∏ j ∈ Finset.univ.erase i, (z (t + (j : ℕ) * T))⁻¹) =
      (∑ i : Fin 6, driftFirstOrderMu A B i * z (t + (i : ℕ) * T)) *
        ∏ j : Fin 6, (z (t + (j : ℕ) * T))⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [hprod_id i, mul_assoc])
  have hprod_bd : |∏ j : Fin 6, (z (t + (j : ℕ) * T))⁻¹| ≤ (z_min⁻¹) ^ 6 := by
    have hle : ∀ j : Fin 6, |(z (t + (j : ℕ) * T))⁻¹| ≤ z_min⁻¹ := fun j ↦ by
      rw [abs_inv]
      exact inv_anti₀ hz_min (hz_sample_lo j)
    rw [Finset.abs_prod, Fin.prod_univ_six]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    exact (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _)
      (by positivity)) h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity))
      h4 (abs_nonneg _) (by positivity)) h5 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlin_bd := drift_first_order_riccati_residual_bound hε hεδ hω hΓ hz hinit ht0 ht1
  rw [hsum_eq, abs_mul]
  have hrhs_nn : 0 ≤ (∑ i : Fin 6, |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2 :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (by positivity))
      (sq_nonneg δ)
  exact (mul_le_mul hlin_bd hprod_bd (abs_nonneg _) hrhs_nn).trans_eq (mul_comm _ _)

/-- Companion $\mathcal{O}(\delta^2)$ six-point implicit polynomial residual bound written directly
in terms of an approximate trajectory $x$ satisfying
$z(t + jT) = (x(t + jT) - q(t + jT) - L)^{-1}$. -/
theorem drift_first_order_implicit_law_riccati_approx_residual_bound
    {ε ω q₀ δ z₀_init z_min L : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hz_min : 0 < z_min)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z x : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit : z 0 = z₀_init)
    (hz_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), z_min ≤ |z s|)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t + 5 * (2 * Real.pi / ω) ≤ driftHorizon δ)
    (hx_rel : ∀ j : Fin 6,
      z (t + (j : ℕ) * (2 * Real.pi / ω)) =
        (x (t + (j : ℕ) * (2 * Real.pi / ω)) -
          driftSignal q₀ δ (t + (j : ℕ) * (2 * Real.pi / ω)) - L)⁻¹) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    let B : ℝ := Real.exp (-δ * T)
    let C : ℝ := driftRecursionConst ε ω q₀ δ
    let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
    |∑ i : Fin 6, driftFirstOrderMu A B i *
        ∏ j ∈ Finset.univ.erase i,
          (x (t + (j : ℕ) * T) - driftSignal q₀ δ (t + (j : ℕ) * T) - L)| ≤
      (z_min⁻¹) ^ 6 * ((∑ i : Fin 6,
        |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2) := by
  have hrew : ∀ j : Fin 6,
      x (t + (j : ℕ) * (2 * Real.pi / ω)) - driftSignal q₀ δ (t + (j : ℕ) * (2 * Real.pi / ω)) - L =
        (z (t + (j : ℕ) * (2 * Real.pi / ω)))⁻¹ := fun j ↦ by rw [hx_rel j, inv_inv]
  simpa only [hrew] using drift_first_order_implicit_law_riccati_residual_bound
    hε hεδ hω hz_min hΓ hz hinit hz_lo ht0 ht1

private theorem abs_prod_sub_prod_le {α : Type*} (s : Finset α)
    {f g : α → ℝ} {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hbd : ∀ j ∈ s, |f j| ≤ M ∧ |g j| ≤ M ∧ |f j - g j| ≤ η) :
    |∏ j ∈ s, f j - ∏ j ∈ s, g j| ≤ (s.card : ℝ) * M ^ (s.card - 1) * η := by
  classical
  have hprod_le : ∀ t : Finset α, (∀ j ∈ t, |f j| ≤ M) → |∏ j ∈ t, f j| ≤ M ^ t.card := by
    intro t ht; induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (ht a (Finset.mem_insert_self a t))
        (ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))) (abs_nonneg _) hM
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_bd := hbd a (Finset.mem_insert_self a s)
    have hs_bd : ∀ j ∈ s, |f j| ≤ M ∧ |g j| ≤ M ∧ |f j - g j| ≤ η :=
      fun j hj ↦ hbd j (Finset.mem_insert_of_mem hj)
    have ihs := ih hs_bd
    have hfp : |∏ j ∈ s, f j| ≤ M ^ s.card := hprod_le s (fun j hj ↦ (hs_bd j hj).1)
    have hid : ∏ j ∈ insert a s, f j - ∏ j ∈ insert a s, g j =
        (f a - g a) * ∏ j ∈ s, f j + g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
    have htri : |∏ j ∈ insert a s, f j - ∏ j ∈ insert a s, g j| ≤
        |f a - g a| * |∏ j ∈ s, f j| + |g a| * |∏ j ∈ s, f j - ∏ j ∈ s, g j| := by
      rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h1 : |f a - g a| * |∏ j ∈ s, f j| ≤ η * M ^ s.card :=
      mul_le_mul ha_bd.2.2 hfp (abs_nonneg _) hη
    have h2 : |g a| * |∏ j ∈ s, f j - ∏ j ∈ s, g j| ≤ (s.card : ℝ) * M ^ s.card * η := by
      have hm := mul_le_mul ha_bd.2.1 ihs (abs_nonneg _) hM
      by_cases hs0 : s.card = 0
      · simpa [hs0] using hm
      · have hpow : M * ((s.card : ℝ) * M ^ (s.card - 1) * η) = (s.card : ℝ) * M ^ s.card * η := by
          have h1 : M * M ^ (s.card - 1) = M ^ s.card := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]
          calc M * ((s.card : ℝ) * M ^ (s.card - 1) * η)
            _ = (s.card : ℝ) * (M * M ^ (s.card - 1)) * η := by ring
            _ = (s.card : ℝ) * M ^ s.card * η := by rw [h1]
        exact hm.trans_eq hpow
    rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith

/-- Quantitative $\mathcal{O}(\delta^2) + \mathcal{O}(\epsilon^2)$ six-point implicit polynomial
residual bound directly on solutions $x$ of the full drift loop ODE (14) on
$[0, \frac{1}{2\delta}]$ coupled with solutions $z$ of the drift Riccati ODE (15) under
$|x - L - q| \ge y_{\min} > 0$, $|z| \ge z_{\min} > 0$, $\Gamma < 1$, and
$C_{\mathrm{loop}} \epsilon^2 \le \frac{z_{\min}}{2}$. -/
theorem drift_first_order_implicit_law_full_loop_residual_bound
    {L ε ω q₀ δ z₀_init y_min z_min : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hy_min : 0 < y_min) (hz_min : 0 < z_min)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {x z : ℝ → ℝ}
    (hx : IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x)
    (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit_x : z₀_init = (x 0 - L - q₀)⁻¹)
    (hinit_z : z 0 = z₀_init)
    (hy_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|)
    (hz_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), z_min ≤ |z s|)
    (hsmall_eps : driftHorizon δ * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
        driftHorizon δ) * ε ^ 2 ≤ z_min / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t + 5 * (2 * Real.pi / ω) ≤ driftHorizon δ) :
    let T := 2 * Real.pi / ω
    let A := Real.exp (ε * T)
    let B := Real.exp (-δ * T)
    let C := driftRecursionConst ε ω q₀ δ
    let α₀ := driftAlphaZero ε ω δ z₀_init
    let Zmax := 2 * α₀
    let C_loop := driftHorizon δ * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + Zmax)) * driftHorizon δ)
    |∑ i : Fin 6, driftFirstOrderMu A B i *
        ∏ j ∈ Finset.univ.erase i,
          (x (t + (j : ℕ) * T) - driftSignal q₀ δ (t + (j : ℕ) * T) - L)| ≤
      (z_min⁻¹) ^ 6 * ((∑ i : Fin 6, |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2) +
      (∑ i : Fin 6, |driftFirstOrderMu A B i|) *
        (5 * (2 * z_min⁻¹) ^ 4 * ((2 / z_min ^ 2) * C_loop)) * ε ^ 2 := by
  intro T A B C α₀ Zmax C_loop
  have hδ : 0 < δ := hε.trans hεδ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hH_nn : 0 ≤ driftHorizon δ := by rw [driftHorizon_def]; positivity
  have hα₀_nn : 0 ≤ α₀ := by dsimp [α₀]; rw [driftAlphaZero_def]; positivity
  have hZmax_nn : 0 ≤ Zmax := by dsimp [Zmax]; positivity
  have hC_loop_nn : 0 ≤ C_loop := by dsimp [C_loop]; positivity
  have hhier := driftPerturbSeq_isHierarchy (ε := ε) (q₀ := q₀) (δ := δ) (z₀_init := z₀_init)
    hω.ne'
  have hconv := suppconvergencelemma hε hεδ hω hhier hΓ
  have hα_sum := drift_alpha_summable hδ hδ.le
    ((drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le)
  have hz_hi : ∀ s ∈ Set.Icc 0 (driftHorizon δ), |z s| ≤ Zmax := fun s hs ↦ by
    rw [drift_riccati_eq_perturbSeries hε hεδ hω hΓ hz hinit_z s hs]
    have hnorm : Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n‖) := by
      simpa only [Real.norm_eq_abs] using (hconv.2 s hs).1
    have hle1 : |∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n| ≤
        ∑' n : ℕ, |driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    refine hle1.trans ((Summable.tsum_le_tsum (fun n ↦ ?_) (hconv.2 s hs).1 hα_sum.1).trans
      hα_sum.2)
    rw [abs_mul, abs_of_pos (pow_pos hδ n)]
    exact mul_le_mul_of_nonneg_right
      ((drift_un_le_alpha hε hεδ.le hω hhier n).2 s hs) (pow_nonneg hδ.le n)
  have hsmall_abs : driftHorizon δ * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * driftHorizon δ) * ε ^ 2 ≤
      z_min / 2 := by
    rw [abs_of_pos hε]; exact hsmall_eps
  have hy_diff := drift_full_loop_y_sub_riccati_inv_bound L ε ω q₀ δ (driftHorizon δ)
    y_min z_min Zmax hδ.le hH_nn hy_min hz_min hZmax_nn hx hz
    (hinit_z.trans hinit_x) hy_lo hz_lo hz_hi hsmall_abs
  let η : ℝ := (2 / z_min ^ 2) * C_loop * ε ^ 2
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hy_diff_s : ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |(x s - driftSignal q₀ δ s - L) - (z s)⁻¹| ≤ η := fun s hs ↦ by
    rw [show x s - driftSignal q₀ δ s - L = x s - L - driftSignal q₀ δ s by ring]
    have h := hy_diff s hs
    rw [abs_of_pos hε] at h
    exact h.trans_eq (by dsimp [η, C_loop, Zmax, α₀]; ring)
  have hη_le : η ≤ z_min⁻¹ := by
    have hmul : (2 / z_min ^ 2) * (C_loop * ε ^ 2) ≤ (2 / z_min ^ 2) * (z_min / 2) :=
      mul_le_mul_of_nonneg_left hsmall_eps (by positivity)
    have h1 : (2 / z_min ^ 2) * (C_loop * ε ^ 2) = η := by dsimp [η]; ring
    have h2 : (2 / z_min ^ 2) * (z_min / 2) = z_min⁻¹ := by field_simp [hz_min.ne']
    linarith
  let M_y : ℝ := 2 * z_min⁻¹
  have hM_y_nn : 0 ≤ M_y := by dsimp [M_y]; positivity
  let f : Fin 6 → ℝ := fun j ↦ x (t + (j : ℕ) * T) - driftSignal q₀ δ (t + (j : ℕ) * T) - L
  let g : Fin 6 → ℝ := fun j ↦ (z (t + (j : ℕ) * T))⁻¹
  have hmem : ∀ j : Fin 6, t + (j : ℕ) * T ∈ Set.Icc 0 (driftHorizon δ) := fun j ↦ by
    have hj : ((j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hmul : ((j : ℕ) : ℝ) * T ≤ 5 * T := mul_le_mul_of_nonneg_right hj hT_pos.le
    exact ⟨by positivity, by linarith⟩
  have hfg_bd : ∀ j : Fin 6, |f j| ≤ M_y ∧ |g j| ≤ M_y ∧ |f j - g j| ≤ η := fun j ↦ by
    have hj_mem := hmem j
    have hgj : |g j| ≤ z_min⁻¹ := by
      dsimp [g]; rw [abs_inv]; exact inv_anti₀ hz_min (hz_lo _ hj_mem)
    have hfgj : |f j - g j| ≤ η := hy_diff_s _ hj_mem
    have hfj : |f j| ≤ M_y := by
      have htri : |f j| ≤ |f j - g j| + |g j| := by
        simpa [sub_add_cancel] using abs_add_le (f j - g j) (g j)
      dsimp [M_y]; linarith
    exact ⟨hfj, hgj.trans (by dsimp [M_y]; linarith [inv_pos.mpr hz_min]), hfgj⟩
  have hprod_err : ∀ i : Fin 6,
      |∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j| ≤
        5 * (2 * z_min⁻¹) ^ 4 * η := fun i ↦ by
    have hcard : (Finset.univ.erase i).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hbd := abs_prod_sub_prod_le (Finset.univ.erase i) hM_y_nn hη_nn
      (fun j _ ↦ hfg_bd j)
    rw [hcard] at hbd
    simpa [M_y] using hbd
  have hdecomp : (∑ i : Fin 6, driftFirstOrderMu A B i * ∏ j ∈ Finset.univ.erase i, f j) =
      (∑ i : Fin 6, driftFirstOrderMu A B i * ∏ j ∈ Finset.univ.erase i, g j) +
      ∑ i : Fin 6, driftFirstOrderMu A B i *
        (∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have hricc_bd := drift_first_order_implicit_law_riccati_residual_bound
    hε hεδ hω hz_min hΓ hz hinit_z hz_lo ht0 ht1
  have hpert_bd : |∑ i : Fin 6, driftFirstOrderMu A B i *
        (∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j)| ≤
      (∑ i : Fin 6, |driftFirstOrderMu A B i|) *
        (5 * (2 * z_min⁻¹) ^ 4 * ((2 / z_min ^ 2) * C_loop)) * ε ^ 2 := by
    have htri : |∑ i : Fin 6, driftFirstOrderMu A B i *
          (∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j)| ≤
        ∑ i : Fin 6, |driftFirstOrderMu A B i *
          (∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_le : (∑ i : Fin 6, |driftFirstOrderMu A B i *
          (∏ j ∈ Finset.univ.erase i, f j - ∏ j ∈ Finset.univ.erase i, g j)|) ≤
        ∑ i : Fin 6, |driftFirstOrderMu A B i| * (5 * (2 * z_min⁻¹) ^ 4 * η) :=
      Finset.sum_le_sum (fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hprod_err i) (abs_nonneg _))
    rw [← Finset.sum_mul] at hsum_le
    exact (htri.trans hsum_le).trans_eq (by dsimp [η]; ring)
  change |∑ i : Fin 6, driftFirstOrderMu A B i * ∏ j ∈ Finset.univ.erase i, f j| ≤ _
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hricc_bd hpert_bd)

end Papers.arxiv_2203_11696
