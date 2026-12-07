module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v3),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13387.StochasticProcess

import Mathlib.Analysis.Convex.Jensen

/-!
# Convergence Analysis of AS-LSVRG under Weak Convexity

This module formalizes the weakly convex ergodic convergence guarantees of Adaptive Sampling
L-SVRG (AS-LSVRG) on finite-sum objectives over a real inner product space `E`, all proved under
standard Lean axioms. Counterexamples to printed discrepancies in `arXiv:2201.13387v3` are
formalized in `Papers.arxiv_2201_13387.LSVRGCounterexamples`.

## Main declarations

* `Papers.arxiv_2201_13387.asLsvrgWeakLyapunov`,
  `Papers.arxiv_2201_13387.asLsvrgAvgIter`: repaired weakly convex Lyapunov potential
  $\Xi(x, w) = \frac{1}{2\eta}\Vert x - x^\star\Vert^2 +
  \frac{6\eta\bar{L}}{5\rho}\mathcal{D}(x^\star, w)$ and ergodic average iterate $\hat{x}^T$.
* `Papers.arxiv_2201_13387.condExp_asLsvrgWeakLyapunov_step_le`: one-step conditional descent
  inequality under $\eta \le 1 / (6 \bar{L})$.
* `Papers.arxiv_2201_13387.asLsvrg_weakConvex_convergence_uninit`,
  `Papers.arxiv_2201_13387.asLsvrg_weakConvex_convergence`,
  `Papers.arxiv_2201_13387.asLsvrgAdaOsmd_weakConvex_convergence`: ergodic convergence bounds
  (both uninitialized and matching Algorithm 1 initialization $x^0 = w^0$) and `AdaOSMD`
  specialization.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v3`):
*  (, proof in Appendix
  ): `asLsvrgWeakLyapunov`, `asLsvrgAvgIter`,
  `condExp_asLsvrgWeakLyapunov_step_le`, `asLsvrg_weakConvex_convergence_uninit`,
  `asLsvrg_weakConvex_convergence`, `asLsvrgAdaOsmd_weakConvex_convergence`.

## Formalization Notes

* **Step-size condition and control-variate factor**: the proof requires $\eta \le 1 / (6
  \bar{L})$ rather than
  $\eta \le 1 / (6 L_F)$, and omitting the spurious $(1 - \rho)$ factor from $\Xi^t$ restores
  one-step conditional descent and the uninitialized convergence bound while a zero-variance
  $t = 0$ step recovers the printed $(1 - \rho)$ coefficient when $x^0 = w^0$; see
  `Papers.arxiv_2201_13387.LSVRGCounterexamples`.
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2201_13387

section WeaklyConvexNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Repaired Lyapunov potential
$\Xi(x, w) = \frac{1}{2\eta}\Vert x - x^\star\Vert^2 +
\frac{6\eta\bar{L}}{5\rho}\mathcal{D}(x^\star, w)$ for weakly convex AS-LSVRG analysis. -/
def asLsvrgWeakLyapunov {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) : ℝ :=
  1 / (2 * η) * ‖x - xStar‖ ^ 2 + 6 * η * avgSmoothness L / (5 * ρ) * controlVariateDist L g xStar w

theorem asLsvrgWeakLyapunov_def {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) :
    asLsvrgWeakLyapunov L g η ρ xStar x w =
      1 / (2 * η) * ‖x - xStar‖ ^ 2 +
        6 * η * avgSmoothness L / (5 * ρ) * controlVariateDist L g xStar w := by rfl

@[simp, grind =]
theorem asLsvrgWeakLyapunov_self {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar : E) : asLsvrgWeakLyapunov L g η ρ xStar xStar xStar = 0 := by
  simp [asLsvrgWeakLyapunov_def]

/-- Nonnegativity of `asLsvrgWeakLyapunov` when all $L_i \ge 0$, $\eta \ge 0$, and $\rho \ge 0$. -/
theorem asLsvrgWeakLyapunov_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 ≤ L i)
    (g : Fin n → E → E) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (xStar x w : E) :
    0 ≤ asLsvrgWeakLyapunov L g η ρ xStar x w := by
  rw [asLsvrgWeakLyapunov_def]
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (by positivity)) (sq_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hη) (avgSmoothness_nonneg hL))
      (by positivity)) (controlVariateDist_nonneg hL g xStar w))

end WeaklyConvexNormed

section WeaklyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ergodic average iterate $\hat{x}^T = \frac{1}{T} \sum_{t=1}^T x^t$ of AS-LSVRG. -/
def asLsvrgAvgIter {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (T : ℕ) (ω : ℕ → Fin n × Bool) : E :=
  (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω

theorem asLsvrgAvgIter_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (T : ℕ) (ω : ℕ → Fin n × Bool) :
    asLsvrgAvgIter g η pPol x₀ w₀ T ω =
      (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω := by rfl

private lemma asLsvrgWeakLyapunov_step_sum_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L)) (hρ0 : 0 < ρ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (hist : List (Fin n × Bool)) (x w : E) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab *
      ((TauCeti.finiteSumObj f (asLsvrgXStep η x (asLsvrgGradEst g x w (pPol hist) ab.1)) -
          TauCeti.finiteSumObj f xStar) +
        asLsvrgWeakLyapunov L g η ρ xStar
          (asLsvrgXStep η x (asLsvrgGradEst g x w (pPol hist) ab.1))
          (coinFlipUpdate x w ab.2)) -
      asLsvrgWeakLyapunov L g η ρ xStar x w ≤
      4 / 5 * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        3 / 5 * η * (effSamplingVar g x w (pPol hist) -
          effSamplingVar g x w (importanceSamplingDist L)) := by
  set p := pPol hist
  set gEst := asLsvrgGradEst g x w p
  set F := TauCeti.finiteSumObj f
  set gradF := TauCeti.finiteSumGrad g
  set Lbar := avgSmoothness L
  set α : ℝ := 6 * η * Lbar / (5 * ρ)
  set β : ℝ := 6 / 5 * η
  have hLbar_pos : 0 < Lbar := avgSmoothness_pos hn hL
  have hconvF : ConvexOn ℝ univ F := TauCeti.convexOn_finiteSumObj hconv
  have hsmoothF : TauCeti.HasLipschitzGrad Lbar F gradF :=
    hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth
  have hα_nonneg : 0 ≤ α := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hη0.le) hLbar_pos.le)
    (by positivity)
  have hβ_pos : 0 < β := by positivity
  have hsplit :
      ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab *
          ((F (asLsvrgXStep η x (gEst ab.1)) - F xStar) +
            asLsvrgWeakLyapunov L g η ρ xStar (asLsvrgXStep η x (gEst ab.1))
              (coinFlipUpdate x w ab.2)) =
        (∑ i : Fin n, p i * ((F (asLsvrgXStep η x (gEst i)) - F xStar) +
          1 / (2 * η) * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2)) +
          α * (ρ * controlVariateDist L g xStar x +
            (1 - ρ) * controlVariateDist L g xStar w) := by
    have hterm : ∀ ab : Fin n × Bool,
        stepTransProb pPol ρ hist ab * ((F (asLsvrgXStep η x (gEst ab.1)) - F xStar) +
          asLsvrgWeakLyapunov L g η ρ xStar (asLsvrgXStep η x (gEst ab.1))
            (coinFlipUpdate x w ab.2)) =
          stepTransProb pPol ρ hist ab * ((F (asLsvrgXStep η x (gEst ab.1)) - F xStar) +
            1 / (2 * η) * ‖asLsvrgXStep η x (gEst ab.1) - xStar‖ ^ 2) +
          α * (stepTransProb pPol ρ hist ab *
            controlVariateDist L g xStar (coinFlipUpdate x w ab.2)) := fun ab ↦ by
      rw [asLsvrgWeakLyapunov_def]; ring
    simp only [hterm, sum_add_distrib, ← mul_sum]
    congr 1
    · exact sum_stepTransProb_fst pPol ρ hist fun i ↦
        (F (asLsvrgXStep η x (gEst i)) - F xStar) +
          1 / (2 * η) * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2
    · congr 1
      rw [sum_stepTransProb_snd hpPol ρ hist fun b ↦
        controlVariateDist L g xStar (coinFlipUpdate x w b)]
      simp only [coinFlipUpdate_true, coinFlipUpdate_false]
  have hstep_i : ∀ i : Fin n,
      (F (asLsvrgXStep η x (gEst i)) - F xStar) +
          1 / (2 * η) * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2 ≤
        (⟪gradF x, x - xStar⟫_ℝ - ⟪gEst i, x - xStar⟫_ℝ) +
          1 / (2 * η) * ‖x - xStar‖ ^ 2 + β / 2 * ‖gEst i - gradF x‖ ^ 2 := fun i ↦ by
    set xNext := asLsvrgXStep η x (gEst i)
    have hdesc := hsmoothF.apply_le_add_inner_add_div_norm_sq x xNext
    have hconv0 : F x - F xStar - ⟪gradF x, x - xStar⟫_ℝ ≤ 0 := by
      have hle := hconvF.add_inner_le_of_hasFDerivAt (hsmoothF.hasFDerivAt x) xStar
      have hin : ⟪gradF x, xStar - x⟫_ℝ = -⟪gradF x, x - xStar⟫_ℝ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
      linarith
    have hdiff_eq : x - xNext = η • gEst i := by
      dsimp only [xNext]; rw [asLsvrgXStep_def]; abel
    have hin_cancel : ⟪gradF x, xNext - x⟫_ℝ + ⟪gEst i, x - xStar⟫_ℝ =
        ⟪gEst i - gradF x, x - xNext⟫_ℝ + ⟪gEst i, xNext - xStar⟫_ℝ := by
      have h1 : ⟪gradF x, xNext - x⟫_ℝ = -⟪gradF x, x - xNext⟫_ℝ := by
        rw [show xNext - x = -(x - xNext) by abel, inner_neg_right]
      have h2 : ⟪gEst i, x - xStar⟫_ℝ = ⟪gEst i, x - xNext⟫_ℝ + ⟪gEst i, xNext - xStar⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      rw [h1, h2, inner_sub_left]; ring
    have hpol : ⟪gEst i, xNext - xStar⟫_ℝ + 1 / (2 * η) * ‖xNext - xStar‖ ^ 2 =
        1 / (2 * η) * ‖x - xStar‖ ^ 2 - 1 / (2 * η) * ‖xNext - x‖ ^ 2 := by
      have hg_eq : gEst i = η⁻¹ • (x - xNext) := by
        rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hη0.ne', one_smul]
      have hsq : ‖x - xStar‖ ^ 2 =
          ‖x - xNext‖ ^ 2 + 2 * ⟪x - xNext, xNext - xStar⟫_ℝ + ‖xNext - xStar‖ ^ 2 := by
        simpa only [sub_add_sub_cancel] using norm_add_sq_real (x - xNext) (xNext - xStar)
      rw [hg_eq, real_inner_smul_left, norm_sub_rev xNext x]
      have hpol_id : ⟪x - xNext, xNext - xStar⟫_ℝ =
          (‖x - xStar‖ ^ 2 - ‖x - xNext‖ ^ 2 - ‖xNext - xStar‖ ^ 2) / 2 := by linarith
      rw [hpol_id]; field_simp [hη0.ne']; ring
    have h_young : ⟪gEst i - gradF x, x - xNext⟫_ℝ ≤
        β / 2 * ‖gEst i - gradF x‖ ^ 2 + 1 / (2 * β) * ‖xNext - x‖ ^ 2 := by
      have h0 : 0 ≤ ‖β • (gEst i - gradF x) - (x - xNext)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow,
        real_inner_smul_left, norm_sub_rev x xNext] at h0
      have hdiv : 2 * β * ⟪gEst i - gradF x, x - xNext⟫_ℝ ≤
          β ^ 2 * ‖gEst i - gradF x‖ ^ 2 + ‖xNext - x‖ ^ 2 := by linarith
      have hdiv2 := div_le_div_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ 2 * β)
      have hl : 2 * β * ⟪gEst i - gradF x, x - xNext⟫_ℝ / (2 * β) =
          ⟪gEst i - gradF x, x - xNext⟫_ℝ := by field_simp [hβ_pos.ne']
      have hr : (β ^ 2 * ‖gEst i - gradF x‖ ^ 2 + ‖xNext - x‖ ^ 2) / (2 * β) =
          β / 2 * ‖gEst i - gradF x‖ ^ 2 + 1 / (2 * β) * ‖xNext - x‖ ^ 2 := by
        field_simp [hβ_pos.ne']
      linarith
    have hη_mul : η * (6 * Lbar) ≤ 1 :=
      (le_div_iff₀ (mul_pos (by norm_num) hLbar_pos)).mp hη_le
    have hcoeff_nonpos : Lbar / 2 + 1 / (2 * β) - 1 / (2 * η) ≤ 0 := by
      have hid : Lbar / 2 + 1 / (2 * β) - 1 / (2 * η) = (6 * η * Lbar - 1) / (12 * η) := by
        dsimp only [β]; field_simp [hη0.ne']; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hdrop : (Lbar / 2 + 1 / (2 * β) - 1 / (2 * η)) * ‖xNext - x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (sq_nonneg _)
    have hdrop' : Lbar / 2 * ‖xNext - x‖ ^ 2 + 1 / (2 * β) * ‖xNext - x‖ ^ 2 -
        1 / (2 * η) * ‖xNext - x‖ ^ 2 ≤ 0 := by
      linarith [hdrop, show (Lbar / 2 + 1 / (2 * β) - 1 / (2 * η)) * ‖xNext - x‖ ^ 2 =
        Lbar / 2 * ‖xNext - x‖ ^ 2 + 1 / (2 * β) * ‖xNext - x‖ ^ 2 -
          1 / (2 * η) * ‖xNext - x‖ ^ 2 by ring]
    linarith
  have hsum_x :
      ∑ i : Fin n, p i * ((F (asLsvrgXStep η x (gEst i)) - F xStar) +
          1 / (2 * η) * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2) ≤
        1 / (2 * η) * ‖x - xStar‖ ^ 2 + β / 2 * samplingVar g x w p := by
    have hle := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hstep_i i) ((hpPol hist).nonneg i)
    have hp_sum : ∑ i : Fin n, p i = 1 := (hpPol hist).sum_eq_one
    have hunb_vec : ∑ i : Fin n, p i • gEst i = gradF x :=
      sum_prob_smul_asLsvrgGradEst hn g x w (hpPol hist).sum_eq_one (fun i ↦ (hpPos hist i).ne')
    have hunb : ∑ i : Fin n, p i * (⟪gradF x, x - xStar⟫_ℝ - ⟪gEst i, x - xStar⟫_ℝ) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, one_mul]
      have hin : ∑ i : Fin n, p i * ⟪gEst i, x - xStar⟫_ℝ =
          ⟪∑ i : Fin n, p i • gEst i, x - xStar⟫_ℝ := by
        rw [sum_inner]
        exact sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hin, hunb_vec, sub_self]
    have hvar_sum : ∑ i : Fin n, p i * ‖gEst i - gradF x‖ ^ 2 = samplingVar g x w p :=
      sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w (hpPol hist) (hpPos hist)
    have hvar : ∑ i : Fin n, p i * (β / 2 * ‖gEst i - gradF x‖ ^ 2) =
        β / 2 * samplingVar g x w p := by
      have heq : ∑ i : Fin n, p i * (β / 2 * ‖gEst i - gradF x‖ ^ 2) =
          β / 2 * ∑ i : Fin n, p i * ‖gEst i - gradF x‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [heq, hvar_sum]
    have hnorm_sum : ∑ i : Fin n, p i * (1 / (2 * η) * ‖x - xStar‖ ^ 2) =
        1 / (2 * η) * ‖x - xStar‖ ^ 2 := by
      rw [← sum_mul, hp_sum, one_mul]
    have hsplit_r :
        ∑ i : Fin n, p i * ((⟪gradF x, x - xStar⟫_ℝ - ⟪gEst i, x - xStar⟫_ℝ) +
          1 / (2 * η) * ‖x - xStar‖ ^ 2 + β / 2 * ‖gEst i - gradF x‖ ^ 2) =
          (∑ i : Fin n, p i * (⟪gradF x, x - xStar⟫_ℝ - ⟪gEst i, x - xStar⟫_ℝ)) +
            (∑ i : Fin n, p i * (1 / (2 * η) * ‖x - xStar‖ ^ 2)) +
            (∑ i : Fin n, p i * (β / 2 * ‖gEst i - gradF x‖ ^ 2)) := by
      simp only [mul_add, sum_add_distrib]
    linarith
  have hvar_bd : samplingVar g x w p ≤ effSamplingVar g x w p :=
    samplingVar_le_effSamplingVar g x w p
  have his_bd : effSamplingVar g x w (importanceSamplingDist L) ≤
      4 * Lbar * (F x - F xStar) + 2 * Lbar * controlVariateDist L g xStar w :=
    effSamplingVar_importanceSamplingDist_le hn hconv hsmooth hL hxStar x w
  have hw_bd : α * ((1 - ρ) * controlVariateDist L g xStar w + ρ * controlVariateDist L g xStar x) ≤
      α * (2 * ρ * (F x - F xStar) + (1 - ρ) * controlVariateDist L g xStar w) :=
    mul_le_mul_of_nonneg_left
      (weighted_controlVariateDist_le hn hconv hsmooth hL hxStar hρ0.le x w) hα_nonneg
  have hvar1 : β / 2 * samplingVar g x w p ≤ β / 2 * effSamplingVar g x w p :=
    mul_le_mul_of_nonneg_left hvar_bd (by positivity)
  have hvar2 : β / 2 * effSamplingVar g x w (importanceSamplingDist L) ≤
      β / 2 * (4 * Lbar * (F x - F xStar) + 2 * Lbar * controlVariateDist L g xStar w) :=
    mul_le_mul_of_nonneg_left his_bd (by positivity)
  have hD_comm :
      α * (ρ * controlVariateDist L g xStar x + (1 - ρ) * controlVariateDist L g xStar w) =
        α * ((1 - ρ) * controlVariateDist L g xStar w + ρ * controlVariateDist L g xStar x) := by
    ring
  have hβ_half : β / 2 = 3 / 5 * η := by dsimp only [β]; ring
  have hV_exp :
      3 / 5 * η * (effSamplingVar g x w p - effSamplingVar g x w (importanceSamplingDist L)) =
        β / 2 * effSamplingVar g x w p -
          β / 2 * effSamplingVar g x w (importanceSamplingDist L) := by
    rw [hβ_half]; ring
  have hf_sub : 0 ≤ F x - F xStar := sub_nonneg.mpr (hxStar (mem_univ x))
  have hη_mul' : η * (6 * Lbar) ≤ 1 :=
    (le_div_iff₀ (mul_pos (by norm_num) hLbar_pos)).mp hη_le
  have hF_coeff : β / 2 * (4 * Lbar * (F x - F xStar)) + α * (2 * ρ * (F x - F xStar)) ≤
      4 / 5 * (F x - F xStar) := by
    have hid : β / 2 * (4 * Lbar * (F x - F xStar)) + α * (2 * ρ * (F x - F xStar)) =
        4 / 5 * (η * (6 * Lbar)) * (F x - F xStar) := by
      dsimp only [α, β]; field_simp [hρ0.ne']; ring
    rw [hid]
    nlinarith
  have hD_coeff : β / 2 * (2 * Lbar * controlVariateDist L g xStar w) +
      α * ((1 - ρ) * controlVariateDist L g xStar w) =
      α * controlVariateDist L g xStar w := by
    dsimp only [α, β]; field_simp [hρ0.ne']; ring
  have hc_F' :
      β / 2 * (4 * Lbar * (F x - F xStar) + 2 * Lbar * controlVariateDist L g xStar w) +
          α * (2 * ρ * (F x - F xStar) + (1 - ρ) * controlVariateDist L g xStar w) =
        (β / 2 * (4 * Lbar * (F x - F xStar)) + α * (2 * ρ * (F x - F xStar))) +
          (β / 2 * (2 * Lbar * controlVariateDist L g xStar w) +
            α * ((1 - ρ) * controlVariateDist L g xStar w)) := by
    ring
  rw [asLsvrgWeakLyapunov_def]
  change _ - (1 / (2 * η) * ‖x - xStar‖ ^ 2 + α * controlVariateDist L g xStar w) ≤ _
  linarith

/-- One-step conditional descent inequality for the repaired weakly convex Lyapunov potential
`asLsvrgWeakLyapunov` under $\eta \le 1 / (6 \bar{L})$. -/
theorem condExp_asLsvrgWeakLyapunov_step_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (t : ℕ) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    (fun ω ↦ μMeas[fun ω' ↦ (TauCeti.finiteSumObj f (x (t + 1) ω') -
        TauCeti.finiteSumObj f xStar) +
        asLsvrgWeakLyapunov L g η ρ xStar (x (t + 1) ω') (w (t + 1) ω') |
        prefixFiltration (Fin n × Bool) t] ω -
        asLsvrgWeakLyapunov L g η ρ xStar (x t ω) (w t ω)) ≤ᵐ[μMeas]
      fun ω ↦ 4 / 5 * (TauCeti.finiteSumObj f (x t ω) - TauCeti.finiteSumObj f xStar) +
        3 / 5 * η * (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    let xNext := asLsvrgXStep η cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1)
    let wNext := coinFlipUpdate cur.1 cur.2 ab.2
    (TauCeti.finiteSumObj f xNext - TauCeti.finiteSumObj f xStar) +
      asLsvrgWeakLyapunov L g η ρ xStar xNext wNext
  have hfun :
      (fun ω ↦ (TauCeti.finiteSumObj f (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω) -
        TauCeti.finiteSumObj f xStar) +
        asLsvrgWeakLyapunov L g η ρ xStar (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)
          (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)) =
        fun ω ↦ G (prefixList t ω) (ω t) := by
    funext ω
    simp only [G, asLsvrgIterX_succ, asLsvrgIterW_succ, asLsvrgIterGrad_def, asLsvrgIterX_def,
      asLsvrgIterW_def]
  have hce := condExp_eval_succ pPol hpPol hρ0.le hρ1 t G
  rw [← hfun] at hce
  refine Eventually.mono hce fun ω hω ↦ ?_
  dsimp only
  rw [hω]
  dsimp only [G]
  simp only [asLsvrgIterX_def, asLsvrgIterW_def]
  exact asLsvrgWeakLyapunov_step_sum_le hn hL hconv hsmooth hxStar hη0 hη_le hρ0 hpPol hpPos
    (prefixList t ω)
    (asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList t ω)).1
    (asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList t ω)).2

private lemma asLsvrg_weakConvex_step_integral {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (t : ℕ) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, (TauCeti.finiteSumObj f (x (t + 1) ω) - TauCeti.finiteSumObj f xStar) ∂μMeas +
        ∫ ω, asLsvrgWeakLyapunov L g η ρ xStar (x (t + 1) ω) (w (t + 1) ω) ∂μMeas ≤
      ∫ ω, asLsvrgWeakLyapunov L g η ρ xStar (x t ω) (w t ω) ∂μMeas +
        4 / 5 * ∫ ω, (TauCeti.finiteSumObj f (x t ω) - TauCeti.finiteSumObj f xStar) ∂μMeas +
        3 / 5 * η * ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
  dsimp only
  let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    let xNext := asLsvrgXStep η cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1)
    let wNext := coinFlipUpdate cur.1 cur.2 ab.2
    (TauCeti.finiteSumObj f xNext - TauCeti.finiteSumObj f xStar) +
      asLsvrgWeakLyapunov L g η ρ xStar xNext wNext
  let H₁ : List (Fin n × Bool) → ℝ := fun hist ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    TauCeti.finiteSumObj f cur.1 - TauCeti.finiteSumObj f xStar
  let H₂ : List (Fin n × Bool) → ℝ := fun hist ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    asLsvrgWeakLyapunov L g η ρ xStar cur.1 cur.2
  let H₃ : List (Fin n × Bool) → ℝ := fun hist ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    effSamplingVar g cur.1 cur.2 (pPol hist) -
      effSamplingVar g cur.1 cur.2 (importanceSamplingDist L)
  let H : List (Fin n × Bool) → ℝ := fun hist ↦
    H₂ hist + 4 / 5 * H₁ hist + 3 / 5 * η * H₃ hist
  have hce := condExp_asLsvrgWeakLyapunov_step_le hn hL hconv hsmooth hxStar hη0 hη_le hρ0 hρ1
    hpPol hpPos x₀ w₀ t
  dsimp only at hce
  have hG_eq :
      (fun ω ↦ (TauCeti.finiteSumObj f (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω) -
        TauCeti.finiteSumObj f xStar) +
        asLsvrgWeakLyapunov L g η ρ xStar (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)
          (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)) =
        fun ω ↦ G (prefixList t ω) (ω t) := by
    funext ω
    simp only [G, asLsvrgIterX_succ, asLsvrgIterW_succ, asLsvrgIterGrad_def, asLsvrgIterX_def,
      asLsvrgIterW_def]
  have hH1_eq : (fun ω ↦ TauCeti.finiteSumObj f (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω) -
      TauCeti.finiteSumObj f xStar) = fun ω ↦ H₁ (prefixList t ω) := by
    funext ω; simp only [H₁, asLsvrgIterX_def]
  have hH2_eq : (fun ω ↦ asLsvrgWeakLyapunov L g η ρ xStar
      (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω)
      (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ t ω)) = fun ω ↦ H₂ (prefixList t ω) := by
    funext ω; simp only [H₂, asLsvrgIterX_def, asLsvrgIterW_def]
  have hH3_eq : (fun ω ↦ effSamplingVar g (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω)
        (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ t ω) (pPol (prefixList t ω)) -
      effSamplingVar g (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω)
        (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ t ω) (importanceSamplingDist L)) =
      fun ω ↦ H₃ (prefixList t ω) := by
    funext ω; simp only [H₃, asLsvrgIterX_def, asLsvrgIterW_def]
  have hH1_succ : (fun ω ↦ TauCeti.finiteSumObj f
      (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω) - TauCeti.finiteSumObj f xStar) =
      fun ω ↦ H₁ (prefixList (t + 1) ω) := by
    funext ω; simp only [H₁, asLsvrgIterX_def]
  have hH2_succ : (fun ω ↦ asLsvrgWeakLyapunov L g η ρ xStar
      (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)
      (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)) =
      fun ω ↦ H₂ (prefixList (t + 1) ω) := by
    funext ω; simp only [H₂, asLsvrgIterX_def, asLsvrgIterW_def]
  have hle_GH : μMeas[fun ω ↦ G (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t]
      ≤ᵐ[μMeas] fun ω ↦ H (prefixList t ω) := by
    refine Eventually.mono hce fun ω hω ↦ ?_
    dsimp only at hω ⊢
    have h1 : μMeas[fun ω' ↦ G (prefixList t ω') (ω' t) | prefixFiltration (Fin n × Bool) t] ω -
        H₂ (prefixList t ω) ≤
      4 / 5 * H₁ (prefixList t ω) + 3 / 5 * η * H₃ (prefixList t ω) := by
      have hH1_at := congr_fun hH1_eq ω
      have hH2_at := congr_fun hH2_eq ω
      have hH3_at := congr_fun hH3_eq ω
      rw [← hG_eq, ← hH2_at, ← hH1_at, ← hH3_at]
      exact hω
    dsimp only [H]
    linarith
  have hint_raw := integral_le_of_condExp_le hn pPol hpPol hρ0.le hρ1 t G H hle_GH
  have hint_f1 : Integrable (fun ω ↦ H₁ (prefixList (t + 1) ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas (t + 1) H₁
  have hint_x1 : Integrable (fun ω ↦ H₂ (prefixList (t + 1) ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas (t + 1) H₂
  have hint_x0 : Integrable (fun ω ↦ H₂ (prefixList t ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas t H₂
  have hint_f0 : Integrable (fun ω ↦ H₁ (prefixList t ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas t H₁
  have hint_v0 : Integrable (fun ω ↦ H₃ (prefixList t ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas t H₃
  have hLHS : ∫ ω, G (prefixList t ω) (ω t) ∂μMeas =
      ∫ ω, H₁ (prefixList (t + 1) ω) ∂μMeas + ∫ ω, H₂ (prefixList (t + 1) ω) ∂μMeas := by
    have hG_add : (fun ω ↦ G (prefixList t ω) (ω t)) =
        fun ω ↦ H₁ (prefixList (t + 1) ω) + H₂ (prefixList (t + 1) ω) := by
      rw [← hG_eq]
      funext ω
      simp only [H₁, H₂, asLsvrgIterX_def, asLsvrgIterW_def]
    rw [hG_add, integral_add hint_f1 hint_x1]
  have hRHS : ∫ ω, H (prefixList t ω) ∂μMeas =
      ∫ ω, H₂ (prefixList t ω) ∂μMeas + 4 / 5 * ∫ ω, H₁ (prefixList t ω) ∂μMeas +
        3 / 5 * η * ∫ ω, H₃ (prefixList t ω) ∂μMeas := by
    have hint_x0f0 :
        Integrable (fun ω ↦ H₂ (prefixList t ω) + 4 / 5 * H₁ (prefixList t ω)) μMeas :=
      hint_x0.add (hint_f0.const_mul _)
    dsimp only [H]
    rw [integral_add hint_x0f0 (hint_v0.const_mul _),
      integral_add hint_x0 (hint_f0.const_mul _), integral_const_mul, integral_const_mul]
  rw [hH1_succ, hH2_succ, hH2_eq, hH1_eq, hH3_eq]
  linarith

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma asLsvrg_weakConvex_jensen {n : ℕ} (hn : 0 < n) {T : ℕ} (hT : 0 < T)
    {f : Fin n → E → ℝ} (g : Fin n → E → E) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (η : ℕ → ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (x₀ w₀ : E) (xStar : E) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0 hρ1
    ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g η pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas ≤
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ∫ ω, (TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
          TauCeti.finiteSumObj f xStar) ∂μMeas := by
  dsimp only
  let μMeas := samplingPathMeasure pPol hpPol hρ0 hρ1
  have hconvF : ConvexOn ℝ univ (TauCeti.finiteSumObj f) := TauCeti.convexOn_finiteSumObj hconv
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hpt : ∀ ω, TauCeti.finiteSumObj f (asLsvrgAvgIter g η pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar ≤
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        (TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
          TauCeti.finiteSumObj f xStar) := fun ω ↦ by
    have hj := hconvF.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun k ↦ asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T))
      (by simp [sum_const, nsmul_eq_mul, hTR])
      (fun _ _ ↦ mem_univ _)
    rw [← smul_sum, ← asLsvrgAvgIter_def] at hj
    simp only [smul_eq_mul, ← mul_sum] at hj
    have hsub : ∑ k ∈ Finset.range T,
          (TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
            TauCeti.finiteSumObj f xStar) =
        (∑ k ∈ Finset.range T,
          TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω)) -
          (T : ℝ) * TauCeti.finiteSumObj f xStar := by
      simp [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hsub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hTR, one_mul]
    linarith
  have hint_L : Integrable (fun ω ↦
      TauCeti.finiteSumObj f (asLsvrgAvgIter g η pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) μMeas := by
    have havg_eq : (fun ω ↦ TauCeti.finiteSumObj f (asLsvrgAvgIter g η pPol x₀ w₀ T ω) -
          TauCeti.finiteSumObj f xStar) =
        fun ω ↦ TauCeti.finiteSumObj f ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T,
          if hk : k < T then (asLsvrgWordState g η pPol x₀ w₀
            ((prefixList T ω).take (k + 1))).1 else 0) - TauCeti.finiteSumObj f xStar := by
      funext ω
      congr 2
      rw [asLsvrgAvgIter_def]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hkT : k < T := Finset.mem_range.mp hk
      rw [dite_eq_left_iff.mpr (fun h ↦ absurd hkT h), asLsvrgIterX_def, take_prefixList hkT]
    rw [havg_eq]
    exact integrable_comp_prefixList_normed hn μMeas T fun hist ↦
      TauCeti.finiteSumObj f ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T,
        if _ : k < T then (asLsvrgWordState g η pPol x₀ w₀ (hist.take (k + 1))).1 else 0) -
        TauCeti.finiteSumObj f xStar
  have hint_k : ∀ k ∈ Finset.range T, Integrable (fun ω ↦
      TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
        TauCeti.finiteSumObj f xStar) μMeas := fun k _ ↦ by
    have heq : (fun ω ↦ TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
        TauCeti.finiteSumObj f xStar) = fun ω ↦
        TauCeti.finiteSumObj f (asLsvrgWordState g η pPol x₀ w₀ (prefixList (k + 1) ω)).1 -
          TauCeti.finiteSumObj f xStar := by
      funext ω; rw [asLsvrgIterX_def]
    rw [heq]
    exact integrable_comp_prefixList_normed hn μMeas (k + 1) fun hist ↦
      TauCeti.finiteSumObj f (asLsvrgWordState g η pPol x₀ w₀ hist).1 -
        TauCeti.finiteSumObj f xStar
  have hint_R : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
      (TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ (k + 1) ω) -
        TauCeti.finiteSumObj f xStar)) μMeas :=
    (integrable_finset_sum' _ hint_k).const_mul _
  have him := integral_mono hint_L hint_R hpt
  rw [integral_const_mul, integral_finset_sum' _ hint_k] at him
  exact him

/-- Uninitialized weakly convex AS-LSVRG ergodic convergence bound valid for arbitrary `(x₀, w₀)`
under $\eta \le 1 / (6 \bar{L})$ using the repaired Lyapunov coefficient
$\frac{12 \eta \bar{L}}{5\rho}$. -/
theorem asLsvrg_weakConvex_convergence_uninit {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ η) pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas ≤
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
  dsimp only
  let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
  let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
  let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
  let a : ℕ → ℝ := fun t ↦
    ∫ ω, (TauCeti.finiteSumObj f (x t ω) - TauCeti.finiteSumObj f xStar) ∂μMeas
  let b : ℕ → ℝ := fun t ↦ ∫ ω, asLsvrgWeakLyapunov L g η ρ xStar (x t ω) (w t ω) ∂μMeas
  let d : ℕ → ℝ := fun t ↦
    ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
      effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas
  have hsum_step :
      ∑ t ∈ Finset.range (T + 1), (a (t + 1) + (b (t + 1) - b t)) ≤
        ∑ t ∈ Finset.range (T + 1), (4 / 5 * a t + 3 / 5 * η * d t) := by
    refine sum_le_sum fun t _ ↦ ?_
    have hs := asLsvrg_weakConvex_step_integral hn hL hconv hsmooth hxStar hη0 hη_le hρ0 hρ1
      hpPol hpPos x₀ w₀ t
    dsimp only at hs
    change a (t + 1) + (b (t + 1) - b t) ≤ 4 / 5 * a t + 3 / 5 * η * d t
    linarith [hs]
  have htel : ∑ t ∈ Finset.range (T + 1), (b (t + 1) - b t) = b (T + 1) - b 0 :=
    Finset.sum_range_sub b (T + 1)
  have ha_shift : ∑ t ∈ Finset.range (T + 1), a (t + 1) =
      (∑ k ∈ Finset.range T, a (k + 1)) + a (T + 1) := Finset.sum_range_succ (fun t ↦ a (t + 1)) T
  have ha_split : ∑ t ∈ Finset.range (T + 1), a t = a 0 + ∑ k ∈ Finset.range T, a (k + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have hsum_eq : 1 / 5 * ∑ k ∈ Finset.range T, a (k + 1) + a (T + 1) + b (T + 1) ≤
      4 / 5 * a 0 + b 0 + 3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t := by
    rw [sum_add_distrib, ha_shift, htel] at hsum_step
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha_split] at hsum_step
    linarith
  have ha_nonneg : 0 ≤ a (T + 1) := integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hb_nonneg : 0 ≤ b (T + 1) :=
    integral_nonneg fun ω ↦ asLsvrgWeakLyapunov_nonneg (fun i ↦ (hL i).le) g hη0.le hρ0.le _ _ _
  have ha0 : a 0 = TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar := by
    simp [a, x, asLsvrgIterX_zero, integral_const, μMeas]
  have hb0 : b 0 = asLsvrgWeakLyapunov L g η ρ xStar x₀ w₀ := by
    simp [b, x, w, asLsvrgIterX_zero, asLsvrgIterW_zero, integral_const, μMeas]
  have hD0 := controlVariateDist_le_two_mul_sub hn hconv hsmooth hL hxStar w₀
  have hLbar_pos : 0 < avgSmoothness L := avgSmoothness_pos hn hL
  have hcW : 0 ≤ 6 * η * avgSmoothness L / (5 * ρ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hη0.le) hLbar_pos.le) (by positivity)
  have hb0_le : b 0 ≤ 1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
      12 * η * avgSmoothness L / (5 * ρ) *
        (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar) := by
    rw [hb0, asLsvrgWeakLyapunov_def]
    have hmul := mul_le_mul_of_nonneg_left hD0 hcW
    have hmul_eq :
        6 * η * avgSmoothness L / (5 * ρ) *
            (2 * (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) =
          12 * η * avgSmoothness L / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar) := by
      ring
    linarith
  have hsum_final : 1 / 5 * ∑ k ∈ Finset.range T, a (k + 1) ≤
      4 / 5 * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 + 12 * η * avgSmoothness L / (5 * ρ) *
          (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t := by linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul_T := mul_le_mul_of_nonneg_left hsum_final (by positivity : 0 ≤ 5 / (T : ℝ))
  have hj := asLsvrg_weakConvex_jensen hn hT g hconv (fun _ ↦ η) pPol hρ0.le hρ1 hpPol x₀ w₀ xStar
  have hlhs_id : 5 / (T : ℝ) * (1 / 5 * ∑ k ∈ Finset.range T, a (k + 1)) =
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, a (k + 1) := by ring
  have hrhs_id :
      5 / (T : ℝ) * (4 / 5 * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 + 12 * η * avgSmoothness L / (5 * ρ) *
          (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t) =
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1), d t := by ring
  linarith

/-- Ergodic convergence rate of AS-LSVRG under weak convexity, repaired step size
$\eta \le 1 / (6 \bar{L})$, and Algorithm 1 initialization $x^0 = w^0$ (recovering the exact
$(1 - \rho)$ coefficient in the initial snapshot suboptimality term). -/
theorem asLsvrg_weakConvex_convergence {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {x₀ w₀ : E} (hxw₀ : x₀ = w₀) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ η) pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas ≤
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (effSamplingVar g (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω)
              (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ t ω)
              (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ t ω)
              (importanceSamplingDist L)) ∂μMeas := by
  dsimp only
  subst hxw₀
  let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
  let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ x₀
  let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ x₀
  let F := TauCeti.finiteSumObj f
  let gradF := TauCeti.finiteSumGrad g
  let Lbar := avgSmoothness L
  let a : ℕ → ℝ := fun t ↦ ∫ ω, (F (x t ω) - F xStar) ∂μMeas
  let b : ℕ → ℝ := fun t ↦ ∫ ω, asLsvrgWeakLyapunov L g η ρ xStar (x t ω) (w t ω) ∂μMeas
  let d : ℕ → ℝ := fun t ↦
    ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
      effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas
  have hLbar_pos : 0 < Lbar := avgSmoothness_pos hn hL
  have hconvF : ConvexOn ℝ univ F := TauCeti.convexOn_finiteSumObj hconv
  have hsmoothF : TauCeti.HasLipschitzGrad Lbar F gradF :=
    hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth
  let x₁ : E := x₀ - η • gradF x₀
  have hx1_eq : ∀ ω, x 1 ω = x₁ := fun ω ↦ by
    dsimp only [x, x₁, gradF]
    rw [asLsvrgIterX_succ, asLsvrgIterGrad_def, asLsvrgIterX_zero, asLsvrgIterW_zero,
      asLsvrgGradEst_apply, asLsvrgXStep_def, sub_self, smul_zero, zero_add]
  have hw1_eq : ∀ ω, w 1 ω = x₀ := fun ω ↦ by
    simp only [w, asLsvrgIterW_succ, asLsvrgIterX_zero, asLsvrgIterW_zero]
    cases (ω 0).2 <;> simp [coinFlipUpdate_true, coinFlipUpdate_false]
  have hd0 : d 0 = 0 := by simp [d, x, w, asLsvrgIterX_zero, asLsvrgIterW_zero]
  have hstep0 : (F x₁ - F xStar) + 1 / (2 * η) * ‖x₁ - xStar‖ ^ 2 ≤
      1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 := by
    have hdesc := hsmoothF.apply_le_add_inner_add_div_norm_sq x₀ x₁
    have hcv := hconvF.add_inner_le_of_hasFDerivAt (hsmoothF.hasFDerivAt x₀) xStar
    have hdiff : x₀ - x₁ = η • gradF x₀ := by dsimp only [x₁]; abel
    have hg : gradF x₀ = η⁻¹ • (x₀ - x₁) := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hη0.ne', one_smul]
    have hsplit : ⟪gradF x₀, x₀ - xStar⟫_ℝ =
        ⟪gradF x₀, x₀ - x₁⟫_ℝ + ⟪gradF x₀, x₁ - xStar⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hneg : ⟪gradF x₀, x₁ - x₀⟫_ℝ = -⟪gradF x₀, x₀ - x₁⟫_ℝ := by
      rw [show x₁ - x₀ = -(x₀ - x₁) by abel, inner_neg_right]
    have hneg2 : ⟪gradF x₀, xStar - x₀⟫_ℝ = -⟪gradF x₀, x₀ - xStar⟫_ℝ := by
      rw [show xStar - x₀ = -(x₀ - xStar) by abel, inner_neg_right]
    have hsq : ‖x₀ - xStar‖ ^ 2 =
        ‖x₀ - x₁‖ ^ 2 + 2 * ⟪x₀ - x₁, x₁ - xStar⟫_ℝ + ‖x₁ - xStar‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (x₀ - x₁) (x₁ - xStar)
    have hpol : ⟪gradF x₀, x₁ - xStar⟫_ℝ + 1 / (2 * η) * ‖x₁ - xStar‖ ^ 2 =
        1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 - 1 / (2 * η) * ‖x₁ - x₀‖ ^ 2 := by
      rw [hg, real_inner_smul_left, norm_sub_rev x₁ x₀]
      have hpol_id : ⟪x₀ - x₁, x₁ - xStar⟫_ℝ =
          (‖x₀ - xStar‖ ^ 2 - ‖x₀ - x₁‖ ^ 2 - ‖x₁ - xStar‖ ^ 2) / 2 := by linarith
      rw [hpol_id]; field_simp [hη0.ne']; ring
    have hη_mul : η * (6 * Lbar) ≤ 1 :=
      (le_div_iff₀ (mul_pos (by norm_num) hLbar_pos)).mp hη_le
    have hcoeff : Lbar / 2 - 1 / (2 * η) ≤ 0 := by
      have hid : Lbar / 2 - 1 / (2 * η) = (η * Lbar - 1) / (2 * η) := by
        field_simp [hη0.ne']
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hη0 hLbar_pos]) (by positivity)
    have hdrop : (Lbar / 2 - 1 / (2 * η)) * ‖x₁ - x₀‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    linarith
  have h1_bound : a 1 + b 1 ≤ 2 / 5 * (F x₀ - F xStar) +
      1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
      12 * η * Lbar * (1 - ρ) / (5 * ρ) * (F x₀ - F xStar) := by
    have ha1 : a 1 = F x₁ - F xStar := by simp [a, hx1_eq, integral_const, μMeas]
    have hb1 : b 1 = asLsvrgWeakLyapunov L g η ρ xStar x₁ x₀ := by
      simp [b, hx1_eq, hw1_eq, integral_const, μMeas]
    have hD0 := controlVariateDist_le_two_mul_sub hn hconv hsmooth hL hxStar x₀
    have hsplit_c : 6 * η * Lbar / (5 * ρ) * controlVariateDist L g xStar x₀ =
        6 * η * Lbar * (1 - ρ) / (5 * ρ) * controlVariateDist L g xStar x₀ +
          6 * η * Lbar / 5 * controlVariateDist L g xStar x₀ := by
      field_simp [hρ0.ne']; ring
    have hc1 : 0 ≤ 6 * η * Lbar * (1 - ρ) / (5 * ρ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hη0.le) hLbar_pos.le)
        (sub_nonneg.mpr hρ1)) (by positivity)
    have hc2 : 0 ≤ 6 * η * Lbar / 5 :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) hη0.le) hLbar_pos.le) (by positivity)
    have hη_mul : η * (6 * Lbar) ≤ 1 :=
      (le_div_iff₀ (mul_pos (by norm_num) hLbar_pos)).mp hη_le
    have hf0 : 0 ≤ F x₀ - F xStar := sub_nonneg.mpr (hxStar (mem_univ x₀))
    have hbound2 : 12 * η * Lbar / 5 * (F x₀ - F xStar) ≤ 2 / 5 * (F x₀ - F xStar) :=
      mul_le_mul_of_nonneg_right (by linarith) hf0
    have h1 := mul_le_mul_of_nonneg_left hD0 hc1
    have h2 := mul_le_mul_of_nonneg_left hD0 hc2
    have hmul1 :
        6 * η * Lbar * (1 - ρ) / (5 * ρ) * (2 * (F x₀ - F xStar)) =
          12 * η * Lbar * (1 - ρ) / (5 * ρ) * (F x₀ - F xStar) := by
      ring
    have hmul2 :
        6 * η * Lbar / 5 * (2 * (F x₀ - F xStar)) = 12 * η * Lbar / 5 * (F x₀ - F xStar) := by
      ring
    rw [ha1, hb1, asLsvrgWeakLyapunov_def, hsplit_c]
    linarith
  have htel_step :
      ∑ k ∈ Finset.range T, (a (k + 2) + (b (k + 2) - b (k + 1))) ≤
        ∑ k ∈ Finset.range T, (4 / 5 * a (k + 1) + 3 / 5 * η * d (k + 1)) := by
    refine sum_le_sum fun k _ ↦ ?_
    have hs := asLsvrg_weakConvex_step_integral hn hL hconv hsmooth hxStar hη0 hη_le hρ0 hρ1
      hpPol hpPos x₀ x₀ (k + 1)
    dsimp only at hs
    change a (k + 2) + (b (k + 2) - b (k + 1)) ≤ 4 / 5 * a (k + 1) + 3 / 5 * η * d (k + 1)
    linarith [hs]
  have htel_b : ∑ k ∈ Finset.range T, (b (k + 2) - b (k + 1)) = b (T + 1) - b 1 := by
    have h := Finset.sum_range_sub (fun k ↦ b (k + 1)) T
    simpa [Nat.add_assoc] using h
  have ha_shift : (∑ k ∈ Finset.range T, a (k + 2)) + a 1 =
      (∑ k ∈ Finset.range T, a (k + 1)) + a (T + 1) := by
    rw [← Finset.sum_range_succ' (fun k ↦ a (k + 1)) T, Finset.sum_range_succ]
  have ha_nonneg : 0 ≤ a (T + 1) := integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hb_nonneg : 0 ≤ b (T + 1) :=
    integral_nonneg fun ω ↦ asLsvrgWeakLyapunov_nonneg (fun i ↦ (hL i).le) g hη0.le hρ0.le _ _ _
  have hd_shift : ∑ k ∈ Finset.range T, d (k + 1) = ∑ t ∈ Finset.range (T + 1), d t := by
    rw [Finset.sum_range_succ' d T, hd0, add_zero]
  have hsum_final : 1 / 5 * ∑ k ∈ Finset.range T, a (k + 1) ≤
      a 1 + b 1 + 3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t := by
    rw [sum_add_distrib, htel_b] at htel_step
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hd_shift] at htel_step
    linarith
  have hf0 : 0 ≤ F x₀ - F xStar := sub_nonneg.mpr (hxStar (mem_univ x₀))
  have h24 : 2 / 5 * (F x₀ - F xStar) ≤ 4 / 5 * (F x₀ - F xStar) :=
    mul_le_mul_of_nonneg_right (by norm_num) hf0
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul_T := mul_le_mul_of_nonneg_left
    (show 1 / 5 * ∑ k ∈ Finset.range T, a (k + 1) ≤
      4 / 5 * (F x₀ - F xStar) + (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
        12 * η * Lbar * (1 - ρ) / (5 * ρ) * (F x₀ - F xStar)) +
        3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t by linarith)
    (by positivity : 0 ≤ 5 / (T : ℝ))
  have hj := asLsvrg_weakConvex_jensen hn hT g hconv (fun _ ↦ η) pPol hρ0.le hρ1 hpPol x₀ x₀ xStar
  have h1 : 5 / (T : ℝ) * (1 / 5 * ∑ k ∈ Finset.range T, a (k + 1)) =
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, a (k + 1) := by ring
  have h2 : 5 / (T : ℝ) * (4 / 5 * (F x₀ - F xStar) + (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
        12 * η * Lbar * (1 - ρ) / (5 * ρ) * (F x₀ - F xStar)) +
        3 / 5 * η * ∑ t ∈ Finset.range (T + 1), d t) =
      4 / (T : ℝ) * (F x₀ - F xStar) + 5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
        12 * η * Lbar * (1 - ρ) / (5 * ρ) * (F x₀ - F xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1), d t := by ring
  linarith

/-- Instantiation of weakly convex AS-LSVRG ergodic convergence to the coupled `AdaOSMD` adaptive
sampling policy `asLsvrgAdaOsmdPolicy`. -/
theorem asLsvrgAdaOsmd_weakConvex_convergence {n numE T : ℕ} (hn : 0 < n) (hE : 0 < numE)
    (hT : 0 < T) {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ α γ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ηExp : Fin numE → ℝ) {x₀ w₀ : E} (hxw₀ : x₀ = w₀) :
    let pPol := asLsvrgAdaOsmdPolicy g (fun _ ↦ η) α γ ηExp x₀ w₀
    let hpPol := isProbDist_asLsvrgAdaOsmdPolicy hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ η) pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas ≤
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas :=
  asLsvrg_weakConvex_convergence hn hT hL hconv hsmooth hxStar hη0 hη_le hρ0 hρ1
    (isProbDist_asLsvrgAdaOsmdPolicy hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀)
    (asLsvrgAdaOsmdPolicy_pos hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀) hxw₀

end WeaklyConvex

end Papers.arxiv_2201_13387
