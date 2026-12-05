module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v1),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_13387.StochasticProcess

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Convergence of AS-LKatyusha and Joint Multidimensional Adaptive-Sampling Witness

One-step conditional Lyapunov contraction, full-expectation linear convergence, `AdaOSMD` and
importance-sampling specializations, accelerated spectral-gap complexity rate, and a joint 2D
Euclidean witness for `arXiv:2201.13387v1` (*L-SVRG and L-Katyusha with Adaptive Sampling* by
Boxin Zhao, Boxiang Lyu, and Mladen Kolar), proved under standard Lean axioms on canonical
`TauCeti` and `Mathlib` carriers.

## Main declarations

* `Papers.arxiv_2201_13387.condExp_katyushaLyapunov_succ_le`: one-step conditional expectation
  contraction of `katyushaLyapunov` with variance gap relative to `importanceSamplingDist L`.
* `Papers.arxiv_2201_13387.asLkatyusha_strongConvex_convergence`: unrolled $T$-step expected
  Lyapunov bound for strongly convex finite-sum minimization under any strictly positive adapted
  sampling policy.
* `Papers.arxiv_2201_13387.asLkatyusha_strongConvex_convergence_init`: specialization to the
  coupled initialization $v^0 = w^0 = z^0$.
* `Papers.arxiv_2201_13387.asLkatyushaAdaOsmd_strongConvex_convergence`: specialization coupling
  AS-LKatyusha directly with the `AdaOSMD` adaptive-sampling policy `asLkatyushaAdaOsmdPolicy`.
* `Papers.arxiv_2201_13387.asLkatyusha_importanceSampling_strongConvex_convergence`:
  specialization to static importance sampling `importanceSamplingDist L` with vanishing variance
  gap.
* `Papers.arxiv_2201_13387.asLkatyusha_accelerated_rate_bound`: explicit accelerated contraction
  and spectral-gap lower bound at $\rho = n^{-1}$ and
  $\theta_1 = \min(\sqrt{2 \kappa n / 3}, 1 / 2)$.
* `Papers.arxiv_2201_13387.exists_euclidean_joint_adaptive_sampling_witness`: concrete 2D
  3-component problem on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting strong convexity,
  smoothness heterogeneity ($1 < L_{\max} / \bar{L}$), global smoothness strictly below average
  smoothness ($L_F < \bar{L}$), positive optimization heterogeneity ($\sigma_\star^2 > 0$), all
  step-size and `AdaOSMD` parameter positivity conditions, and strict dynamic-vs-importance
  concept-shift variance reduction.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v1`):
* , ,
  : `condExp_katyushaLyapunov_succ_le`,
  `asLkatyusha_strongConvex_convergence`, `asLkatyusha_strongConvex_convergence_init`,
  `asLkatyushaAdaOsmd_strongConvex_convergence`,
  `asLkatyusha_importanceSampling_strongConvex_convergence`,
  `asLkatyusha_accelerated_rate_bound`.
* , :
  `asLkatyusha_strongConvex_convergence_init`, `asLkatyushaAdaOsmd_strongConvex_convergence`.
* , :
  `exists_euclidean_joint_adaptive_sampling_witness`.

## Formalization Notes

None on the statement of . In the proof section
, two intermediate displays omit `\nabla` on
$f_i(w^t)$ (matching the typographical omission already noted in `Defs.lean`), and one
intermediate aligned display repeats the variance-gap term
$+\frac{\theta_2}{2\bar{L}\theta_1}\{V_e^t - V_e^{\mathrm{IS}}\}$ twice before restoring the
single term on the next line.
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2201_13387

/-! ### 1. Conditional one-step Lyapunov contraction for AS-LKatyusha -/

section OneStepContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma katyusha_deterministic_zv_step_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ θ₁ θ₂ : ℝ} (hμ : 0 ≤ μ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (p : Fin n → ℝ) (x z w xStar : E) (i : Fin n) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let η := θ₂ / ((1 + θ₂) * θ₁)
    let gEst := asLsvrgGradEst g x w p i
    let zNext := asLkatyushaZStep η κ Lbar x z gEst
    let vNext := asLkatyushaVStep θ₁ x z zNext
    katyushaZPotential Lbar η κ xStar zNext + katyushaVPotential f θ₁ xStar vNext ≤
      (1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
        θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        ⟪gEst, xStar - z⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2 +
        θ₂ / (2 * Lbar * θ₁) * ‖gEst - TauCeti.finiteSumGrad g x‖ ^ 2 := by
  dsimp only
  set Lbar : ℝ := avgSmoothness L
  set κ : ℝ := μ / Lbar
  set η : ℝ := θ₂ / ((1 + θ₂) * θ₁)
  set gEst : E := asLsvrgGradEst g x w p i
  set zNext : E := asLkatyushaZStep η κ Lbar x z gEst
  set vNext : E := asLkatyushaVStep θ₁ x z zNext
  have hη : 0 < η := div_pos hθ₂ (mul_pos (by linarith) hθ₁)
  have hz := katyushaZPotential_avgSmoothness_step_le hn hL hη hμ x z gEst xStar
  have hv := finiteSumObj_asLkatyushaVStep_le_of_eta_eq hn hsmooth hL hθ₁ hθ₂ x z zNext gEst
  have hnorm_rev : ‖zNext - z‖ ^ 2 = ‖z - zNext‖ ^ 2 := by rw [norm_sub_rev]
  have hinner : ⟪gEst, xStar - zNext⟫_ℝ + ⟪gEst, zNext - z⟫_ℝ = ⟪gEst, xStar - z⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hV_split : katyushaVPotential f θ₁ xStar vNext =
      θ₁⁻¹ * (TauCeti.finiteSumObj f vNext - TauCeti.finiteSumObj f x) +
        θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) := by
    rw [katyushaVPotential_def]; ring
  rw [hnorm_rev] at hv
  rw [hV_split]
  linarith

private lemma sum_stepTransProb_katyushaLyapunov_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (xStar : E)
    {ρ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ_sum : θ₁ + θ₂ ≤ 1)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (hist : List (Fin n × Bool)) (z v w : E) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let η := θ₂ / ((1 + θ₂) * θ₁)
    let x := asLkatyushaInterp θ₁ θ₂ z w v
    ∑ ab : Fin n × Bool,
        stepTransProb pPol ρ hist ab *
          katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
            (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1))
            (asLkatyushaVStep θ₁ x z
              (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1)))
            (coinFlipUpdate v w ab.2) ≤
      (1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
        (1 - θ₁ * (1 - θ₂)) * katyushaVPotential f θ₁ xStar v +
        (1 - ρ * θ₁ / (1 + θ₁)) * katyushaWPotential f ρ θ₁ θ₂ xStar w +
        θ₂ / (2 * Lbar * θ₁) *
          (effSamplingVar g x w (pPol hist) -
            effSamplingVar g x w (importanceSamplingDist L)) := by
  dsimp only
  set Lbar : ℝ := avgSmoothness L
  set κ : ℝ := μ / Lbar
  set η : ℝ := θ₂ / ((1 + θ₂) * θ₁)
  set x : E := asLkatyushaInterp θ₁ θ₂ z w v
  have hp : IsProbDist (pPol hist) := hpPol hist
  have hp_pos : ∀ i : Fin n, 0 < pPol hist i := hpPos hist
  have hLbar : 0 < Lbar := avgSmoothness_pos hn hL
  have hFconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f) := TauCeti.convexOn_finiteSumObj hconv
  have hFsmooth :
      TauCeti.HasLipschitzGrad Lbar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth
  have hsplit_sum :
      ∑ ab : Fin n × Bool,
          stepTransProb pPol ρ hist ab *
            katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
              (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1))
              (asLkatyushaVStep θ₁ x z
                (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1)))
              (coinFlipUpdate v w ab.2) =
        (∑ i : Fin n, pPol hist i *
            (katyushaZPotential Lbar η κ xStar
                (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)) +
              katyushaVPotential f θ₁ xStar
                (asLkatyushaVStep θ₁ x z
                  (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i))))) +
          (ρ * katyushaWPotential f ρ θ₁ θ₂ xStar v +
            (1 - ρ) * katyushaWPotential f ρ θ₁ θ₂ xStar w) := by
    have hadd : ∀ ab : Fin n × Bool,
        stepTransProb pPol ρ hist ab *
          katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
            (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1))
            (asLkatyushaVStep θ₁ x z
              (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1)))
            (coinFlipUpdate v w ab.2) =
          stepTransProb pPol ρ hist ab *
            (katyushaZPotential Lbar η κ xStar
                (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1)) +
              katyushaVPotential f θ₁ xStar
                (asLkatyushaVStep θ₁ x z
                  (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) ab.1)))) +
          stepTransProb pPol ρ hist ab *
            katyushaWPotential f ρ θ₁ θ₂ xStar (coinFlipUpdate v w ab.2) := fun ab ↦ by
      rw [katyushaLyapunov_def]; ring
    simp_rw [hadd, sum_add_distrib]
    rw [sum_stepTransProb_fst pPol ρ hist (fun i ↦
        katyushaZPotential Lbar η κ xStar
            (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)) +
          katyushaVPotential f θ₁ xStar
            (asLkatyushaVStep θ₁ x z
              (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)))),
      sum_stepTransProb_snd hpPol ρ hist
        (fun b ↦ katyushaWPotential f ρ θ₁ θ₂ xStar (coinFlipUpdate v w b)),
      coinFlipUpdate_true, coinFlipUpdate_false]
  have hzv_sum :
      ∑ i : Fin n, pPol hist i *
          (katyushaZPotential Lbar η κ xStar
              (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)) +
            katyushaVPotential f θ₁ xStar
              (asLkatyushaVStep θ₁ x z
                (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)))) ≤
        (1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
          θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
          ⟪TauCeti.finiteSumGrad g x, xStar - z⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2 +
          θ₂ / (2 * Lbar * θ₁) * effSamplingVar g x w (pPol hist) := by
    have hpt :
        ∑ i : Fin n, pPol hist i *
            (katyushaZPotential Lbar η κ xStar
                (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)) +
              katyushaVPotential f θ₁ xStar
                (asLkatyushaVStep θ₁ x z
                  (asLkatyushaZStep η κ Lbar x z (asLsvrgGradEst g x w (pPol hist) i)))) ≤
          ∑ i : Fin n, pPol hist i *
            ((1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
              θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
              ⟪asLsvrgGradEst g x w (pPol hist) i, xStar - z⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2 +
              θ₂ / (2 * Lbar * θ₁) *
                ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (katyusha_deterministic_zv_step_le hn hL hsmooth hμ hθ₁ hθ₂ (pPol hist) x z w xStar i)
        (hp.nonneg i)
    have hconst : ∀ c : ℝ, ∑ i : Fin n, pPol hist i * c = c := fun c ↦ by
      rw [← sum_mul, hp.sum_eq_one, one_mul]
    have hunb : ∑ i : Fin n, pPol hist i * ⟪asLsvrgGradEst g x w (pPol hist) i, xStar - z⟫_ℝ =
        ⟪TauCeti.finiteSumGrad g x, xStar - z⟫_ℝ := by
      have hsmul : ∑ i : Fin n, pPol hist i * ⟪asLsvrgGradEst g x w (pPol hist) i, xStar - z⟫_ℝ =
          ⟪∑ i : Fin n, pPol hist i • asLsvrgGradEst g x w (pPol hist) i, xStar - z⟫_ℝ := by
        rw [sum_inner]
        exact sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hsmul, sum_prob_smul_asLsvrgGradEst hn g x w hp.sum_eq_one fun i ↦ (hp_pos i).ne']
    have hvar :
        ∑ i : Fin n, pPol hist i *
            ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
          effSamplingVar g x w (pPol hist) := by
      rw [sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w hp hp_pos]
      exact samplingVar_le_effSamplingVar g x w (pPol hist)
    have hcoeff_pos : 0 ≤ θ₂ / (2 * Lbar * θ₁) := by positivity
    have hvar_term :
        ∑ i : Fin n, pPol hist i * (θ₂ / (2 * Lbar * θ₁) *
            ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2) =
          θ₂ / (2 * Lbar * θ₁) * ∑ i : Fin n, pPol hist i *
            ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    have hexpand :
        ∑ i : Fin n, pPol hist i *
            ((1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
              θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
              ⟪asLsvrgGradEst g x w (pPol hist) i, xStar - z⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2 +
              θ₂ / (2 * Lbar * θ₁) *
                ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2) =
          (1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z +
            θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
            ⟪TauCeti.finiteSumGrad g x, xStar - z⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2 +
            θ₂ / (2 * Lbar * θ₁) *
              ∑ i : Fin n, pPol hist i *
                ‖asLsvrgGradEst g x w (pPol hist) i - TauCeti.finiteSumGrad g x‖ ^ 2 := by
      simp_rw [mul_add, sum_add_distrib]
      rw [hconst, hconst, hunb, hconst, hvar_term]
    rw [hexpand] at hpt
    nlinarith [mul_le_mul_of_nonneg_left hvar hcoeff_pos]
  have hstrong_bd :
      TauCeti.finiteSumObj f x + μ / 2 * ‖x - xStar‖ ^ 2 +
          ⟪TauCeti.finiteSumGrad g x, xStar - z⟫_ℝ +
          (θ₂ / θ₁) * ⟪TauCeti.finiteSumGrad g x, x - w⟫_ℝ +
          ((1 - θ₁ - θ₂) / θ₁) * ⟪TauCeti.finiteSumGrad g x, x - v⟫_ℝ ≤
        TauCeti.finiteSumObj f xStar := by
    have hsc := strongConvexOn_inner_sub_le hstrong hFsmooth.hasFDerivAt x xStar
    rw [norm_sub_rev xStar x] at hsc
    have hsplit_vec : xStar - x = (xStar - z) + (z - x) := by abel
    have hsub_interp : z - x =
        (θ₂ / θ₁) • (x - w) + ((1 - θ₁ - θ₂) / θ₁) • (x - v) :=
      sub_asLkatyushaInterp_eq hθ₁.ne' z w v
    have hinner_split : ⟪TauCeti.finiteSumGrad g x, xStar - x⟫_ℝ =
        ⟪TauCeti.finiteSumGrad g x, xStar - z⟫_ℝ +
          (θ₂ / θ₁) * ⟪TauCeti.finiteSumGrad g x, x - w⟫_ℝ +
          ((1 - θ₁ - θ₂) / θ₁) * ⟪TauCeti.finiteSumGrad g x, x - v⟫_ℝ := by
      rw [hsplit_vec, inner_add_right, hsub_interp, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      ring
    linarith
  have his_bd :
      θ₂ / (2 * Lbar * θ₁) * effSamplingVar g x w (importanceSamplingDist L) ≤
        (θ₂ / θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f x +
          ⟪TauCeti.finiteSumGrad g x, x - w⟫_ℝ) := by
    have hb := effSamplingVar_importanceSamplingDist_le_bregman hn hconv hsmooth hL x w
    have hneg_in : -⟪TauCeti.finiteSumGrad g x, w - x⟫_ℝ =
        ⟪TauCeti.finiteSumGrad g x, x - w⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ θ₂ / (2 * Lbar * θ₁))
    have hcoeff_eq : θ₂ / (2 * Lbar * θ₁) * (2 * Lbar) = θ₂ / θ₁ := by
      field_simp [hLbar.ne', hθ₁.ne']
    rw [← mul_assoc, hcoeff_eq, sub_eq_add_neg, hneg_in] at hmul
    exact hmul
  have hv_conv :
      -((1 - θ₁ - θ₂) / θ₁) * ⟪TauCeti.finiteSumGrad g x, x - v⟫_ℝ ≤
        ((1 - θ₁ - θ₂) / θ₁) * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f x) := by
    have hb := (bregman_nonneg_and_le_half_mul_norm_sq hFconv hFsmooth x v).1
    have hneg_in : -⟪TauCeti.finiteSumGrad g x, v - x⟫_ℝ =
        ⟪TauCeti.finiteSumGrad g x, x - v⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hnonneg : 0 ≤ (1 - θ₁ - θ₂) / θ₁ := div_nonneg (by linarith) hθ₁.le
    have hmul := mul_le_mul_of_nonneg_left hb hnonneg
    nlinarith [hneg_in]
  have hF_cancel :
      θ₁⁻¹ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
          (TauCeti.finiteSumObj f xStar - TauCeti.finiteSumObj f x) +
          (θ₂ / θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f x) +
          ((1 - θ₁ - θ₂) / θ₁) * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f x) =
        (θ₂ / θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) +
          ((1 - θ₁ - θ₂) / θ₁) * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f xStar) := by
    field_simp [hθ₁.ne']; ring
  have hV_coeff :
      ((1 - θ₁ - θ₂) / θ₁) * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f xStar) +
          ρ * katyushaWPotential f ρ θ₁ θ₂ xStar v =
        (1 - θ₁ * (1 - θ₂)) * katyushaVPotential f θ₁ xStar v := by
    rw [katyushaVPotential_def, katyushaWPotential_def]
    field_simp [hρ.ne', hθ₁.ne']; ring
  have hW_coeff :
      (θ₂ / θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) +
          (1 - ρ) * katyushaWPotential f ρ θ₁ θ₂ xStar w =
        (1 - ρ * θ₁ / (1 + θ₁)) * katyushaWPotential f ρ θ₁ θ₂ xStar w := by
    have h1θ₁ : 1 + θ₁ ≠ 0 := by linarith
    rw [katyushaWPotential_def]
    field_simp [hρ.ne', hθ₁.ne', h1θ₁]; ring
  rw [hsplit_sum]
  linarith

private def katyushaStepLyapunov {n : ℕ} (f : Fin n → E → ℝ) (g : Fin n → E → E)
    (Lbar η κ ρ θ₁ θ₂ : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (xStar z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) : ℝ :=
  let cur := asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ hist
  let xh := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
  let gEst := asLsvrgGradEst g xh cur.2.2 (pPol hist) ab.1
  let zNext := asLkatyushaZStep η κ Lbar xh cur.1 gEst
  let vNext := asLkatyushaVStep θ₁ xh cur.1 zNext
  let wNext := coinFlipUpdate cur.2.1 cur.2.2 ab.2
  katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar zNext vNext wNext

private lemma katyushaLyapunov_iter_succ_eq {n : ℕ} (f : Fin n → E → ℝ) (g : Fin n → E → E)
    (Lbar η κ ρ θ₁ θ₂ : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (xStar z₀ v₀ w₀ : E)
    (t : ℕ) :
    (fun ω ↦ katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
        (asLkatyushaIterZ g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (t + 1) ω)
        (asLkatyushaIterV g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (t + 1) ω)
        (asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (t + 1) ω)) =
      fun ω ↦ katyushaStepLyapunov f g Lbar η κ ρ θ₁ θ₂ pPol xStar z₀ v₀ w₀
        (prefixList t ω) (ω t) := by
  funext ω
  dsimp only [katyushaStepLyapunov]
  rw [asLkatyushaIterZ_succ, asLkatyushaIterV_succ, asLkatyushaIterW_succ,
    asLkatyushaIterZ_succ, asLkatyushaIterGrad_def, asLkatyushaIterX_def,
    asLkatyushaIterZ_def, asLkatyushaIterV_def, asLkatyushaIterW_def]

/-- One-step conditional Lyapunov contraction for AS-LKatyusha under $\mu$-strong convexity and
$\theta_2 = 1 / 2$: the conditional expectation of `katyushaLyapunov` at step `t + 1` given the
prefix history up to step `t` is bounded almost surely by `asLkatyushaRate η κ θ₁ ρ` times the
step-`t` Lyapunov function plus $(4 \bar{L} \theta_1)^{-1}$ times the instantaneous variance gap
relative to static importance sampling. -/
theorem condExp_katyushaLyapunov_succ_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ 1 / 2)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (z₀ v₀ w₀ : E) (t : ℕ) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let θ₂ : ℝ := 1 / 2
    let η := θ₂ / ((1 + θ₂) * θ₁)
    let μMeas := samplingPathMeasure pPol hpPol hρ.le hρ1
    let z := asLkatyushaIterZ g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let v := asLkatyushaIterV g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let w := asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let x := asLkatyushaIterX g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    μMeas[fun ω ↦ katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
          (z (t + 1) ω) (v (t + 1) ω) (w (t + 1) ω) |
        prefixFiltration (Fin n × Bool) t] ≤ᵐ[μMeas]
      fun ω ↦ asLkatyushaRate η κ θ₁ ρ *
          katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) +
        1 / (4 * Lbar * θ₁) *
          (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) := by
  intro Lbar κ θ₂ η μMeas z v w x
  rw [katyushaLyapunov_iter_succ_eq]
  refine (condExp_eval_succ pPol hpPol hρ.le hρ1 t
    (katyushaStepLyapunov f g Lbar η κ ρ θ₁ θ₂ pPol xStar z₀ v₀ w₀)).trans_le
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [katyushaStepLyapunov]
  have hLbar : 0 < Lbar := avgSmoothness_pos hn hL
  have hη : 0 < η := div_pos (by norm_num : (0 : ℝ) < θ₂) (mul_pos (by norm_num) hθ₁_pos)
  have hκ : 0 < κ := div_pos hμ hLbar
  have hθ_sum : θ₁ + θ₂ ≤ 1 := by change θ₁ + 1 / 2 ≤ 1; linarith
  have hsum := sum_stepTransProb_katyushaLyapunov_le hn hL hconv hsmooth hμ.le hstrong xStar
    hρ hθ₁_pos (by norm_num : (0 : ℝ) < θ₂) hθ_sum pPol hpPol hpPos
    (prefixList t ω) (z t ω) (v t ω) (w t ω)
  dsimp only at hsum
  have hcoeff_eq : θ₂ / (2 * Lbar * θ₁) = 1 / (4 * Lbar * θ₁) := by
    change (1 / 2 : ℝ) / (2 * Lbar * θ₁) = 1 / (4 * Lbar * θ₁); ring
  have hmid_eq : 1 - θ₁ * (1 - θ₂) = 1 - θ₁ / 2 := by
    change 1 - θ₁ * (1 - (1 / 2 : ℝ)) = 1 - θ₁ / 2; ring
  have hZ_nn : 0 ≤ katyushaZPotential Lbar η κ xStar (z t ω) :=
    katyushaZPotential_nonneg hLbar.le hη (by positivity) xStar (z t ω)
  have hV_nn : 0 ≤ katyushaVPotential f θ₁ xStar (v t ω) :=
    katyushaVPotential_nonneg hθ₁_pos.le hxStar (v t ω)
  have hW_nn : 0 ≤ katyushaWPotential f ρ θ₁ θ₂ xStar (w t ω) :=
    katyushaWPotential_nonneg hρ hθ₁_pos (by norm_num) hxStar (w t ω)
  have hr1 : (1 + η * κ)⁻¹ ≤ asLkatyushaRate η κ θ₁ ρ := by
    rw [asLkatyushaRate_def]; exact le_max_left _ _
  have hr2 : 1 - θ₁ / 2 ≤ asLkatyushaRate η κ θ₁ ρ := by
    rw [asLkatyushaRate_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hr3 : 1 - ρ * θ₁ / (1 + θ₁) ≤ asLkatyushaRate η κ θ₁ ρ := by
    rw [asLkatyushaRate_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hLyap_def :
      katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) =
        katyushaZPotential Lbar η κ xStar (z t ω) +
          katyushaVPotential f θ₁ xStar (v t ω) +
          katyushaWPotential f ρ θ₁ θ₂ xStar (w t ω) :=
    katyushaLyapunov_def f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω)
  have hz_eq : z t ω =
      (asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (prefixList t ω)).1 :=
    asLkatyushaIterZ_def g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω
  have hv_eq : v t ω =
      (asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (prefixList t ω)).2.1 :=
    asLkatyushaIterV_def g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω
  have hw_eq : w t ω =
      (asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ (prefixList t ω)).2.2 :=
    asLkatyushaIterW_def g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω
  have hx_eq : x t ω = asLkatyushaInterp θ₁ θ₂ (z t ω) (w t ω) (v t ω) :=
    asLkatyushaIterX_def g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω
  rw [← hz_eq, ← hv_eq, ← hw_eq, ← hx_eq]
  rw [← hx_eq, hcoeff_eq, hmid_eq] at hsum
  have hLyap_mul :
      asLkatyushaRate η κ θ₁ ρ *
          katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) =
        asLkatyushaRate η κ θ₁ ρ * katyushaZPotential Lbar η κ xStar (z t ω) +
          asLkatyushaRate η κ θ₁ ρ * katyushaVPotential f θ₁ xStar (v t ω) +
          asLkatyushaRate η κ θ₁ ρ * katyushaWPotential f ρ θ₁ θ₂ xStar (w t ω) := by
    rw [hLyap_def]; ring
  dsimp only [Lbar, κ, η] at hsum hZ_nn hV_nn hW_nn hr1 hr2 hr3 hLyap_mul ⊢
  linarith [hsum, mul_le_mul_of_nonneg_right hr1 hZ_nn,
    mul_le_mul_of_nonneg_right hr2 hV_nn, mul_le_mul_of_nonneg_right hr3 hW_nn, hLyap_mul]

end OneStepContraction

/-! ### 2. Full convergence of AS-LKatyusha, policy specializations, and accelerated rate -/

section ConvergenceAndRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_katyushaLyapunov_succ_le_of_condExp {n : ℕ} (hn : 0 < n)
    (L : Fin n → ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E)
    (Lbar η κ ρ θ₁ θ₂ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (xStar z₀ v₀ w₀ : E) (t : ℕ)
    (hce :
      let μMeas := samplingPathMeasure pPol hpPol hρ0 hρ1
      μMeas[fun ω ↦ katyushaStepLyapunov f g Lbar η κ ρ θ₁ θ₂ pPol xStar z₀ v₀ w₀
            (prefixList t ω) (ω t) |
          prefixFiltration (Fin n × Bool) t] ≤ᵐ[μMeas]
        fun ω ↦ asLkatyushaRate η κ θ₁ ρ *
            katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
              (asLkatyushaIterZ g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
              (asLkatyushaIterV g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
              (asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω) +
          1 / (4 * Lbar * θ₁) *
            (effSamplingVar g
                (asLkatyushaIterX g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
                (asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
                (pPol (prefixList t ω)) -
              effSamplingVar g
                (asLkatyushaIterX g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
                (asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ t ω)
                (importanceSamplingDist L))) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0 hρ1
    let z := asLkatyushaIterZ g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let v := asLkatyushaIterV g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let w := asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let x := asLkatyushaIterX g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar
          (z (t + 1) ω) (v (t + 1) ω) (w (t + 1) ω) ∂μMeas ≤
      asLkatyushaRate η κ θ₁ ρ *
          ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) ∂μMeas +
        1 / (4 * Lbar * θ₁) *
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
  intro μMeas z v w x
  let H₁ : List (Fin n × Bool) → ℝ := fun hist ↦
    let cur := asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ hist
    katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar cur.1 cur.2.1 cur.2.2
  let H₂ : List (Fin n × Bool) → ℝ := fun hist ↦
    let cur := asLkatyushaWordState g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀ hist
    let xh := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
    effSamplingVar g xh cur.2.2 (pPol hist) -
      effSamplingVar g xh cur.2.2 (importanceSamplingDist L)
  let H : List (Fin n × Bool) → ℝ := fun hist ↦
    asLkatyushaRate η κ θ₁ ρ * H₁ hist + 1 / (4 * Lbar * θ₁) * H₂ hist
  have hH_eq : (fun ω ↦ asLkatyushaRate η κ θ₁ ρ *
        katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) +
      1 / (4 * Lbar * θ₁) *
        (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L))) =
      fun ω ↦ H (prefixList t ω) := by
    funext ω
    dsimp only [H, H₁, H₂, x, z, v, w]
    rw [asLkatyushaIterX_def, asLkatyushaIterZ_def, asLkatyushaIterV_def, asLkatyushaIterW_def]
  have hle_GH :
      μMeas[fun ω ↦ katyushaStepLyapunov f g Lbar η κ ρ θ₁ θ₂ pPol xStar z₀ v₀ w₀
            (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t] ≤ᵐ[μMeas]
        fun ω ↦ H (prefixList t ω) := by
    rw [← hH_eq]
    exact hce
  have hint_raw := integral_le_of_condExp_le hn pPol hpPol hρ0 hρ1 t
    (katyushaStepLyapunov f g Lbar η κ ρ θ₁ θ₂ pPol xStar z₀ v₀ w₀) H hle_GH
  have hint1 : Integrable (fun ω ↦ H₁ (prefixList t ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas t H₁
  have hint2 : Integrable (fun ω ↦ H₂ (prefixList t ω)) μMeas :=
    integrable_comp_prefixList_normed hn μMeas t H₂
  have hA_t :
      (∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) ∂μMeas) =
        ∫ ω, H₁ (prefixList t ω) ∂μMeas := by
    dsimp only [H₁, z, v, w]
    simp_rw [asLkatyushaIterZ_def, asLkatyushaIterV_def, asLkatyushaIterW_def]
  have hB_t :
      (∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas) =
        ∫ ω, H₂ (prefixList t ω) ∂μMeas := by
    dsimp only [H₂, x, z, v, w]
    simp_rw [asLkatyushaIterX_def, asLkatyushaIterZ_def, asLkatyushaIterV_def,
      asLkatyushaIterW_def]
  have hRHS_eq :
      ∫ ω, H (prefixList t ω) ∂μMeas =
        asLkatyushaRate η κ θ₁ ρ *
            ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z t ω) (v t ω) (w t ω) ∂μMeas +
          1 / (4 * Lbar * θ₁) *
            ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
              effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
    dsimp only [H]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, ← hA_t, ← hB_t]
  rw [katyushaLyapunov_iter_succ_eq]
  exact hint_raw.trans_eq hRHS_eq

/-- Full-expectation $T$-step convergence bound for AS-LKatyusha under $\mu$-strong convexity and
any history-adapted strictly positive sampling policy `pPol`. -/
theorem asLkatyusha_strongConvex_convergence {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ 1 / 2)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (z₀ v₀ w₀ : E) (T : ℕ) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let η := (1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁)
    let μMeas := samplingPathMeasure pPol hpPol hρ.le hρ1
    let z := asLkatyushaIterZ g (fun _ ↦ η) θ₁ (1 / 2) κ Lbar pPol z₀ v₀ w₀
    let v := asLkatyushaIterV g (fun _ ↦ η) θ₁ (1 / 2) κ Lbar pPol z₀ v₀ w₀
    let w := asLkatyushaIterW g (fun _ ↦ η) θ₁ (1 / 2) κ Lbar pPol z₀ v₀ w₀
    let x := asLkatyushaIterX g (fun _ ↦ η) θ₁ (1 / 2) κ Lbar pPol z₀ v₀ w₀
    ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ (1 / 2) xStar (z T ω) (v T ω) (w T ω) ∂μMeas ≤
      asLkatyushaRate η κ θ₁ ρ ^ T *
          katyushaLyapunov f Lbar η κ ρ θ₁ (1 / 2) xStar z₀ v₀ w₀ +
        1 / (4 * Lbar * θ₁) * ∑ t ∈ Finset.range T,
          asLkatyushaRate η κ θ₁ ρ ^ (T - 1 - t) *
            ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
              effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
  intro Lbar κ η μMeas z v w x
  set A : ℕ → ℝ := fun t ↦
    ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ (1 / 2) xStar (z t ω) (v t ω) (w t ω) ∂μMeas
  set B : ℕ → ℝ := fun t ↦
    1 / (4 * Lbar * θ₁) *
      ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
        effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas
  have hLbar : 0 < Lbar := avgSmoothness_pos hn hL
  have hη : 0 < η := div_pos (by norm_num) (mul_pos (by norm_num) hθ₁_pos)
  have hκ : 0 < κ := div_pos hμ hLbar
  have hrate : 0 < asLkatyushaRate η κ θ₁ ρ ∧ asLkatyushaRate η κ θ₁ ρ < 1 :=
    asLkatyushaRate_mem_Ioo hη hκ hθ₁_pos hθ₁_le hρ
  have hstep : ∀ t : ℕ, A (t + 1) ≤ asLkatyushaRate η κ θ₁ ρ * A t + B t := fun t ↦ by
    have hce := condExp_katyushaLyapunov_succ_le hn hL hconv hsmooth hμ hstrong hxStar hρ hρ1
      hθ₁_pos hθ₁_le pPol hpPol hpPos z₀ v₀ w₀ t
    dsimp only at hce
    rw [katyushaLyapunov_iter_succ_eq] at hce
    exact integral_katyushaLyapunov_succ_le_of_condExp hn L f g Lbar η κ ρ θ₁ (1 / 2)
      hρ.le hρ1 pPol hpPol xStar z₀ v₀ w₀ t hce
  have hA0 : A 0 = katyushaLyapunov f Lbar η κ ρ θ₁ (1 / 2) xStar z₀ v₀ w₀ := by
    dsimp only [A, z, v, w]
    simp_rw [asLkatyushaIterZ_zero, asLkatyushaIterV_zero, asLkatyushaIterW_zero]
    simp [μMeas]
  have hunroll := linear_rec_le_pow_add_sum hrate.1.le hstep T
  rw [hA0] at hunroll
  refine hunroll.trans_eq ?_
  congr 1
  dsimp only [B]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Coupled-initialization specialization ($v^0 = w^0 = z^0$) of the strongly convex
AS-LKatyusha convergence bound with explicit initial Lyapunov potential. -/
theorem asLkatyusha_strongConvex_convergence_init {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ 1 / 2)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (z₀ : E) (T : ℕ) :
    let Lbar := avgSmoothness L
    let η := (1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁)
    let μMeas := samplingPathMeasure pPol hpPol hρ.le hρ1
    ∫ ω, katyushaLyapunov f Lbar η (μ / Lbar) ρ θ₁ (1 / 2) xStar
          (asLkatyushaIterZ g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ T ω)
          (asLkatyushaIterV g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ T ω)
          (asLkatyushaIterW g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ T ω)
        ∂μMeas ≤
      asLkatyushaRate η (μ / Lbar) θ₁ ρ ^ T *
          ((3 * θ₁ * Lbar + μ) / 2 * ‖z₀ - xStar‖ ^ 2 +
            (2 * ρ + 1 + θ₁) / (2 * ρ * θ₁) *
              (TauCeti.finiteSumObj f z₀ - TauCeti.finiteSumObj f xStar)) +
        1 / (4 * Lbar * θ₁) * ∑ t ∈ Finset.range T,
          asLkatyushaRate η (μ / Lbar) θ₁ ρ ^ (T - 1 - t) *
            ∫ ω, (effSamplingVar g
                (asLkatyushaIterX g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ t ω)
                (asLkatyushaIterW g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ t ω)
                (pPol (prefixList t ω)) -
              effSamplingVar g
                (asLkatyushaIterX g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ t ω)
                (asLkatyushaIterW g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ z₀ z₀ t ω)
                (importanceSamplingDist L)) ∂μMeas := by
  intro Lbar η μMeas
  have hmain := asLkatyusha_strongConvex_convergence hn hL hconv hsmooth hμ hstrong hxStar hρ hρ1
    hθ₁_pos hθ₁_le pPol hpPol hpPos z₀ z₀ z₀ T
  dsimp only at hmain
  have hLbar : 0 < Lbar := avgSmoothness_pos hn hL
  have hinit :
      katyushaLyapunov f Lbar η (μ / Lbar) ρ θ₁ (1 / 2) xStar z₀ z₀ z₀ =
        (3 * θ₁ * Lbar + μ) / 2 * ‖z₀ - xStar‖ ^ 2 +
          (2 * ρ + 1 + θ₁) / (2 * ρ * θ₁) *
            (TauCeti.finiteSumObj f z₀ - TauCeti.finiteSumObj f xStar) := by
    rw [katyushaLyapunov_def, katyushaZPotential_def, katyushaVPotential_def,
      katyushaWPotential_def]
    dsimp only [η]
    field_simp [hLbar.ne', hρ.ne', hθ₁_pos.ne']
    ring
  rwa [hinit] at hmain

/-- Coupled `AdaOSMD` instantiation of the strongly convex AS-LKatyusha convergence guarantee,
driving the sampling policy with `asLkatyushaAdaOsmdPolicy` over the truncated simplex. -/
theorem asLkatyushaAdaOsmd_strongConvex_convergence {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ 1 / 2)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (γ : ℝ) (ηExp : Fin numE → ℝ)
    (z₀ v₀ w₀ : E) (T : ℕ) :
    let Lbar := avgSmoothness L
    let η := (1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁)
    let pPol := asLkatyushaAdaOsmdPolicy g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar α γ ηExp
      z₀ v₀ w₀
    let hpPol := isProbDist_asLkatyushaAdaOsmdPolicy hn hE hα0 hα1 g (fun _ ↦ η) θ₁ (1 / 2)
      (μ / Lbar) Lbar γ ηExp z₀ v₀ w₀
    let μMeas := samplingPathMeasure pPol hpPol hρ.le hρ1
    let z := asLkatyushaIterZ g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ v₀ w₀
    let v := asLkatyushaIterV g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ v₀ w₀
    let w := asLkatyushaIterW g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ v₀ w₀
    let x := asLkatyushaIterX g (fun _ ↦ η) θ₁ (1 / 2) (μ / Lbar) Lbar pPol z₀ v₀ w₀
    ∫ ω, katyushaLyapunov f Lbar η (μ / Lbar) ρ θ₁ (1 / 2) xStar
          (z T ω) (v T ω) (w T ω) ∂μMeas ≤
      asLkatyushaRate η (μ / Lbar) θ₁ ρ ^ T *
          katyushaLyapunov f Lbar η (μ / Lbar) ρ θ₁ (1 / 2) xStar z₀ v₀ w₀ +
        1 / (4 * Lbar * θ₁) * ∑ t ∈ Finset.range T,
          asLkatyushaRate η (μ / Lbar) θ₁ ρ ^ (T - 1 - t) *
            ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
              effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas :=
  asLkatyusha_strongConvex_convergence hn hL hconv hsmooth hμ hstrong hxStar hρ hρ1
    hθ₁_pos hθ₁_le _
    (isProbDist_asLkatyushaAdaOsmdPolicy hn hE hα0 hα1 g _ _ _ _ _ γ ηExp z₀ v₀ w₀)
    (asLkatyushaAdaOsmdPolicy_pos hn hE hα0 hα1 g _ _ _ _ _ γ ηExp z₀ v₀ w₀)
    z₀ v₀ w₀ T

/-- Static importance-sampling specialization of the strongly convex AS-LKatyusha convergence
guarantee, where the variance-gap sum relative to `importanceSamplingDist L` vanishes
identically. -/
theorem asLkatyusha_importanceSampling_strongConvex_convergence {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ 1 / 2)
    (z₀ v₀ w₀ : E) (T : ℕ) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let θ₂ : ℝ := 1 / 2
    let η := θ₂ / ((1 + θ₂) * θ₁)
    let pPol : List (Fin n × Bool) → Fin n → ℝ := fun _ ↦ importanceSamplingDist L
    let μMeas := samplingPathMeasure pPol (fun _ ↦ isProbDist_importanceSamplingDist hn hL)
      hρ.le hρ1
    let z := asLkatyushaIterZ g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let v := asLkatyushaIterV g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    let w := asLkatyushaIterW g (fun _ ↦ η) θ₁ θ₂ κ Lbar pPol z₀ v₀ w₀
    ∫ ω, katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar (z T ω) (v T ω) (w T ω) ∂μMeas ≤
      asLkatyushaRate η κ θ₁ ρ ^ T *
        katyushaLyapunov f Lbar η κ ρ θ₁ θ₂ xStar z₀ v₀ w₀ := by
  have hmain := asLkatyusha_strongConvex_convergence hn hL hconv hsmooth hμ hstrong hxStar hρ hρ1
    hθ₁_pos hθ₁_le (fun _ ↦ importanceSamplingDist L)
    (fun _ ↦ isProbDist_importanceSamplingDist hn hL)
    (fun _ ↦ importanceSamplingDist_pos hn hL) z₀ v₀ w₀ T
  simpa only [sub_self, integral_zero, mul_zero, sum_const_zero, add_zero] using hmain

private lemma le_inv_one_add_of_le {u r : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) :
    1 - u ≤ (1 + r)⁻¹ := by
  have h1r : 0 < 1 + r := by linarith
  rw [inv_eq_one_div, le_div_iff₀ h1r]
  nlinarith

private lemma sqrt_mu_div_six_eq {n : ℕ} (hn : 0 < n) {Lbar μ : ℝ} (hLbar : 0 < Lbar)
    (hμ : 0 < μ) :
    Real.sqrt (μ / (6 * (n : ℝ) * Lbar)) =
      Real.sqrt (2 * (μ / Lbar) * (n : ℝ) / 3) / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : μ / (6 * (n : ℝ) * Lbar) =
      (Real.sqrt (2 * (μ / Lbar) * (n : ℝ) / 3) / (2 * (n : ℝ))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hLbar.ne', hn_pos.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Accelerated parameter bounds and spectral gap for AS-LKatyusha at $\rho = n^{-1}$ and
$\theta_1 = \min(\sqrt{2 \kappa n / 3}, 1 / 2)$: we have $0 < \theta_1 \le 1 / 2$,
$\alpha_2 \le (1 + r)^{-1} < 1$, and $1 - \alpha_2 \ge \frac{4}{5} r$ for
$r = \min((4 n)^{-1}, \sqrt{\mu / (6 n \bar{L})})$, establishing the
$O((n + \sqrt{n \bar{L} / \mu}) \log(1 / \epsilon))$ iteration complexity scale. -/
theorem asLkatyusha_accelerated_rate_bound {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {μ : ℝ} (hμ : 0 < μ) :
    let Lbar := avgSmoothness L
    let κ := μ / Lbar
    let ρ := (n : ℝ)⁻¹
    let θ₁ := min (Real.sqrt (2 * κ * (n : ℝ) / 3)) (1 / 2)
    let η := (1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁)
    let r := min (1 / (4 * (n : ℝ))) (Real.sqrt (μ / (6 * (n : ℝ) * Lbar)))
    0 < θ₁ ∧ θ₁ ≤ 1 / 2 ∧ asLkatyushaRate η κ θ₁ ρ < 1 ∧
      asLkatyushaRate η κ θ₁ ρ ≤ (1 + r)⁻¹ ∧
      4 / 5 * r ≤ 1 - asLkatyushaRate η κ θ₁ ρ := by
  dsimp only
  set Lbar : ℝ := avgSmoothness L
  set κ : ℝ := μ / Lbar
  set ρ : ℝ := (n : ℝ)⁻¹
  set θ₁ : ℝ := min (Real.sqrt (2 * κ * (n : ℝ) / 3)) (1 / 2)
  set η : ℝ := (1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁)
  set r : ℝ := min (1 / (4 * (n : ℝ))) (Real.sqrt (μ / (6 * (n : ℝ) * Lbar)))
  have hLbar : 0 < Lbar := avgSmoothness_pos hn hL
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 < κ := div_pos hμ hLbar
  have hθ₁_pos : 0 < θ₁ := lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hθ₁_le : θ₁ ≤ 1 / 2 := min_le_right _ _
  have hη : 0 < η := div_pos (by norm_num) (mul_pos (by norm_num) hθ₁_pos)
  have hρ : 0 < ρ := inv_pos.mpr hn_pos
  have hr_pos : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr_le_quarter : r ≤ 1 / 4 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith))
  have hη_simp : η = 1 / (3 * θ₁) := by
    dsimp only [η]; field_simp [hθ₁_pos.ne']; ring
  have hr_le_ηκ : r ≤ η * κ := by
    rw [hη_simp]
    rcases le_total (1 / 2 : ℝ) (Real.sqrt (2 * κ * (n : ℝ) / 3)) with hle | hle
    · have hθ_eq : θ₁ = 1 / 2 := min_eq_right hle
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt (2 * κ * (n : ℝ) / 3) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hle 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hκ_ge : 3 / (8 * (n : ℝ)) ≤ κ := by
        rw [div_le_iff₀ (by positivity : 0 < 8 * (n : ℝ))]; linarith
      have hmul_ge : 1 / (4 * (n : ℝ)) ≤ 1 / (3 * θ₁) * κ := by
        rw [hθ_eq]
        calc
          1 / (4 * (n : ℝ)) = 2 / 3 * (3 / (8 * (n : ℝ))) := by
            field_simp [hn_pos.ne']; ring
          _ ≤ 2 / 3 * κ := mul_le_mul_of_nonneg_left hκ_ge (by norm_num)
          _ = 1 / (3 * (1 / 2)) * κ := by ring
      exact (min_le_left _ _).trans hmul_ge
    · have hθ_eq : θ₁ = Real.sqrt (2 * κ * (n : ℝ) / 3) := min_eq_left hle
      have hsqrt_id : 1 / (3 * θ₁) * κ = Real.sqrt (μ / (6 * (n : ℝ) * Lbar)) := by
        rw [hθ_eq]
        have hlhs_pos : 0 ≤ 1 / (3 * Real.sqrt (2 * κ * (n : ℝ) / 3)) * κ := by positivity
        rw [← Real.sqrt_sq hlhs_pos, mul_pow, div_pow, one_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        congr 1
        dsimp only [κ]
        field_simp [hLbar.ne', hn_pos.ne', hμ.ne']; ring
      exact (min_le_right _ _).trans hsqrt_id.symm.le
  have hr_le_half_θ₁ : r ≤ θ₁ / 2 := by
    rcases le_total (1 / 2 : ℝ) (Real.sqrt (2 * κ * (n : ℝ) / 3)) with hle | hle
    · have hθ_eq : θ₁ = 1 / 2 := min_eq_right hle
      rw [hθ_eq]; exact hr_le_quarter.trans (by norm_num)
    · have hθ_eq : θ₁ = Real.sqrt (2 * κ * (n : ℝ) / 3) := min_eq_left hle
      have hsqrt_rel : Real.sqrt (μ / (6 * (n : ℝ) * Lbar)) = θ₁ / (2 * (n : ℝ)) :=
        (sqrt_mu_div_six_eq hn hLbar hμ).trans (by rw [hθ_eq])
      have hdiv_le : θ₁ / (2 * (n : ℝ)) ≤ θ₁ / 2 :=
        div_le_div_of_nonneg_left hθ₁_pos.le (by norm_num) (by linarith)
      exact (min_le_right _ _).trans (hsqrt_rel.le.trans hdiv_le)
  have hr_le_ρ_term : r ≤ ρ * θ₁ / (1 + θ₁) := by
    have h1θ₁_le : 1 + θ₁ ≤ 3 / 2 := by linarith
    have h1θ₁_pos : 0 < 1 + θ₁ := by linarith
    rcases le_total (1 / 2 : ℝ) (Real.sqrt (2 * κ * (n : ℝ) / 3)) with hle | hle
    · have hθ_eq : θ₁ = 1 / 2 := min_eq_right hle
      have hterm_eq : ρ * θ₁ / (1 + θ₁) = 1 / (3 * (n : ℝ)) := by
        dsimp only [ρ]; rw [hθ_eq]; field_simp [hn_pos.ne']; ring
      have hle_div : 1 / (4 * (n : ℝ)) ≤ 1 / (3 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      exact (min_le_left _ _).trans (hle_div.trans hterm_eq.symm.le)
    · have hθ_eq : θ₁ = Real.sqrt (2 * κ * (n : ℝ) / 3) := min_eq_left hle
      have hsqrt_rel : Real.sqrt (μ / (6 * (n : ℝ) * Lbar)) = θ₁ / (2 * (n : ℝ)) :=
        (sqrt_mu_div_six_eq hn hLbar hμ).trans (by rw [hθ_eq])
      have hcomp : θ₁ / (2 * (n : ℝ)) ≤ ρ * θ₁ / (1 + θ₁) := by
        have h1 : θ₁ / (2 * (n : ℝ)) ≤ (2 / 3) * (θ₁ / (n : ℝ)) := by
          have : 0 ≤ θ₁ / (n : ℝ) := by positivity
          linarith [show θ₁ / (2 * (n : ℝ)) = (1 / 2) * (θ₁ / (n : ℝ)) by ring]
        have h2 : (2 / 3) * (θ₁ / (n : ℝ)) ≤ ρ * θ₁ / (1 + θ₁) := by
          rw [show ρ * θ₁ / (1 + θ₁) = (1 + θ₁)⁻¹ * (θ₁ / (n : ℝ)) by
            dsimp only [ρ]; field_simp [hn_pos.ne', h1θ₁_pos.ne']]
          exact mul_le_mul_of_nonneg_right
            (by rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
                exact inv_anti₀ h1θ₁_pos h1θ₁_le) (by positivity)
        exact h1.trans h2
      exact (min_le_right _ _).trans (hsqrt_rel.le.trans hcomp)
  have hbound : asLkatyushaRate η κ θ₁ ρ ≤ (1 + r)⁻¹ := by
    rw [asLkatyushaRate_def]
    refine max_le (inv_anti₀ (by linarith) (by linarith)) (max_le ?_ ?_)
    · exact le_inv_one_add_of_le hr_pos.le hr_le_half_θ₁
    · exact le_inv_one_add_of_le hr_pos.le hr_le_ρ_term
  have hlt1 : asLkatyushaRate η κ θ₁ ρ < 1 :=
    (asLkatyushaRate_mem_Ioo hη hκ hθ₁_pos hθ₁_le hρ).2
  have hgap : 4 / 5 * r ≤ 1 - asLkatyushaRate η κ θ₁ ρ := by
    have h1r_pos : 0 < 1 + r := by linarith
    have hinv : (4 / 5 : ℝ) ≤ (1 + r)⁻¹ := by
      rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ h1r_pos (by linarith)
    have hsub_inv : 4 / 5 * r ≤ 1 - (1 + r)⁻¹ := by
      calc
        4 / 5 * r = r * (4 / 5) := by ring
        _ ≤ r * (1 + r)⁻¹ := mul_le_mul_of_nonneg_left hinv hr_pos.le
        _ = 1 - (1 + r)⁻¹ := by field_simp [h1r_pos.ne']; ring
    linarith
  exact ⟨hθ₁_pos, hθ₁_le, hlt1, hbound, hgap⟩

end ConvergenceAndRates

/-! ### 3. Joint multidimensional non-vacuity and concept-shift witness -/

section EuclideanWitness

private lemma convexOn_half_mul_inner_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (u a : E) :
    ConvexOn ℝ univ (fun x : E ↦ c / 2 * ⟪u, x - a⟫_ℝ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : ⟪u, p • x + q • y - a⟫_ℝ = p * ⟪u, x - a⟫_ℝ + q * ⟪u, y - a⟫_ℝ := by
    have ha : a = p • a + q • a := by rw [← add_smul, hpq, one_smul]
    rw [show p • x + q • y - a = p • (x - a) + q • (y - a) by
      conv_lhs => rw [ha]
      match_scalars <;> ring]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hlin]
  have hsq : (p * ⟪u, x - a⟫_ℝ + q * ⟪u, y - a⟫_ℝ) ^ 2 ≤
      p * ⟪u, x - a⟫_ℝ ^ 2 + q * ⟪u, y - a⟫_ℝ ^ 2 := by
    have hdiff : (p + q) * (p * ⟪u, x - a⟫_ℝ ^ 2 + q * ⟪u, y - a⟫_ℝ ^ 2) -
        (p * ⟪u, x - a⟫_ℝ + q * ⟪u, y - a⟫_ℝ) ^ 2 =
        p * q * (⟪u, x - a⟫_ℝ - ⟪u, y - a⟫_ℝ) ^ 2 := by ring
    rw [hpq, one_mul] at hdiff
    nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (⟪u, x - a⟫_ℝ - ⟪u, y - a⟫_ℝ))]
  calc
    c / 2 * (p * ⟪u, x - a⟫_ℝ + q * ⟪u, y - a⟫_ℝ) ^ 2
      ≤ c / 2 * (p * ⟪u, x - a⟫_ℝ ^ 2 + q * ⟪u, y - a⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = p * (c / 2 * ⟪u, x - a⟫_ℝ ^ 2) + q * (c / 2 * ⟪u, y - a⟫_ℝ ^ 2) := by ring

private lemma hasLipschitzGrad_half_mul_inner_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) {u : E} (hu : ‖u‖ ≤ 1) (a : E) :
    TauCeti.HasLipschitzGrad c (fun x : E ↦ c / 2 * ⟪u, x - a⟫_ℝ ^ 2)
      (fun x : E ↦ (c * ⟪u, x - a⟫_ℝ) • u) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : E ↦ ⟪u, z - a⟫_ℝ) (innerSL ℝ u) x := by
      have hsub : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const a
      simpa [Function.comp_def] using (innerSL ℝ u).hasFDerivAt.comp x hsub
    have hsq : HasFDerivAt (fun z : E ↦ ⟪u, z - a⟫_ℝ ^ 2)
        (⟪u, x - a⟫_ℝ • innerSL ℝ u + ⟪u, x - a⟫_ℝ • innerSL ℝ u) x := by
      simpa only [sq] using hlin.fun_mul hlin
    refine (hsq.const_smul (c / 2)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
    ring
  · have hdiff : (c * ⟪u, x - a⟫_ℝ) • u - (c * ⟪u, y - a⟫_ℝ) • u =
        (c * ⟪u, x - y⟫_ℝ) • u := by
      rw [← sub_smul, ← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    calc
      c * |⟪u, x - y⟫_ℝ| * ‖u‖
        ≤ c * (‖u‖ * ‖x - y‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u (x - y)) hc) (norm_nonneg u)
      _ = c * (‖u‖ * ‖u‖) * ‖x - y‖ := by ring
      _ ≤ c * 1 * ‖x - y‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (norm_nonneg _)
          nlinarith [norm_nonneg u]
      _ = c * ‖x - y‖ := by ring

/-- Concrete 2D, 3-component strongly convex optimization problem on `EuclideanSpace ℝ (Fin 2)`
simultaneously inhabiting all hypotheses of the strongly convex and weakly convex AS-LSVRG and
AS-LKatyusha convergence theorems, `AdaOSMD` at $\alpha = 2 / 5$, strict smoothness and
optimization heterogeneity, global smoothness strictly below average smoothness ($L_F < \bar{L}$),
and a strict dynamic-vs-importance concept-shift variance gain
$V_e(\mathbf{p}_\star) < V_e(\mathbf{p}^{\mathrm{IS}})$. -/
theorem exists_euclidean_joint_adaptive_sampling_witness :
    ∃ (L : Fin 3 → ℝ) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ wRef : EuclideanSpace ℝ (Fin 2)) (L_F μ ρ η₁ η₂ θ₁ : ℝ),
      (∀ i : Fin 3, 0 < L i) ∧
      (∀ i : Fin 3, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 3, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      L_F < avgSmoothness L ∧
      0 < μ ∧
      StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < ρ ∧ ρ ≤ 1 ∧
      0 < η₁ ∧ η₁ ≤ 1 / (6 * avgSmoothness L + L_F) ∧
      0 < asLsvrgRate η₁ μ ρ ∧ asLsvrgRate η₁ μ ρ < 1 ∧
      0 < η₂ ∧ η₂ ≤ 1 / (6 * avgSmoothness L) ∧ η₂ ≤ 1 / (6 * L_F) ∧
      0 < θ₁ ∧ θ₁ ≤ 1 / 2 ∧
      0 < asLkatyushaRate ((1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁))
        (μ / avgSmoothness L) θ₁ ρ ∧
      asLkatyushaRate ((1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁))
        (μ / avgSmoothness L) θ₁ ρ < 1 ∧
      (∀ T : ℕ, 0 < T →
        0 < adaOsmdInitGradBound (by decide : 0 < 3) g x₀ ∧
        0 < adaOsmdMetaRate 3 T (2 / 5 : ℝ)
          (adaOsmdInitGradBound (by decide : 0 < 3) g x₀) ∧
        ∀ e : Fin (adaOsmdNumExperts 3 T (2 / 5 : ℝ)),
          0 < adaOsmdExpertRate 3 T (2 / 5 : ℝ)
            (adaOsmdInitGradBound (by decide : 0 < 3) g x₀) e.1) ∧
      1 < smoothnessHeterogeneity (by decide : 0 < 3) L ∧
      0 < optHeterogeneity g xStar ∧
      effSamplingVar g x₀ wRef (oracleSamplingDist g x₀ wRef) <
        effSamplingVar g x₀ wRef (importanceSamplingDist L) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁, Fin.sum_univ_two]
  have hin₀ : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e₀, x⟫_ℝ = x 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, Fin.sum_univ_two, dotProduct]
  have hin₁ : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e₁, x⟫_ℝ = x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₁, Fin.sum_univ_two, dotProduct]
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let L : Fin 3 → ℝ := ![3, 1, 3]
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    match i with
    | 0 => (3 / 2 : ℝ) * ⟪e₀, x - p₀⟫_ℝ ^ 2
    | 1 => (1 / 2 : ℝ) * ⟪e₀, x - p₁⟫_ℝ ^ 2
    | 2 => (3 / 2 : ℝ) * ⟪e₁, x - p₂⟫_ℝ ^ 2
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    match i with
    | 0 => ((3 : ℝ) * ⟪e₀, x - p₀⟫_ℝ) • e₀
    | 1 => ((1 : ℝ) * ⟪e₀, x - p₁⟫_ℝ) • e₀
    | 2 => ((3 : ℝ) * ⟪e₁, x - p₂⟫_ℝ) • e₁
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let wRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let L_F : ℝ := 4 / 3
  let μ : ℝ := 1
  let ρ : ℝ := (3 : ℝ)⁻¹
  let η₁ : ℝ := 1 / (6 * avgSmoothness L + L_F)
  let η₂ : ℝ := 1 / (6 * avgSmoothness L)
  let θ₁ : ℝ := min (Real.sqrt (2 * (μ / avgSmoothness L) * (3 : ℝ) / 3)) (1 / 2)
  have hL_pos : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have havg : avgSmoothness L = 7 / 3 := by
    simp [avgSmoothness_def, Fin.sum_univ_three, L]; norm_num
  have hF_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj f x =
        2 / 3 * (x 0 - 1 / 2) ^ 2 + 1 / 2 * (x 1 - 2) ^ 2 + 1 / 2 := fun x ↦ by
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_three]
    have h0 : ⟪e₀, x - p₀⟫_ℝ = x 0 - 1 := by
      rw [hin₀]; simp [p₀]
    have h1 : ⟪e₀, x - p₁⟫_ℝ = x 0 + 1 := by
      rw [hin₀]; simp [p₁]
    have h2 : ⟪e₁, x - p₂⟫_ℝ = x 1 - 2 := by
      rw [hin₁]; simp [p₂]
    dsimp only [f]
    rw [h0, h1, h2]
    ring
  have hG_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumGrad g x =
        (4 / 3 * x 0 - 2 / 3) • e₀ + (x 1 - 2) • e₁ := fun x ↦ by
    rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_three]
    have h0 : ⟪e₀, x - p₀⟫_ℝ = x 0 - 1 := by rw [hin₀]; simp [p₀]
    have h1 : ⟪e₀, x - p₁⟫_ℝ = x 0 + 1 := by rw [hin₀]; simp [p₁]
    have h2 : ⟪e₁, x - p₂⟫_ℝ = x 1 - 2 := by rw [hin₁]; simp [p₂]
    dsimp only [g]
    rw [h0, h1, h2]
    match_scalars <;> ring
  have hconv : ∀ i : Fin 3, ConvexOn ℝ univ (f i) := fun i ↦ by
    fin_cases i
    · simpa [f] using convexOn_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 3) e₀ p₀
    · simpa [f] using convexOn_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 1) e₀ p₁
    · simpa [f] using convexOn_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 3) e₁ p₂
  have hsmooth : ∀ i : Fin 3, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [L, f, g] using hasLipschitzGrad_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 3)
        he₀_norm.le p₀
    · simpa [L, f, g] using hasLipschitzGrad_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 1)
        he₀_norm.le p₁
    · simpa [L, f, g] using hasLipschitzGrad_half_mul_inner_sq (by norm_num : (0 : ℝ) ≤ 3)
        he₁_norm.le p₂
  have hF_smooth_avg := hasLipschitzGrad_finiteSumObj_avgSmoothness (by decide : 0 < 3) hsmooth
  have hF_smooth :
      TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num [L_F], hF_smooth_avg.hasFDerivAt,
      fun x y ↦ ?_⟩
    rw [hG_eval x, hG_eval y]
    have hdiff :
        ((4 / 3 * x 0 - 2 / 3) • e₀ + (x 1 - 2) • e₁) -
          ((4 / 3 * y 0 - 2 / 3) • e₀ + (y 1 - 2) • e₁) =
          (4 / 3 * (x 0 - y 0)) • e₀ + (x 1 - y 1) • e₁ := by
      match_scalars <;> ring
    rw [hdiff]
    have hnorm_lhs : ‖(4 / 3 * (x 0 - y 0)) • e₀ + (x 1 - y 1) • e₁‖ ^ 2 =
        (4 / 3 * (x 0 - y 0)) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, e₀, e₁]
    have hnorm_rhs : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hsq_le : ‖(4 / 3 * (x 0 - y 0)) • e₀ + (x 1 - y 1) • e₁‖ ^ 2 ≤
        (L_F * ‖x - y‖) ^ 2 := by
      rw [hnorm_lhs, mul_pow L_F ‖x - y‖, hnorm_rhs]
      dsimp only [L_F]
      nlinarith [sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hsq_le (mul_nonneg (by norm_num [L_F]) (norm_nonneg _))
  have hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [hF_eval, hF_eval, hF_eval]
    have hnorm_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hxy0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have hxy1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    dsimp only; rw [hxy0, hxy1, hnorm_sq]
    simp only [smul_eq_mul, μ]
    have h1 : a * x 0 + b * y 0 - 1 / 2 =
        a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) := by
      calc a * x 0 + b * y 0 - 1 / 2
          = a * x 0 + b * y 0 - (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) := by ring
    have h2 : a * x 1 + b * y 1 - 2 =
        a * (x 1 - 2) + b * (y 1 - 2) := by
      calc a * x 1 + b * y 1 - 2
          = a * x 1 + b * y 1 - (a + b) * 2 := by rw [hab, one_mul]
        _ = a * (x 1 - 2) + b * (y 1 - 2) := by ring
    have hsq0 : (a * x 0 + b * y 0 - 1 / 2) ^ 2 =
        a * (x 0 - 1 / 2) ^ 2 + b * (y 0 - 1 / 2) ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
      rw [h1]
      have hid : (a + b) * (a * (x 0 - 1 / 2) ^ 2 + b * (y 0 - 1 / 2) ^ 2) -
          (a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2)) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by ring
      rw [hab, one_mul] at hid; linarith
    have hsq1 : (a * x 1 + b * y 1 - 2) ^ 2 =
        a * (x 1 - 2) ^ 2 + b * (y 1 - 2) ^ 2 - a * b * (x 1 - y 1) ^ 2 := by
      rw [h2]
      have hid : (a + b) * (a * (x 1 - 2) ^ 2 + b * (y 1 - 2) ^ 2) -
          (a * (x 1 - 2) + b * (y 1 - 2)) ^ 2 =
          a * b * (x 1 - y 1) ^ 2 := by ring
      rw [hab, one_mul] at hid; linarith
    have hhalf : a * (1 / 2 : ℝ) + b * (1 / 2 : ℝ) = 1 / 2 := by
      rw [← add_mul, hab, one_mul]
    rw [hsq0, hsq1]
    have h0_nn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
    linarith
  have hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar := by
    intro x _
    change TauCeti.finiteSumObj f xStar ≤ TauCeti.finiteSumObj f x
    rw [hF_eval xStar, hF_eval x]
    have hxS0 : xStar 0 = 1 / 2 := by simp [xStar]
    have hxS1 : xStar 1 = 2 := by simp [xStar]
    rw [hxS0, hxS1]
    nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 2)]
  have hacc := asLkatyusha_accelerated_rate_bound (by decide : 0 < 3) hL_pos
    (by norm_num : (0 : ℝ) < μ)
  dsimp only at hacc
  have hθ₁_rate :
      0 < asLkatyushaRate ((1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁))
          (μ / avgSmoothness L) θ₁ ρ ∧
        asLkatyushaRate ((1 / 2 : ℝ) / ((1 + (1 / 2 : ℝ)) * θ₁))
          (μ / avgSmoothness L) θ₁ ρ < 1 :=
    asLkatyushaRate_mem_Ioo
      (div_pos (by norm_num) (mul_pos (by norm_num) hacc.1))
      (div_pos (by norm_num) (avgSmoothness_pos (by decide : 0 < 3) hL_pos))
      hacc.1 hacc.2.1 (by norm_num [ρ])
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁, L_F]; rw [havg]; norm_num
  have hη₁_le : η₁ ≤ 1 / (6 * avgSmoothness L + L_F) := le_rfl
  have hlsvrg_rate : 0 < asLsvrgRate η₁ μ ρ ∧ asLsvrgRate η₁ μ ρ < 1 := by
    apply asLsvrgRate_mem_Ioo
    · exact mul_pos hη₁_pos (by norm_num [μ])
    · dsimp only [η₁, μ, L_F]; rw [havg]; norm_num
    · norm_num [ρ]
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; rw [havg]; norm_num
  have hη₂_le_avg : η₂ ≤ 1 / (6 * avgSmoothness L) := le_rfl
  have hη₂_le_F : η₂ ≤ 1 / (6 * L_F) := by dsimp only [η₂, L_F]; rw [havg]; norm_num
  have hAda : ∀ T : ℕ, 0 < T →
      0 < adaOsmdInitGradBound (by decide : 0 < 3) g x₀ ∧
      0 < adaOsmdMetaRate 3 T (2 / 5 : ℝ)
        (adaOsmdInitGradBound (by decide : 0 < 3) g x₀) ∧
      ∀ e : Fin (adaOsmdNumExperts 3 T (2 / 5 : ℝ)),
        0 < adaOsmdExpertRate 3 T (2 / 5 : ℝ)
          (adaOsmdInitGradBound (by decide : 0 < 3) g x₀) e.1 := by
    intro T hT
    have hg0 : g 0 x₀ = (-3 : ℝ) • e₀ := by
      dsimp only [g]
      have : ⟪e₀, x₀ - p₀⟫_ℝ = -1 := by rw [hin₀]; simp [x₀, p₀]
      rw [this]; match_scalars; norm_num
    have haBar_pos : 0 < adaOsmdInitGradBound (by decide : 0 < 3) g x₀ := by
      have hn0 : 0 < ‖g 0 x₀‖ := by
        rw [hg0, norm_smul, he₀_norm, mul_one]; norm_num
      exact hn0.trans_le (norm_le_adaOsmdInitGradBound (by decide : 0 < 3) g x₀ 0)
    refine ⟨haBar_pos,
      adaOsmdMetaRate_pos (by decide : 0 < 3) hT (by norm_num) haBar_pos,
      fun e ↦ adaOsmdExpertRate_pos (by decide : 2 ≤ 3) hT (by norm_num) haBar_pos e.1⟩
  have hsmooth_het : 1 < smoothnessHeterogeneity (by decide : 0 < 3) L := by
    have hmax : maxSmoothness (by decide : 0 < 3) L = 3 := by
      refine le_antisymm ?_ (le_maxSmoothness (by decide : 0 < 3) L 0)
      simp only [maxSmoothness_def, Finset.sup'_le_iff]
      intro i _; fin_cases i <;> simp [L]
    rw [smoothnessHeterogeneity_def, hmax, havg]; norm_num
  have hopt_het : 0 < optHeterogeneity g xStar := by
    have h0 : g 0 xStar = (-3 / 2 : ℝ) • e₀ := by
      dsimp only [g]
      have : ⟪e₀, xStar - p₀⟫_ℝ = -1 / 2 := by rw [hin₀]; simp [xStar, p₀]; norm_num
      rw [this]; match_scalars; norm_num
    have h1 : g 1 xStar = (3 / 2 : ℝ) • e₀ := by
      dsimp only [g]
      have : ⟪e₀, xStar - p₁⟫_ℝ = 3 / 2 := by rw [hin₀]; simp [xStar, p₁]; norm_num
      rw [this]; match_scalars; norm_num
    have h2 : g 2 xStar = 0 := by
      dsimp only [g]
      have : ⟪e₁, xStar - p₂⟫_ℝ = 0 := by rw [hin₁]; simp [xStar, p₂]
      rw [this, mul_zero, zero_smul]
    rw [optHeterogeneity_def, Fin.sum_univ_three, h0, h1, h2, norm_smul, norm_smul, he₀_norm]
    norm_num
  have hvar_gap :
      effSamplingVar g x₀ wRef (oracleSamplingDist g x₀ wRef) <
        effSamplingVar g x₀ wRef (importanceSamplingDist L) := by
    have hd0 : ‖g 0 x₀ - g 0 wRef‖ = 3 := by
      dsimp only [g]
      have heq : ⟪e₀, x₀ - p₀⟫_ℝ - ⟪e₀, wRef - p₀⟫_ℝ = -1 := by
        rw [hin₀, hin₀]; simp [x₀, wRef, p₀]
      rw [← sub_smul, ← mul_sub, heq]
      rw [norm_smul, he₀_norm, mul_one]; norm_num
    have hd1 : ‖g 1 x₀ - g 1 wRef‖ = 1 := by
      dsimp only [g]
      have heq : ⟪e₀, x₀ - p₁⟫_ℝ - ⟪e₀, wRef - p₁⟫_ℝ = -1 := by
        rw [hin₀, hin₀]; simp [x₀, wRef, p₁]
      rw [← sub_smul, ← mul_sub, heq]
      rw [norm_smul, he₀_norm, mul_one]; norm_num
    have hd2 : ‖g 2 x₀ - g 2 wRef‖ = 6 := by
      dsimp only [g]
      have heq : ⟪e₁, x₀ - p₂⟫_ℝ - ⟪e₁, wRef - p₂⟫_ℝ = -2 := by
        rw [hin₁, hin₁]; simp [x₀, wRef, p₂]
      rw [← sub_smul, ← mul_sub, heq]
      rw [norm_smul, he₁_norm, mul_one]; norm_num
    have horacle : effSamplingVar g x₀ wRef (oracleSamplingDist g x₀ wRef) = 100 / 9 := by
      rw [effSamplingVar_oracleSamplingDist_eq, Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num
    have his : effSamplingVar g x₀ wRef (importanceSamplingDist L) = 112 / 9 := by
      rw [effSamplingVar_importanceSamplingDist (by decide : 0 < 3) hL_pos, havg,
        Fin.sum_univ_three, hd0, hd1, hd2]
      simp [L]; norm_num
    linarith
  exact ⟨L, f, g, xStar, x₀, wRef, L_F, μ, ρ, η₁, η₂, θ₁, hL_pos, hconv, hsmooth, hF_smooth,
    by rw [havg]; norm_num [L_F], by norm_num [μ], hstrong, hxStar, by norm_num [ρ],
    by norm_num [ρ], hη₁_pos, hη₁_le, hlsvrg_rate.1, hlsvrg_rate.2, hη₂_pos, hη₂_le_avg,
    hη₂_le_F, hacc.1, hacc.2.1, hθ₁_rate.1, hθ₁_rate.2, hAda, hsmooth_het, hopt_het, hvar_gap⟩

end EuclideanWitness

end Papers.arxiv_2201_13387
