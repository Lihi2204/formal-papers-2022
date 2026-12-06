module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08281.FirstOrderEstimator

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# First-Order Stochastic Gradient Convergence in Geometrically Decaying Environments

This module formalizes Section 3.2 and Appendix C of `arXiv:2204.08281v1` on top of
`Papers.arxiv_2204_08281.FirstOrderEstimator`, covering sharp dynamic gradient bias bounds
(Lemma 3), one-epoch mean-squared contraction (Theorem 2), and multi-super-epoch step-decay
convergence (Corollary 2), together with standing-assumption-compliant 1D counterexamples to
the printed bounds in Lemma 3, Theorem 2, and Corollary 2, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.norm_foExpectedGrad_sub_gradient_performativeRisk_le`,
  `Papers.arxiv_2204_08281.norm_gradient_foEpochRisk_sub_le`: sharp repaired dynamic
  gradient-bias bounds (Lemma 3).
- `Papers.arxiv_2204_08281.fo_oneStep_sq_dist_le_of_bias`,
  `Papers.arxiv_2204_08281.fo_convergence_repaired`,
  `Papers.arxiv_2204_08281.fo_convergence_repaired_of_log_epoch`: sharp repaired one-epoch
  mean-squared contraction (Theorem 2).
(See `Papers.arxiv_2204_08281.FirstOrderSuperEpoch` for Corollary 2 step-decay schedules and
`Papers.arxiv_2204_08281.FirstOrderCounterexamples` for the 1D counterexamples.)

## Source correspondence

- Section 3.2 & Appendix C (`results_empirical.tex:92–99`, `120–138`,
  `2022aaai_final.tex:460–568`): `norm_foExpectedGrad_sub_gradient_performativeRisk_le`,
  `norm_gradient_foEpochRisk_sub_le`, `fo_convergence_repaired`,
  and `fo_convergence_repaired_of_log_epoch`.

## Formalization Notes

In `arXiv:2204.08281v1`, Section 3.2 and Appendix C exhibit three connected bound discrepancies
(witnessed by explicit 1D counterexamples in `Papers.arxiv_2204_08281.FirstOrderCounterexamples`):
1. Lemma 3 (`results_empirical.tex:92–99`, `2022aaai_final.tex:462–505`) states the gradient bias
   bound `L (λ^n W̄₁(p₀) + λ^n γ η₁ L (1 + ‖A‖) λ / (1 - λ)^2)`, omitting the `β √(1 + ‖A‖²)`
   Lipschitz factor on `W₁(p_t, D(x_t))` and the `λ^n ‖A‖ L` bias term between `μ_t(x_t)` and
   `∇ L(x_t)`.
2. Theorem 2 (`results_empirical.tex:120–127`, `2022aaai_final.tex:508–568`) assumes
   `η ≤ α / (2 G^2)` while the proof requires `η ≤ α / (4 G^2)` (so `Δ₁ ≥ 1 / (2 η)`) and uses
   the unamended Lemma 3 bias bound.
3. Corollary 2 (`results_empirical.tex:131–138`) sets `K = ⌈1 + log₂(2 η₁ σ² / (α ε))⌉` instead
   of `max 1 ⌈1 + log₂(16 η₁ σ² / (α ε))⌉`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 4. Sharp repaired Lemma 3 (`lemma:bounded_gradient`) and counterexample -/

section BoundedGradient

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- Algebraic geometric-series bound `∑ i ∈ Finset.range k, (i : ℝ) * lam ^ i ≤ lam / (1 - lam)^2`
for `0 ≤ lam < 1`. -/
theorem sum_mul_pow_le_div_one_sub_sq {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, (i : ℝ) * lam ^ i ≤ lam / (1 - lam) ^ 2 := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hid : (1 - lam) ^ 2 * ∑ i ∈ Finset.range k, (i : ℝ) * lam ^ i =
      lam - (k : ℝ) * lam ^ k + ((k : ℝ) - 1) * lam ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hnonneg : 0 ≤ (k : ℝ) * lam ^ k - ((k : ℝ) - 1) * lam ^ (k + 1) := by
    cases k with
    | zero => simp [hlam₀]
    | succ k =>
      push_cast
      have hsub : ((k : ℝ) + 1) * lam ^ (k + 1) - ((k : ℝ) + 1 - 1) * lam ^ (k + 1 + 1) =
          lam ^ (k + 1) * ((k : ℝ) * (1 - lam) + 1) := by ring
      rw [hsub]
      exact mul_nonneg (pow_nonneg hlam₀ _) (by nlinarith)
  rw [le_div_iff₀ (sq_pos_of_pos h1m)]
  linarith

/-- Recursive tracking bound along Algorithm 2: for `0 ≤ lam < 1` and `1 ≤ n k` for all `k`,
`W₁(foDist ... T ω, D (foIter ... T ω))` is at most
`lam ^ T * maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) * ∑_{i<T} lam^i`. -/
theorem wasserstein1_foDist_curr_le {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) :
    ∀ (T : ℕ) (ω : foHistSpace Z T),
      wasserstein1 (foDist X lam D A ℓ η n x₁ p₀ T ω)
        (D (foIter X lam D A ℓ η n x₁ p₀ T ω)) ≤
        lam ^ T * maxWasserstein1 X D p₀ +
          γ * ηMax * L * (1 + ‖A‖) * (∑ i ∈ Finset.range T, lam ^ i) := by
  have hXbdd : Bornology.IsBounded X :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset hX.subset_closedBall
  have hbdd : BddAbove ((fun x ↦ wasserstein1 p₀ (D x)) '' X) :=
    bddAbove_wasserstein1_image hXbdd hStand.gamma_pos.le hp₀
      (fun x _ ↦ hStand.prob_D x) (fun x hx x' hx' ↦ hStand.wasserstein1_D_le hx hx')
  have hηMax : 0 ≤ ηMax := (abs_nonneg (η 1)).trans (hη 1 le_rfl)
  intro T
  induction T with
  | zero =>
    intro ω
    simp only [foDist_zero, foIter_zero, pow_zero, one_mul, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero]
    exact wasserstein1_le_maxWasserstein1 hbdd hx₁
  | succ T ih =>
    intro ω
    rcases ω with ⟨ωprev, z⟩
    set xPrev := foIter X lam D A ℓ η n x₁ p₀ T ωprev
    set pPrev := foDist X lam D A ℓ η n x₁ p₀ T ωprev
    set pCur := transitionIter lam D (n (T + 1)) pPrev xPrev
    set xNext := foIter X lam D A ℓ η n x₁ p₀ (T + 1) (ωprev, z)
    have hxPrev_mem : xPrev ∈ X :=
      foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η n hx₁ p₀ T ωprev
    have hxNext_mem : xNext ∈ X :=
      foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η n hx₁ p₀ (T + 1) (ωprev, z)
    have hpPrev_prob : IsFiniteFirstMomentProb pPrev :=
      isFiniteFirstMomentProb_foDist hlam₀ hlam₁.le hStand.prob_D A ℓ X η n x₁ hp₀ T ωprev
    have hpCur_prob : IsFiniteFirstMomentProb pCur :=
      isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁.le (n (T + 1)) hpPrev_prob
        (hStand.prob_D xPrev)
    have hdist_cur :
        wasserstein1 pCur (D xPrev) ≤ lam ^ (n (T + 1)) * wasserstein1 pPrev (D xPrev) :=
      wasserstein1_transitionIter_self_le hlam₀ hlam₁.le (n (T + 1)) hpPrev_prob
        (hStand.prob_D xPrev)
    have hpow_le : lam ^ (n (T + 1)) ≤ lam := by
      have h1 : 1 ≤ n (T + 1) := hn (T + 1) (Nat.succ_le_succ (Nat.zero_le T))
      calc lam ^ (n (T + 1)) ≤ lam ^ 1 := pow_le_pow_of_le_one hlam₀ hlam₁.le h1
        _ = lam := pow_one lam
    have hstep_norm : ‖xNext - xPrev‖ ≤ ηMax * (L * (1 + ‖A‖)) := by
      rw [show xNext = projSet X (xPrev - η (T + 1) •
          foGradEst lam (n (T + 1)) A ℓ xPrev z) from rfl]
      calc ‖projSet X (xPrev - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ xPrev z) -
              xPrev‖
          = ‖projSet X (xPrev - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ xPrev z) -
              projSet X xPrev‖ := by rw [projSet_eq_self_of_mem hxPrev_mem]
        _ ≤ ‖(xPrev - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ xPrev z) - xPrev‖ :=
            norm_projSet_sub_projSet_le hX.nonempty hX.isClosed hX.convex _ _
        _ = |η (T + 1)| * ‖foGradEst lam (n (T + 1)) A ℓ xPrev z‖ := by
            rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ ηMax * (L * (1 + ‖A‖)) :=
            mul_le_mul (hη (T + 1) (Nat.succ_le_succ (Nat.zero_le T)))
              (norm_foGradEst_le hlam₀ hlam₁.le (n (T + 1)) A hStand.L_nonneg
                hStand.lip_jointLoss _ _)
              (norm_nonneg _) hηMax
    have hD_shift : wasserstein1 (D xPrev) (D xNext) ≤ γ * ηMax * L * (1 + ‖A‖) := by
      rw [wasserstein1_comm (D xPrev) (D xNext)]
      calc wasserstein1 (D xNext) (D xPrev) ≤ γ * ‖xNext - xPrev‖ :=
            hStand.wasserstein1_D_le hxNext_mem hxPrev_mem
        _ ≤ γ * (ηMax * (L * (1 + ‖A‖))) :=
            mul_le_mul_of_nonneg_left hstep_norm hStand.gamma_pos.le
        _ = γ * ηMax * L * (1 + ‖A‖) := by ring
    have htri := wasserstein1_triangle hpCur_prob (hStand.prob_D xPrev) (hStand.prob_D xNext)
    have hcur_lam : wasserstein1 pCur (D xPrev) ≤ lam * wasserstein1 pPrev (D xPrev) :=
      hdist_cur.trans (mul_le_mul_of_nonneg_right hpow_le (wasserstein1_nonneg _ _))
    have hih := ih ωprev
    have hmul_ih := mul_le_mul_of_nonneg_left hih hlam₀
    have hsum_succ : ∑ i ∈ Finset.range (T + 1), lam ^ i =
        1 + lam * ∑ i ∈ Finset.range T, lam ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    calc wasserstein1 (foDist X lam D A ℓ η n x₁ p₀ (T + 1) (ωprev, z))
          (D (foIter X lam D A ℓ η n x₁ p₀ (T + 1) (ωprev, z)))
        = wasserstein1 pCur (D xNext) := rfl
      _ ≤ wasserstein1 pCur (D xPrev) + wasserstein1 (D xPrev) (D xNext) := htri
      _ ≤ lam * wasserstein1 pPrev (D xPrev) + γ * ηMax * L * (1 + ‖A‖) :=
          add_le_add hcur_lam hD_shift
      _ ≤ lam * (lam ^ T * maxWasserstein1 X D p₀ +
            γ * ηMax * L * (1 + ‖A‖) * ∑ i ∈ Finset.range T, lam ^ i) +
            γ * ηMax * L * (1 + ‖A‖) :=
          add_le_add hmul_ih le_rfl
      _ = lam ^ (T + 1) * maxWasserstein1 X D p₀ +
            γ * ηMax * L * (1 + ‖A‖) * (1 + lam * ∑ i ∈ Finset.range T, lam ^ i) := by
          rw [pow_succ']; ring
      _ = lam ^ (T + 1) * maxWasserstein1 X D p₀ +
            γ * ηMax * L * (1 + ‖A‖) * ∑ i ∈ Finset.range (T + 1), lam ^ i := by
          rw [hsum_succ]

/-- Sharp geometric-series Wasserstein tracking bound for `foNextDist ... T ω` (`p_{T+1}`)
at decision `foIter ... T ω` (`x_{T+1}`):
`W₁(p_{T+1}, D(x_{T+1})) ≤ lam ^ (n (T + 1)) * (W̄(p₀) + γ ηMax L (1 + ‖A‖) / (1 - lam))`. -/
theorem wasserstein1_foNextDist_le {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    wasserstein1 (foNextDist X lam D A ℓ η n x₁ p₀ T ω)
      (D (foIter X lam D A ℓ η n x₁ p₀ T ω)) ≤
      lam ^ (n (T + 1)) * (maxWasserstein1 X D p₀ +
        γ * ηMax * L * (1 + ‖A‖) / (1 - lam)) := by
  have hηMax : 0 ≤ ηMax := (abs_nonneg (η 1)).trans (hη 1 le_rfl)
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hsum_le : ∑ i ∈ Finset.range T, lam ^ i ≤ (1 - lam)⁻¹ := by
    have hgeom : (∑ i ∈ Finset.range T, lam ^ i) * (1 - lam) = 1 - lam ^ T :=
      geom_sum_mul_neg lam T
    have hle : (∑ i ∈ Finset.range T, lam ^ i) * (1 - lam) ≤ 1 := by
      rw [hgeom]; linarith [pow_nonneg hlam₀ T]
    exact ((le_div_iff₀ h1m).mpr hle).trans_eq (one_div (1 - lam))
  have hcurr := wasserstein1_foDist_curr_le hX hStand hlam₀ hlam₁ hη hn hx₁ hp₀ T ω (A := A)
  have hlamT : lam ^ T ≤ 1 := pow_le_one₀ hlam₀ hlam₁.le
  have hW_nonneg : 0 ≤ maxWasserstein1 X D p₀ := maxWasserstein1_nonneg X D p₀
  have hc_nonneg : 0 ≤ γ * ηMax * L * (1 + ‖A‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg hStand.gamma_pos.le hηMax) hStand.L_nonneg)
      (by positivity)
  have hprev_le : wasserstein1 (foDist X lam D A ℓ η n x₁ p₀ T ω)
      (D (foIter X lam D A ℓ η n x₁ p₀ T ω)) ≤
      maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) := by
    calc wasserstein1 (foDist X lam D A ℓ η n x₁ p₀ T ω)
          (D (foIter X lam D A ℓ η n x₁ p₀ T ω))
        ≤ lam ^ T * maxWasserstein1 X D p₀ +
            γ * ηMax * L * (1 + ‖A‖) * ∑ i ∈ Finset.range T, lam ^ i := hcurr
      _ ≤ 1 * maxWasserstein1 X D p₀ +
            γ * ηMax * L * (1 + ‖A‖) * (1 - lam)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right hlamT hW_nonneg)
            (mul_le_mul_of_nonneg_left hsum_le hc_nonneg)
      _ = maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) := by
          rw [one_mul, div_eq_mul_inv]
  have htrans := wasserstein1_transitionIter_self_le hlam₀ hlam₁.le (n (T + 1))
    (isFiniteFirstMomentProb_foDist hlam₀ hlam₁.le hStand.prob_D A ℓ X η n x₁ hp₀ T ω)
    (hStand.prob_D (foIter X lam D A ℓ η n x₁ p₀ T ω))
  rw [← foNextDist_def] at htrans
  exact htrans.trans (mul_le_mul_of_nonneg_left hprev_le (pow_nonneg hlam₀ _))

/-- Weaker `/ (1 - lam) ^ 2` form of `wasserstein1_foNextDist_le` matching the denominator
order in Lemma 3 (`results_empirical.tex:96`). -/
theorem wasserstein1_foNextDist_le_sq {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    wasserstein1 (foNextDist X lam D A ℓ η n x₁ p₀ T ω)
      (D (foIter X lam D A ℓ η n x₁ p₀ T ω)) ≤
      lam ^ (n (T + 1)) * (maxWasserstein1 X D p₀ +
        γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2) := by
  have hηMax : 0 ≤ ηMax := (abs_nonneg (η 1)).trans (hη 1 le_rfl)
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam₁
  have h1m_le : 1 - lam ≤ 1 := sub_le_self 1 hlam₀
  have hsq_le : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith
  have hinv_le : (1 - lam)⁻¹ ≤ ((1 - lam) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos h1m_pos) hsq_le
  have hc_nonneg : 0 ≤ γ * ηMax * L * (1 + ‖A‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg hStand.gamma_pos.le hηMax) hStand.L_nonneg) (by positivity)
  have hle : maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ≤
      maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv_le hc_nonneg)
  exact (wasserstein1_foNextDist_le hX hStand hlam₀ hlam₁ hη hn hx₁ hp₀ T ω (A := A)).trans
    (mul_le_mul_of_nonneg_left hle (pow_nonneg hlam₀ _))

/-- Pointwise gradient-estimator discrepancy between `foExpectedGrad lam n A ℓ p x` and
`gradient (performativeRisk ℓ D) x` in terms of `W₁(p, D(x))`:
bounded by `β * √(1 + ‖A‖^2) * W₁(p, D(x)) + lam^n * ‖A‖ * L`. -/
theorem norm_foExpectedGrad_sub_gradient_performativeRisk_le_wasserstein1 {X : Set E}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) {p : Measure Z} (hp : IsFiniteFirstMomentProb p) (x : E) :
    ‖foExpectedGrad lam n A ℓ p x - gradient (performativeRisk ℓ D) x‖ ≤
      β * Real.sqrt (1 + ‖A‖ ^ 2) * wasserstein1 p (D x) + lam ^ n * ‖A‖ * L := by
  have hD_prob := hStand.prob_D x
  have _ := hp.isProbabilityMeasure
  have _ := hD_prob.isProbabilityMeasure
  have hgradPR := gradient_performativeRisk_of_isLocationScaleFamily hStand hLS x
  have hgxD := hStand.integrable_gradX x hD_prob
  have hgzD := hStand.integrable_gradZ x hD_prob
  have hsplit_PR : gradient (performativeRisk ℓ D) x =
      ∫ z, gradX ℓ x z ∂(D x) + A.adjoint (∫ z, gradZ ℓ x z ∂(D x)) := by
    rw [hgradPR, integral_add hgxD (A.adjoint.integrable_comp hgzD),
      ContinuousLinearMap.integral_comp_comm _ hgzD]
  have hexp_fo : foExpectedGrad lam n A ℓ p x =
      ∫ z, foGradEst lam n A ℓ x z ∂p := foExpectedGrad_def _ _ _ _ _ _
  have hexp_D : foExpectedGrad lam n A ℓ (D x) x =
      ∫ z, foGradEst lam n A ℓ x z ∂(D x) := foExpectedGrad_def _ _ _ _ _ _
  have hdiff1 : ‖foExpectedGrad lam n A ℓ p x - foExpectedGrad lam n A ℓ (D x) x‖ ≤
      β * Real.sqrt (1 + ‖A‖ ^ 2) * wasserstein1 p (D x) := by
    rw [hexp_fo, hexp_D]
    exact norm_integral_sub_integral_le_mul_wasserstein1 hp hD_prob
      (mul_nonneg hStand.beta_nonneg (Real.sqrt_nonneg _))
      (fun z₁ z₂ ↦ by
        simpa [dist_eq_norm] using norm_foGradEst_sub_right hlam₀ hlam₁ n A hStand.beta_nonneg
          hStand.differentiable_jointLoss hStand.lip_gradient_jointLoss x z₁ z₂)
  have hdiff2 : ‖foExpectedGrad lam n A ℓ (D x) x - gradient (performativeRisk ℓ D) x‖ ≤
      lam ^ n * ‖A‖ * L := by
    rw [foExpectedGrad_eq hStand lam n A hD_prob x, hsplit_PR]
    have hsub : (∫ z, gradX ℓ x z ∂(D x) + (1 - lam ^ n) • A.adjoint (∫ z, gradZ ℓ x z ∂(D x))) -
        (∫ z, gradX ℓ x z ∂(D x) + A.adjoint (∫ z, gradZ ℓ x z ∂(D x))) =
        -(lam ^ n • A.adjoint (∫ z, gradZ ℓ x z ∂(D x))) := by
      rw [sub_smul, one_smul]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam₀ n)]
    have hgz_norm : ‖∫ z, gradZ ℓ x z ∂(D x)‖ ≤ L := by
      calc ‖∫ z, gradZ ℓ x z ∂(D x)‖ ≤ ∫ z, ‖gradZ ℓ x z‖ ∂(D x) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _z, L ∂(D x) := integral_mono hgzD.norm (integrable_const L)
            (fun z ↦ norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss x z)
        _ = L := by rw [integral_const, probReal_univ, one_smul]
    calc lam ^ n * ‖A.adjoint (∫ z, gradZ ℓ x z ∂(D x))‖
        ≤ lam ^ n * (‖A.adjoint‖ * ‖∫ z, gradZ ℓ x z ∂(D x)‖) :=
          mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (pow_nonneg hlam₀ n)
      _ = lam ^ n * (‖A‖ * ‖∫ z, gradZ ℓ x z ∂(D x)‖) := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ lam ^ n * (‖A‖ * L) := by gcongr
      _ = lam ^ n * ‖A‖ * L := by ring
  calc ‖foExpectedGrad lam n A ℓ p x - gradient (performativeRisk ℓ D) x‖
      = ‖(foExpectedGrad lam n A ℓ p x - foExpectedGrad lam n A ℓ (D x) x) +
          (foExpectedGrad lam n A ℓ (D x) x - gradient (performativeRisk ℓ D) x)‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ ‖foExpectedGrad lam n A ℓ p x - foExpectedGrad lam n A ℓ (D x) x‖ +
          ‖foExpectedGrad lam n A ℓ (D x) x - gradient (performativeRisk ℓ D) x‖ := norm_add_le _ _
    _ ≤ β * Real.sqrt (1 + ‖A‖ ^ 2) * wasserstein1 p (D x) + lam ^ n * ‖A‖ * L :=
        add_le_add hdiff1 hdiff2

/-- **Sharp repaired Lemma 3 (`lemma:bounded_gradient`)** for the stochastic estimator mean
`foExpectedGrad`: along any Algorithm 2 trajectory (`0 ≤ lam < 1`, step sizes bounded by `ηMax`,
epoch lengths `n s ≥ 1`), `‖μ_{T+1}(x_{T+1}) - ∇ L(x_{T+1})‖` is bounded by
`lam ^ (n (T+1)) * (β * √(1 + ‖A‖^2) * (W̄(p₀) + γ ηMax L (1 + ‖A‖) / (1 - lam)^2) + ‖A‖ L)`. -/
theorem norm_foExpectedGrad_sub_gradient_performativeRisk_le {X : Set E} {r R : ℝ}
    (hX : IsDecisionSet X r R) {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z}
    {A : E →L[ℝ] Z} {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    ‖foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω)
        (foIter X lam D A ℓ η n x₁ p₀ T ω) -
      gradient (performativeRisk ℓ D) (foIter X lam D A ℓ η n x₁ p₀ T ω)‖ ≤
      lam ^ (n (T + 1)) * (β * Real.sqrt (1 + ‖A‖ ^ 2) *
        (maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) := by
  have hw := wasserstein1_foNextDist_le_sq hX hStand hlam₀ hlam₁ hη hn hx₁ hp₀ T ω (A := A)
  have hpt := norm_foExpectedGrad_sub_gradient_performativeRisk_le_wasserstein1 hStand hLS hlam₀
    hlam₁.le (n (T + 1))
    (isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁.le hStand.prob_D A ℓ X η n x₁ hp₀ T ω)
    (foIter X lam D A ℓ η n x₁ p₀ T ω)
  have h1 := mul_le_mul_of_nonneg_left hw
    (mul_nonneg hStand.beta_nonneg (Real.sqrt_nonneg (1 + ‖A‖ ^ 2)))
  linarith [hpt]

/-- Squared form of `norm_foExpectedGrad_sub_gradient_performativeRisk_le`. -/
theorem norm_foExpectedGrad_sub_gradient_performativeRisk_sq_le {X : Set E} {r R : ℝ}
    (hX : IsDecisionSet X r R) {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z}
    {A : E →L[ℝ] Z} {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    ‖foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω)
        (foIter X lam D A ℓ η n x₁ p₀ T ω) -
      gradient (performativeRisk ℓ D) (foIter X lam D A ℓ η n x₁ p₀ T ω)‖ ^ 2 ≤
      (lam ^ (n (T + 1)) * (β * Real.sqrt (1 + ‖A‖ ^ 2) *
        (maxWasserstein1 X D p₀ + γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L)) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_foExpectedGrad_sub_gradient_performativeRisk_le hX hStand hLS hlam₀ hlam₁ hη hn hx₁ hp₀
      T ω) 2

/-- Sharp repaired Lemma 3 for the epoch-risk gradient `gradient (foEpochRisk ...)`:
`‖∇ L_{T+1}(x_{T+1}) - ∇ L(x_{T+1})‖` is bounded by
`lam ^ (n (T+1)) * (β * (W̄(p₀) + γ ηMax L (1 + ‖A‖) / (1 - lam)^2) + ‖A‖ L)`. -/
theorem norm_gradient_foEpochRisk_sub_le {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {η : ℕ → ℝ} {ηMax : ℝ} (hη : ∀ s : ℕ, 1 ≤ s → |η s| ≤ ηMax)
    {n : ℕ → ℕ} (hn : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s)
    {x₁ : E} (hx₁ : x₁ ∈ X) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    ‖gradient (foEpochRisk lam D (n (T + 1)) (foDist X lam D A ℓ η n x₁ p₀ T ω) ℓ)
        (foIter X lam D A ℓ η n x₁ p₀ T ω) -
      gradient (performativeRisk ℓ D) (foIter X lam D A ℓ η n x₁ p₀ T ω)‖ ≤
      lam ^ (n (T + 1)) * (β * (maxWasserstein1 X D p₀ +
        γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) := by
  set xCur := foIter X lam D A ℓ η n x₁ p₀ T ω
  set pPrev := foDist X lam D A ℓ η n x₁ p₀ T ω
  set pCur := foNextDist X lam D A ℓ η n x₁ p₀ T ω
  have hpPrev := isFiniteFirstMomentProb_foDist hlam₀ hlam₁.le hStand.prob_D A ℓ X η n x₁ hp₀ T ω
  have hpCur := isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁.le hStand.prob_D A ℓ X η n x₁ hp₀ T ω
  have hD_prob := hStand.prob_D xCur
  have hgrad_ep := gradient_foEpochRisk hStand hLS hlam₀ hlam₁.le (n (T + 1)) hpPrev xCur
  have hgrad_pr := gradient_performativeRisk_of_isLocationScaleFamily hStand hLS xCur
  have hgxD := hStand.integrable_gradX xCur hD_prob
  have hgzD := hStand.integrable_gradZ xCur hD_prob
  have hsplit_pr : gradient (performativeRisk ℓ D) xCur =
      ∫ z, gradX ℓ xCur z ∂(D xCur) + A.adjoint (∫ z, gradZ ℓ xCur z ∂(D xCur)) := by
    rw [hgrad_pr, integral_add hgxD (A.adjoint.integrable_comp hgzD),
      ContinuousLinearMap.integral_comp_comm _ hgzD]
  have hsub : gradient (foEpochRisk lam D (n (T + 1)) pPrev ℓ) xCur -
      gradient (performativeRisk ℓ D) xCur =
      (∫ z, gradX ℓ xCur z ∂pCur - ∫ z, gradX ℓ xCur z ∂(D xCur)) -
        lam ^ (n (T + 1)) • A.adjoint (∫ z, gradZ ℓ xCur z ∂(D xCur)) := by
    rw [hgrad_ep, hsplit_pr, ← foNextDist_def]
    rw [sub_smul, one_smul]
    abel
  have h1 : ‖∫ z, gradX ℓ xCur z ∂pCur - ∫ z, gradX ℓ xCur z ∂(D xCur)‖ ≤
      β * wasserstein1 pCur (D xCur) :=
    norm_integral_sub_integral_le_mul_wasserstein1 hpCur hD_prob hStand.beta_nonneg
      (fun z₁ z₂ ↦ by simpa [dist_eq_norm] using hStand.norm_gradX_sub_right xCur z₁ z₂)
  have hgz_norm : ‖∫ z, gradZ ℓ xCur z ∂(D xCur)‖ ≤ L := by
    have _ := hD_prob.isProbabilityMeasure
    calc ‖∫ z, gradZ ℓ xCur z ∂(D xCur)‖ ≤ ∫ z, ‖gradZ ℓ xCur z‖ ∂(D xCur) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _z, L ∂(D xCur) := integral_mono hgzD.norm (integrable_const L)
          (fun z ↦ norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss xCur z)
      _ = L := by rw [integral_const, probReal_univ, one_smul]
  have h2 : ‖lam ^ (n (T + 1)) • A.adjoint (∫ z, gradZ ℓ xCur z ∂(D xCur))‖ ≤
      lam ^ (n (T + 1)) * (‖A‖ * L) := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam₀ _)]
    calc lam ^ (n (T + 1)) * ‖A.adjoint (∫ z, gradZ ℓ xCur z ∂(D xCur))‖
        ≤ lam ^ (n (T + 1)) * (‖A.adjoint‖ * ‖∫ z, gradZ ℓ xCur z ∂(D xCur)‖) :=
          mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (pow_nonneg hlam₀ _)
      _ = lam ^ (n (T + 1)) * (‖A‖ * ‖∫ z, gradZ ℓ xCur z ∂(D xCur)‖) := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ lam ^ (n (T + 1)) * (‖A‖ * L) := by gcongr
  have hw := wasserstein1_foNextDist_le_sq hX hStand hlam₀ hlam₁ hη hn hx₁ hp₀ T ω (A := A)
  calc ‖gradient (foEpochRisk lam D (n (T + 1)) pPrev ℓ) xCur -
        gradient (performativeRisk ℓ D) xCur‖
      ≤ ‖∫ z, gradX ℓ xCur z ∂pCur - ∫ z, gradX ℓ xCur z ∂(D xCur)‖ +
          ‖lam ^ (n (T + 1)) • A.adjoint (∫ z, gradZ ℓ xCur z ∂(D xCur))‖ := by
        rw [hsub]; exact norm_sub_le _ _
    _ ≤ β * wasserstein1 pCur (D xCur) + lam ^ (n (T + 1)) * (‖A‖ * L) := add_le_add h1 h2
    _ ≤ β * (lam ^ (n (T + 1)) * (maxWasserstein1 X D p₀ +
          γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2)) + lam ^ (n (T + 1)) * (‖A‖ * L) :=
        add_le_add (mul_le_mul_of_nonneg_left hw hStand.beta_nonneg) le_rfl
    _ = lam ^ (n (T + 1)) * (β * (maxWasserstein1 X D p₀ +
          γ * ηMax * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) := by ring

end BoundedGradient

/-! ### 5. Repaired Theorem 2 (`thm:fo_convergence`): one-epoch mean-squared contraction -/

section Convergence

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma fo_pointwise_real_ineq (α η Δ₁ G s1 s0 sd gv bi in_g in_sc in_p1 in_p2 in_zero : ℝ)
    (hη : 0 ≤ η) (hα : 0 < α) (hΔ₁_eq : Δ₁ = 1 / η - 2 * G ^ 2 / α)
    (hη_ne : η ≠ 0)
    (hproj : (1 / 2 : ℝ) * s1 ≤ (1 / 2 : ℝ) * s0 - (1 / 2 : ℝ) * sd + η * in_g)
    (hsplit : in_g = -in_sc + in_p1 + in_p2 + in_zero)
    (hsc : α * s1 ≤ in_sc)
    (hp1 : in_p1 ≤ gv / (2 * Δ₁) + (Δ₁ / 2) * sd)
    (hp2 : in_p2 ≤ (2 * bi + 2 * G ^ 2 * sd) / (2 * α) + (α / 2) * s1) :
    ((1 + η * α) / 2) * s1 ≤
      (1 / 2 : ℝ) * s0 + (η / (2 * Δ₁)) * gv + (η / α) * bi + η * in_zero := by
  have h1 : η * (-in_sc) ≤ -(η * α * s1) := by
    have := mul_le_mul_of_nonneg_left hsc hη
    linarith
  have h2 : η * in_p1 ≤ (η / (2 * Δ₁)) * gv + η * (Δ₁ / 2) * sd := by
    have := mul_le_mul_of_nonneg_left hp1 hη
    linarith [show η * (gv / (2 * Δ₁) + (Δ₁ / 2) * sd) =
      (η / (2 * Δ₁)) * gv + η * (Δ₁ / 2) * sd by ring]
  have h3 : η * in_p2 ≤ (η / α) * bi + η * (G ^ 2 / α) * sd + (η * α / 2) * s1 := by
    have := mul_le_mul_of_nonneg_left hp2 hη
    have hid : η * ((2 * bi + 2 * G ^ 2 * sd) / (2 * α) + (α / 2) * s1) =
        (η / α) * bi + η * (G ^ 2 / α) * sd + (η * α / 2) * s1 := by
      field_simp [hα.ne']
    linarith
  have hcancel : -(1 / 2 : ℝ) * sd + η * (Δ₁ / 2) * sd + η * (G ^ 2 / α) * sd = 0 := by
    rw [hΔ₁_eq]
    have hcoef : -(1 / 2 : ℝ) + η * ((1 / η - 2 * G ^ 2 / α) / 2) + η * (G ^ 2 / α) = 0 := by
      field_simp [hη_ne, hα.ne']; ring
    linarith [show -(1 / 2 : ℝ) * sd + η * ((1 / η - 2 * G ^ 2 / α) / 2) * sd +
      η * (G ^ 2 / α) * sd =
      (-(1 / 2 : ℝ) + η * ((1 / η - 2 * G ^ 2 / α) / 2) + η * (G ^ 2 / α)) * sd by ring,
      show (-(1 / 2 : ℝ) + η * ((1 / η - 2 * G ^ 2 / α) / 2) + η * (G ^ 2 / α)) * sd = 0 by
        rw [hcoef, zero_mul]]
  have hs : η * in_g = η * (-in_sc) + η * in_p1 + η * in_p2 + η * in_zero := by
    rw [hsplit]; ring
  linarith

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma fo_oneStep_cond_sq_dist_le
    {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ G H σ lam : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    {xStar : E} (hxStar : IsPerformativelyOptimal X ℓ D xStar)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {x_t : E} (_hx_t : x_t ∈ X) {p_t : Measure Z} (hp_t : IsFiniteFirstMomentProb p_t)
    {η_t : ℝ} (hη_pos : 0 < η_t) (hη_le : η_t ≤ (ξ - 2 * γ * β) / (4 * G ^ 2))
    (n_t : ℕ)
    (hvar_le : ∫ z, ‖foGradEst lam n_t A ℓ x_t z -
      foExpectedGrad lam n_t A ℓ p_t x_t‖ ^ 2 ∂p_t ≤ σ ^ 2)
    (hbias : ‖foExpectedGrad lam n_t A ℓ p_t x_t - gradient (performativeRisk ℓ D) x_t‖ ^ 2 ≤
      (ξ - 2 * γ * β) * η_t * σ ^ 2) :
    (∫ z, ‖projSet X (x_t - η_t • foGradEst lam n_t A ℓ x_t z) - xStar‖ ^ 2 ∂p_t) ≤
      (1 / (1 + η_t * (ξ - 2 * γ * β))) * ‖x_t - xStar‖ ^ 2 +
        4 * η_t ^ 2 * σ ^ 2 / (1 + η_t * (ξ - 2 * γ * β)) := by
  let α := ξ - 2 * γ * β
  have hα' : 0 < α := hα
  have hG_pos : 0 < G := by
    by_contra hle
    have hG0 : G = 0 := le_antisymm (le_of_not_gt hle) hSmooth.G_nonneg
    rw [hG0, sq, mul_zero, mul_zero, div_zero] at hη_le
    linarith
  have h1_pos : 0 < 1 + η_t * α := by positivity
  have hΔ₁_lb : 1 / (2 * η_t) ≤ 1 / η_t - 2 * G ^ 2 / α := by
    have h2G : 2 * G ^ 2 / α ≤ 1 / (2 * η_t) := by
      rw [div_le_div_iff₀ hα' (by positivity)]
      have h4G : 4 * G ^ 2 ≠ 0 := by positivity
      calc 2 * G ^ 2 * (2 * η_t) = 4 * G ^ 2 * η_t := by ring
        _ ≤ 4 * G ^ 2 * (α / (4 * G ^ 2)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = 1 * α := by field_simp [h4G]
    have hhalf : 1 / η_t - 1 / (2 * η_t) = 1 / (2 * η_t) := by field_simp [hη_pos.ne']; ring
    linarith
  let Δ₁ := 1 / η_t - 2 * G ^ 2 / α
  have hΔ₁_pos : 0 < Δ₁ := (by positivity : 0 < 1 / (2 * η_t)).trans_le hΔ₁_lb
  have hη_div_Δ₁ : η_t / (2 * Δ₁) ≤ η_t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : η_t ≤ η_t ^ 2 * (2 * (1 / (2 * η_t))) := by
      field_simp [hη_pos.ne']; ring_nf; exact le_rfl
    exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ₁_lb zero_le_two)
      (sq_nonneg η_t))
  have hscPR := strongConvexOn_performativeRisk hX.convex hStand hMix
  have hoptPR : Performative.IsFirstOrderOptimalOn X (gradient (performativeRisk ℓ D)) xStar :=
    Performative.isFirstOrderOptimalOn_of_isMinOn hX.convex hxStar.mem hxStar.isMinOn
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hSmooth.differentiable xStar).hasGradientAt)
  have hsc_inner : ∀ y ∈ X, α * ‖y - xStar‖ ^ 2 ≤
      ⟪gradient (performativeRisk ℓ D) y, y - xStar⟫_ℝ := fun y hy ↦ by
    have hsc_in := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX.convex
      (fun x _ ↦ (hSmooth.differentiable x).hasGradientAt)).mp hscPR xStar hxStar.mem y hy
    have hopt_y := hoptPR.2 y hy
    rw [inner_sub_left] at hsc_in
    linarith
  have _ := hp_t.isProbabilityMeasure
  let μ := foExpectedGrad lam n_t A ℓ p_t x_t
  let g : Z → E := fun z ↦ foGradEst lam n_t A ℓ x_t z
  let xNext : Z → E := fun z ↦ projSet X (x_t - η_t • g z)
  have hxNext_mem (z : Z) : xNext z ∈ X := projSet_mem hX.nonempty hX.isClosed hX.convex _
  have hg_cont : Continuous g := continuous_foGradEst_right hStand hlam₀ hlam₁ n_t A x_t
  have hxNext_cont : Continuous xNext :=
    (continuous_projSet hX.nonempty hX.isClosed hX.convex).comp
      (continuous_const.sub (continuous_const.smul hg_cont))
  have hxNext_sq_int : Integrable (fun z ↦ ‖xNext z - xStar‖ ^ 2) p_t := by
    refine Integrable.of_bound
      ((hxNext_cont.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((2 * R) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hX.norm_sub_le_two_mul (hxNext_mem z) hxStar.mem) 2
  have hg_int : Integrable g p_t := integrable_foGradEst hStand hlam₀ hlam₁ n_t A hp_t x_t
  have hvar_int : Integrable (fun z ↦ ‖g z - μ‖ ^ 2) p_t := by
    refine Integrable.of_bound
      ((hg_cont.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((2 * (L * (1 + ‖A‖))) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hμ_norm : ‖μ‖ ≤ L * (1 + ‖A‖) := by
      dsimp [μ]; rw [foExpectedGrad_def]
      calc ‖∫ z', g z' ∂p_t‖ ≤ ∫ z', ‖g z'‖ ∂p_t := norm_integral_le_integral_norm _
        _ ≤ ∫ _z', L * (1 + ‖A‖) ∂p_t := integral_mono hg_int.norm (integrable_const _)
            (fun z' ↦ norm_foGradEst_le hlam₀ hlam₁ n_t A hStand.L_nonneg
              hStand.lip_jointLoss x_t z')
        _ = L * (1 + ‖A‖) := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
      linarith [norm_foGradEst_le hlam₀ hlam₁ n_t A hStand.L_nonneg
        hStand.lip_jointLoss x_t z])) 2
  have hzero_int : Integrable (fun z ↦ η_t * ⟪g z - μ, xStar - x_t⟫_ℝ) p_t := by
    have heq : (fun z ↦ η_t * ⟪g z - μ, xStar - x_t⟫_ℝ) =
        fun z ↦ η_t * (innerSL ℝ (xStar - x_t)) (g z - μ) := by
      ext z; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact ((innerSL ℝ (xStar - x_t)).integrable_comp (hg_int.sub (integrable_const μ))).const_mul
      η_t
  have hzero_val : (∫ z, η_t * ⟪g z - μ, xStar - x_t⟫_ℝ ∂p_t) = 0 := by
    have heq : (fun z ↦ ⟪g z - μ, xStar - x_t⟫_ℝ) =
        fun z ↦ (innerSL ℝ (xStar - x_t)) (g z - μ) := by
      ext z; rw [innerSL_apply_apply, real_inner_comm]
    rw [integral_const_mul, heq]
    have hint_sub : Integrable (fun z ↦ g z - μ) p_t := hg_int.sub (integrable_const μ)
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ (xStar - x_t)) hint_sub,
      integral_sub hg_int (integrable_const μ), integral_const, probReal_univ, one_smul]
    have hμ_eq : ∫ z, g z ∂p_t = μ := (foExpectedGrad_def _ _ _ _ _ _).symm
    rw [hμ_eq, sub_self, map_zero, mul_zero]
  have hpt_z (z : Z) :
      ((1 + η_t * α) / 2) * ‖xNext z - xStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 + (η_t / (2 * Δ₁)) * ‖g z - μ‖ ^ 2 +
          (η_t / α) * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 +
          η_t * ⟪g z - μ, xStar - x_t⟫_ℝ := by
    have hproj := half_norm_projSet_sub_sq_le hX.isClosed hX.convex
      (x_t - η_t • g z) hxStar.mem
    change (1 / 2 : ℝ) * ‖xNext z - xStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x_t - η_t • g z - xStar‖ ^ 2 -
          (1 / 2 : ℝ) * ‖x_t - η_t • g z - xNext z‖ ^ 2 at hproj
    have hsq1 : ‖x_t - η_t • g z - xStar‖ ^ 2 =
        ‖x_t - xStar‖ ^ 2 - 2 * η_t * ⟪g z, x_t - xStar⟫_ℝ + η_t ^ 2 * ‖g z‖ ^ 2 := by
      rw [show x_t - η_t • g z - xStar = (x_t - xStar) - η_t • g z by abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le,
        real_inner_smul_right, real_inner_comm]
      ring
    have hsq2 : ‖x_t - η_t • g z - xNext z‖ ^ 2 =
        ‖xNext z - x_t‖ ^ 2 - 2 * η_t * ⟪g z, x_t - xNext z⟫_ℝ + η_t ^ 2 * ‖g z‖ ^ 2 := by
      rw [show x_t - η_t • g z - xNext z = (x_t - xNext z) - η_t • g z by abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le,
        real_inner_smul_right, real_inner_comm, norm_sub_rev x_t (xNext z)]
      ring
    have hsplit_inner : -⟪g z, xNext z - xStar⟫_ℝ =
        -⟪gradient (performativeRisk ℓ D) (xNext z), xNext z - xStar⟫_ℝ +
          ⟪g z - μ, x_t - xNext z⟫_ℝ +
          ⟪μ - gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ +
          ⟪g z - μ, xStar - x_t⟫_ℝ := by
      have h1 : ⟪g z, xNext z - xStar⟫_ℝ = -⟪g z, xStar - xNext z⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have h2 : ⟪gradient (performativeRisk ℓ D) (xNext z), xNext z - xStar⟫_ℝ =
          -⟪gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have h3 : ⟪g z - μ, x_t - xNext z⟫_ℝ + ⟪g z - μ, xStar - x_t⟫_ℝ =
          ⟪g z - μ, xStar - xNext z⟫_ℝ := by
        rw [← inner_add_right, show (x_t - xNext z) + (xStar - x_t) = xStar - xNext z by abel]
      have h4 : ⟪gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ +
          ⟪g z - μ, xStar - xNext z⟫_ℝ +
          ⟪μ - gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ =
          ⟪g z, xStar - xNext z⟫_ℝ := by
        rw [← inner_add_left, ← inner_add_left]
        congr 1; abel
      linarith
    have hP1 : ⟪g z - μ, x_t - xNext z⟫_ℝ ≤
        ‖g z - μ‖ ^ 2 / (2 * Δ₁) + (Δ₁ / 2) * ‖xNext z - x_t‖ ^ 2 := by
      have hcs := real_inner_le_norm (g z - μ) (x_t - xNext z)
      rw [norm_sub_rev x_t (xNext z)] at hcs
      let u := ‖g z - μ‖; let v := ‖xNext z - x_t‖
      have hy : 2 * Δ₁ * (u * v) ≤ u ^ 2 + (Δ₁ * v) ^ 2 := by nlinarith [sq_nonneg (u - Δ₁ * v)]
      have hdiv := div_le_div_of_nonneg_right hy (by positivity : 0 ≤ 2 * Δ₁)
      have hl : 2 * Δ₁ * (u * v) / (2 * Δ₁) = u * v := by field_simp [hΔ₁_pos.ne']
      have hr : (u ^ 2 + (Δ₁ * v) ^ 2) / (2 * Δ₁) = u ^ 2 / (2 * Δ₁) + (Δ₁ / 2) * v ^ 2 := by
        field_simp [hΔ₁_pos.ne']
      rw [hl, hr] at hdiv
      exact hcs.trans hdiv
    have hP2 : ⟪μ - gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ ≤
        ‖μ - gradient (performativeRisk ℓ D) (xNext z)‖ ^ 2 / (2 * α) +
          (α / 2) * ‖xNext z - xStar‖ ^ 2 := by
      have hcs := real_inner_le_norm
        (μ - gradient (performativeRisk ℓ D) (xNext z)) (xStar - xNext z)
      rw [norm_sub_rev xStar (xNext z)] at hcs
      let u := ‖μ - gradient (performativeRisk ℓ D) (xNext z)‖; let v := ‖xNext z - xStar‖
      have hy : 2 * α * (u * v) ≤ u ^ 2 + (α * v) ^ 2 := by nlinarith [sq_nonneg (u - α * v)]
      have hdiv := div_le_div_of_nonneg_right hy (by positivity : 0 ≤ 2 * α)
      have hl : 2 * α * (u * v) / (2 * α) = u * v := by field_simp [hα'.ne']
      have hr : (u ^ 2 + (α * v) ^ 2) / (2 * α) = u ^ 2 / (2 * α) + (α / 2) * v ^ 2 := by
        field_simp [hα'.ne']
      rw [hl, hr] at hdiv
      exact hcs.trans hdiv
    have hμ_diff : ‖μ - gradient (performativeRisk ℓ D) (xNext z)‖ ^ 2 ≤
        2 * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 +
          2 * G ^ 2 * ‖xNext z - x_t‖ ^ 2 := by
      have htri : ‖μ - gradient (performativeRisk ℓ D) (xNext z)‖ ≤
          ‖μ - gradient (performativeRisk ℓ D) x_t‖ +
            ‖gradient (performativeRisk ℓ D) x_t - gradient (performativeRisk ℓ D) (xNext z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hglip : ‖gradient (performativeRisk ℓ D) x_t -
          gradient (performativeRisk ℓ D) (xNext z)‖ ≤ G * ‖xNext z - x_t‖ :=
        (hSmooth.lip_gradient x_t (xNext z)).trans_eq (by rw [norm_sub_rev])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add le_rfl hglip)) 2
      calc ‖μ - gradient (performativeRisk ℓ D) (xNext z)‖ ^ 2
          ≤ (‖μ - gradient (performativeRisk ℓ D) x_t‖ + G * ‖xNext z - x_t‖) ^ 2 := hsq
        _ ≤ 2 * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 + 2 * (G * ‖xNext z - x_t‖) ^ 2 :=
            sq_add_le_two_mul_sq _ _
        _ = 2 * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 +
              2 * G ^ 2 * ‖xNext z - x_t‖ ^ 2 := by ring
    have hP2' : ⟪μ - gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ ≤
        (2 * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 + 2 * G ^ 2 * ‖xNext z - x_t‖ ^ 2) /
          (2 * α) + (α / 2) * ‖xNext z - xStar‖ ^ 2 :=
      hP2.trans (add_le_add (div_le_div_of_nonneg_right hμ_diff (by positivity)) le_rfl)
    have hproj_rw : (1 / 2 : ℝ) * ‖xNext z - xStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖xNext z - x_t‖ ^ 2 +
          η_t * (-⟪g z, xNext z - xStar⟫_ℝ) := by
      rw [hsq1, hsq2] at hproj
      have hinner_split : ⟪g z, x_t - xStar⟫_ℝ - ⟪g z, x_t - xNext z⟫_ℝ =
          ⟪g z, xNext z - xStar⟫_ℝ := by
        rw [← inner_sub_right, show (x_t - xStar) - (x_t - xNext z) = xNext z - xStar by abel]
      have hrw : (1 / 2 : ℝ) * (‖x_t - xStar‖ ^ 2 - 2 * η_t * ⟪g z, x_t - xStar⟫_ℝ +
            η_t ^ 2 * ‖g z‖ ^ 2) -
          (1 / 2 : ℝ) * (‖xNext z - x_t‖ ^ 2 - 2 * η_t * ⟪g z, x_t - xNext z⟫_ℝ +
            η_t ^ 2 * ‖g z‖ ^ 2) =
          (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖xNext z - x_t‖ ^ 2 -
            η_t * (⟪g z, x_t - xStar⟫_ℝ - ⟪g z, x_t - xNext z⟫_ℝ) := by ring
      rw [hrw, hinner_split] at hproj
      exact hproj.trans_eq (by ring)
    exact fo_pointwise_real_ineq α η_t Δ₁ G
      (‖xNext z - xStar‖ ^ 2) (‖x_t - xStar‖ ^ 2) (‖xNext z - x_t‖ ^ 2)
      (‖g z - μ‖ ^ 2) (‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2)
      (-⟪g z, xNext z - xStar⟫_ℝ)
      ⟪gradient (performativeRisk ℓ D) (xNext z), xNext z - xStar⟫_ℝ
      ⟪g z - μ, x_t - xNext z⟫_ℝ
      ⟪μ - gradient (performativeRisk ℓ D) (xNext z), xStar - xNext z⟫_ℝ
      ⟪g z - μ, xStar - x_t⟫_ℝ
      hη_pos.le hα' rfl hη_pos.ne' hproj_rw hsplit_inner
      (hsc_inner (xNext z) (hxNext_mem z)) hP1 hP2'
  let c₀ := (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2
  let c₁ := (η_t / α) * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2
  have h_c₀ : Integrable (fun _ : Z ↦ c₀) p_t := integrable_const c₀
  have h_v : Integrable (fun z ↦ (η_t / (2 * Δ₁)) * ‖g z - μ‖ ^ 2) p_t :=
    hvar_int.const_mul (η_t / (2 * Δ₁))
  have h_c₁ : Integrable (fun _ : Z ↦ c₁) p_t := integrable_const c₁
  have h_01 : Integrable (fun z ↦ c₀ + (η_t / (2 * Δ₁)) * ‖g z - μ‖ ^ 2) p_t := h_c₀.add h_v
  have h_012 : Integrable (fun z ↦ c₀ + (η_t / (2 * Δ₁)) * ‖g z - μ‖ ^ 2 + c₁) p_t :=
    h_01.add h_c₁
  have h_rhs_int : Integrable (fun z ↦
      c₀ + (η_t / (2 * Δ₁)) * ‖g z - μ‖ ^ 2 + c₁ + η_t * ⟪g z - μ, xStar - x_t⟫_ℝ) p_t :=
    h_012.add hzero_int
  have hint_mono := integral_mono (hxNext_sq_int.const_mul ((1 + η_t * α) / 2))
    h_rhs_int hpt_z
  rw [integral_const_mul] at hint_mono
  rw [integral_add h_012 hzero_int, integral_add h_01 h_c₁, integral_add h_c₀ h_v,
      integral_const, integral_const_mul, integral_const, probReal_univ, one_smul, one_smul,
      hzero_val, add_zero] at hint_mono
  have hvar_bound : ∫ z, ‖g z - μ‖ ^ 2 ∂p_t ≤ σ ^ 2 := hvar_le
  have hvar_term : (η_t / (2 * Δ₁)) * ∫ z, ‖g z - μ‖ ^ 2 ∂p_t ≤ η_t ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hvar_bound (by positivity)).trans
      (mul_le_mul_of_nonneg_right hη_div_Δ₁ (sq_nonneg σ))
  have hbias_term : (η_t / α) * ‖μ - gradient (performativeRisk ℓ D) x_t‖ ^ 2 ≤
      η_t ^ 2 * σ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbias (div_nonneg hη_pos.le hα'.le)
    refine hmul.trans_eq ?_
    dsimp [α]; field_simp [hα'.ne']
  have hcomb : ((1 + η_t * α) / 2) * ∫ z, ‖xNext z - xStar‖ ^ 2 ∂p_t ≤
      (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 + 2 * η_t ^ 2 * σ ^ 2 := by
    dsimp only [c₀, c₁] at hint_mono
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ (1 + η_t * α) / 2)
  have hlhs_rw : ((1 + η_t * α) / 2) * (∫ z, ‖xNext z - xStar‖ ^ 2 ∂p_t) /
      ((1 + η_t * α) / 2) = ∫ z, ‖xNext z - xStar‖ ^ 2 ∂p_t := by
    field_simp [h1_pos.ne']
  have hrhs_rw : ((1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 + 2 * η_t ^ 2 * σ ^ 2) /
      ((1 + η_t * α) / 2) =
      (1 / (1 + η_t * α)) * ‖x_t - xStar‖ ^ 2 + 4 * η_t ^ 2 * σ ^ 2 / (1 + η_t * α) := by
    field_simp [h1_pos.ne']; ring
  rwa [hlhs_rw, hrhs_rw] at hdiv

/-- Step-local version of `fo_oneStep_sq_dist_le_of_bias` requiring the conditional gradient
variance bound only at epoch `T + 1` along `foNextDist ... T ω₀`. -/
theorem fo_oneStep_sq_dist_le_of_bias_step {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ G H σ lam : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hLS : IsLocationScaleFamily D P A)
    {xStar : E} (hxStar : IsPerformativelyOptimal X ℓ D xStar)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {η : ℕ → ℝ} {n : ℕ → ℕ} {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) (T : ℕ)
    (hη_pos : 0 < η (T + 1)) (hη_le : η (T + 1) ≤ (ξ - 2 * γ * β) / (4 * G ^ 2))
    (hvar_step : ∀ ω₀ : foHistSpace Z T,
      ∫ z, ‖foGradEst lam (n (T + 1)) A ℓ (foIter X lam D A ℓ η n x₁ p₀ T ω₀) z -
        foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω₀)
          (foIter X lam D A ℓ η n x₁ p₀ T ω₀)‖ ^ 2
        ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω₀) ≤ σ ^ 2)
    (hbias : ∀ ω₀ : foHistSpace Z T,
      ‖foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω₀)
          (foIter X lam D A ℓ η n x₁ p₀ T ω₀) -
        gradient (performativeRisk ℓ D) (foIter X lam D A ℓ η n x₁ p₀ T ω₀)‖ ^ 2 ≤
        (ξ - 2 * γ * β) * η (T + 1) * σ ^ 2) :
    (∫ ω, ‖foIter X lam D A ℓ η n x₁ p₀ (T + 1) ω - xStar‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁ A η n x₁ p₀ (T + 1)) ≤
      (1 / (1 + η (T + 1) * (ξ - 2 * γ * β))) *
        (∫ ω₀, ‖foIter X lam D A ℓ η n x₁ p₀ T ω₀ - xStar‖ ^ 2
          ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
            (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁ A η n x₁ p₀ T) +
        4 * η (T + 1) ^ 2 * σ ^ 2 / (1 + η (T + 1) * (ξ - 2 * γ * β)) := by
  have hDmeas := measurable_D_of_isLocationScaleFamily hLS
  have hint_T := integrable_norm_foIter_sub_sq hX hStand hDmeas hlam₀ hlam₁ A η n
    hx₁ hxStar.mem hp₀ T
  have hint_T1 := integrable_norm_foIter_sub_sq hX hStand hDmeas hlam₀ hlam₁ A η n
    hx₁ hxStar.mem hp₀ (T + 1)
  have _ := isProbabilityMeasure_foPathLaw hX.nonempty hX.isClosed hX.convex hStand hDmeas
    hlam₀ hlam₁ A η n x₁ hp₀ T
  have _ := isMarkovKernel_foStepKernel hX.nonempty hX.isClosed hX.convex hStand hDmeas
    hlam₀ hlam₁ A η n x₁ hp₀ T
  rw [integral_foPathLaw_succ hX.nonempty hX.isClosed hX.convex hStand hDmeas hlam₀ hlam₁ A η n
    x₁ hp₀ T hint_T1]
  have hpt_ω₀ : ∀ ω₀ : foHistSpace Z T,
      (∫ z, ‖foIter X lam D A ℓ η n x₁ p₀ (T + 1) (ω₀, z) - xStar‖ ^ 2
          ∂foNextDist X lam D A ℓ η n x₁ p₀ T ω₀) ≤
        (1 / (1 + η (T + 1) * (ξ - 2 * γ * β))) *
            ‖foIter X lam D A ℓ η n x₁ p₀ T ω₀ - xStar‖ ^ 2 +
          4 * η (T + 1) ^ 2 * σ ^ 2 / (1 + η (T + 1) * (ξ - 2 * γ * β)) := fun ω₀ ↦
    fo_oneStep_cond_sq_dist_le hX hStand hMix hSmooth hxStar hα hlam₀ hlam₁
      (foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η n hx₁ p₀ T ω₀)
      (isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁ hStand.prob_D A ℓ X η n x₁ hp₀ T ω₀)
      hη_pos hη_le (n (T + 1)) (hvar_step ω₀) (hbias ω₀)
  have hint_t1_cp : Integrable (fun ω : foHistSpace Z T × Z ↦
      ‖foIter X lam D A ℓ η n x₁ p₀ (T + 1) ω - xStar‖ ^ 2)
      (foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
        foStepKernel X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
          lam hlam₀ hlam₁ A η n x₁ p₀ T) := hint_T1
  have hint_inner : Integrable (fun ω₀ : foHistSpace Z T ↦
      ∫ z, ‖foIter X lam D A ℓ η n x₁ p₀ (T + 1) (ω₀, z) - xStar‖ ^ 2
        ∂foNextDist X lam D A ℓ η n x₁ p₀ T ω₀)
      (foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam hlam₀ hlam₁ A η n x₁ p₀ T) :=
    hint_t1_cp.integral_compProd
  have hint_m := hint_T.const_mul (1 / (1 + η (T + 1) * (ξ - 2 * γ * β)))
  have hint_c : Integrable (fun _ : foHistSpace Z T ↦
      4 * η (T + 1) ^ 2 * σ ^ 2 / (1 + η (T + 1) * (ξ - 2 * γ * β)))
      (foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam hlam₀ hlam₁ A η n x₁ p₀ T) := integrable_const _
  have hmono := integral_mono hint_inner (hint_m.add hint_c) hpt_ω₀
  rw [integral_add' hint_m hint_c, integral_const_mul, integral_const, probReal_univ, one_smul]
    at hmono
  exact hmono

/-- **One-step Algorithm 2 mean-squared contraction under a pointwise bias bound**:
if `0 < η (T + 1) ≤ α / (4 * G ^ 2)` (`α = ξ - 2 * γ * β`) and at step `T` the expected
first-order estimator bias satisfies `‖μ_{T+1}(x_{T+1}) - ∇ L(x_{T+1})‖^2 ≤ α * η (T+1) * σ^2`,
then
`E‖x_{T+2} - x*‖^2 ≤ (1/(1 + η(T+1) α)) E‖x_{T+1} - x*‖^2 + 4 η(T+1)^2 σ^2 / (1 + η(T+1) α)`. -/
theorem fo_oneStep_sq_dist_le_of_bias {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ G H σ lam : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hLS : IsLocationScaleFamily D P A)
    {xStar : E} (hxStar : IsPerformativelyOptimal X ℓ D xStar)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {η : ℕ → ℝ} {n : ℕ → ℕ} {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (hVar : HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ) (T : ℕ)
    (hη_pos : 0 < η (T + 1)) (hη_le : η (T + 1) ≤ (ξ - 2 * γ * β) / (4 * G ^ 2))
    (hbias : ∀ ω₀ : foHistSpace Z T,
      ‖foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω₀)
          (foIter X lam D A ℓ η n x₁ p₀ T ω₀) -
        gradient (performativeRisk ℓ D) (foIter X lam D A ℓ η n x₁ p₀ T ω₀)‖ ^ 2 ≤
        (ξ - 2 * γ * β) * η (T + 1) * σ ^ 2) :
    (∫ ω, ‖foIter X lam D A ℓ η n x₁ p₀ (T + 1) ω - xStar‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁ A η n x₁ p₀ (T + 1)) ≤
      (1 / (1 + η (T + 1) * (ξ - 2 * γ * β))) *
        (∫ ω₀, ‖foIter X lam D A ℓ η n x₁ p₀ T ω₀ - xStar‖ ^ 2
          ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
            (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁ A η n x₁ p₀ T) +
        4 * η (T + 1) ^ 2 * σ ^ 2 / (1 + η (T + 1) * (ξ - 2 * γ * β)) :=
  fo_oneStep_sq_dist_le_of_bias_step hX hStand hMix hSmooth hLS hxStar hα hlam₀ hlam₁ hx₁ hp₀ T
    hη_pos hη_le
    (fun ω₀ ↦ hVar.variance_le T ω₀
      (foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η n hx₁ p₀ T ω₀))
    hbias

/-- **Repaired Theorem 2 (`thm:fo_convergence`, algebraic epoch-length form)**:
for constant step size `0 < η ≤ α / (4 * G^2)` and constant epoch length `n ≥ 1` satisfying
`lam^n (β √(1 + ‖A‖^2) (W̄₁(p₀) + γ η L (1 + ‖A‖) / (1 - lam)^2) + ‖A‖ L) ≤ √(α η) σ`,
Algorithm 2 satisfies
`E‖x_{T+2} - x*‖^2 ≤ (1 / (1 + η α)) * E‖x_{T+1} - x*‖^2 + 4 η^2 σ^2 / (1 + η α)`. -/
theorem fo_convergence_repaired [FiniteDimensional ℝ E] {X : Set E} {r R : ℝ}
    (hX : IsDecisionSet X r R) {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z}
    {A : E →L[ℝ] Z} {L β ξ γ G H σ lam η_c : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη_pos : 0 < η_c) (hη_le : η_c ≤ (ξ - 2 * γ * β) / (4 * G ^ 2))
    {n_c : ℕ} (hn_pos : 1 ≤ n_c)
    (hVar : HasFiniteGradVariance X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ σ)
    (hn_pow : lam ^ n_c * (β * Real.sqrt (1 + ‖A‖ ^ 2) *
      (maxWasserstein1 X D p₀ + γ * η_c * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) ≤
      Real.sqrt ((ξ - 2 * γ * β) * η_c) * σ) (T : ℕ) :
    (∫ ω, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1) ω -
          performativeOpt X ℓ D‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁.le A
          (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1)) ≤
      (1 / (1 + η_c * (ξ - 2 * γ * β))) *
        (∫ ω₀, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀ -
              performativeOpt X ℓ D‖ ^ 2
          ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
            (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀ hlam₁.le A
            (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T) +
        4 * η_c ^ 2 * σ ^ 2 / (1 + η_c * (ξ - 2 * γ * β)) := by
  refine fo_oneStep_sq_dist_le_of_bias hX hStand hMix hSmooth hLS
    (performativeOpt_isPerformativelyOptimal hX hStand hMix hα) hα hlam₀ hlam₁.le hx₁ hp₀
    hVar T hη_pos hη_le fun ω₀ ↦ ?_
  have hbias := norm_foExpectedGrad_sub_gradient_performativeRisk_le hX hStand hLS hlam₀ hlam₁
    (η := fun _ ↦ η_c) (ηMax := η_c) (fun _ _ ↦ by simp [abs_of_pos hη_pos])
    (fun _ _ ↦ hn_pos) hx₁ hp₀ T ω₀ (A := A)
  have hsq : ‖foExpectedGrad lam n_c A ℓ
      (foNextDist X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀)
      (foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀) -
      gradient (performativeRisk ℓ D)
        (foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀)‖ ^ 2 ≤
      (Real.sqrt ((ξ - 2 * γ * β) * η_c) * σ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbias.trans hn_pow) 2
  rwa [mul_pow, Real.sq_sqrt (mul_nonneg hα.le hη_pos.le)] at hsq

/-- Helper: for `0 < lam < 1`, `0 ≤ C`, `0 < B`, if `Real.log (C / B) / Real.log (1 / lam) ≤ m`,
then `lam ^ m * C ≤ B`. -/
private lemma pow_mul_le_of_log_div_log_le {lam C B : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hC : 0 ≤ C) (hB : 0 < B) {m : ℕ}
    (hm : Real.log (C / B) / Real.log (1 / lam) ≤ (m : ℝ)) :
    lam ^ m * C ≤ B := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · rw [mul_zero]; exact hB.le
  · have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div hlam₀ hlam₁)
    have hmul := (div_le_iff₀ hlog_pos).mp hm
    rw [← Real.log_pow] at hmul
    have hle := (Real.log_le_log_iff (div_pos hC_pos hB)
      (pow_pos (one_div_pos.mpr hlam₀) m)).mp hmul
    rw [one_div_pow] at hle
    have hpow_pos : 0 < lam ^ m := pow_pos hlam₀ m
    have h1 : C ≤ (1 / lam ^ m) * B := by
      have := mul_le_mul_of_nonneg_right hle hB.le
      rwa [div_mul_cancel₀ _ hB.ne'] at this
    exact (mul_le_mul_of_nonneg_left h1 hpow_pos.le).trans_eq (by field_simp [hpow_pos.ne'])

/-- **Repaired Theorem 2 (`thm:fo_convergence`, logarithmic epoch-length form)**:
for `0 < lam < 1`, `0 < η ≤ α / (4 * G^2)`, and `n ≥ 1` satisfying the repaired logarithmic
epoch-length threshold, Algorithm 2 satisfies the one-epoch contraction bound. -/
theorem fo_convergence_repaired_of_log_epoch [FiniteDimensional ℝ E] {X : Set E} {r R : ℝ}
    (hX : IsDecisionSet X r R) {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z}
    {A : E →L[ℝ] Z} {L β ξ γ G H σ lam η_c : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη_pos : 0 < η_c) (hη_le : η_c ≤ (ξ - 2 * γ * β) / (4 * G ^ 2))
    {n_c : ℕ} (hn_pos : 1 ≤ n_c)
    (hVar : HasFiniteGradVariance X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ σ)
    (hn_log : Real.log ((β * Real.sqrt (1 + ‖A‖ ^ 2) *
        (maxWasserstein1 X D p₀ + γ * η_c * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) /
        (Real.sqrt ((ξ - 2 * γ * β) * η_c) * σ)) /
        Real.log (1 / lam) ≤ (n_c : ℝ))
    (T : ℕ) :
    (∫ ω, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1) ω -
          performativeOpt X ℓ D‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam (le_of_lt hlam₀) hlam₁.le A
          (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1)) ≤
      (1 / (1 + η_c * (ξ - 2 * γ * β))) *
        (∫ ω₀, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀ -
              performativeOpt X ℓ D‖ ^ 2
          ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
            (measurable_D_of_isLocationScaleFamily hLS) lam (le_of_lt hlam₀) hlam₁.le A
            (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T) +
        4 * η_c ^ 2 * σ ^ 2 / (1 + η_c * (ξ - 2 * γ * β)) := by
  have hW := maxWasserstein1_nonneg X D p₀
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hC : 0 ≤ β * Real.sqrt (1 + ‖A‖ ^ 2) *
      (maxWasserstein1 X D p₀ + γ * η_c * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L := by
    have := hStand.beta_nonneg; have := hStand.gamma_pos; have := hStand.L_nonneg; positivity
  have hB : 0 < Real.sqrt ((ξ - 2 * γ * β) * η_c) * σ :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hα hη_pos)) hVar.sigma_pos
  exact fo_convergence_repaired hX hStand hMix hSmooth hLS hα (le_of_lt hlam₀) hlam₁ hx₁ hp₀
    hη_pos hη_le hn_pos hVar (pow_mul_le_of_log_div_log_le hlam₀ hlam₁ hC hB hn_log) T

end Convergence

end Papers.arxiv_2204_08281
