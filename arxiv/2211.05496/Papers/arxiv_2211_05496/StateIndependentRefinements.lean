module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05496.StateIndependent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotics, Centered Inner-Product Refinements, and Witnesses for State-Independent SParareal

This module develops the $\Delta T$-independent prefactor separation, asymptotic $\Delta T \to 0^+$
and $q \to \infty$ limits, the sharpened inner-product convergence bounds for centered independent
perturbations, the moment-order counterexample at `rMax = 1`, and a joint-hypothesis
realizability witness for state-independent stochastic parareal (arXiv:2211.05496).

## Main declarations

- `Papers.arxiv_2211_05496.looseBoundCoeff`, `Papers.arxiv_2211_05496.loose_superlinear_bound`,
  `Papers.arxiv_2211_05496.looseLinearBoundCoeff`,
  `Papers.arxiv_2211_05496.loose_linear_bound`: $\Delta T$-independent superlinear and linear
  prefactor bounds separating $(\Delta T^{(2p+1)k}, \Delta T^{2q})$.
- `Papers.arxiv_2211_05496.tendsto_spararealConstLambda_nhdsWithin_zero`,
  `Papers.arxiv_2211_05496.tendsto_doubleRecBound_nhdsWithin_zero`,
  `Papers.arxiv_2211_05496.tendsto_linearBound_nhdsWithin_zero`: vanishing as
  $\Delta T \to 0^+$ when $q > 0$.
- `Papers.arxiv_2211_05496.le_spararealConstLambda_zero`,
  `Papers.arxiv_2211_05496.exists_erratum5_q_eq_zero`: lower bound $\Lambda \ge C_2^2 > 0$ at
  $q = 0$.
- `Papers.arxiv_2211_05496.tendsto_spararealConstLambda_q_atTop`,
  `Papers.arxiv_2211_05496.tendsto_doubleRecBound_q_atTop`,
  `Papers.arxiv_2211_05496.tendsto_linearBound_q_atTop`: deterministic recovery as $q \to \infty$
  when $0 < \Delta T < 1$.
- `Papers.arxiv_2211_05496.mse_spararealIter_succ_succ_centered_inner_le`,
  `Papers.arxiv_2211_05496.superlinear_bound_centered_inner`,
  `Papers.arxiv_2211_05496.linear_bound_centered_inner`: sharpened superlinear and linear error
  bounds for centered independent noise in inner product spaces.
- `Papers.arxiv_2211_05496.exists_counterexample_stateIndep_rMax_one`,
  `Papers.arxiv_2211_05496.exists_witness_stateIndependent`: moment-order counterexample at
  `rMax = 1` and active joint-hypothesis witness.

## Source correspondence

- Remark 4.9 and Eq. (4.16) (`4_Convergence.tex:167–175`):
  `looseBoundCoeff`, `loose_superlinear_bound`, `looseLinearBoundCoeff`, `loose_linear_bound`.
- Remark 4.10, asymptotic $\Delta T \to 0^+$ (`4_Convergence.tex:177–180`):
  `tendsto_spararealConstLambda_nhdsWithin_zero`, `tendsto_doubleRecBound_nhdsWithin_zero`,
  `tendsto_linearBound_nhdsWithin_zero`, `le_spararealConstLambda_zero`,
  `exists_erratum5_q_eq_zero`.
- Remark 4.11, asymptotic $q \to \infty$ (`4_Convergence.tex:182–186`):
  `tendsto_spararealConstLambda_q_atTop`, `tendsto_doubleRecBound_q_atTop`,
  `tendsto_linearBound_q_atTop`.
- Remark 4.12, centered inner-product / $L^2$ (`4_Convergence.tex:188–195`):
  `mse_spararealIter_succ_succ_centered_inner_le`, `superlinear_bound_centered_inner`,
  `linear_bound_centered_inner`.

## Formalization notes

- **Moment-order guard (Assumption 4.4, `4_Convergence.tex:68–71, 89–96, 122, 137–144`)**:
  `exists_counterexample_stateIndep_rMax_one` shows `rMax = 1` admits finite $L^1$ noise with
  divergent $L^2$ moments.
- **Small-step limit (Remark 4.10, `4_Convergence.tex:177–180`)**: the remark that both bounds
  vanish as $\Delta T \to 0^+$ holds iff $q > 0$; at $q = 0$, $\Lambda \ge C_2^2 > 0$, proved in
  `le_spararealConstLambda_zero` and `exists_erratum5_q_eq_zero`. See
  `Papers/arxiv_2211_05496/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2211_05496

/-! ### 1. Prefactor Separation and Asymptotic Regimes -/

section LooseBoundAndAsymptotics

/-- $\Delta T$-independent prefactor $C_{k, n}$ assuming $0 < \Delta T \le 1$, so that
$\Delta T^{2p + 1} (2 \Delta T + 1) \le 3 \Delta T^{2p + 1}$, $B \le 3 L_G^2$, and
$\Delta T^{2q} (2 \Delta T + 1) \le 3 \Delta T^{2q}$. -/
def looseBoundCoeff (e₀ C₁ L_G C₂ : ℝ) (k n : ℕ) : ℝ :=
  e₀ * (3 * C₁ ^ 2) ^ k *
      (∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ) +
    (3 * C₂ ^ 2) * ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
      (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ

lemma looseBoundCoeff_def (e₀ C₁ L_G C₂ : ℝ) (k n : ℕ) :
    looseBoundCoeff e₀ C₁ L_G C₂ k n =
      e₀ * (3 * C₁ ^ 2) ^ k *
          (∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ) +
        (3 * C₂ ^ 2) * ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
          (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ :=
  by rfl

private lemma spararealConstA_eq_mul_pow {C₁ ΔT : ℝ} (hΔT : ΔT ≠ 0) (p : ℕ) :
    spararealConstA C₁ ΔT p = C₁ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * p + 1) := by
  rw [spararealConstA_def]
  have h : ΔT ^ (2 * p + 2) * (2 + ΔT⁻¹) = (2 * ΔT + 1) * ΔT ^ (2 * p + 1) := by
    rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega, pow_succ]
    field_simp
  rw [mul_assoc, h]
  ring

private lemma spararealConstA_le_of_le_one {C₁ ΔT : ℝ} (hΔT : 0 < ΔT) (hΔT1 : ΔT ≤ 1) (p : ℕ) :
    spararealConstA C₁ ΔT p ≤ (3 * C₁ ^ 2) * ΔT ^ (2 * p + 1) := by
  rw [spararealConstA_eq_mul_pow hΔT.ne' p]
  have h21 : 2 * ΔT + 1 ≤ 3 := by linarith
  have hc : 0 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 1) := mul_nonneg (sq_nonneg _) (pow_nonneg hΔT.le _)
  calc
    C₁ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * p + 1) = (2 * ΔT + 1) * (C₁ ^ 2 * ΔT ^ (2 * p + 1)) := by
      ring
    _ ≤ 3 * (C₁ ^ 2 * ΔT ^ (2 * p + 1)) := mul_le_mul_of_nonneg_right h21 hc
    _ = 3 * C₁ ^ 2 * ΔT ^ (2 * p + 1) := by ring

private lemma spararealConstB_le_of_le_one (L_G : ℝ) {ΔT : ℝ} (hΔT1 : ΔT ≤ 1) :
    spararealConstB L_G ΔT ≤ 3 * L_G ^ 2 := by
  rw [spararealConstB_def]
  have h12 : 1 + 2 * ΔT ≤ 3 := by linarith
  have hl : 0 ≤ L_G ^ 2 := sq_nonneg _
  nlinarith

private lemma spararealConstLambda_eq_mul_rpow {C₂ ΔT : ℝ} (hΔT : 0 < ΔT) (q : ℝ) :
    spararealConstLambda C₂ ΔT q = C₂ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * q) := by
  rw [spararealConstLambda_def]
  have hpow : ΔT ^ (2 * q + 1) = ΔT ^ (2 * q) * ΔT :=
    (Real.rpow_add hΔT (2 * q) 1).trans (by rw [Real.rpow_one])
  rw [hpow]
  have hinv : ΔT * (2 + ΔT⁻¹) = 2 * ΔT + 1 := by field_simp [hΔT.ne']
  calc
    C₂ ^ 2 * (ΔT ^ (2 * q) * ΔT) * (2 + ΔT⁻¹) =
        C₂ ^ 2 * (ΔT * (2 + ΔT⁻¹)) * ΔT ^ (2 * q) := by ring
    _ = C₂ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * q) := by rw [hinv]

private lemma spararealConstLambda_le_of_le_one {C₂ ΔT : ℝ} (hΔT : 0 < ΔT) (hΔT1 : ΔT ≤ 1)
    (q : ℝ) :
    spararealConstLambda C₂ ΔT q ≤ (3 * C₂ ^ 2) * ΔT ^ (2 * q) := by
  rw [spararealConstLambda_eq_mul_rpow hΔT q]
  have h21 : 2 * ΔT + 1 ≤ 3 := by linarith
  have hc : 0 ≤ C₂ ^ 2 * ΔT ^ (2 * q) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hΔT.le _)
  calc
    C₂ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * q) = (2 * ΔT + 1) * (C₂ ^ 2 * ΔT ^ (2 * q)) := by ring
    _ ≤ 3 * (C₂ ^ 2 * ΔT ^ (2 * q)) := mul_le_mul_of_nonneg_right h21 hc
    _ = 3 * C₂ ^ 2 * ΔT ^ (2 * q) := by ring

/-- $\Delta T$-independent prefactor separation for the superlinear bound: whenever
$0 < \Delta T \le 1$, for all $2 \le k \le n \le N$,
$e^k_n \le C_{k, n} \max(\Delta T^{(2p + 1) k}, \Delta T^{2q})$ with the $\Delta T$-independent
prefactor `looseBoundCoeff`. -/
theorem loose_superlinear_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [SeminormedAddCommGroup E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hΔT1 : ΔT ≤ 1) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) k n ≤
      looseBoundCoeff (maxMse P u (spararealIter G F u₀ ξ) N 0) C₁ L_G C₂ k n *
        max (ΔT ^ ((2 * p + 1) * k)) (ΔT ^ (2 * q)) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hsup := superlinear_bound (P := P) hu₀ hu hDefect hLipG hMom hr₂ hk hkn hn
  let M : ℝ := max (ΔT ^ ((2 * p + 1) * k)) (ΔT ^ (2 * q))
  have hA_le := spararealConstA_le_of_le_one (C₁ := C₁) hΔT hΔT1 p
  have hB_le := spararealConstB_le_of_le_one L_G hΔT1
  have hLam_le := spararealConstLambda_le_of_le_one (C₂ := C₂) hΔT hΔT1 q
  have hpow_le_one : ΔT ^ (2 * p + 1) ≤ 1 := pow_le_one₀ hΔT.le hΔT1
  have hA_le_coeff : spararealConstA C₁ ΔT p ≤ 3 * C₁ ^ 2 := by
    calc
      spararealConstA C₁ ΔT p ≤ 3 * C₁ ^ 2 * ΔT ^ (2 * p + 1) := hA_le
      _ ≤ 3 * C₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow_le_one (by positivity)
      _ = 3 * C₁ ^ 2 := mul_one _
  have hA_nonneg : 0 ≤ spararealConstA C₁ ΔT p := spararealConstA_nonneg C₁ hΔT p
  have hB_nonneg : 0 ≤ spararealConstB L_G ΔT := spararealConstB_nonneg L_G hΔT.le
  have he0_nonneg : 0 ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 := maxMse_nonneg P u _ N 0
  have hterm1 :
      (spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0) *
          spararealConstA C₁ ΔT p ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ) ≤
        maxMse P u (spararealIter G F u₀ ξ) N 0 * (3 * C₁ ^ 2) ^ k *
            (∑ ℓ ∈ Finset.Iic (n - k),
              (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ) * M := by
    have hA_pow : spararealConstA C₁ ΔT p ^ k ≤ (3 * C₁ ^ 2) ^ k * ΔT ^ ((2 * p + 1) * k) := by
      calc
        spararealConstA C₁ ΔT p ^ k ≤ (3 * C₁ ^ 2 * ΔT ^ (2 * p + 1)) ^ k :=
          pow_le_pow_left₀ hA_nonneg hA_le k
        _ = (3 * C₁ ^ 2) ^ k * (ΔT ^ (2 * p + 1)) ^ k := mul_pow _ _ _
        _ = (3 * C₁ ^ 2) ^ k * ΔT ^ ((2 * p + 1) * k) := by rw [← pow_mul]
    have hsum1 :
        ∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ ≤
          ∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ :=
      Finset.sum_le_sum fun ℓ _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB_nonneg hB_le ℓ) (Nat.cast_nonneg _)
    have hA_split :
        (spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0) *
            spararealConstA C₁ ΔT p ^ (k - 1) =
          maxMse P u (spararealIter G F u₀ ξ) N 0 * spararealConstA C₁ ΔT p ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      ring
    have hpow_le_M : ΔT ^ ((2 * p + 1) * k) ≤ M := le_max_left _ _
    have hS1_nn : 0 ≤ ∑ ℓ ∈ Finset.Iic (n - k),
        (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
    rw [hA_split]
    calc
      maxMse P u (spararealIter G F u₀ ξ) N 0 * spararealConstA C₁ ΔT p ^ k *
          ∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ
        ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 * ((3 * C₁ ^ 2) ^ k * ΔT ^ ((2 * p + 1) * k)) *
            ∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ := by
          gcongr
      _ ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 * ((3 * C₁ ^ 2) ^ k * M) *
            ∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ := by
          gcongr
      _ = maxMse P u (spararealIter G F u₀ ξ) N 0 * (3 * C₁ ^ 2) ^ k *
            (∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (3 * L_G ^ 2) ^ ℓ) * M := by
          ring
  have hterm2 :
      spararealConstLambda C₂ ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA C₁ ΔT p ^ j * spararealConstB L_G ΔT ^ ℓ ≤
        (3 * C₂ ^ 2) * (∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
          (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ) * M := by
    have hsum2 :
        ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA C₁ ΔT p ^ j * spararealConstB L_G ΔT ^ ℓ ≤
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hc_nn : 0 ≤ ((ℓ + j).choose ℓ : ℝ) := Nat.cast_nonneg _
      have ha_pow : spararealConstA C₁ ΔT p ^ j ≤ (3 * C₁ ^ 2) ^ j :=
        pow_le_pow_left₀ hA_nonneg hA_le_coeff j
      have hb_pow : spararealConstB L_G ΔT ^ ℓ ≤ (3 * L_G ^ 2) ^ ℓ :=
        pow_le_pow_left₀ hB_nonneg hB_le ℓ
      gcongr
    have hpow_le_M : ΔT ^ (2 * q) ≤ M := le_max_right _ _
    have hLam_le_M : spararealConstLambda C₂ ΔT q ≤ 3 * C₂ ^ 2 * M := by
      calc
        spararealConstLambda C₂ ΔT q ≤ (3 * C₂ ^ 2) * ΔT ^ (2 * q) := hLam_le
        _ ≤ (3 * C₂ ^ 2) * M := mul_le_mul_of_nonneg_left hpow_le_M (by positivity)
    have hS2_nn :
        0 ≤ ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
          (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
          (pow_nonneg (by positivity) _)
    calc
      spararealConstLambda C₂ ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA C₁ ΔT p ^ j * spararealConstB L_G ΔT ^ ℓ
        ≤ (3 * C₂ ^ 2 * M) *
            ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
              (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ := by
          gcongr
      _ = (3 * C₂ ^ 2) * (∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) * (3 * C₁ ^ 2) ^ j * (3 * L_G ^ 2) ^ ℓ) * M := by
          ring
  rw [looseBoundCoeff_def, add_mul]
  exact hsup.trans (add_le_add hterm1 hterm2)

/-- $\Delta T$-independent prefactor
$e_0 \left(\frac{3 C_1^2}{1 - B_0}\right)^k +
\frac{3 C_2^2}{1 - B_0} \sum_{j < k - 1} \left(\frac{3 C_1^2}{1 - B_0}\right)^j$
for the linear maximal mean-square error bound, separating $(\Delta T^{(2p + 1) k}, \Delta T^{2q})$
under a uniform bound $B \le B_0 < 1$ and $0 < \Delta T \le 1$. -/
def looseLinearBoundCoeff (e₀ C₁ C₂ B₀ : ℝ) (k : ℕ) : ℝ :=
  e₀ * (3 * C₁ ^ 2 / (1 - B₀)) ^ k +
    (3 * C₂ ^ 2 / (1 - B₀)) * ∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j

lemma looseLinearBoundCoeff_def (e₀ C₁ C₂ B₀ : ℝ) (k : ℕ) :
    looseLinearBoundCoeff e₀ C₁ C₂ B₀ k =
      e₀ * (3 * C₁ ^ 2 / (1 - B₀)) ^ k +
        (3 * C₂ ^ 2 / (1 - B₀)) * ∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j :=
  by rfl

/-- Companion linear-bound prefactor separation: whenever `spararealConstB L_G ΔT ≤ B₀` with
$B_0 < 1$ and $\Delta T \le 1$ (with $\Delta T > 0$ from `hDefect`), for all $k \ge 1$,
$\hat{e}^k \le C_k \max(\Delta T^{(2p + 1) k}, \Delta T^{2q})$ with the $\Delta T$-independent
prefactor `looseLinearBoundCoeff`. -/
theorem loose_linear_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [SeminormedAddCommGroup E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ B₀ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hB₀ : spararealConstB L_G ΔT ≤ B₀) (hB₀_lt : B₀ < 1)
    (hΔT1 : ΔT ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealIter G F u₀ ξ) N k ≤
      looseLinearBoundCoeff (maxMse P u (spararealIter G F u₀ ξ) N 0) C₁ C₂ B₀ k *
        max (ΔT ^ ((2 * p + 1) * k)) (ΔT ^ (2 * q)) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hB_lt : spararealConstB L_G ΔT < 1 := hB₀.trans_lt hB₀_lt
  have hlin := linear_bound_of_init (P := P) hu₀ hu hDefect hLipG hMom hr₂ hB_lt hk
  let M : ℝ := max (ΔT ^ ((2 * p + 1) * k)) (ΔT ^ (2 * q))
  have h1B₀_pos : 0 < 1 - B₀ := sub_pos.mpr hB₀_lt
  have h1B_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB_lt
  have h1B_ge : 1 - B₀ ≤ 1 - spararealConstB L_G ΔT := sub_le_sub_left hB₀ 1
  have hA_le := spararealConstA_le_of_le_one (C₁ := C₁) hΔT hΔT1 p
  have hLam_le := spararealConstLambda_le_of_le_one (C₂ := C₂) hΔT hΔT1 q
  have hA_nonneg : 0 ≤ spararealConstA C₁ ΔT p := spararealConstA_nonneg C₁ hΔT p
  have he0_nonneg : 0 ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 := maxMse_nonneg P u _ N 0
  have hA_div_nn : 0 ≤ spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) :=
    div_nonneg hA_nonneg h1B_pos.le
  have hA_div_step :
      spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) ≤
        (3 * C₁ ^ 2 / (1 - B₀)) * ΔT ^ (2 * p + 1) := by
    calc
      spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) ≤
          (3 * C₁ ^ 2 * ΔT ^ (2 * p + 1)) / (1 - B₀) := by
        gcongr
      _ = (3 * C₁ ^ 2 / (1 - B₀)) * ΔT ^ (2 * p + 1) := mul_div_right_comm _ _ _
  have hA_div_coeff :
      spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) ≤ 3 * C₁ ^ 2 / (1 - B₀) := by
    have hpow_le_one : ΔT ^ (2 * p + 1) ≤ 1 := pow_le_one₀ hΔT.le hΔT1
    calc
      spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) ≤
          (3 * C₁ ^ 2 / (1 - B₀)) * ΔT ^ (2 * p + 1) := hA_div_step
      _ ≤ (3 * C₁ ^ 2 / (1 - B₀)) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le_one (by positivity)
      _ = 3 * C₁ ^ 2 / (1 - B₀) := mul_one _
  have hterm1 :
      maxMse P u (spararealIter G F u₀ ξ) N 0 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k ≤
        maxMse P u (spararealIter G F u₀ ξ) N 0 * (3 * C₁ ^ 2 / (1 - B₀)) ^ k * M := by
    have hpow :
        (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k ≤
          (3 * C₁ ^ 2 / (1 - B₀)) ^ k * ΔT ^ ((2 * p + 1) * k) := by
      calc
        (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k ≤
            ((3 * C₁ ^ 2 / (1 - B₀)) * ΔT ^ (2 * p + 1)) ^ k :=
          pow_le_pow_left₀ hA_div_nn hA_div_step k
        _ = (3 * C₁ ^ 2 / (1 - B₀)) ^ k * (ΔT ^ (2 * p + 1)) ^ k := mul_pow _ _ _
        _ = (3 * C₁ ^ 2 / (1 - B₀)) ^ k * ΔT ^ ((2 * p + 1) * k) := by rw [← pow_mul]
    have hpow_le_M : ΔT ^ ((2 * p + 1) * k) ≤ M := le_max_left _ _
    calc
      maxMse P u (spararealIter G F u₀ ξ) N 0 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k
        ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 *
            ((3 * C₁ ^ 2 / (1 - B₀)) ^ k * ΔT ^ ((2 * p + 1) * k)) :=
          mul_le_mul_of_nonneg_left hpow he0_nonneg
      _ ≤ maxMse P u (spararealIter G F u₀ ξ) N 0 * ((3 * C₁ ^ 2 / (1 - B₀)) ^ k * M) := by
          gcongr
      _ = maxMse P u (spararealIter G F u₀ ξ) N 0 * (3 * C₁ ^ 2 / (1 - B₀)) ^ k * M := by
          ring
  have hterm2 :
      (spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT)) *
          (∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j) ≤
        (3 * C₂ ^ 2 / (1 - B₀)) *
          (∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j) * M := by
    have hsum :
        ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j ≤
          ∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hA_div_nn hA_div_coeff j
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k - 1),
        (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hA_div_nn _
    have hpow_le_M : ΔT ^ (2 * q) ≤ M := le_max_right _ _
    have hLam_div_M :
        spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT) ≤
          (3 * C₂ ^ 2 / (1 - B₀)) * M := by
      calc
        spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT) ≤
            (3 * C₂ ^ 2 * ΔT ^ (2 * q)) / (1 - B₀) := by
          have hc : 0 ≤ 3 * C₂ ^ 2 * ΔT ^ (2 * q) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hΔT.le _)
          gcongr
        _ = (3 * C₂ ^ 2 / (1 - B₀)) * ΔT ^ (2 * q) := mul_div_right_comm _ _ _
        _ ≤ (3 * C₂ ^ 2 / (1 - B₀)) * M :=
          mul_le_mul_of_nonneg_left hpow_le_M (by positivity)
    have hLam_M_nn : 0 ≤ (3 * C₂ ^ 2 / (1 - B₀)) * M :=
      mul_nonneg (by positivity) ((Real.rpow_nonneg hΔT.le _).trans hpow_le_M)
    calc
      (spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j
        ≤ ((3 * C₂ ^ 2 / (1 - B₀)) * M) *
            ∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j :=
          mul_le_mul hLam_div_M hsum hsum_nn hLam_M_nn
      _ = (3 * C₂ ^ 2 / (1 - B₀)) *
            (∑ j ∈ Finset.range (k - 1), (3 * C₁ ^ 2 / (1 - B₀)) ^ j) * M := by
          ring
  rw [looseLinearBoundCoeff_def, add_mul]
  exact hlin.trans (add_le_add hterm1 hterm2)

private lemma tendsto_spararealConstA_nhdsWithin_zero (C₁ : ℝ) (p : ℕ) :
    Tendsto (fun ΔT ↦ spararealConstA C₁ ΔT p) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ ΔT in 𝓝[>] (0 : ℝ),
      spararealConstA C₁ ΔT p = C₁ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * p + 1) := by
    filter_upwards [self_mem_nhdsWithin] with ΔT (hΔT : 0 < ΔT)
    exact spararealConstA_eq_mul_pow hΔT.ne' p
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hlim : Tendsto (fun ΔT : ℝ ↦ C₁ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * p + 1)) (𝓝[>] 0)
      (𝓝 (C₁ ^ 2 * (2 * 0 + 1) * (0 : ℝ) ^ (2 * p + 1))) :=
    ((continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).mul
      (continuous_id.pow (2 * p + 1))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [pow_succ'] using hlim

private lemma tendsto_spararealConstB_nhdsWithin_zero (L_G : ℝ) :
    Tendsto (fun ΔT ↦ spararealConstB L_G ΔT) (𝓝[>] 0) (𝓝 (L_G ^ 2)) := by
  have hlim : Tendsto (fun ΔT : ℝ ↦ L_G ^ 2 * (1 + 2 * ΔT)) (𝓝[>] 0)
      (𝓝 (L_G ^ 2 * (1 + 2 * 0))) :=
    (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [spararealConstB_def] using hlim

/-- As $\Delta T \to 0^+$ with $q > 0$, `spararealConstLambda C₂ ΔT q` tends to $0$. -/
theorem tendsto_spararealConstLambda_nhdsWithin_zero (C₂ : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ΔT ↦ spararealConstLambda C₂ ΔT q) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ ΔT in 𝓝[>] (0 : ℝ),
      spararealConstLambda C₂ ΔT q = C₂ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * q) := by
    filter_upwards [self_mem_nhdsWithin] with ΔT (hΔT : 0 < ΔT)
    exact spararealConstLambda_eq_mul_rpow hΔT q
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 : Tendsto (fun ΔT : ℝ ↦ C₂ ^ 2 * (2 * ΔT + 1)) (𝓝[>] 0) (𝓝 (C₂ ^ 2 * (2 * 0 + 1))) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).add
      continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ΔT : ℝ ↦ ΔT ^ (2 * q)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 * q))) :=
    (Real.continuousAt_rpow_const 0 (2 * q) (Or.inr (by linarith))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [Real.zero_rpow (by linarith)] at h2
  have hmul := h1.mul h2
  simpa using hmul

/-- As $\Delta T \to 0^+$ with $q > 0$, the superlinear `doubleRecBound` with fixed initial error
$e_0$ tends to $0$ for every $k, n \in \mathbb{N}$. -/
theorem tendsto_doubleRecBound_nhdsWithin_zero (e₀ C₁ L_G C₂ : ℝ) (p : ℕ) {q : ℝ} (hq : 0 < q)
    (k n : ℕ) :
    Tendsto (fun ΔT ↦ doubleRecBound (spararealConstA C₁ ΔT p * e₀) (spararealConstA C₁ ΔT p)
        (spararealConstB L_G ΔT) (spararealConstLambda C₂ ΔT q) k n)
      (𝓝[>] 0) (𝓝 0) := by
  have hA := tendsto_spararealConstA_nhdsWithin_zero C₁ p
  have hB := tendsto_spararealConstB_nhdsWithin_zero L_G
  have hLam := tendsto_spararealConstLambda_nhdsWithin_zero C₂ hq
  have hD : Tendsto (fun ΔT ↦ spararealConstA C₁ ΔT p * e₀) (𝓝[>] 0) (𝓝 (0 * e₀)) :=
    hA.mul tendsto_const_nhds
  rw [zero_mul] at hD
  have hsum1 : Tendsto (fun ΔT ↦ ∑ ℓ ∈ Finset.range (n + 1 - k),
      (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ) (𝓝[>] 0)
      (𝓝 (∑ ℓ ∈ Finset.range (n + 1 - k),
        (Nat.choose (ℓ + k - 1) ℓ : ℝ) * (L_G ^ 2) ^ ℓ)) :=
    tendsto_finsetSum _ fun ℓ _ ↦ tendsto_const_nhds.mul (hB.pow ℓ)
  have hsum2 : Tendsto (fun ΔT ↦ ∑ j ∈ Finset.range (k - 1), ∑ ℓ ∈ Finset.range (n - j),
      (Nat.choose (ℓ + j) ℓ : ℝ) * spararealConstA C₁ ΔT p ^ j * spararealConstB L_G ΔT ^ ℓ)
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range (k - 1), ∑ ℓ ∈ Finset.range (n - j),
        (Nat.choose (ℓ + j) ℓ : ℝ) * (0 : ℝ) ^ j * (L_G ^ 2) ^ ℓ)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun ℓ _ ↦
      ((tendsto_const_nhds.mul (hA.pow j)).mul (hB.pow ℓ))
  have ht1 := ((hD.mul (hA.pow (k - 1))).mul hsum1)
  have ht2 := hLam.mul hsum2
  have hadd := ht1.add ht2
  simpa [doubleRecBound_def] using hadd

/-- As $\Delta T \to 0^+$ with $L_G^2 < 1$ and $q > 0$, the linear upper bound tends to $0$ for
every $k \ge 1$. -/
theorem tendsto_linearBound_nhdsWithin_zero (e₀ C₁ L_G C₂ : ℝ) (p : ℕ) {q : ℝ} (hq : 0 < q)
    (hLG : L_G ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ΔT ↦ e₀ * (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k +
        (spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j)
      (𝓝[>] 0) (𝓝 0) := by
  have hA := tendsto_spararealConstA_nhdsWithin_zero C₁ p
  have hB := tendsto_spararealConstB_nhdsWithin_zero L_G
  have hLam := tendsto_spararealConstLambda_nhdsWithin_zero C₂ hq
  have h1B : Tendsto (fun ΔT ↦ 1 - spararealConstB L_G ΔT) (𝓝[>] 0) (𝓝 (1 - L_G ^ 2)) :=
    tendsto_const_nhds.sub hB
  have hne : 1 - L_G ^ 2 ≠ 0 := by linarith
  have hA_div : Tendsto (fun ΔT ↦ spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := hA.div h1B hne
    rw [zero_div] at hd
    exact hd
  have hLam_div : Tendsto (fun ΔT ↦ spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := hLam.div h1B hne
    rw [zero_div] at hd
    exact hd
  have hpowk : Tendsto
      (fun ΔT ↦ (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k) (𝓝[>] 0) (𝓝 0) := by
    have hp := hA_div.pow k
    rw [zero_pow (by omega : k ≠ 0)] at hp
    exact hp
  have hsum : Tendsto (fun ΔT ↦ ∑ j ∈ Finset.range (k - 1),
      (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j) (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range (k - 1), (0 : ℝ) ^ j)) :=
    tendsto_finsetSum _ fun j _ ↦ hA_div.pow j
  have ht1 : Tendsto (fun ΔT ↦ e₀ *
      (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k) (𝓝[>] 0) (𝓝 (e₀ * 0)) :=
    (tendsto_const_nhds (x := e₀)).mul hpowk
  rw [mul_zero] at ht1
  have ht2 := hLam_div.mul hsum
  rw [zero_mul] at ht2
  simpa using ht1.add ht2

/-- Lower bound on `spararealConstLambda` at $q = 0$: for every $\Delta T > 0$ and
$C_2 \in \mathbb{R}$, $\Lambda(C_2, \Delta T, 0) = C_2^2 (2 \Delta T + 1) \ge C_2^2$. -/
theorem le_spararealConstLambda_zero (C₂ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) :
    C₂ ^ 2 ≤ spararealConstLambda C₂ ΔT 0 := by
  rw [spararealConstLambda_eq_mul_rpow hΔT 0, mul_zero, Real.rpow_zero, mul_one]
  nlinarith [sq_nonneg C₂]

/-- Non-vanishing counterexample at $q = 0$: when $q = 0$ and $C_2 > 0$,
`spararealConstLambda C₂ ΔT 0` does not vanish as $\Delta T \to 0^+$; in fact $\Lambda \to C_2^2$
and every `doubleRecBound` with $k \ge 2, k < n$ stays at least $C_2^2$. -/
theorem exists_erratum5_q_eq_zero :
    ∃ (C₂ : ℝ) (k n : ℕ), 0 < C₂ ∧ 2 ≤ k ∧ k < n ∧
      ∀ {C₁ L_G e₀ ΔT : ℝ} {p : ℕ}, 0 ≤ C₁ → 0 ≤ L_G → 0 ≤ e₀ → 0 < ΔT →
        C₂ ^ 2 ≤ doubleRecBound (spararealConstA C₁ ΔT p * e₀) (spararealConstA C₁ ΔT p)
          (spararealConstB L_G ΔT) (spararealConstLambda C₂ ΔT 0) k n := by
  refine ⟨1, 2, 3, zero_lt_one, le_rfl, by omega, ?_⟩
  intro C₁ L_G e₀ ΔT p hC₁ hLG he₀ hΔT
  rw [doubleRecBound_def]
  have hA := spararealConstA_nonneg C₁ hΔT p
  have hB := spararealConstB_nonneg L_G hΔT.le
  have h1 : 0 ≤ spararealConstA C₁ ΔT p * e₀ * spararealConstA C₁ ΔT p ^ (2 - 1) *
      ∑ ℓ ∈ Finset.range (3 + 1 - 2),
        (Nat.choose (ℓ + 2 - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg hA he₀) (pow_nonneg hA _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _))
  have h2 : (1 : ℝ) ^ 2 ≤ spararealConstLambda 1 ΔT 0 *
      ∑ j ∈ Finset.range (2 - 1), ∑ ℓ ∈ Finset.range (3 - j),
        (Nat.choose (ℓ + j) ℓ : ℝ) * spararealConstA C₁ ΔT p ^ j *
          spararealConstB L_G ΔT ^ ℓ := by
    have hLam : (1 : ℝ) ^ 2 ≤ spararealConstLambda 1 ΔT 0 := le_spararealConstLambda_zero 1 hΔT
    have hsum_ge : 1 ≤ ∑ j ∈ Finset.range (2 - 1), ∑ ℓ ∈ Finset.range (3 - j),
        (Nat.choose (ℓ + j) ℓ : ℝ) * spararealConstA C₁ ΔT p ^ j *
          spararealConstB L_G ΔT ^ ℓ := by
      have hsub : 2 - 1 = 1 := by rfl
      rw [hsub, Finset.sum_range_one, Nat.sub_zero]
      have hpos : 0 ≤ ∑ ℓ ∈ Finset.range 3,
          (Nat.choose (ℓ + 0) ℓ : ℝ) * spararealConstA C₁ ΔT p ^ 0 *
            spararealConstB L_G ΔT ^ ℓ - 1 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, zero_add,
          add_sub_cancel_right]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _)
      linarith
    have h12 : (1 : ℝ) ^ 2 ≤ spararealConstLambda 1 ΔT 0 * 1 := by simpa using hLam
    exact h12.trans (mul_le_mul_of_nonneg_left hsum_ge
      ((by norm_num : (0 : ℝ) ≤ (1 : ℝ) ^ 2).trans hLam))
  linarith

/-- As $q \to \infty$ with $0 < \Delta T < 1$, `spararealConstLambda C₂ ΔT q` vanishes. -/
theorem tendsto_spararealConstLambda_q_atTop (C₂ : ℝ) {ΔT : ℝ} (hΔT0 : 0 < ΔT)
    (hΔT1 : ΔT < 1) :
    Tendsto (fun q : ℝ ↦ spararealConstLambda C₂ ΔT q) atTop (𝓝 0) := by
  have heq : (fun q : ℝ ↦ spararealConstLambda C₂ ΔT q) =
      fun q : ℝ ↦ C₂ ^ 2 * (2 * ΔT + 1) * ΔT ^ (2 * q) := by
    ext q; exact spararealConstLambda_eq_mul_rpow hΔT0 q
  rw [heq]
  have hq : Tendsto (fun q : ℝ ↦ 2 * q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b / 2, fun x hx ↦ by linarith⟩
  have hpow : Tendsto (fun q : ℝ ↦ ΔT ^ (2 * q)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one ΔT (by linarith) hΔT1).comp hq
  simpa using tendsto_const_nhds.mul hpow

/-- As $q \to \infty$ with $0 < \Delta T < 1$, the stochastic remainder in `doubleRecBound` vanishes
and `doubleRecBound` converges to the pure classic-parareal ($\Lambda = 0$) bound. -/
theorem tendsto_doubleRecBound_q_atTop (D A B C₂ : ℝ) {ΔT : ℝ} (hΔT0 : 0 < ΔT) (hΔT1 : ΔT < 1)
    (k n : ℕ) :
    Tendsto (fun q : ℝ ↦ doubleRecBound D A B (spararealConstLambda C₂ ΔT q) k n) atTop
      (𝓝 (doubleRecBound D A B 0 k n)) := by
  have hLam := tendsto_spararealConstLambda_q_atTop C₂ hΔT0 hΔT1
  simp only [doubleRecBound_def, zero_mul, add_zero]
  simpa using tendsto_const_nhds.add (hLam.mul tendsto_const_nhds)

/-- As $q \to \infty$ with $0 < \Delta T < 1$, the stochastic remainder in the linear
bound vanishes and the linear bound converges to its deterministic ($\Lambda = 0$) counterpart. -/
theorem tendsto_linearBound_q_atTop (e₀ A B C₂ : ℝ) {ΔT : ℝ} (hΔT0 : 0 < ΔT) (hΔT1 : ΔT < 1)
    (k : ℕ) :
    Tendsto (fun q : ℝ ↦ e₀ * (A / (1 - B)) ^ k +
        (spararealConstLambda C₂ ΔT q / (1 - B)) * ∑ j ∈ Finset.range (k - 1), (A / (1 - B)) ^ j)
      atTop (𝓝 (e₀ * (A / (1 - B)) ^ k)) := by
  have hLam := tendsto_spararealConstLambda_q_atTop C₂ hΔT0 hΔT1
  have hdiv : Tendsto (fun q : ℝ ↦ spararealConstLambda C₂ ΔT q / (1 - B)) atTop (𝓝 0) := by
    simpa using hLam.div_const (1 - B)
  have ht2 : Tendsto (fun q : ℝ ↦ (spararealConstLambda C₂ ΔT q / (1 - B)) *
      ∑ j ∈ Finset.range (k - 1), (A / (1 - B)) ^ j) atTop (𝓝 0) := by
    simpa using hdiv.mul tendsto_const_nhds
  simpa using tendsto_const_nhds.add ht2

end LooseBoundAndAsymptotics

/-! ### 2. Centered Inner-Product Refinement -/

section CenteredInnerProductRefinement

private lemma continuous_of_lip {E : Type*} [SeminormedAddCommGroup E] {G : E → E} {L : ℝ}
    (hLipG : HasPropagatorLipschitz G L) : Continuous G :=
  ((hasPropagatorLipschitz_iff_lipschitzWith G hLipG.pos).mp hLipG).continuous

private lemma continuous_defect_of_bound {E : Type*} [SeminormedAddCommGroup E] {G F : E → E}
    {C₁ ΔT : ℝ} {p : ℕ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) :
    Continuous (fun x ↦ F x - G x) :=
  (LipschitzWith.of_dist_le_mul (K := (C₁ * ΔT ^ (p + 1)).toNNReal) fun u v ↦ by
    have hc₁ : 0 ≤ C₁ * ΔT ^ (p + 1) :=
      mul_nonneg hDefect.c₁_pos.le (pow_nonneg hDefect.step_pos.le _)
    simp only [Real.coe_toNNReal _ hc₁, dist_eq_norm]
    exact hDefect.norm_defect_sub_le u v).continuous

private noncomputable def stateIndepPrefixMap {E : Type*} [AddCommGroup E] (G F : E → E) (u₀ : E) :
    ℕ → ℕ → (ℕ × ℕ → E) → E
  | 0, n, _ => seqTraj (fun _ ↦ G) u₀ n
  | 1, n, _ => classicParareal G F u₀ 1 n
  | _ + 2, 0, _ => u₀
  | m + 2, n + 1, x =>
      G (stateIndepPrefixMap G F u₀ (m + 2) n x) +
        (F (stateIndepPrefixMap G F u₀ (m + 1) n x) - G (stateIndepPrefixMap G F u₀ (m + 1) n x)) +
        if m + 1 < n then x (m + 1, n) else 0

private lemma stateIndepPrefixMap_eq_spararealIter {Ω E : Type*} [AddCommGroup E]
    (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) (k n : ℕ) (ω : Ω) :
    stateIndepPrefixMap G F u₀ k n (fun p ↦ ξ p.1 p.2 ω) = spararealIter G F u₀ ξ k n ω := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp [stateIndepPrefixMap]
  | one => simp [stateIndepPrefixMap]
  | more m _ ih1 =>
    induction n with
    | zero => simp [stateIndepPrefixMap]
    | succ r ihr =>
      rw [stateIndepPrefixMap, ihr, ih1 r,
        ← spararealIter_succ_iter_succ_slice G F u₀ ξ (Nat.le_add_left 1 m) r ω]

private lemma stateIndepPrefixMap_eq_of_eqOn {E : Type*} [AddCommGroup E] (G F : E → E) (u₀ : E) :
    ∀ (k n : ℕ) (f₁ f₂ : ℕ × ℕ → E),
      (∀ p ∈ Finset.range k ×ˢ Finset.range n, f₁ p = f₂ p) →
      stateIndepPrefixMap G F u₀ k n f₁ = stateIndepPrefixMap G F u₀ k n f₂ := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro _ _ _ _; simp only [stateIndepPrefixMap]
  | one => intro _ _ _ _; simp only [stateIndepPrefixMap]
  | more a _ iha1 =>
    intro n f₁ f₂ hf
    induction n with
    | zero => simp only [stateIndepPrefixMap]
    | succ b ihb =>
      have hrec1 := ihb fun p hp ↦ hf p (by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨hp.1, hp.2.trans (Nat.lt_succ_self b)⟩)
      have hrec2 := iha1 b f₁ f₂ fun p hp ↦ hf p (by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨hp.1.trans (Nat.lt_succ_self (a + 1)), hp.2.trans (Nat.lt_succ_self b)⟩)
      dsimp only [stateIndepPrefixMap]
      rw [hrec1, hrec2]
      split_ifs with hlt
      · rw [hf (a + 1, b) (by
          simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩)]
      · rfl

private lemma measurable_stateIndepPrefixMap_restrict {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {G F : E → E} {u₀ : E}
    (hG : Continuous G) (hD : Continuous (fun x ↦ F x - G x)) :
    ∀ k n : ℕ, Measurable (fun x : (p : Finset.range k ×ˢ Finset.range n) → E ↦
      stateIndepPrefixMap G F u₀ k n fun p ↦
        if hp : p ∈ Finset.range k ×ˢ Finset.range n then x ⟨p, hp⟩ else 0) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro n
    simp only [stateIndepPrefixMap]
    exact measurable_const
  | one =>
    intro n
    simp only [stateIndepPrefixMap]
    exact measurable_const
  | more m _ ih1 =>
    intro n
    induction n with
    | zero =>
      simp only [stateIndepPrefixMap]
      exact measurable_const
    | succ r ihr =>
      have hres1 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
          stateIndepPrefixMap G F u₀ (m + 2) r fun p ↦
            if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0) := by
        have hsub : Finset.range (m + 2) ×ˢ Finset.range r ⊆
            Finset.range (m + 2) ×ˢ Finset.range (r + 1) := by
          intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨hp.1, hp.2.trans (Nat.lt_succ_self r)⟩
        have h_eq :
            (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
              stateIndepPrefixMap G F u₀ (m + 2) r fun p ↦
                if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0) =
            (fun y : (p : Finset.range (m + 2) ×ˢ Finset.range r) → E ↦
              stateIndepPrefixMap G F u₀ (m + 2) r fun p ↦
                if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range r then y ⟨p, hp⟩ else 0) ∘
              (fun x (q : Finset.range (m + 2) ×ˢ Finset.range r) ↦ x ⟨q.1, hsub q.2⟩) := by
          ext x
          exact stateIndepPrefixMap_eq_of_eqOn G F u₀ (m + 2) r _ _ fun p hp ↦ by
            simp only [hp, hsub hp, ↓reduceDIte]
        rw [h_eq]
        exact ihr.comp (measurable_pi_iff.mpr fun q ↦
          measurable_pi_apply (⟨q.1, hsub q.2⟩ : Finset.range (m + 2) ×ˢ Finset.range (r + 1)))
      have hres2 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
          stateIndepPrefixMap G F u₀ (m + 1) r fun p ↦
            if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0) := by
        have hsub : Finset.range (m + 1) ×ˢ Finset.range r ⊆
            Finset.range (m + 2) ×ˢ Finset.range (r + 1) := by
          intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨hp.1.trans (Nat.lt_succ_self _), hp.2.trans (Nat.lt_succ_self _)⟩
        have h_eq :
            (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
              stateIndepPrefixMap G F u₀ (m + 1) r fun p ↦
                if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0) =
            (fun y : (p : Finset.range (m + 1) ×ˢ Finset.range r) → E ↦
              stateIndepPrefixMap G F u₀ (m + 1) r fun p ↦
                if hp : p ∈ Finset.range (m + 1) ×ˢ Finset.range r then y ⟨p, hp⟩ else 0) ∘
              (fun x (q : Finset.range (m + 1) ×ˢ Finset.range r) ↦ x ⟨q.1, hsub q.2⟩) := by
          ext x
          exact stateIndepPrefixMap_eq_of_eqOn G F u₀ (m + 1) r _ _ fun p hp ↦ by
            simp only [hp, hsub hp, ↓reduceDIte]
        rw [h_eq]
        exact (ih1 r).comp (measurable_pi_iff.mpr fun q ↦
          measurable_pi_apply (⟨q.1, hsub q.2⟩ : Finset.range (m + 2) ×ˢ Finset.range (r + 1)))
      have hterm1 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
          G (stateIndepPrefixMap G F u₀ (m + 2) r fun p ↦
            if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0)) :=
        hG.measurable.comp hres1
      have hterm2 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
          F (stateIndepPrefixMap G F u₀ (m + 1) r fun p ↦
            if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0) -
          G (stateIndepPrefixMap G F u₀ (m + 1) r fun p ↦
            if hp : p ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then x ⟨p, hp⟩ else 0)) :=
        hD.measurable.comp hres2
      have hterm3 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) → E ↦
          if m + 1 < r then
            if hp : (m + 1, r) ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then
              x ⟨(m + 1, r), hp⟩
            else 0
          else 0) := by
        by_cases hlt : m + 1 < r
        · have hmem : (m + 1, r) ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) := by
            simp only [Finset.mem_product, Finset.mem_range]
            exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          simp only [hlt, ↓reduceIte, hmem, ↓reduceDIte]
          exact measurable_pi_apply _
        · simp only [hlt, ↓reduceIte]
          exact measurable_const
      exact (hterm1.add hterm2).add hterm3

private lemma stateIndepPrefixMap_indepFun_ξ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {G F : E → E} {u₀ : E} {ξ : ℕ → ℕ → Ω → E}
    (hG : Continuous G) (hD : Continuous (fun x ↦ F x - G x))
    (hξ_meas : ∀ j m, Measurable (ξ j m))
    (hIndep : ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (k n j m : ℕ) (hj : j ≤ k + 1) (hm : m ≤ n) :
    IndepFun (fun ω ↦ spararealIter G F u₀ ξ j m ω) (ξ k n) P := by
  let S : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range n
  let T : Finset (ℕ × ℕ) := {(k, n)}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    simp only [S, Finset.mem_product, Finset.mem_range] at hmem
    exact Nat.lt_irrefl n hmem.2
  have hST := iIndepFun.indepFun_finset S T hdisj hIndep fun p ↦ hξ_meas p.1 p.2
  let ψ : ((p : S) → E) → E := fun x ↦
    stateIndepPrefixMap G F u₀ j m fun p ↦ if hp : p ∈ S then x ⟨p, hp⟩ else 0
  have hsub : Finset.range j ×ˢ Finset.range m ⊆ S := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hj, lt_of_lt_of_le hp.2 hm⟩
  have hψ_meas : Measurable ψ := by
    have h_eq : ψ = (fun y : (p : Finset.range j ×ˢ Finset.range m) → E ↦
          stateIndepPrefixMap G F u₀ j m fun p ↦
            if hp : p ∈ Finset.range j ×ˢ Finset.range m then y ⟨p, hp⟩ else 0) ∘
          (fun x (q : Finset.range j ×ˢ Finset.range m) ↦ x ⟨q.1, hsub q.2⟩) := by
      ext x
      exact stateIndepPrefixMap_eq_of_eqOn G F u₀ j m _ _ fun p hp ↦ by
        simp only [hp, hsub hp, ↓reduceDIte]
    rw [h_eq]
    exact (measurable_stateIndepPrefixMap_restrict (u₀ := u₀) hG hD j m).comp
      (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨q.1, hsub q.2⟩ : S))
  have hcomp_eq : ψ ∘ (fun ω (i : S) ↦ ξ i.1.1 i.1.2 ω) =
      fun ω ↦ spararealIter G F u₀ ξ j m ω := by
    ext ω
    rw [Function.comp_apply, ← stateIndepPrefixMap_eq_spararealIter G F u₀ ξ j m ω]
    exact stateIndepPrefixMap_eq_of_eqOn G F u₀ j m _ _ fun p hp ↦ by
      simp only [hsub hp, ↓reduceDIte]
  let evalT : ((p : T) → E) → E := fun y ↦ y ⟨(k, n), Finset.mem_singleton_self _⟩
  have hevalT_meas : Measurable evalT := measurable_pi_apply _
  have hcomp := hST.comp hψ_meas hevalT_meas
  simpa only [hcomp_eq, evalT, Function.comp_def] using hcomp

private lemma integrable_of_sq_norm_integrable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hm : AEStronglyMeasurable f P) (hsq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    Integrable f P :=
  (memLp_two_iff_integrable_sq_norm hm |>.mpr hsq).integrable one_le_two

private lemma pow_norm_add_sq_le_one_inv {E : Type*} [SeminormedAddCommGroup E]
    (W₁ W₂ : E) {C₁ L_G ΔT : ℝ} {p : ℕ} (hΔT : 0 < ΔT) {x₁ x₂ : ℝ}
    (h1 : ‖W₁‖ ≤ C₁ * ΔT ^ (p + 1) * x₁) (h2 : ‖W₂‖ ≤ L_G * x₂) :
    ‖W₁ + W₂‖ ^ 2 ≤
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * x₁ ^ 2) +
        (1 + ΔT) * (L_G ^ 2 * x₂ ^ 2) := by
  have h2t := norm_add_sq_le W₁ W₂ hΔT
  have hW1_sq : ‖W₁‖ ^ 2 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * x₁ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    congr 2
    ring
  have hW2_sq : ‖W₂‖ ^ 2 ≤ L_G ^ 2 * x₂ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow] at hsq
  have h1d_nn : 0 ≤ 1 + ΔT⁻¹ := by positivity
  have h1dp_nn : 0 ≤ 1 + ΔT := by positivity
  exact h2t.trans (add_le_add (mul_le_mul_of_nonneg_left hW1_sq h1d_nn)
    (mul_le_mul_of_nonneg_left hW2_sq h1dp_nn))

private lemma integrable_norm_sq_add_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : Ω → E} (hXm : AEStronglyMeasurable X P)
    (hYm : AEStronglyMeasurable Y P) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX.add hY).const_mul 2) ((hXm.add hYm).norm.pow 2) ?_
  refine ae_of_all P fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_add_sq_le_two_mul (X ω) (Y ω)

/-- Sharpened coupled double recurrence for centered independent noise in a separable real inner
product space: $e^{k+1}_{n+1} \le A' e^k_n + B' e^{k+1}_n + \Lambda'$ where
$A' = C_1^2 \Delta T^{2p+2}(1 + \Delta T^{-1})$, $B' = L_G^2 (1 + \Delta T)$, and
$\Lambda' = C_2^2 \Delta T^{2q+1}$. -/
theorem mse_spararealIter_succ_succ_centered_inner_le {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hξ_meas : ∀ j m, Measurable (ξ j m))
    (hCentered : ∀ j m, 1 ≤ j → j ≤ m → ∫ ω, ξ j m ω ∂P = 0)
    (hIndep : ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < N) :
    mse P u (spararealIter G F u₀ ξ) (k + 1) (n + 1) ≤
      spararealInnerConstA C₁ ΔT p * mse P u (spararealIter G F u₀ ξ) k n +
        spararealInnerConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) (k + 1) n +
        spararealInnerConstLambda C₂ ΔT q := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hG_cont := continuous_of_lip hLipG
  have hD_cont := continuous_defect_of_bound hDefect
  let noise : Ω → E := fun ω ↦ if k < n then ξ k n ω else 0
  let W₁ : Ω → E := fun ω ↦ (F (u n) - G (u n)) - (F (spararealIter G F u₀ ξ k n ω) -
    G (spararealIter G F u₀ ξ k n ω))
  let W₂ : Ω → E := fun ω ↦ G (u n) - G (spararealIter G F u₀ ξ (k + 1) n ω)
  let W₃ : Ω → E := fun ω ↦ -noise ω
  have hid : ∀ ω, u (n + 1) - spararealIter G F u₀ ξ (k + 1) (n + 1) ω =
      (W₁ ω + W₂ ω) + W₃ ω := by
    intro ω
    dsimp only [W₁, W₂, W₃, noise]
    rw [hu.succ hn, spararealIter_succ_iter_succ_slice G F u₀ ξ hk n ω]
    abel
  have hInt_prev : Integrable (fun ω ↦ ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2) P :=
    integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ k n
  have hInt_curr : Integrable (fun ω ↦ ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖ ^ 2) P :=
    integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ (k + 1) n
  have hnoise_int_sq : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P := by
    by_cases hlt : k < n
    · simp only [noise, hlt, ↓reduceIte]
      exact hMom.integrable_norm_sq hr₂ hk hlt.le
    · simp only [noise, hlt, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact integrable_const _
  have hnoise_bound : (∫ ω, ‖W₃ ω‖ ^ 2 ∂P) ≤ spararealInnerConstLambda C₂ ΔT q := by
    rw [spararealInnerConstLambda_def]
    have hnorm3 : (fun ω ↦ ‖W₃ ω‖ ^ 2) = fun ω ↦ ‖noise ω‖ ^ 2 := by
      ext ω; simp [W₃]
    rw [hnorm3]
    by_cases hlt : k < n
    · simp only [noise, hlt, ↓reduceIte]
      exact hMom.integral_norm_sq_le hr₂ hk hlt.le
    · simp only [noise, hlt, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      have hpow : 0 ≤ ΔT ^ (2 * q + 1) := Real.rpow_nonneg hΔT.le _
      positivity
  have hW1_meas : AEStronglyMeasurable W₁ P := by
    have hm := aestronglyMeasurable_spararealIter (u₀ := u₀) hDefect hLipG
      hMom.aestronglyMeasurable k n
    exact aestronglyMeasurable_const.sub (hD_cont.comp_aestronglyMeasurable hm)
  have hW2_meas : AEStronglyMeasurable W₂ P := by
    have hm := aestronglyMeasurable_spararealIter (u₀ := u₀) hDefect hLipG
      hMom.aestronglyMeasurable (k + 1) n
    exact aestronglyMeasurable_const.sub (hG_cont.comp_aestronglyMeasurable hm)
  have hW1_int_sq : Integrable (fun ω ↦ ‖W₁ ω‖ ^ 2) P := by
    refine Integrable.mono' (hInt_prev.const_mul (C₁ ^ 2 * ΔT ^ (2 * p + 2)))
      (hW1_meas.norm.pow 2) ?_
    refine ae_of_all P fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hDefect.norm_defect_sub_le (u n) (spararealIter G F u₀ ξ k n ω)
    have hsq : ‖W₁ ω‖ ^ 2 ≤ (C₁ * ΔT ^ (p + 1) * ‖u n - spararealIter G F u₀ ξ k n ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    congr 2
    ring
  have hW2_int_sq : Integrable (fun ω ↦ ‖W₂ ω‖ ^ 2) P := by
    refine Integrable.mono' (hInt_curr.const_mul (L_G ^ 2)) (hW2_meas.norm.pow 2) ?_
    refine ae_of_all P fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := hLipG.norm_sub_le (u n) (spararealIter G F u₀ ξ (k + 1) n ω)
    have hsq : ‖W₂ ω‖ ^ 2 ≤ (L_G * ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow] at hsq
  have hW1_int : Integrable W₁ P := integrable_of_sq_norm_integrable hW1_meas hW1_int_sq
  have hW2_int : Integrable W₂ P := integrable_of_sq_norm_integrable hW2_meas hW2_int_sq
  have hW3_meas : AEStronglyMeasurable W₃ P := by
    by_cases hlt : k < n
    · exact (hξ_meas k n).neg.aestronglyMeasurable.congr
        (ae_of_all P fun ω ↦ by simp [W₃, noise, hlt])
    · simp only [W₃, noise, hlt, ↓reduceIte, neg_zero]
      exact aestronglyMeasurable_const
  have hW3_int : Integrable W₃ P :=
    integrable_of_sq_norm_integrable hW3_meas (by simpa [W₃] using hnoise_int_sq)
  have hcross1 : ∫ ω, ⟪W₁ ω, W₃ ω⟫_ℝ ∂P = 0 := by
    by_cases hlt : k < n
    · have hind : IndepFun W₁ W₃ P := by
        have hbase := stateIndepPrefixMap_indepFun_ξ (u₀ := u₀) hG_cont hD_cont hξ_meas hIndep
          k n k n (Nat.le_succ k) le_rfl
        have hψ₁ : Measurable (fun x : E ↦ (F (u n) - G (u n)) - (F x - G x)) :=
          measurable_const.sub hD_cont.measurable
        exact (hbase.comp hψ₁ measurable_neg).congr
          (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ by simp [W₃, noise, hlt])
      have hbilin : ∫ ω, ⟪W₁ ω, W₃ ω⟫_ℝ ∂P = ⟪∫ ω, W₁ ω ∂P, ∫ ω, W₃ ω ∂P⟫_ℝ :=
        hind.integral_bilin hW1_int hW3_int (innerSL ℝ)
      have hE3 : ∫ ω, W₃ ω ∂P = 0 := by
        simp only [W₃, noise, hlt, ↓reduceIte, integral_neg, hCentered k n hk hlt.le, neg_zero]
      rw [hbilin, hE3, inner_zero_right]
    · simp [W₃, noise, hlt]
  have hcross2 : ∫ ω, ⟪W₂ ω, W₃ ω⟫_ℝ ∂P = 0 := by
    by_cases hlt : k < n
    · have hind : IndepFun W₂ W₃ P := by
        have hbase := stateIndepPrefixMap_indepFun_ξ (u₀ := u₀) hG_cont hD_cont hξ_meas hIndep
          k n (k + 1) n le_rfl le_rfl
        have hψ₂ : Measurable (fun x : E ↦ G (u n) - G x) :=
          measurable_const.sub hG_cont.measurable
        exact (hbase.comp hψ₂ measurable_neg).congr
          (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ by simp [W₃, noise, hlt])
      have hbilin : ∫ ω, ⟪W₂ ω, W₃ ω⟫_ℝ ∂P = ⟪∫ ω, W₂ ω ∂P, ∫ ω, W₃ ω ∂P⟫_ℝ :=
        hind.integral_bilin hW2_int hW3_int (innerSL ℝ)
      have hE3 : ∫ ω, W₃ ω ∂P = 0 := by
        simp only [W₃, noise, hlt, ↓reduceIte, integral_neg, hCentered k n hk hlt.le, neg_zero]
      rw [hbilin, hE3, inner_zero_right]
    · simp [W₃, noise, hlt]
  have hid_eq : (fun ω ↦ ‖u (n + 1) - spararealIter G F u₀ ξ (k + 1) (n + 1) ω‖ ^ 2) =
      fun ω ↦ ‖W₁ ω + W₂ ω‖ ^ 2 + 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ + ‖W₃ ω‖ ^ 2 := by
    ext ω
    rw [hid ω, norm_add_sq_real]
  have hW12_int_sq : Integrable (fun ω ↦ ‖W₁ ω + W₂ ω‖ ^ 2) P :=
    integrable_norm_sq_add_two hW1_meas hW2_meas hW1_int_sq hW2_int_sq
  have hW13_int : Integrable (fun ω ↦ ⟪W₁ ω, W₃ ω⟫_ℝ) P := by
    by_cases hlt : k < n
    · have hind : IndepFun W₁ W₃ P := by
        have hbase := stateIndepPrefixMap_indepFun_ξ (u₀ := u₀) hG_cont hD_cont hξ_meas hIndep
          k n k n (Nat.le_succ k) le_rfl
        exact (hbase.comp (measurable_const.sub hD_cont.measurable) measurable_neg).congr
          (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ by simp [W₃, noise, hlt])
      exact hind.integrable_bilin hW1_int hW3_int (innerSL ℝ)
    · simp [W₃, noise, hlt]
  have hW23_int : Integrable (fun ω ↦ ⟪W₂ ω, W₃ ω⟫_ℝ) P := by
    by_cases hlt : k < n
    · have hind : IndepFun W₂ W₃ P := by
        have hbase := stateIndepPrefixMap_indepFun_ξ (u₀ := u₀) hG_cont hD_cont hξ_meas hIndep
          k n (k + 1) n le_rfl le_rfl
        exact (hbase.comp (measurable_const.sub hG_cont.measurable) measurable_neg).congr
          (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ by simp [W₃, noise, hlt])
      exact hind.integrable_bilin hW2_int hW3_int (innerSL ℝ)
    · simp [W₃, noise, hlt]
  have hinner_sum : (fun ω ↦ 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ) =
      fun ω ↦ 2 * (⟪W₁ ω, W₃ ω⟫_ℝ + ⟪W₂ ω, W₃ ω⟫_ℝ) := by
    ext ω; rw [inner_add_left]
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ) P := by
    rw [hinner_sum]
    exact (hW13_int.add hW23_int).const_mul 2
  have hinner_eq : ∫ ω, 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ ∂P = 0 := by
    rw [hinner_sum, integral_const_mul, integral_add hW13_int hW23_int, hcross1, hcross2,
      add_zero, mul_zero]
  have hpw12 : ∀ ω, ‖W₁ ω + W₂ ω‖ ^ 2 ≤
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2) +
        (1 + ΔT) * (L_G ^ 2 * ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖ ^ 2) :=
    fun ω ↦ pow_norm_add_sq_le_one_inv (W₁ ω) (W₂ ω) hΔT
      (hDefect.norm_defect_sub_le (u n) (spararealIter G F u₀ ξ k n ω))
      (hLipG.norm_sub_le (u n) (spararealIter G F u₀ ξ (k + 1) n ω))
  have hint_t1 : Integrable (fun ω ↦ (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
      ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2)) P := (hInt_prev.const_mul _).const_mul _
  have hint_t2 : Integrable (fun ω ↦ (1 + ΔT) * (L_G ^ 2 *
      ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖ ^ 2)) P := (hInt_curr.const_mul _).const_mul _
  have hW3_int_sq' : Integrable (fun ω ↦ ‖W₃ ω‖ ^ 2) P := by
    simpa [W₃] using hnoise_int_sq
  have hmono12 : (∫ ω, ‖W₁ ω + W₂ ω‖ ^ 2 ∂P) ≤
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * mse P u (spararealIter G F u₀ ξ) k n) +
        (1 + ΔT) * (L_G ^ 2 * mse P u (spararealIter G F u₀ ξ) (k + 1) n) := by
    calc
      ∫ ω, ‖W₁ ω + W₂ ω‖ ^ 2 ∂P ≤
          ∫ ω, (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
              ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2) +
            (1 + ΔT) * (L_G ^ 2 * ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖ ^ 2) ∂P :=
        integral_mono hW12_int_sq (hint_t1.add hint_t2) hpw12
      _ = (∫ ω, (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
              ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2) ∂P) +
            ∫ ω, (1 + ΔT) * (L_G ^ 2 * ‖u n - spararealIter G F u₀ ξ (k + 1) n ω‖ ^ 2) ∂P :=
        integral_add hint_t1 hint_t2
      _ = (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * mse P u (spararealIter G F u₀ ξ) k n) +
            (1 + ΔT) * (L_G ^ 2 * mse P u (spararealIter G F u₀ ξ) (k + 1) n) := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          ← mse_def, ← mse_def]
  have h12_sum : Integrable (fun ω ↦ ‖W₁ ω + W₂ ω‖ ^ 2 + 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ) P :=
    hW12_int_sq.add hinner_int
  calc
    mse P u (spararealIter G F u₀ ξ) (k + 1) (n + 1) =
        ∫ ω, (‖W₁ ω + W₂ ω‖ ^ 2 + 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ) + ‖W₃ ω‖ ^ 2 ∂P := by
      rw [mse_def, hid_eq]
    _ = (∫ ω, ‖W₁ ω + W₂ ω‖ ^ 2 ∂P) + (∫ ω, 2 * ⟪W₁ ω + W₂ ω, W₃ ω⟫_ℝ ∂P) +
          ∫ ω, ‖W₃ ω‖ ^ 2 ∂P := by
      rw [integral_add h12_sum hW3_int_sq', integral_add hW12_int_sq hinner_int]
    _ ≤ spararealInnerConstA C₁ ΔT p * mse P u (spararealIter G F u₀ ξ) k n +
          spararealInnerConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) (k + 1) n +
          spararealInnerConstLambda C₂ ΔT q := by
      rw [hinner_eq, add_zero, spararealInnerConstA_def, spararealInnerConstB_def]
      linarith

private lemma mse_spararealIter_one_succ_inner_le {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (ξ : ℕ → ℕ → Ω → E) {m : ℕ} (hm : m < N) :
    mse P u (spararealIter G F u₀ ξ) 1 (m + 1) ≤
      spararealInnerConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 +
        spararealInnerConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) 1 m := by
  have hint0 : Integrable (fun ω ↦ ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2) P := by
    have hc : (fun ω ↦ ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2) =
        fun _ ↦ ‖u m - seqTraj (fun _ ↦ G) u₀ m‖ ^ 2 := by
      ext ω; rw [spararealIter_zero_iter]
    rw [hc]; exact integrable_const _
  have hint1 : Integrable (fun ω ↦ ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2) P := by
    have hc : (fun ω ↦ ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2) =
        fun _ ↦ ‖u m - classicParareal G F u₀ 1 m‖ ^ 2 := by
      ext ω; rw [spararealIter_one_iter]
    rw [hc]; exact integrable_const _
  have hint1' : Integrable (fun ω ↦ ‖u (m + 1) - spararealIter G F u₀ ξ 1 (m + 1) ω‖ ^ 2) P := by
    have hc : (fun ω ↦ ‖u (m + 1) - spararealIter G F u₀ ξ 1 (m + 1) ω‖ ^ 2) =
        fun _ ↦ ‖u (m + 1) - classicParareal G F u₀ 1 (m + 1)‖ ^ 2 := by
      ext ω; rw [spararealIter_one_iter]
    rw [hc]; exact integrable_const _
  have hΔT := hDefect.step_pos
  have hpw12 : ∀ ω, ‖u (m + 1) - spararealIter G F u₀ ξ 1 (m + 1) ω‖ ^ 2 ≤
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
          ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2) +
        (1 + ΔT) * (L_G ^ 2 * ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2) := by
    intro ω
    have hid : u (m + 1) - spararealIter G F u₀ ξ 1 (m + 1) ω =
        ((F (u m) - G (u m)) - (F (spararealIter G F u₀ ξ 0 m ω) -
          G (spararealIter G F u₀ ξ 0 m ω))) +
        (G (u m) - G (spararealIter G F u₀ ξ 1 m ω)) := by
      rw [hu.succ hm, spararealIter_one_succ_slice]
      abel
    rw [hid]
    exact pow_norm_add_sq_le_one_inv _ _ hΔT
      (hDefect.norm_defect_sub_le (u m) (spararealIter G F u₀ ξ 0 m ω))
      (hLipG.norm_sub_le (u m) (spararealIter G F u₀ ξ 1 m ω))
  have ht1_int : Integrable (fun ω ↦ (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
      ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2)) P := (hint0.const_mul _).const_mul _
  have ht2_int : Integrable (fun ω ↦ (1 + ΔT) * (L_G ^ 2 *
      ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2)) P := (hint1.const_mul _).const_mul _
  have hmono : mse P u (spararealIter G F u₀ ξ) 1 (m + 1) ≤
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * mse P u (spararealIter G F u₀ ξ) 0 m) +
        (1 + ΔT) * (L_G ^ 2 * mse P u (spararealIter G F u₀ ξ) 1 m) := by
    rw [mse_def, mse_def, mse_def]
    calc
      ∫ ω, ‖u (m + 1) - spararealIter G F u₀ ξ 1 (m + 1) ω‖ ^ 2 ∂P ≤
          ∫ ω, (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
              ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2) +
            (1 + ΔT) * (L_G ^ 2 * ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2) ∂P :=
        integral_mono hint1' (ht1_int.add ht2_int) hpw12
      _ = (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
            ∫ ω, ‖u m - spararealIter G F u₀ ξ 0 m ω‖ ^ 2 ∂P) +
          (1 + ΔT) * (L_G ^ 2 * ∫ ω, ‖u m - spararealIter G F u₀ ξ 1 m ω‖ ^ 2 ∂P) := by
        rw [integral_add ht1_int ht2_int, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
  have h0_le : mse P u (spararealIter G F u₀ ξ) 0 m ≤
      maxMse P u (spararealIter G F u₀ ξ) N 0 := by
    cases m with
    | zero =>
      rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ le_rfl (Nat.zero_le N)]
      exact maxMse_nonneg P u _ N 0
    | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm.le 0
  have h1d_nn : 0 ≤ (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2)) := by positivity
  rw [spararealInnerConstA_def, spararealInnerConstB_def]
  have hstep1 : (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * mse P u (spararealIter G F u₀ ξ) 0 m) ≤
      C₁ ^ 2 * ΔT ^ (2 * p + 2) * (1 + ΔT⁻¹) * maxMse P u (spararealIter G F u₀ ξ) N 0 := by
    calc
      (1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * mse P u (spararealIter G F u₀ ξ) 0 m) =
          ((1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2))) * mse P u (spararealIter G F u₀ ξ) 0 m := by
        ring
      _ ≤ ((1 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2))) * maxMse P u (spararealIter G F u₀ ξ) N 0 :=
        mul_le_mul_of_nonneg_left h0_le h1d_nn
      _ = _ := by ring
  linarith

/-- Sharpened superlinear bound with $A', B', \Lambda'$, and $D' = A' \hat{e}^0$ when the
perturbations are centered and mutually independent in a separable real inner product space. -/
theorem superlinear_bound_centered_inner {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hξ_meas : ∀ j m, Measurable (ξ j m))
    (hCentered : ∀ j m, 1 ≤ j → j ≤ m → ∫ ω, ξ j m ω ∂P = 0)
    (hIndep : ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) k n ≤
      (spararealInnerConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0) *
          spararealInnerConstA C₁ ΔT p ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealInnerConstB L_G ΔT ^ ℓ) +
        spararealInnerConstLambda C₂ ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealInnerConstA C₁ ΔT p ^ j * spararealInnerConstB L_G ΔT ^ ℓ := by
  have he0 : ∀ j, 1 ≤ j → mse P u (spararealIter G F u₀ ξ) j 0 ≤ 0 := by
    intro j _
    rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le j) (Nat.zero_le N)]
  exact double_rec_le_paper_sum
    (spararealInnerConstA_nonneg C₁ hDefect.step_pos p)
    (spararealInnerConstB_nonneg L_G hDefect.step_pos.le)
    he0
    (fun m hm ↦ mse_spararealIter_one_succ_inner_le hu₀ hu hDefect hLipG ξ hm)
    (fun j hj m hm ↦ mse_spararealIter_succ_succ_centered_inner_le
      hu hDefect hLipG hMom hr₂ hξ_meas hCentered hIndep hj hm)
    hk hkn hn

/-- Sharpened linear bound with $A', B', \Lambda'$ whenever $B' < 1$ and the perturbations are
centered and mutually independent in a separable real inner product space. -/
theorem linear_bound_centered_inner {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hξ_meas : ∀ j m, Measurable (ξ j m))
    (hCentered : ∀ j m, 1 ≤ j → j ≤ m → ∫ ω, ξ j m ω ∂P = 0)
    (hIndep : ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hB' : spararealInnerConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealIter G F u₀ ξ) N k ≤
      maxMse P u (spararealIter G F u₀ ξ) N 1 *
          (spararealInnerConstA C₁ ΔT p / (1 - spararealInnerConstB L_G ΔT)) ^ (k - 1) +
        (spararealInnerConstLambda C₂ ΔT q / (1 - spararealInnerConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealInnerConstA C₁ ΔT p / (1 - spararealInnerConstB L_G ΔT)) ^ j := by
  have hB'_pos : 0 < 1 - spararealInnerConstB L_G ΔT := sub_pos.mpr hB'
  have ha : 0 ≤ spararealInnerConstA C₁ ΔT p / (1 - spararealInnerConstB L_G ΔT) :=
    div_nonneg (spararealInnerConstA_nonneg C₁ hDefect.step_pos p) hB'_pos.le
  refine affine_rec_le ha (fun j hj _ ↦ ?_) hk le_rfl
  by_cases hN : 1 ≤ N
  · have hsup : maxMse P u (spararealIter G F u₀ ξ) N (j + 1) ≤
        spararealInnerConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N j +
          spararealInnerConstB L_G ΔT * maxMse P u (spararealIter G F u₀ ξ) N (j + 1) +
          spararealInnerConstLambda C₂ ΔT q := by
      rw [maxMse_le_iff P u _ hN (j + 1)]
      intro n hn1 hnN
      cases n with
      | zero => omega
      | succ m =>
        have hm_lt : m < N := hnN
        have hrec := mse_spararealIter_succ_succ_centered_inner_le (P := P) (u₀ := u₀)
          hu hDefect hLipG hMom hr₂ hξ_meas hCentered hIndep hj hm_lt
        have hj_bound : mse P u (spararealIter G F u₀ ξ) j m ≤
            maxMse P u (spararealIter G F u₀ ξ) N j := by
          cases m with
          | zero =>
            rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le j) (Nat.zero_le N)]
            exact maxMse_nonneg P u _ N j
          | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm_lt.le j
        have hj1_bound : mse P u (spararealIter G F u₀ ξ) (j + 1) m ≤
            maxMse P u (spararealIter G F u₀ ξ) N (j + 1) := by
          cases m with
          | zero =>
            rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le _) (Nat.zero_le N)]
            exact maxMse_nonneg P u _ N (j + 1)
          | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm_lt.le (j + 1)
        have hA_nn := spararealInnerConstA_nonneg C₁ hDefect.step_pos p
        have hB_nn := spararealInnerConstB_nonneg L_G hDefect.step_pos.le
        exact hrec.trans (by gcongr)
    have hmul : (1 - spararealInnerConstB L_G ΔT) *
          maxMse P u (spararealIter G F u₀ ξ) N (j + 1) ≤
        spararealInnerConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N j +
          spararealInnerConstLambda C₂ ΔT q := by
      linarith
    have hdiv : maxMse P u (spararealIter G F u₀ ξ) N (j + 1) ≤
        (spararealInnerConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N j +
          spararealInnerConstLambda C₂ ΔT q) / (1 - spararealInnerConstB L_G ΔT) :=
      (le_div_iff₀' hB'_pos).mpr hmul
    refine hdiv.trans_eq ?_
    ring
  · simp only [Nat.not_le, Nat.lt_one_iff] at hN
    subst hN
    have hLam_nn := spararealInnerConstLambda_nonneg C₂ hDefect.step_pos q
    rw [maxMse_zero, maxMse_zero, mul_zero, zero_add]
    exact div_nonneg hLam_nn hB'_pos.le

end CenteredInnerProductRefinement

/-! ### 3. Moment-Order Counterexample and Joint-Hypothesis Witness -/

section CounterexampleAndWitness

private lemma integrable_uniformMeasure_unit_inv_sqrt :
    Integrable (fun x : ℝ ↦ |1 / Real.sqrt x|) (TauCeti.Probability.uniformMeasure 0 1) := by
  have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : IntegrableOn (fun x : ℝ ↦ 1 / Real.sqrt x) (Set.Ioc 0 1) volume := by
    refine hi.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    simp only [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le]
  exact (TauCeti.Probability.integrable_uniformMeasure h1).abs

private lemma integral_uniformMeasure_unit_inv_sqrt_eq_two :
    ∫ x : ℝ, |1 / Real.sqrt x| ∂TauCeti.Probability.uniformMeasure 0 1 = 2 := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |1 / Real.sqrt x| = x ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hx.1)),
      Real.sqrt_eq_rpow, one_div (x ^ (1 / 2 : ℝ)), ← Real.rpow_neg hx.1.le]
  have heq : (∫ x in (0 : ℝ)..1, |1 / Real.sqrt x|) = ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact hcongr x hx)
  rw [heq, _root_.integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Heavy-tailed `rMax = 1` counterexample for `HasBoundedMoments`: allowing `rMax = 1` admits
integrable perturbations (`ω ↦ 1 / √(ω 0)` under `unitUniformPiMeasure 1`, which has finite $L^1$
norm $2$ and thus satisfies `HasBoundedMoments ... 2 1 0 1`) whose $L^2$ norm diverges (the
integral of $(x^{-1/2})^2 = 1/x$ on $(0, 1]$ is infinite). -/
theorem exists_counterexample_stateIndep_rMax_one :
    ∃ (ξ : ℕ → ℕ → (Fin 1 → ℝ) → ℝ) (C₂ ΔT q : ℝ) (rMax : ℕ∞),
      HasBoundedMoments (unitUniformPiMeasure 1) ξ C₂ ΔT q rMax ∧
      ¬ Integrable (fun ω : Fin 1 → ℝ ↦ ‖ξ 1 2 ω‖ ^ 2) (unitUniformPiMeasure 1) := by
  let f : ℝ → ℝ := fun x ↦ 1 / Real.sqrt x
  let ξ : ℕ → ℕ → (Fin 1 → ℝ) → ℝ := fun _ _ ω ↦ f (ω 0)
  have hf_meas : Measurable f := by fun_prop
  have hm0 : MeasurePreserving (fun ω : Fin 1 → ℝ ↦ ω 0) (unitUniformPiMeasure 1)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [unitUniformPiMeasure_def]
    exact MeasureTheory.measurePreserving_eval _ 0
  have hint_abs : Integrable (fun ω : Fin 1 → ℝ ↦ |ξ 1 2 ω|) (unitUniformPiMeasure 1) :=
    (hm0.integrable_comp_of_integrable integrable_uniformMeasure_unit_inv_sqrt).congr
      (ae_of_all _ fun _ ↦ rfl)
  refine ⟨ξ, 2, 1, 0, 1, ?_, ?_⟩
  · refine ⟨by norm_num, zero_lt_one, le_rfl,
        fun _ _ ↦ (hf_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable,
        fun k n r _ _ hr hr1 ↦ ?_⟩
    have hr_eq : r = 1 := by
      have : (r : ℕ∞) ≤ (1 : ℕ∞) := hr1
      have : r ≤ 1 := by exact_mod_cast this
      omega
    subst hr_eq
    simp only [Real.norm_eq_abs, pow_one, Real.one_rpow, mul_one]
    refine ⟨hint_abs, ?_⟩
    have hmap := integral_map (μ := unitUniformPiMeasure 1)
      (φ := fun ω : Fin 1 → ℝ ↦ ω 0) (f := fun x : ℝ ↦ |f x|)
      (measurable_pi_apply 0).aemeasurable
      (hm0.map_eq ▸ integrable_uniformMeasure_unit_inv_sqrt.aestronglyMeasurable)
    rw [hm0.map_eq] at hmap
    calc
      ∫ ω : Fin 1 → ℝ, |ξ k n ω| ∂unitUniformPiMeasure 1 =
          ∫ x : ℝ, |f x| ∂TauCeti.Probability.uniformMeasure 0 1 := hmap.symm
      _ ≤ 2 := le_of_eq integral_uniformMeasure_unit_inv_sqrt_eq_two
  · intro hsq
    have hfm : AEStronglyMeasurable (fun x : ℝ ↦ (f x) ^ 2)
        (TauCeti.Probability.uniformMeasure 0 1) :=
      (by fun_prop : Measurable (fun x : ℝ ↦ (f x) ^ 2)).aestronglyMeasurable
    have hint1 : Integrable (fun x : ℝ ↦ (f x) ^ 2) (TauCeti.Probability.uniformMeasure 0 1) :=
      (hm0.integrable_comp hfm).mp (hsq.congr (ae_of_all _ fun ω ↦ by simp [ξ, sq_abs]))
    have hnot : ¬ IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
      rw [intervalIntegrable_inv_iff, Set.uIcc_of_le zero_le_one]
      norm_num
    apply hnot
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hIoc : IntegrableOn (fun x : ℝ ↦ (f x) ^ 2) (Set.Ioc 0 1) volume := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
        one_smul] at hint1
      exact hint1
    refine hIoc.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    simp only [f, one_div, inv_pow, Real.sq_sqrt hx.1.le]

/-- **Active joint-hypothesis witness** for state-independent SParareal (`superlinear_bound` and
`linear_bound`): explicit nontrivial carrier `ℝ`, `G x = (1/4) * x`, `F x = (1/2) * x`, `u₀ = 1`,
`N = 3`, `ΔT = 1`, `p = 1`, `C₁ = 1/4`, `L_G = 1/4`, `B = 3/16 < 1`, constant small noise
`ξ _ _ _ = 1/4` satisfying `HasBoundedMoments ... (1/4) 1 0 ⊤`, realizing every hypothesis of
`superlinear_bound` and `linear_bound` simultaneously and producing strictly positive `mse` at
`k = 2, n = 3`. -/
theorem exists_witness_stateIndependent :
    ∃ (G F : ℝ → ℝ) (u₀ : ℝ) (N : ℕ) (u : ℕ → ℝ)
      (ξ : ℕ → ℕ → (Fin 1 → ℝ) → ℝ) (C₁ L_G C₂ ΔT q : ℝ) (p : ℕ) (rMax : ℕ∞),
      1 ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧
      HasPropagatorLipschitz G L_G ∧
      HasBoundedMoments (unitUniformPiMeasure 1) ξ C₂ ΔT q rMax ∧
      (2 : ℕ∞) ≤ rMax ∧
      spararealConstB L_G ΔT < 1 ∧
      0 < mse (unitUniformPiMeasure 1) u (spararealIter G F u₀ ξ) 2 3 := by
  let G : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x
  let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let u : ℕ → ℝ := seqTraj (fun _ ↦ F) 1
  let ξ : ℕ → ℕ → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 1 / 4
  refine ⟨G, F, 1, 3, u, ξ, 1 / 4, 1 / 4, 1 / 4, 1, 0, 1, 2, ?_⟩
  refine ⟨by decide, rfl, isExactFlowOn_seqTraj F 1 3, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · refine ⟨by norm_num, zero_lt_one, le_rfl, fun x y ↦ ?_⟩
    simp only [G, F, Real.norm_eq_abs, one_pow, mul_one]
    have heq : |(1 / 2 * x - 1 / 4 * x) - (1 / 2 * y - 1 / 4 * y)| = (1 / 4 : ℝ) * |x - y| := by
      rw [show (1 / 2 * x - 1 / 4 * x) - (1 / 2 * y - 1 / 4 * y) = (1 / 4 : ℝ) * (x - y) by ring,
        abs_mul, abs_of_pos (by norm_num)]
    exact heq.le
  · refine ⟨by norm_num, fun x y ↦ ?_⟩
    simp only [G, Real.norm_eq_abs]
    rw [show 1 / 4 * x - 1 / 4 * y = (1 / 4 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num)]
  · refine ⟨by norm_num, zero_lt_one, le_rfl, fun _ _ ↦ aestronglyMeasurable_const,
        fun _ _ r _ _ _ _ ↦ ?_⟩
    refine ⟨integrable_const (‖(1 / 4 : ℝ)‖ ^ r), ?_⟩
    simp only [ξ, Real.norm_eq_abs, integral_const, probReal_univ, one_smul, Real.one_rpow,
      mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), le_rfl]
  · rw [spararealConstB_def]
    norm_num
  · rw [mse_def]
    have hconst : ∀ ω : Fin 1 → ℝ, u 3 - spararealIter G F 1 ξ 2 3 ω = -(15 / 64 : ℝ) := fun ω ↦ by
      have hu1 : u 1 = 1 / 2 := by simp only [u, seqTraj_succ, seqTraj_zero, F]; norm_num
      have hu2 : u 2 = 1 / 4 := by rw [show u 2 = F (u 1) from rfl, hu1]; norm_num [F]
      have hu3 : u 3 = 1 / 8 := by rw [show u 3 = F (u 2) from rfl, hu2]; norm_num [F]
      have hU22 : spararealIter G F 1 ξ 2 2 ω = u 2 :=
        spararealIter_eq_seqTraj_of_le G F 1 ξ (by decide : 2 ≤ 2) ω
      have hU01 : spararealIter G F 1 ξ 0 1 ω = 1 / 4 := by
        rw [spararealIter_zero_iter, seqTraj_succ, seqTraj_zero]; norm_num [G]
      have hU11 : spararealIter G F 1 ξ 1 1 ω = 1 / 2 := by
        rw [spararealIter_eq_seqTraj_of_le G F 1 ξ (by decide : 1 ≤ 1) ω]; exact hu1
      have hU12 : spararealIter G F 1 ξ 1 2 ω = 3 / 16 := by
        rw [spararealIter_one_succ_slice G F 1 ξ 1 ω, hU11, hU01]; norm_num [F, G]
      have hU23 : spararealIter G F 1 ξ 2 3 ω = 23 / 64 := by
        rw [spararealIter_succ_iter_succ_slice G F 1 ξ (by decide : 1 ≤ 1) 2 ω, hU22, hu2, hU12]
        simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte, ξ, F, G]; norm_num
      rw [hu3, hU23]; norm_num
    simp only [hconst, Real.norm_eq_abs, abs_neg, integral_const, probReal_univ, one_smul]
    norm_num

/-- Active joint-hypothesis realizability witness for `superlinear_bound_centered_inner` and
`linear_bound_centered_inner` on `ℝ` with independent centered uniform perturbations. -/
theorem exists_witness_centered_inner :
    ∃ (P : Measure (ℕ × ℕ → ℝ)) (G F : ℝ → ℝ) (u₀ : ℝ) (N : ℕ) (u : ℕ → ℝ)
      (ξ : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ) (C₁ L_G C₂ ΔT q : ℝ) (p : ℕ) (rMax : ℕ∞),
      IsProbabilityMeasure P ∧ 1 ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧ HasPropagatorLipschitz G L_G ∧
      HasBoundedMoments P ξ C₂ ΔT q rMax ∧ (2 : ℕ∞) ≤ rMax ∧
      (∀ j m, Measurable (ξ j m)) ∧ (∀ j m, 1 ≤ j → j ≤ m → ∫ ω, ξ j m ω ∂P = 0) ∧
      ProbabilityTheory.iIndepFun (fun idx : ℕ × ℕ ↦ ξ idx.1 idx.2) P ∧
      spararealInnerConstB L_G ΔT < 1 ∧ (∃ ω₁ ω₂, ξ 1 2 ω₁ ≠ ξ 1 2 ω₂) ∧
      0 < mse P u (spararealIter G F u₀ ξ) 2 3 := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ ↦ μ
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (2 * x - 1)
  have hg_cont : Continuous g := by fun_prop
  have hg_meas : Measurable g := hg_cont.measurable
  let G : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x
  let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let u : ℕ → ℝ := seqTraj (fun _ ↦ F) 1
  let ξ : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun j m ω ↦ g (ω (j, m))
  have hmp : ∀ idx : ℕ × ℕ, MeasurePreserving (fun ω : ℕ × ℕ → ℝ ↦ ω idx) P μ := fun idx ↦
    _root_.measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) idx
  have hbd : ∀ j m, ∀ᵐ ω ∂P, ‖ξ j m ω‖ ≤ 1 / 4 := fun j m ↦ by
    have hae : ∀ᵐ ω ∂P, ω (j, m) ∈ Set.Ioc (0 : ℝ) 1 := (hmp (j, m)).quasiMeasurePreserving.ae (by
      rw [ae_iff, TauCeti.Probability.uniformMeasure_apply,
        show {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Ioc (0 : ℝ) 1 = ∅ by ext x; simp]; simp)
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_le]; constructor <;> dsimp [ξ, g] <;> linarith [hω.1, hω.2]
  have hmean : ∀ j m, ∫ ω, ξ j m ω ∂P = 0 := fun j m ↦ by
    rw [show (∫ ω, ξ j m ω ∂P) = ∫ x, g x ∂μ by
        rw [← (hmp (j, m)).map_eq,
          integral_map (measurable_pi_apply (j, m)).aemeasurable hg_meas.aestronglyMeasurable],
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (1 / 4 : ℝ) * (t ^ 2 - t))
        (fun x _ ↦ (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).const_mul _).congr_deriv
          (by dsimp [g]; ring)) (hg_cont.intervalIntegrable 0 1)]
    norm_num
  have hξ_meas : ∀ j m, Measurable (ξ j m) := fun j m ↦ hg_meas.comp (measurable_pi_apply (j, m))
  refine ⟨P, G, F, 1, 3, u, ξ, 1 / 4, 1 / 4, 1 / 4, 1, 0, 1, 2, inferInstance, by decide, rfl,
    isExactFlowOn_seqTraj F 1 3, ?_, ?_, ?_, le_rfl, hξ_meas, fun j m _ _ ↦ hmean j m, ?_, ?_,
    ⟨fun _ ↦ 0, fun _ ↦ 1, by dsimp [ξ, g]; norm_num⟩, ?_⟩
  · refine ⟨by norm_num, zero_lt_one, le_rfl, fun x y ↦ ?_⟩
    simp only [G, F, Real.norm_eq_abs, one_pow, mul_one]
    rw [show (1 / 2 * x - 1 / 4 * x) - (1 / 2 * y - 1 / 4 * y) = (1 / 4 : ℝ) * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  · refine ⟨by norm_num, fun x y ↦ ?_⟩
    simp only [G, Real.norm_eq_abs]
    rw [show 1 / 4 * x - 1 / 4 * y = (1 / 4 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num)]
  · refine ⟨by norm_num, zero_lt_one, le_rfl, fun j m ↦ (hξ_meas j m).aestronglyMeasurable,
        fun j m r _ _ _ _ ↦ ?_⟩
    have hpow : ∀ᵐ ω ∂P, ‖ξ j m ω‖ ^ r ≤ (1 / 4 : ℝ) ^ r := by
      filter_upwards [hbd j m] with ω hω; exact pow_le_pow_left₀ (norm_nonneg _) hω r
    have hint : Integrable (fun ω ↦ ‖ξ j m ω‖ ^ r) P :=
      (integrable_const _).mono' ((hξ_meas j m).norm.pow_const r).aestronglyMeasurable
        (by filter_upwards [hpow] with ω hω
            rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)])
    exact ⟨hint, (integral_mono_ae hint (integrable_const _) hpow).trans_eq (by simp)⟩
  · exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ μ) (X := fun _ ↦ g)
      (fun _ ↦ hg_meas)
  · rw [spararealInnerConstB_def]; norm_num
  · rw [mse_def]
    have hdiff : ∀ ω, u 3 - spararealIter G F 1 ξ 2 3 ω = (1 / 64 : ℝ) - ξ 1 2 ω := fun ω ↦ by
      have hu1 : u 1 = 1 / 2 := by simp only [u, seqTraj_succ, seqTraj_zero, F]; norm_num
      have hu2 : u 2 = 1 / 4 := by rw [show u 2 = F (u 1) from rfl, hu1]; norm_num [F]
      have hu3 : u 3 = 1 / 8 := by rw [show u 3 = F (u 2) from rfl, hu2]; norm_num [F]
      have hU22 : spararealIter G F 1 ξ 2 2 ω = u 2 :=
        spararealIter_eq_seqTraj_of_le G F 1 ξ (by decide : 2 ≤ 2) ω
      have hU01 : spararealIter G F 1 ξ 0 1 ω = 1 / 4 := by
        rw [spararealIter_zero_iter, seqTraj_succ, seqTraj_zero]; norm_num [G]
      have hU11 : spararealIter G F 1 ξ 1 1 ω = 1 / 2 := by
        rw [spararealIter_eq_seqTraj_of_le G F 1 ξ (by decide : 1 ≤ 1) ω]; exact hu1
      have hU12 : spararealIter G F 1 ξ 1 2 ω = 3 / 16 := by
        rw [spararealIter_one_succ_slice G F 1 ξ 1 ω, hU11, hU01]; norm_num [F, G]
      have hU23 : spararealIter G F 1 ξ 2 3 ω = 7 / 64 + ξ 1 2 ω := by
        rw [spararealIter_succ_iter_succ_slice G F 1 ξ (by decide : 1 ≤ 1) 2 ω, hU22, hu2, hU12]
        simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte, F, G]; ring
      rw [hu3, hU23]; ring
    have hξ1 : Integrable (ξ 1 2) P :=
      (integrable_const _).mono' (hξ_meas 1 2).aestronglyMeasurable (hbd 1 2)
    have hξ2 : Integrable (fun ω ↦ (ξ 1 2 ω) ^ 2) P :=
      (integrable_const ((1 / 4 : ℝ) ^ 2)).mono' ((hξ_meas 1 2).pow_const 2).aestronglyMeasurable
        (by filter_upwards [hbd 1 2] with ω hω
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hω) 2)
    have h12 : Integrable (fun ω ↦ (1 / 64 : ℝ) ^ 2 + (-(1 / 32 : ℝ)) * ξ 1 2 ω) P :=
      (integrable_const _).add (hξ1.const_mul _)
    have hexp : (fun ω ↦ ‖u 3 - spararealIter G F 1 ξ 2 3 ω‖ ^ 2) =
        fun ω ↦ ((1 / 64 : ℝ) ^ 2 + (-(1 / 32 : ℝ)) * ξ 1 2 ω) + (ξ 1 2 ω) ^ 2 :=
      funext fun ω ↦ by rw [hdiff ω, Real.norm_eq_abs, sq_abs]; ring
    rw [hexp, integral_add h12 hξ2, integral_add (integrable_const _) (hξ1.const_mul _),
      integral_const_mul, hmean 1 2]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (ξ 1 2 ω),
      show (0 : ℝ) < (1 / 64 : ℝ) ^ 2 by norm_num]

end CounterexampleAndWitness

end Papers.arxiv_2211_05496

end
