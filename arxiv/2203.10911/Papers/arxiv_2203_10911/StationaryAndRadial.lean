module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.PolyharmonicRadial
public import PaperLib.Analysis.Harmonic.RieszKernelDecay
public import Papers.arxiv_2203_10911.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of Positive Solutions and Exterior Riesz–Kernel Decay

This module establishes the positive-solution existence results and the exterior Riesz–kernel
convolution decay estimate for higher-order nonlocal evolution inequalities from
R. Filippucci and M. Ghergu, *Higher order evolution inequalities with nonlinear convolution terms*
(`arXiv:2203.10911`, `Hyperbolic_inequalities.tex`), on genuine
Euclidean space-time carriers `EuclideanSpace ℝ (Fin N) × ℝ`.

## Main declarations

- `Papers.«arxiv-2203.10911».thmain1_existence_even`: global positive `C^∞` weak solutions for
  even time order `k`, `1 ≤ q`, and any Condition `(A)` radial decreasing potential `K`, satisfying
  `∂_t^{k-1} u(·, 0) < 0` on `ℝ^N`.
- `Papers.«arxiv-2203.10911».lemma_inte`: exterior Riesz–kernel convolution decay on
  `EuclideanSpace ℝ (Fin N)` in both subcritical (`σ < N`) and supercritical (`N < σ`) regimes,
  with a constant independent of `lam ∈ [1, 2]` and `‖x‖ ≥ 1`.
- `Papers.«arxiv-2203.10911».cor1_existence`: global positive `C^∞` stationary weak solutions for
  the parabolic Riesz-kernel inequality (`k = 1`, `K(r) = r ^ (-α)`) in the supercritical range
  `2 * m < N`, `min p q > (N - α) / (N - 2 * m)`, and `p + q > (2 * N - α) / (N - 2 * m)`.
- `Papers.«arxiv-2203.10911».cor2_existence_pos_dt`: global positive `C^∞` weak solutions for the
  hyperbolic Riesz-kernel inequality (`m = 1`, `k = 2`, `K(r) = r ^ (-α)`) when `2 < N`,
  `min p q > (N - α) / (N - 2)`, and `p + q > (2 * N - α) / (N - 2)`, satisfying
  `∂_t u(x, t) > 0` for all `x ∈ ℝ^N` and all `t ≥ 0`.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

- Theorem 1(i) (`\label{thmain1}`, lines 213–220; proof lines 382–427):
  `Papers.«arxiv-2203.10911».thmain1_existence_even`.
- Lemma 3.1 (`\label{inte}`, lines 711–724): `Papers.«arxiv-2203.10911».lemma_inte`.
- Corollary 1(ii) (`\label{cor1}`, lines 257–273): `Papers.«arxiv-2203.10911».cor1_existence`.
- Corollary 2(iii) (`\label{cor2}`, lines 284–304; proof lines 675–821):
  `Papers.«arxiv-2203.10911».cor2_existence_pos_dt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_10911

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Shared Analytical Helpers -/

section Helpers

private lemma nontrivial_euclidean {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h
    simp at h0⟩⟩

private lemma norm_sq_add_const_le_of_dist_le {N : ℕ} {x x₀ z : EuclideanSpace ℝ (Fin N)}
    (hx : dist x x₀ ≤ 1) : 1 + ‖x₀ - z‖ ^ 2 ≤ 3 * (1 + ‖x - z‖ ^ 2) := by
  have htri : ‖x₀ - z‖ ≤ ‖x - z‖ + 1 := by
    calc ‖x₀ - z‖ = ‖(x - z) + (x₀ - x)‖ := by abel_nf
      _ ≤ ‖x - z‖ + ‖x₀ - x‖ := norm_add_le _ _
      _ ≤ ‖x - z‖ + 1 := by
        have h1 : ‖x₀ - x‖ ≤ 1 := by simpa [dist_eq_norm, norm_sub_rev] using hx
        linarith
  nlinarith [norm_nonneg (x₀ - z), norm_nonneg (x - z), sq_nonneg (‖x - z‖ - 1)]

private lemma iteratedDeriv_exp_const_mul (c a : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (c * s) * a) t = c ^ k * Real.exp (c * t) * a := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ Real.exp (c * s) * a) =
        fun s ↦ c ^ k * Real.exp (c * s) * a from funext ih]
    have hd : HasDerivAt (fun s : ℝ ↦ c ^ k * Real.exp (c * s) * a)
        ((c ^ k * (c * Real.exp (c * t))) * a) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id' t).const_mul c).exp
      exact ((h1.const_mul (c ^ k)).mul_const a).congr_deriv (by ring)
    rw [hd.deriv]
    ring

private lemma rpow_neg_half_mul_rpow {a b c : ℝ} (ha : 0 ≤ a) :
    ((a ^ (-b / 2)) ^ c) = a ^ (-(b * c) / 2) := by
  rw [← Real.rpow_mul ha]
  congr 1
  ring

private lemma exp_neg_mul_rpow (a p : ℝ) : (Real.exp a) ^ p = Real.exp (a * p) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]

private lemma exists_subcritical_rpow_exponent {N m : ℕ} (hm : 1 ≤ m) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hαN : α < (N : ℝ))
    (hmN : 2 * (m : ℝ) < (N : ℝ))
    (hmin : ((N : ℝ) - α) / ((N : ℝ) - 2 * m) < min p q)
    (hsum : (2 * (N : ℝ) - α) / ((N : ℝ) - 2 * m) < p + q) :
    ∃ β : ℝ,
      0 < β ∧ β + 2 * (m : ℝ) < (N : ℝ) ∧ (N : ℝ) - α < β * p ∧ β * p ≠ (N : ℝ) ∧
        1 < p + q ∧ (N : ℝ) + 2 * (m : ℝ) - α < β * (p + q - 1) ∧
        β + 2 * (m : ℝ) < α + β * q := by
  have hmN_pos : 0 < (N : ℝ) - 2 * (m : ℝ) := by linarith
  have hmin_pos : 0 < min p q := lt_min hp hq
  have hNα_pos : 0 < (N : ℝ) - α := by linarith
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum_pos : 0 < (N : ℝ) + 2 * (m : ℝ) - α := by linarith
  have hmin_lt : (N : ℝ) - α < min p q * ((N : ℝ) - 2 * (m : ℝ)) :=
    (div_lt_iff₀ hmN_pos).mp hmin
  have hq_lt : (N : ℝ) - α < q * ((N : ℝ) - 2 * (m : ℝ)) :=
    lt_of_lt_of_le hmin_lt (mul_le_mul_of_nonneg_right (min_le_right p q) hmN_pos.le)
  have hsum_lt : 2 * (N : ℝ) - α < (p + q) * ((N : ℝ) - 2 * (m : ℝ)) :=
    (div_lt_iff₀ hmN_pos).mp hsum
  have hsub_lt : (N : ℝ) + 2 * (m : ℝ) - α < (p + q - 1) * ((N : ℝ) - 2 * (m : ℝ)) := by
    linarith
  have hpq1 : 0 < p + q - 1 := by
    by_contra hle
    push Not at hle
    have : (p + q - 1) * ((N : ℝ) - 2 * (m : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hmN_pos.le
    linarith
  set A : ℝ := max (((N : ℝ) - α) / min p q) (((N : ℝ) + 2 * (m : ℝ) - α) / (p + q - 1))
  set B : ℝ := (N : ℝ) - 2 * (m : ℝ)
  have hA_pos : 0 < A := lt_max_of_lt_left (div_pos hNα_pos hmin_pos)
  have hA_lt_B : A < B := max_lt ((div_lt_iff₀' hmin_pos).mpr hmin_lt)
    ((div_lt_iff₀' hpq1).mpr hsub_lt)
  set β₀ : ℝ := (A + B) / 2
  set β : ℝ := if β₀ * p = (N : ℝ) then (A + β₀) / 2 else β₀
  have hAβ : A < β := by
    dsimp [β, β₀]
    split_ifs <;> linarith
  have hβB : β < B := by
    dsimp [β, β₀]
    split_ifs <;> linarith
  have hβ_ne : β * p ≠ (N : ℝ) := by
    dsimp [β]
    split_ifs with heq
    · have hlt : (A + β₀) / 2 < β₀ := by dsimp [β₀]; linarith
      exact ne_of_lt (by rw [← heq]; exact mul_lt_mul_of_pos_right hlt hp)
    · exact heq
  have hβ_min : (N : ℝ) - α < β * min p q :=
    (div_lt_iff₀ hmin_pos).mp (lt_of_le_of_lt (le_max_left _ _) hAβ)
  have hβp : (N : ℝ) - α < β * p :=
    lt_of_lt_of_le hβ_min (mul_le_mul_of_nonneg_left (min_le_left p q) (hA_pos.trans hAβ).le)
  have hβq : (N : ℝ) - α < β * q :=
    lt_of_lt_of_le hβ_min (mul_le_mul_of_nonneg_left (min_le_right p q) (hA_pos.trans hAβ).le)
  have hβ_sum : (N : ℝ) + 2 * (m : ℝ) - α < β * (p + q - 1) :=
    (div_lt_iff₀ hpq1).mp (lt_of_le_of_lt (le_max_right _ _) hAβ)
  have hβq_exp : β + 2 * (m : ℝ) < α + β * q := by
    rcases le_or_gt q 1 with hq1 | hq1
    · have hmul : (1 - q) * β ≤ (1 - q) * B :=
        mul_le_mul_of_nonneg_left hβB.le (by linarith)
      have hB_eq : (1 - q) * B = B - q * B := by ring
      dsimp [B] at hB_eq hmul
      linarith
    · have hq_div1 : (N : ℝ) - α < q * β := by linarith
      have hq_div2 : ((N : ℝ) - α) / q < β := (div_lt_iff₀' hq).mpr hq_div1
      have hq_div3 : ((N : ℝ) - α) / q < B := (div_lt_iff₀' hq).mpr hq_lt
      have hmul : (((N : ℝ) - α) / q) * (q - 1) < β * (q - 1) :=
        mul_lt_mul_of_pos_right hq_div2 (by linarith)
      have hleft : (((N : ℝ) - α) / q) * (q - 1) = ((N : ℝ) - α) - ((N : ℝ) - α) / q := by
        field_simp
      dsimp [B] at hq_div3
      linarith
  exact ⟨β, hA_pos.trans hAβ, by dsimp [B] at hβB; linarith, hβp, hβ_ne, by linarith,
    hβ_sum, hβq_exp⟩

end Helpers

/-! ### 2. Theorem 1(i): Global Positive Solutions for Even Time Order -/

section Theorem1

private lemma thmain1_conv_bound {N : ℕ} (hN : 1 ≤ N) {p γ Kmax : ℝ}
    (hpγ : (N : ℝ) < p * γ) {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) (hKmax_pos : 0 < Kmax)
    (hKmax : ∀ r ≥ 1, K r ≤ Kmax) :
    let f₀_p : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(p * γ) / 2)
    let C₁ : ℝ := (∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1, K ‖z‖) +
      Kmax * ∫ y : EuclideanSpace ℝ (Fin N), f₀_p y
    0 ≤ C₁ ∧
      (∀ x : EuclideanSpace ℝ (Fin N), Integrable (fun z ↦ K ‖z‖ * f₀_p (x - z)) volume) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), ∫ z, K ‖z‖ * f₀_p (x - z) ≤ C₁) ∧
      Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ∫ z, K ‖z‖ * f₀_p (x - z)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclidean hN
  have hpγ_pos : 0 < p * γ := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  let f₀_p : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(p * γ) / 2)
  have hf₀_p_pos : ∀ x, 0 < f₀_p x := fun x ↦ Real.rpow_pos_of_pos (by positivity) _
  have hf₀_p_le_one : ∀ x, f₀_p x ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
      (by linarith)
  have hf₀_p_int : Integrable f₀_p volume := by
    simpa [f₀_p] using integrable_one_add_norm_sq_rpow
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume) (σ := p * γ)
      (by simpa [finrank_euclideanSpace_fin] using hpγ)
  let C₁ : ℝ := (∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1, K ‖z‖) +
    Kmax * ∫ y : EuclideanSpace ℝ (Fin N), f₀_p y
  have hball_nn : 0 ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1, K ‖z‖ := by
    refine setIntegral_nonneg_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))]
      with z hz
    exact hK.nonneg ‖z‖ (norm_pos_iff.mpr hz)
  have hC₁ : 0 ≤ C₁ :=
    add_nonneg hball_nn (mul_nonneg hKmax_pos.le (integral_nonneg fun y ↦ (hf₀_p_pos y).le))
  have hint : ∀ x : EuclideanSpace ℝ (Fin N),
      Integrable (fun z ↦ K ‖z‖ * f₀_p (x - z)) volume := by
    intro x
    have hf_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ f₀_p (x - z)) :=
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
    have hmeas : AEStronglyMeasurable (fun z ↦ K ‖z‖ * f₀_p (x - z)) volume :=
      hK.locallyIntegrable.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 1),
      integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine hK.integrableOn_ball_one.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_of_ae (μ := volume)
        (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N))))] with z hz
      have hK_nn : 0 ≤ K ‖z‖ := hK.nonneg ‖z‖ (norm_pos_iff.mpr hz)
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hf₀_p_pos _).le)]
      exact mul_le_of_le_one_right hK_nn (hf₀_p_le_one _)
    · have htail : IntegrableOn (fun z ↦ Kmax * f₀_p (x - z))
          (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ volume :=
        ((hf₀_p_int.comp_sub_left x).const_mul Kmax).integrableOn
      refine htail.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
      have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right] using hz
      have hK_nn : 0 ≤ K ‖z‖ := hK.nonneg ‖z‖ (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hf₀_p_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hKmax ‖z‖ hz1) (hf₀_p_pos _).le
  have hle : ∀ x : EuclideanSpace ℝ (Fin N), ∫ z, K ‖z‖ * f₀_p (x - z) ≤ C₁ := by
    intro x
    rw [← integral_add_compl
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := 1)) (hint x)]
    refine add_le_add ?_ ?_
    · refine setIntegral_mono_ae (hint x).integrableOn hK.integrableOn_ball_one ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))]
        with z hz
      exact mul_le_of_le_one_right (hK.nonneg ‖z‖ (norm_pos_iff.mpr hz)) (hf₀_p_le_one _)
    · have htail_int : Integrable (fun z ↦ Kmax * f₀_p (x - z)) volume :=
        (hf₀_p_int.comp_sub_left x).const_mul Kmax
      calc ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, K ‖z‖ * f₀_p (x - z)
          ≤ ∫ z in (ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, Kmax * f₀_p (x - z) := by
            refine setIntegral_mono_on (hint x).integrableOn htail_int.integrableOn
              measurableSet_ball.compl fun z hz ↦ ?_
            have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right] using hz
            exact mul_le_mul_of_nonneg_right (hKmax ‖z‖ hz1) (hf₀_p_pos _).le
        _ ≤ ∫ z, Kmax * f₀_p (x - z) :=
            setIntegral_le_integral htail_int (ae_of_all _ fun z ↦
              mul_nonneg hKmax_pos.le (hf₀_p_pos _).le)
        _ = Kmax * ∫ y, f₀_p y := by
            rw [integral_const_mul, integral_sub_left_eq_self f₀_p volume x]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ∫ z, K ‖z‖ * f₀_p (x - z)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ (3 : ℝ) ^ (p * γ / 2) * (K ‖z‖ * f₀_p (x₀ - z))
    refine continuousAt_of_dominated (bound := bound)
      (Eventually.of_forall fun x ↦ (hint x).aestronglyMeasurable)
      ?_ ((hint x₀).const_mul _) ?_
    · filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : _))] with z hz
      have hK_nn : 0 ≤ K ‖z‖ := hK.nonneg ‖z‖ (norm_pos_iff.mpr hz)
      have hsq : 1 + ‖x₀ - z‖ ^ 2 ≤ 3 * (1 + ‖x - z‖ ^ 2) :=
        norm_sq_add_const_le_of_dist_le (mem_closedBall.mp hx)
      have hrpow : (3 * (1 + ‖x - z‖ ^ 2)) ^ (-(p * γ) / 2) ≤ f₀_p (x₀ - z) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hrpow
      have hf_le : f₀_p (x - z) ≤ (3 : ℝ) ^ (p * γ / 2) * f₀_p (x₀ - z) := by
        calc f₀_p (x - z)
            = (3 : ℝ) ^ (p * γ / 2) *
                ((3 : ℝ) ^ (-(p * γ) / 2) * (1 + ‖x - z‖ ^ 2) ^ (-(p * γ) / 2)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num),
                show p * γ / 2 + -(p * γ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
          _ ≤ (3 : ℝ) ^ (p * γ / 2) * f₀_p (x₀ - z) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hf₀_p_pos _).le)]
      calc K ‖z‖ * f₀_p (x - z)
          ≤ K ‖z‖ * ((3 : ℝ) ^ (p * γ / 2) * f₀_p (x₀ - z)) :=
            mul_le_mul_of_nonneg_left hf_le hK_nn
        _ = bound z := by dsimp [bound]; ring
    · refine Eventually.of_forall fun z ↦ Continuous.continuousAt ?_
      exact continuous_const.mul
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  exact ⟨hC₁, hint, hle, hcont⟩

/-- Global positive `C^∞` weak solution for even time order: for `1 ≤ N, m, k`, `Even k`,
`0 < p`, `1 ≤ q`, and any radial decreasing potential `K` satisfying Condition `(A)`, there exists a
strictly positive `u ∈ C^∞(ℝ^N × ℝ)` solving the weak evolution inequality
`∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` with `∂_t^{k-1} u(·, 0) < 0` everywhere on `ℝ^N`. -/
theorem thmain1_existence_even {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hk_even : Even k) {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol m k p q K (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
        ∀ x, iteratedDeriv (k - 1) (fun s ↦ u (x, s)) 0 < 0 := by
  let γ : ℝ := ((N : ℝ) + 1) / p
  have hγ : 0 < γ := by positivity
  have hpγ : (N : ℝ) < p * γ := by
    dsimp [γ]; rw [mul_div_cancel₀ _ hp.ne']; linarith
  obtain ⟨Kmax, hKmax_pos, hKmax⟩ := hK.exists_bddAbove_Ici_one
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(γ / 2))
  let f₀_p : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(p * γ) / 2)
  have hf₀_pos : ∀ x, 0 < f₀ x := fun x ↦ Real.rpow_pos_of_pos (by positivity) _
  have hf₀_le_one : ∀ x, f₀ x ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)
  have hf₀_cd : ContDiff ℝ ∞ f₀ := (contDiff_one_add_norm_sq_rpow (-(γ / 2))).of_le le_top
  have hf₀_cd_top : ContDiff ℝ ⊤ f₀ := contDiff_one_add_norm_sq_rpow (-(γ / 2))
  have hf₀_pow_p : ∀ x, f₀ x ^ p = f₀_p x := fun x ↦ by
    dsimp [f₀, f₀_p]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  obtain ⟨hC₁, hint, hle, hcont⟩ :=
    thmain1_conv_bound hN hpγ hK hKmax_pos hKmax
  set C₁ : ℝ := (∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1, K ‖z‖) +
    Kmax * ∫ y : EuclideanSpace ℝ (Fin N), f₀_p y
  set C₂ : ℝ := ∑ j ∈ Finset.range (m + 1), |polyharmonicRadialCoeff N m j (γ / 2)|
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlap_f₀ : ∀ x, -C₂ * f₀ x ≤ (-1 : ℝ) ^ m * iteratedLaplacian m f₀ x := by
    intro x
    have hexp := iteratedNegLaplacian_one_add_norm_sq_rpow (E := EuclideanSpace ℝ (Fin N)) m
      (γ / 2) x
    rw [finrank_euclideanSpace_fin] at hexp
    change (-1 : ℝ) ^ m * iteratedLaplacian m f₀ x = _ at hexp
    rw [hexp]
    dsimp only [C₂]
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow_pos : 0 < (1 + ‖x‖ ^ 2) ^ (-(γ / 2 + (m : ℝ) + (j : ℝ))) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow_le : (1 + ‖x‖ ^ 2) ^ (-(γ / 2 + (m : ℝ) + (j : ℝ))) ≤ f₀ x := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) ?_
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    calc (-|polyharmonicRadialCoeff N m j (γ / 2)|) * f₀ x
        ≤ (-|polyharmonicRadialCoeff N m j (γ / 2)|) *
            (1 + ‖x‖ ^ 2) ^ (-(γ / 2 + (m : ℝ) + (j : ℝ))) := by
          rw [neg_mul, neg_mul]
          gcongr
      _ ≤ polyharmonicRadialCoeff N m j (γ / 2) *
            (1 + ‖x‖ ^ 2) ^ (-(γ / 2 + (m : ℝ) + (j : ℝ))) :=
          mul_le_mul_of_nonneg_right (neg_abs_le _) hpow_pos.le
  set M : ℝ := C₁ + C₂ + 2
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := zero_lt_one.trans hM1
  have hMk : C₁ + C₂ ≤ M ^ k := by
    have hM_le_pow : M ≤ M ^ k := le_self_pow₀ hM1.le (by omega)
    linarith
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ Real.exp (-M * pt.2) * f₀ pt.1
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦ mul_pos (Real.exp_pos _) (hf₀_pos pt.1)
  have hu_cd : ContDiff ℝ ∞ u :=
    ((contDiff_const.mul contDiff_snd).exp).mul (hf₀_cd.comp contDiff_fst)
  have hconv_eq : ∀ x t,
      radialConv K p u x t = Real.exp (-M * p * t) * ∫ z, K ‖z‖ * f₀_p (x - z) := by
    intro x t
    rw [radialConv_def]
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ K ‖x - y‖ * |u (y, t)| ^ p) =
        fun y ↦ Real.exp (-M * p * t) * (K ‖x - y‖ * f₀_p y) := by
      ext y
      rw [abs_of_pos (hu_pos (y, t))]
      dsimp [u]
      rw [Real.mul_rpow (Real.exp_pos _).le (hf₀_pos y).le, hf₀_pow_p y, exp_neg_mul_rpow]
      ring_nf
    rw [heq, integral_const_mul, ← integral_sub_left_eq_self (fun y ↦ K ‖x - y‖ * f₀_p y) volume x]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sub_sub_cancel])
  have hconv_ae : ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume := by
    refine Eventually.of_forall fun pt ↦ ?_
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) =
        fun y ↦ Real.exp (-M * p * pt.2) * (K ‖pt.1 - y‖ * f₀_p y) := by
      ext y
      rw [abs_of_pos (hu_pos (y, pt.2))]
      dsimp [u]
      rw [Real.mul_rpow (Real.exp_pos _).le (hf₀_pos y).le, hf₀_pow_p y, exp_neg_mul_rpow]
      ring_nf
    rw [heq]
    have hcomp : Integrable (fun y ↦ K ‖pt.1 - y‖ * f₀_p y) volume := by
      simpa [sub_sub_cancel] using (hint pt.1).comp_sub_left pt.1
    exact hcomp.const_mul _
  have hconv_cont : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      radialConv K p u pt.1 pt.2) := by
    have heq : (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ radialConv K p u pt.1 pt.2) =
        fun pt ↦ Real.exp (-M * p * pt.2) * ∫ z, K ‖z‖ * f₀_p (pt.1 - z) :=
      funext fun pt ↦ hconv_eq pt.1 pt.2
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hcont.comp continuous_fst)
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := by
    have hcont_nonlin : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        radialConv K p u pt.1 pt.2 * |u pt| ^ q) :=
      hconv_cont.mul
        ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦ Or.inr (by linarith))
    exact hcont_nonlin.locallyIntegrable.locallyIntegrableOn _
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv K p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : 0 < t := ht
    have hconv_le : radialConv K p u x t ≤ Real.exp (-M * p * t) * C₁ := by
      rw [hconv_eq]
      exact mul_le_mul_of_nonneg_left (hle x) (Real.exp_pos _).le
    have huq_le : |u (x, t)| ^ q ≤ Real.exp (-M * q * t) * f₀ x := by
      rw [abs_of_pos (hu_pos (x, t))]
      dsimp [u]
      rw [Real.mul_rpow (Real.exp_pos _).le (hf₀_pos x).le, exp_neg_mul_rpow]
      have hf_q : f₀ x ^ q ≤ f₀ x :=
        Real.rpow_le_self_of_le_one (hf₀_pos x).le (hf₀_le_one x) hq
      have hexp_eq : -M * t * q = -M * q * t := by ring
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_left hf_q (Real.exp_pos _).le
    have hexp_prod : Real.exp (-M * p * t) * Real.exp (-M * q * t) ≤ Real.exp (-M * t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h_nonneg : 0 ≤ M * (p + q - 1) * t :=
        mul_nonneg (mul_nonneg hM0.le (by linarith)) ht0.le
      linarith
    have hrhs_le : radialConv K p u x t * |u (x, t)| ^ q ≤
        C₁ * Real.exp (-M * t) * f₀ x := by
      calc radialConv K p u x t * |u (x, t)| ^ q
          ≤ (Real.exp (-M * p * t) * C₁) * (Real.exp (-M * q * t) * f₀ x) :=
            mul_le_mul hconv_le huq_le (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
        _ = C₁ * (Real.exp (-M * p * t) * Real.exp (-M * q * t)) * f₀ x := by ring
        _ ≤ C₁ * Real.exp (-M * t) * f₀ x := by
            gcongr
    have hdt : iteratedDeriv k (fun s ↦ u (x, s)) t = M ^ k * Real.exp (-M * t) * f₀ x := by
      dsimp [u]
      rw [iteratedDeriv_exp_const_mul (-M) (f₀ x) k t, hk_even.neg_pow]
    have hlap : (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, t)) x ≥
        -C₂ * Real.exp (-M * t) * f₀ x := by
      have hsmul := (iteratedLaplacian_smul_nhds (m := m) (Real.exp (-M * t))
        ((hf₀_cd_top.of_le le_top).contDiffAt (x := x))).self_of_nhds
      change iteratedLaplacian m (fun y ↦ u (y, t)) x =
        Real.exp (-M * t) * iteratedLaplacian m f₀ x at hsmul
      rw [hsmul]
      calc -C₂ * Real.exp (-M * t) * f₀ x
          = Real.exp (-M * t) * (-C₂ * f₀ x) := by ring
        _ ≤ Real.exp (-M * t) * ((-1 : ℝ) ^ m * iteratedLaplacian m f₀ x) :=
            mul_le_mul_of_nonneg_left (hlap_f₀ x) (Real.exp_pos _).le
        _ = (-1 : ℝ) ^ m * (Real.exp (-M * t) * iteratedLaplacian m f₀ x) := by ring
    linarith [mul_le_mul_of_nonneg_right hMk (mul_nonneg (Real.exp_pos (-M * t)).le (hf₀_pos x).le)]
  refine ⟨u, hu_cd, hu_pos,
    isWeakEvolutionSol_of_classical hN hm hk hp (by linarith) hu_cd hconv_ae hconv_loc hineq,
    fun x ↦ ?_⟩
  have hodd : Odd (k - 1) := by
    obtain ⟨j, rfl⟩ := hk_even
    refine ⟨j - 1, ?_⟩
    omega
  dsimp [u]
  rw [iteratedDeriv_exp_const_mul (-M) (f₀ x) (k - 1) 0, hodd.neg_pow]
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hM0 _)) (hf₀_pos x)

end Theorem1

/-! ### 3. Exterior Riesz–Kernel Convolution Decay -/

section LemmaInte

/-- Uniform exterior Riesz–kernel convolution decay on `EuclideanSpace ℝ (Fin N)` with Lebesgue
measure for `0 < α < N`, `N - α < σ`, `1 ≤ lam ≤ 2`, and `1 ≤ ‖x‖`, covering both the
subcritical (`σ < N`) and supercritical (`N < σ`) regimes with a constant independent of `lam` and
`x`. -/
theorem lemma_inte {N : ℕ} {α σ : ℝ} (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hσ : (N : ℝ) - α < σ) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 →
      ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄, 1 ≤ ‖x‖ →
        (σ < (N : ℝ) →
          ∫ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤
            C * (lam + ‖x‖ ^ 2) ^ (((N : ℝ) - α - σ) / 2)) ∧
        ((N : ℝ) < σ →
          ∫ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤
            C * (lam + ‖x‖ ^ 2) ^ (-α / 2)) := by
  rcases lt_trichotomy σ (N : ℝ) with hlt | heq | hgt
  · obtain ⟨C, hC, h⟩ := exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_lt
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume) hα0
      (by simpa [finrank_euclideanSpace_fin] using hαN)
      (by simpa [finrank_euclideanSpace_fin] using hσ)
      (by simpa [finrank_euclideanSpace_fin] using hlt)
    refine ⟨C, hC, fun lam hlam1 hlam2 x hx ↦ ⟨fun _ ↦ ?_, fun hgt' ↦ absurd (hlt.trans hgt')
      (lt_irrefl _)⟩⟩
    simpa [finrank_euclideanSpace_fin] using h hlam1 hlam2 hx
  · exact ⟨1, one_pos, fun _ _ _ _ _ ↦
      ⟨fun hlt' ↦ absurd (heq ▸ hlt') (lt_irrefl _),
        fun hgt' ↦ absurd (heq ▸ hgt') (lt_irrefl _)⟩⟩
  · obtain ⟨C, hC, h⟩ := exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_gt
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume) hα0
      (by simpa [finrank_euclideanSpace_fin] using hαN)
      (by simpa [finrank_euclideanSpace_fin] using hgt)
    exact ⟨C, hC, fun lam hlam1 hlam2 x hx ↦
      ⟨fun hlt' ↦ absurd (hlt'.trans hgt) (lt_irrefl _), fun _ ↦ h hlam1 hlam2 hx⟩⟩

end LemmaInte

/-! ### 4. Shared Riesz–Convolution Regularity and Decay Bounds -/

section RieszHelpers

private lemma riesz_add_norm_sq_rpow_uniform_bound {N m : ℕ} {p q α β : ℝ}
    (hα0 : 0 < α) (hαN : α < (N : ℝ)) (hβ0 : 0 < β) (hσ0 : (N : ℝ) - α < β * p)
    (hσ_ne : β * p ≠ (N : ℝ)) (hsum : (N : ℝ) + 2 * (m : ℝ) - α ≤ β * (p + q - 1))
    (hq_exp : β + 2 * (m : ℝ) ≤ α + β * q) (hq0 : 0 < q) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 → ∀ x : EuclideanSpace ℝ (Fin N),
      (∫ y : EuclideanSpace ℝ (Fin N),
          ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
        (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2) ≤
        C * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) := by
  obtain ⟨C₁, hC₁, h_in⟩ := exists_norm_le_one_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le
    (E := EuclideanSpace ℝ (Fin N)) (μ := volume) hα0
    (by simpa [finrank_euclideanSpace_fin] using hαN)
    (by simpa [finrank_euclideanSpace_fin] using hσ0)
  obtain ⟨C₂, hC₂, h_out⟩ := lemma_inte (N := N) hα0 hαN hσ0
  set C : ℝ := max (C₁ * (3 : ℝ) ^ ((β + 2 * (m : ℝ)) / 2)) C₂
  have hC : 0 < C := lt_max_of_lt_right hC₂
  refine ⟨C, hC, fun lam hlam1 hlam2 x ↦ ?_⟩
  have hbase_ge1 : 1 ≤ lam + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hbase_pos : 0 < lam + ‖x‖ ^ 2 := by positivity
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1
  · have hint_le : ∫ y : EuclideanSpace ℝ (Fin N),
        ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2) ≤ C₁ := by
      simpa only [neg_div] using h_in lam hlam1 x hx1
    have hx_q_le : (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1 (by linarith [mul_pos hβ0 hq0])
    have hbase_le3 : lam + ‖x‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg x]
    have hrpow_ge : (3 : ℝ) ^ (-(β + 2 * (m : ℝ)) / 2) ≤
        (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le3
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hint_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin N),
        ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2) :=
      integral_nonneg fun y ↦ by positivity
    calc (∫ y : EuclideanSpace ℝ (Fin N),
            ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
          (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2)
        ≤ C₁ * 1 := mul_le_mul hint_le hx_q_le (by positivity) hC₁.le
      _ = (C₁ * (3 : ℝ) ^ ((β + 2 * (m : ℝ)) / 2)) * (3 : ℝ) ^ (-(β + 2 * (m : ℝ)) / 2) := by
          rw [mul_one, mul_assoc, ← Real.rpow_add (by norm_num),
            show (β + 2 * (m : ℝ)) / 2 + -(β + 2 * (m : ℝ)) / 2 = 0 by ring,
            Real.rpow_zero, mul_one]
      _ ≤ C * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
          mul_le_mul (le_max_left _ _) hrpow_ge (by positivity) hC.le
  · rcases lt_or_gt_of_ne hσ_ne with hσ_lt | hσ_gt
    · have hout := (h_out hlam1 hlam2 hx1.le).1 hσ_lt
      have hexp : (((N : ℝ) - α - β * p) / 2) + -(β * q) / 2 =
          ((N : ℝ) - α - β * (p + q)) / 2 := by ring
      have hexp_le : ((N : ℝ) - α - β * (p + q)) / 2 ≤ -(β + 2 * (m : ℝ)) / 2 := by linarith
      calc (∫ y : EuclideanSpace ℝ (Fin N),
              ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
            (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2)
          ≤ (C₂ * (lam + ‖x‖ ^ 2) ^ (((N : ℝ) - α - β * p) / 2)) *
              (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2) :=
            mul_le_mul_of_nonneg_right (by simpa only [neg_div] using hout) (by positivity)
        _ = C₂ * (lam + ‖x‖ ^ 2) ^ (((N : ℝ) - α - β * (p + q)) / 2) := by
            rw [mul_assoc, ← Real.rpow_add hbase_pos, hexp]
        _ ≤ C₂ * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le) hC₂.le
        _ ≤ C * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hout := (h_out hlam1 hlam2 hx1.le).2 hσ_gt
      have hexp : -α / 2 + -(β * q) / 2 = -(α + β * q) / 2 := by ring
      have hexp_le : -(α + β * q) / 2 ≤ -(β + 2 * (m : ℝ)) / 2 := by linarith
      calc (∫ y : EuclideanSpace ℝ (Fin N),
              ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
            (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2)
          ≤ (C₂ * (lam + ‖x‖ ^ 2) ^ (-α / 2)) * (lam + ‖x‖ ^ 2) ^ (-(β * q) / 2) :=
            mul_le_mul_of_nonneg_right (by simpa only [neg_div] using hout) (by positivity)
        _ = C₂ * (lam + ‖x‖ ^ 2) ^ (-(α + β * q) / 2) := by
            rw [mul_assoc, ← Real.rpow_add hbase_pos, hexp]
        _ ≤ C₂ * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le) hC₂.le
        _ ≤ C * (lam + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma rieszConv_integrable_and_continuous {N : ℕ} {p α β M : ℝ}
    (hα0 : 0 < α) (hαN : α < (N : ℝ)) (hσ : (N : ℝ) - α < β * p) (hM : 0 < M)
    {lam : ℝ → ℝ} (hlam_cont : Continuous lam) (hlam_ge : ∀ t, 1 ≤ lam t) :
    let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
    (∀ x t, Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (-α) * |u (y, t)| ^ p) volume) ∧
      (∀ x t, radialConv (fun r ↦ r ^ (-α)) p u x t =
        M ^ p * ∫ y : EuclideanSpace ℝ (Fin N),
          ‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) ∧
      Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2) := by
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by linarith [hlam_ge pt.2, sq_nonneg ‖pt.1‖]) _)
  have hintegrand : ∀ x t (y : EuclideanSpace ℝ (Fin N)),
      ‖x - y‖ ^ (-α) * |u (y, t)| ^ p =
        M ^ p * (‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) := by
    intro x t y
    rw [abs_of_pos (hu_pos (y, t))]
    dsimp [u]
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by linarith [hlam_ge t, sq_nonneg ‖y‖]) _),
      rpow_neg_half_mul_rpow (by linarith [hlam_ge t, sq_nonneg ‖y‖])]
    ring
  have hint_base : ∀ (lam₀ : ℝ), 0 < lam₀ → ∀ x : EuclideanSpace ℝ (Fin N),
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (-α) * (lam₀ + ‖y‖ ^ 2) ^ (-(β * p) / 2)) volume := fun lam₀ hlam₀ x ↦ by
    simpa only [neg_div] using integrable_norm_sub_rpow_mul_add_norm_sq_rpow
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume) hα0
      (by simpa [finrank_euclideanSpace_fin] using hαN)
      (by simpa [finrank_euclideanSpace_fin] using hσ) hlam₀ x
  have hint_u : ∀ x t, Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (-α) * |u (y, t)| ^ p) volume := fun x t ↦ by
    simp_rw [hintegrand]
    exact (hint_base (lam t) (by linarith [hlam_ge t]) x).const_mul _
  have hconv_eq : ∀ x t, radialConv (fun r ↦ r ^ (-α)) p u x t =
      M ^ p * ∫ y : EuclideanSpace ℝ (Fin N),
        ‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2) := fun x t ↦ by
    rw [radialConv_def]
    simp_rw [hintegrand]
    exact integral_const_mul _ _
  have hcont_int : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ∫ y : EuclideanSpace ℝ (Fin N),
        ‖pt.1 - y‖ ^ (-α) * (lam pt.2 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) := by
    have hshift : (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        ∫ y : EuclideanSpace ℝ (Fin N),
          ‖pt.1 - y‖ ^ (-α) * (lam pt.2 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) =
        fun pt ↦ ∫ z : EuclideanSpace ℝ (Fin N),
          ‖z‖ ^ (-α) * (lam pt.2 + ‖pt.1 - z‖ ^ 2) ^ (-(β * p) / 2) := by
      ext ⟨x, t⟩
      rw [← integral_sub_left_eq_self
        (fun y ↦ ‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) volume x]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sub_sub_cancel])
    rw [hshift, continuous_iff_continuousAt]
    rintro ⟨x₀, t₀⟩
    have hβp_pos : 0 < β * p := by linarith
    have hint_shift : ∀ (x : EuclideanSpace ℝ (Fin N)) (lam₀ : ℝ), 0 < lam₀ →
        Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦
          ‖z‖ ^ (-α) * (lam₀ + ‖x - z‖ ^ 2) ^ (-(β * p) / 2)) volume := fun x lam₀ hlam₀ ↦ by
      simpa [sub_sub_cancel] using (hint_base lam₀ hlam₀ x).comp_sub_left x
    let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ (3 : ℝ) ^ (β * p / 2) * (‖z‖ ^ (-α) * (1 + ‖x₀ - z‖ ^ 2) ^ (-(β * p) / 2))
    refine continuousAt_of_dominated (bound := bound)
      (Eventually.of_forall fun pt ↦
        (hint_shift pt.1 (lam pt.2) (by linarith [hlam_ge pt.2])).aestronglyMeasurable)
      ?_ ((hint_shift x₀ 1 zero_lt_one).const_mul _) ?_
    · have hnhds : (ball x₀ 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 (x₀, t₀) :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self one_pos, mem_univ _⟩
      filter_upwards [hnhds] with ⟨x, t⟩ ⟨hx, _⟩
      filter_upwards with z
      have hsq : 1 + ‖x₀ - z‖ ^ 2 ≤ 3 * (1 + ‖x - z‖ ^ 2) :=
        norm_sq_add_const_le_of_dist_le (mem_ball.mp hx).le
      have hsq_lam : 1 + ‖x₀ - z‖ ^ 2 ≤ 3 * (lam t + ‖x - z‖ ^ 2) :=
        hsq.trans (mul_le_mul_of_nonneg_left (by linarith [hlam_ge t]) (by norm_num))
      have hrpow : (3 * (lam t + ‖x - z‖ ^ 2)) ^ (-(β * p) / 2) ≤
          (1 + ‖x₀ - z‖ ^ 2) ^ (-(β * p) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq_lam (by linarith)
      rw [Real.mul_rpow (by norm_num) (by linarith [hlam_ge t, sq_nonneg ‖x - z‖])] at hrpow
      have hle_z : (lam t + ‖x - z‖ ^ 2) ^ (-(β * p) / 2) ≤
          (3 : ℝ) ^ (β * p / 2) * (1 + ‖x₀ - z‖ ^ 2) ^ (-(β * p) / 2) := by
        calc (lam t + ‖x - z‖ ^ 2) ^ (-(β * p) / 2)
            = (3 : ℝ) ^ (β * p / 2) *
                ((3 : ℝ) ^ (-(β * p) / 2) * (lam t + ‖x - z‖ ^ 2) ^ (-(β * p) / 2)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num),
                show β * p / 2 + -(β * p) / 2 = 0 by ring, Real.rpow_zero, one_mul]
          _ ≤ (3 : ℝ) ^ (β * p / 2) * (1 + ‖x₀ - z‖ ^ 2) ^ (-(β * p) / 2) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (by linarith [hlam_ge t, sq_nonneg ‖x - z‖]) _))]
      calc ‖z‖ ^ (-α) * (lam t + ‖x - z‖ ^ 2) ^ (-(β * p) / 2)
          ≤ ‖z‖ ^ (-α) * ((3 : ℝ) ^ (β * p / 2) * (1 + ‖x₀ - z‖ ^ 2) ^ (-(β * p) / 2)) :=
            mul_le_mul_of_nonneg_left hle_z (Real.rpow_nonneg (norm_nonneg _) _)
        _ = bound z := by dsimp [bound]; ring
    · refine Eventually.of_forall fun z ↦ Continuous.continuousAt ?_
      refine continuous_const.mul (Continuous.rpow_const ?_ fun pt ↦
        Or.inl (by linarith [hlam_ge pt.2, sq_nonneg ‖pt.1 - z‖]))
      exact (hlam_cont.comp continuous_snd).add
        ((continuous_fst.sub continuous_const).norm.pow 2)
  have hcont_conv : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2) := by
    have heq : (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2) =
        fun pt ↦ M ^ p * ∫ y : EuclideanSpace ℝ (Fin N),
          ‖pt.1 - y‖ ^ (-α) * (lam pt.2 + ‖y‖ ^ 2) ^ (-(β * p) / 2) :=
      funext fun pt ↦ hconv_eq pt.1 pt.2
    rw [heq]
    exact continuous_const.mul hcont_int
  exact ⟨hint_u, hconv_eq, hcont_conv⟩

end RieszHelpers

/-! ### 5. Corollary 1(ii): Stationary Positive Solutions for Parabolic Riesz Inequalities -/

section Corollary1

/-- Stationary positive `C^∞` weak solution for parabolic Riesz-kernel inequalities: for
`1 ≤ N, m` with `2 * m < N`, `0 < p, q`, `0 < α < N`, `min p q > (N - α) / (N - 2 * m)`, and
`p + q > (2 * N - α) / (N - 2 * m)`, the inequality
`∂_t u + (-Δ)^m u ≥ (|x|^{-α} * |u|^p) |u|^q` admits a strictly positive `C^∞` stationary weak
solution `u(x, t) = u(x, 0)`. -/
theorem cor1_existence {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hmN : 2 * (m : ℝ) < (N : ℝ))
    (hmin : ((N : ℝ) - α) / ((N : ℝ) - 2 * m) < min p q)
    (hsum : (2 * (N : ℝ) - α) / ((N : ℝ) - 2 * m) < p + q) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol m 1 p q (fun r ↦ r ^ (-α)) (fun _ x ↦ u (x, 0)) u := by
  obtain ⟨β, hβ0, hβN, hβp, hβ_ne, hpq1, hβ_sum, hβq_exp⟩ :=
    exists_subcritical_rpow_exponent hm hp hq hαN hmN hmin hsum
  obtain ⟨C_rhs, hC_rhs, hrhs_bound⟩ :=
    riesz_add_norm_sq_rpow_uniform_bound (N := N) (m := m) hα0 hαN hβ0 hβp hβ_ne
      hβ_sum.le hβq_exp.le hq
  let c₀ : ℝ := polyharmonicRadialCoeff N m 0 (β / 2)
  have hc₀ : 0 < c₀ :=
    polyharmonicRadialCoeff_zero_pos (by linarith) (by linarith)
  let M : ℝ := (c₀ / C_rhs) ^ ((p + q - 1)⁻¹)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc₀ hC_rhs) _
  have hM_pow : M ^ (p + q) * C_rhs = M * c₀ := by
    have hpq_ne : p + q - 1 ≠ 0 := by linarith
    have h1 : M ^ (p + q - 1) = c₀ / C_rhs := by
      dsimp [M]
      rw [← Real.rpow_mul (div_pos hc₀ hC_rhs).le, inv_mul_cancel₀ hpq_ne, Real.rpow_one]
    calc M ^ (p + q) * C_rhs
        = M ^ (1 + (p + q - 1)) * C_rhs := by ring_nf
      _ = M * M ^ (p + q - 1) * C_rhs := by rw [Real.rpow_add hM, Real.rpow_one]
      _ = M * (c₀ / C_rhs) * C_rhs := by rw [h1]
      _ = M * c₀ := by field_simp
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (1 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by positivity) _)
  have hf₀_cd_top : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) := by
    simpa only [neg_div] using contDiff_one_add_norm_sq_rpow (-(β / 2))
  have hf₀_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) :=
    hf₀_cd_top.of_le le_top
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.mul (hf₀_cd.comp contDiff_fst)
  obtain ⟨hint_u, hconv_eq, hcont_conv⟩ :=
    rieszConv_integrable_and_continuous (N := N) (lam := fun _ ↦ (1 : ℝ)) hα0 hαN hβp hM
      continuous_const (fun _ ↦ le_rfl)
  have hconv_ae : ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ (‖pt.1 - y‖ ^ (-α)) * |u (y, pt.2)| ^ p) volume :=
    Eventually.of_forall fun pt ↦ hint_u pt.1 pt.2
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) :=
    (hcont_conv.mul ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦
      Or.inr hq.le)).locallyIntegrable.locallyIntegrableOn _
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv 1 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ _
    have hdt : iteratedDeriv 1 (fun s ↦ u (x, s)) t = 0 := by
      dsimp [u]
      rw [iteratedDeriv_one, deriv_const]
    have hlap : M * c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) ≤
        (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, t)) x := by
      have hsmul := (iteratedLaplacian_smul_nhds (m := m) M
        ((hf₀_cd_top.of_le le_top).contDiffAt (x := x))).self_of_nhds
      change iteratedLaplacian m (fun y ↦ u (y, t)) x =
        M * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x at hsmul
      have hlow := le_iteratedNegLaplacian_one_add_norm_sq_rpow (E := EuclideanSpace ℝ (Fin N))
        (m := m) (b := β / 2) (by linarith)
        (by rw [finrank_euclideanSpace_fin]; linarith) x
      rw [finrank_euclideanSpace_fin] at hlow
      have hneg_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-(β / 2))) =
          fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2) := by
        simp_rw [neg_div]
      rw [hneg_eq] at hlow
      have hexp_eq : -(β / 2 + (m : ℝ)) = -(β + 2 * (m : ℝ)) / 2 := by ring
      rw [hexp_eq] at hlow
      rw [hsmul]
      calc M * c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2)
          = M * (c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2)) := by ring
        _ ≤ M * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x) :=
            mul_le_mul_of_nonneg_left hlow hM.le
        _ = (-1 : ℝ) ^ m * (M * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x) := by
            ring
    have hrhs_le : radialConv (fun r ↦ r ^ (-α)) p u x t * |u (x, t)| ^ q ≤
        M ^ (p + q) * C_rhs * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) := by
      rw [hconv_eq x t, abs_of_pos (hu_pos (x, t))]
      dsimp [u]
      rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by positivity) _),
        rpow_neg_half_mul_rpow (by positivity)]
      have hmul : M ^ p * (∫ y : EuclideanSpace ℝ (Fin N),
            ‖x - y‖ ^ (-α) * (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
          (M ^ q * (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2)) =
          M ^ (p + q) * ((∫ y : EuclideanSpace ℝ (Fin N),
            ‖x - y‖ ^ (-α) * (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
            (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2)) := by
        rw [Real.rpow_add hM]; ring
      rw [hmul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrhs_bound le_rfl (by norm_num) x) (by positivity)
    rw [hdt, zero_add]
    exact hrhs_le.trans (by rw [hM_pow]; exact hlap)
  have hsol := isWeakEvolutionSol_of_classical hN hm le_rfl hp hq hu_cd hconv_ae hconv_loc hineq
  have hinit_eq : (fun i : Fin 1 ↦ fun x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) =
      (fun _ x ↦ u (x, 0)) := by
    ext i x
    rw [Fin.eq_zero i, Fin.val_zero, iteratedDeriv_zero]
  rw [hinit_eq] at hsol
  exact ⟨u, hu_cd, hu_pos, hsol⟩

end Corollary1

/-! ### 6. Growing-in-Time Positive Solutions for Wave-Type Riesz Inequalities -/

section Corollary2

private noncomputable def smoothPosShift (t : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (4 * t + 3) * (t + 3 / 4)

private lemma contDiff_smoothPosShift : ContDiff ℝ ∞ smoothPosShift :=
  contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

private lemma one_fourth_le_smoothPosShift (t : ℝ) : 1 / 4 ≤ smoothPosShift t := by
  dsimp [smoothPosShift]
  rcases le_or_gt t (-3 / 4) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · have h1 : 0 ≤ Real.smoothTransition (4 * t + 3) := Real.smoothTransition.nonneg _
    have h2 : 0 < t + 3 / 4 := by linarith
    linarith [mul_nonneg h1 h2.le]

private lemma smoothPosShift_eq_of_ge {t : ℝ} (ht : -1 / 2 ≤ t) : smoothPosShift t = 1 + t := by
  dsimp [smoothPosShift]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

private lemma neg_laplacian_one_add_norm_sq_rpow_dilated {N : ℕ} (c b : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖c • y‖ ^ 2) ^ (-b)) x =
      c ^ 2 * (4 * b * ((N : ℝ) / 2 - 1 - b) * (1 + ‖c • x‖ ^ 2) ^ (-(b + 1)) +
        4 * b * (b + 1) * (1 + ‖c • x‖ ^ 2) ^ (-(b + 2))) := by
  have hdil := congrFun
    (iteratedLaplacian_comp_smul_right 1 c
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b))) x
  simp only [smul_eq_mul, mul_one] at hdil
  have hneg := neg_laplacian_one_add_norm_sq_rpow (E := EuclideanSpace ℝ (Fin N)) b (c • x)
  rw [finrank_euclideanSpace_fin, ← iteratedLaplacian_one] at hneg
  have hlhs : (-1 : ℝ) ^ 1 * (c ^ 2 * iteratedLaplacian 1
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b)) (c • x)) =
      c ^ 2 * (-iteratedLaplacian 1
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b)) (c • x)) := by
    ring
  rw [hdil, hlhs, hneg]

private lemma le_neg_laplacian_lam_add_norm_sq_rpow {N : ℕ} {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin N)) :
    β * ((N : ℝ) - 2 - β) * (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
      (-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam + ‖y‖ ^ 2) ^ (-(β / 2))) x := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hc : 0 < (Real.sqrt lam)⁻¹ := inv_pos.mpr hsq_pos
  have hc_sq : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hlam.le]
  have hscale : ∀ y : EuclideanSpace ℝ (Fin N),
      lam + ‖y‖ ^ 2 = lam * (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hc_sq, mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ hlam.ne', one_mul]
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam + ‖y‖ ^ 2) ^ (-(β / 2))) =
      lam ^ (-(β / 2)) • fun y ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2)) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hscale y, Real.mul_rpow hlam.le (by positivity)]
  have hfc_cd : ContDiffAt ℝ (2 * 1 : ℕ)
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x := by
    have hsmul_cd : ContDiff ℝ ⊤
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (Real.sqrt lam)⁻¹ • y) :=
      contDiff_id.const_smul (Real.sqrt lam)⁻¹
    have hcd : ContDiff ℝ ⊤
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) :=
      (contDiff_one_add_norm_sq_rpow (-(β / 2))).comp hsmul_cd
    exact (hcd.of_le le_top).contDiffAt
  have hsmul := (iteratedLaplacian_smul_nhds (m := 1) (lam ^ (-(β / 2))) hfc_cd).self_of_nhds
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  have hdil := neg_laplacian_one_add_norm_sq_rpow_dilated (Real.sqrt lam)⁻¹ (β / 2) x
  have hterm2_nn : 0 ≤ 4 * (β / 2) * (β / 2 + 1) *
      (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)) := by
    positivity
  have hpow_comb : lam ^ (-(β / 2)) * ((Real.sqrt lam)⁻¹) ^ 2 *
      (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2) =
      (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
    have hlam_pow : lam ^ (-(β / 2)) * ((Real.sqrt lam)⁻¹) ^ 2 = lam ^ (-(β + 2) / 2) := by
      rw [hc_sq, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
      congr 1; ring
    rw [hlam_pow, ← Real.mul_rpow hlam.le (by positivity), ← hscale x]
  rw [hfun_eq, hsmul]
  have hlhs_eq : (-1 : ℝ) ^ 1 * (lam ^ (-(β / 2)) * iteratedLaplacian 1
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x) =
      lam ^ (-(β / 2)) * ((-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x) := by
    ring
  rw [hlhs_eq, hdil]
  have hcoef : 4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) = β * ((N : ℝ) - 2 - β) := by ring
  have hexp : -(β / 2 + 1) = -(β + 2) / 2 := by ring
  have hle_in : β * ((N : ℝ) - 2 - β) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2) ≤
      4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 1)) +
        4 * (β / 2) * (β / 2 + 1) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)) := by
    rw [hcoef, hexp]
    linarith
  calc β * ((N : ℝ) - 2 - β) * (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
      = lam ^ (-(β / 2)) * (((Real.sqrt lam)⁻¹) ^ 2 *
          (β * ((N : ℝ) - 2 - β) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2))) := by
        rw [← hpow_comb]; ring
    _ ≤ lam ^ (-(β / 2)) * (((Real.sqrt lam)⁻¹) ^ 2 *
          (4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) *
            (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 1)) +
          4 * (β / 2) * (β / 2 + 1) *
            (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)))) := by
        gcongr

private lemma cor2_time_deriv_bounds {a β r t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hr : 1 ≤ r)
    (ht : 0 ≤ t) :
    let w : ℝ → ℝ := fun s ↦ (1 + s) ^ (-a) + r
    deriv (fun s ↦ (w s) ^ (-β / 2)) t =
        (a * β / 2) * ((1 + t) ^ (-a - 1) * (w t) ^ (-(β + 2) / 2)) ∧
      -(a * (a + 1) * β / 2) * (w t) ^ (-(β + 2) / 2) ≤
        iteratedDeriv 2 (fun s ↦ (w s) ^ (-β / 2)) t := by
  let w : ℝ → ℝ := fun s ↦ (1 + s) ^ (-a) + r
  have hw_pos : ∀ s, -1 / 2 ≤ s → 0 < w s := fun s hs ↦ by
    dsimp [w]
    have h1s : 0 < 1 + s := by linarith
    linarith [Real.rpow_pos_of_pos h1s (-a)]
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hw_deriv : ∀ s, -1 / 2 ≤ s →
      HasDerivAt w ((-a) * (1 + s) ^ (-a - 1)) s := fun s hs ↦ by
    have h1s : 1 + s ≠ 0 := by linarith
    have hpow := (Real.hasDerivAt_rpow_const (p := -a) (Or.inl h1s)).comp s
      ((hasDerivAt_id s).const_add 1)
    simpa [w] using hpow.add_const r
  have hg_deriv : ∀ s, -1 / 2 ≤ s →
      HasDerivAt (fun s ↦ (w s) ^ (-β / 2))
        ((a * β / 2) * ((1 + s) ^ (-a - 1) * (w s) ^ (-(β + 2) / 2))) s := fun s hs ↦ by
    have hcomp := (Real.hasDerivAt_rpow_const (p := -β / 2) (Or.inl (hw_pos s hs).ne')).comp s
      (hw_deriv s hs)
    refine hcomp.congr_deriv ?_
    have hexp : -β / 2 - 1 = -(β + 2) / 2 := by ring
    rw [hexp]
    ring
  have hd1 : deriv (fun s ↦ (w s) ^ (-β / 2)) t =
      (a * β / 2) * ((1 + t) ^ (-a - 1) * (w t) ^ (-(β + 2) / 2)) :=
    (hg_deriv t (by linarith)).deriv
  have hev : deriv (fun s ↦ (w s) ^ (-β / 2)) =ᶠ[𝓝 t]
      fun s ↦ (a * β / 2) * ((1 + s) ^ (-a - 1) * (w s) ^ (-(β + 2) / 2)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with s hs
    exact (hg_deriv s hs.le).deriv
  have hpow1_deriv : HasDerivAt (fun s ↦ (1 + s) ^ (-a - 1))
      ((-a - 1) * (1 + t) ^ (-a - 2)) t := by
    have h := (Real.hasDerivAt_rpow_const (p := -a - 1) (Or.inl h1t_pos.ne')).comp t
      ((hasDerivAt_id t).const_add 1)
    refine h.congr_deriv ?_
    have hexp : -a - 1 - 1 = -a - 2 := by ring
    rw [hexp, mul_one]
  have hpow2_deriv : HasDerivAt (fun s ↦ (w s) ^ (-(β + 2) / 2))
      ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) * ((-a) * (1 + t) ^ (-a - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := -(β + 2) / 2)
      (Or.inl (hw_pos t (by linarith)).ne')).comp t (hw_deriv t (by linarith))
  have hprod : HasDerivAt (fun s ↦ (a * β / 2) * ((1 + s) ^ (-a - 1) * w s ^ (-(β + 2) / 2)))
      ((a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
        (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
          ((-a) * (1 + t) ^ (-a - 1))))) t :=
    (hpow1_deriv.mul hpow2_deriv).const_mul (a * β / 2)
  have hd2 : iteratedDeriv 2 (fun s ↦ (w s) ^ (-β / 2)) t =
      (a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
        (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
          ((-a) * (1 + t) ^ (-a - 1)))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hprod.deriv]
  have h1t_le1 : (1 + t) ^ (-a - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1t_ge1 (by linarith)
  have hterm1 : -(a + 1) * (w t) ^ (-(β + 2) / 2) ≤
      ((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) := by
    have h_a1 : -(a + 1) ≤ (-a - 1) * (1 + t) ^ (-a - 2) := by
      have hmul : (a + 1) * (1 + t) ^ (-a - 2) ≤ (a + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1t_le1 (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right h_a1 (Real.rpow_nonneg (hw_pos t (by linarith)).le _)
  have hterm2 : 0 ≤ (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
      ((-a) * (1 + t) ^ (-a - 1))) := by
    have heq : (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
        ((-a) * (1 + t) ^ (-a - 1))) =
        (a * (β + 2) / 2) * ((1 + t) ^ (-a - 1)) ^ 2 * (w t) ^ (-(β + 2) / 2 - 1) := by ring
    rw [heq]
    have hwt_pos := hw_pos t (by linarith)
    positivity
  refine ⟨hd1, ?_⟩
  rw [hd2]
  calc -(a * (a + 1) * β / 2) * (w t) ^ (-(β + 2) / 2)
      = (a * β / 2) * (-(a + 1) * (w t) ^ (-(β + 2) / 2) + 0) := by ring
    _ ≤ (a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
          (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
            ((-a) * (1 + t) ^ (-a - 1)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)

/-- Growing-in-time positive `C^∞` weak solution for hyperbolic Riesz-kernel inequalities: for
`2 < N`, `0 < p, q`, `0 < α < N`, `min p q > (N - α) / (N - 2)`, and
`p + q > (2 * N - α) / (N - 2)`,
the inequality `∂_t^2 u - Δ u ≥ (|x|^{-α} * |u|^p) |u|^q` admits a strictly positive `C^∞` weak
solution satisfying `∂_t u(x, t) > 0` for all `x ∈ ℝ^N` and all `t ≥ 0`. -/
theorem cor2_existence_pos_dt {N : ℕ} (hN : 2 < N) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hmin : ((N : ℝ) - α) / ((N : ℝ) - 2) < min p q)
    (hsum : (2 * (N : ℝ) - α) / ((N : ℝ) - 2) < p + q) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α))
          (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
        ∀ x t, 0 ≤ t → 0 < deriv (fun s ↦ u (x, s)) t := by
  have hmN : 2 * ((1 : ℕ) : ℝ) < (N : ℝ) := by
    push_cast
    exact_mod_cast hN
  have hmin' : ((N : ℝ) - α) / ((N : ℝ) - 2 * ((1 : ℕ) : ℝ)) < min p q := by
    simpa using hmin
  have hsum' : (2 * (N : ℝ) - α) / ((N : ℝ) - 2 * ((1 : ℕ) : ℝ)) < p + q := by
    simpa using hsum
  obtain ⟨β, hβ0, hβN, hβp, hβ_ne, hpq1, hβ_sum, hβq_exp⟩ :=
    exists_subcritical_rpow_exponent (m := 1) le_rfl hp hq hαN hmN hmin' hsum'
  have hβN2 : β + 2 < (N : ℝ) := by simpa using hβN
  let a : ℝ := min 1 (((N : ℝ) - 2 - β) / 2)
  have ha0 : 0 < a := lt_min zero_lt_one (by linarith)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_rem : a ≤ ((N : ℝ) - 2 - β) / 2 := min_le_right _ _
  let c_lhs : ℝ := β * ((N : ℝ) - 2 - β - a * (a + 1) / 2)
  have hc_lhs : 0 < c_lhs := by
    have ha_quad : a * (a + 1) / 2 ≤ ((N : ℝ) - 2 - β) / 2 := by nlinarith
    dsimp [c_lhs]
    exact mul_pos hβ0 (by linarith)
  obtain ⟨C_rhs, hC_rhs, hrhs_bound⟩ :=
    riesz_add_norm_sq_rpow_uniform_bound (N := N) (m := 1) hα0 hαN hβ0 hβp hβ_ne
      (by simpa using hβ_sum.le) (by simpa using hβq_exp.le) hq
  let M : ℝ := (c_lhs / C_rhs) ^ ((p + q - 1)⁻¹)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc_lhs hC_rhs) _
  have hM_pow : M ^ (p + q) * C_rhs = M * c_lhs := by
    have hpq_ne : p + q - 1 ≠ 0 := by linarith
    have h1 : M ^ (p + q - 1) = c_lhs / C_rhs := by
      dsimp [M]
      rw [← Real.rpow_mul (div_pos hc_lhs hC_rhs).le, inv_mul_cancel₀ hpq_ne, Real.rpow_one]
    calc M ^ (p + q) * C_rhs
        = M ^ (1 + (p + q - 1)) * C_rhs := by ring_nf
      _ = M * M ^ (p + q - 1) * C_rhs := by rw [Real.rpow_add hM, Real.rpow_one]
      _ = M * (c_lhs / C_rhs) * C_rhs := by rw [h1]
      _ = M * c_lhs := by field_simp
  let lam : ℝ → ℝ := fun t ↦ smoothPosShift t ^ (-a) + 1
  have hlam_cont : Continuous lam :=
    (Continuous.rpow_const contDiff_smoothPosShift.continuous fun t ↦
      Or.inl (by linarith [one_fourth_le_smoothPosShift t])).add continuous_const
  have hlam_ge1 : ∀ t, 1 ≤ lam t := fun t ↦ by
    dsimp [lam]
    have hτ_pos : 0 < smoothPosShift t := by linarith [one_fourth_le_smoothPosShift t]
    linarith [Real.rpow_pos_of_pos hτ_pos (-a)]
  have hlam_le2 : ∀ t, 0 ≤ t → lam t ≤ 2 := fun t ht ↦ by
    dsimp [lam]
    rw [smoothPosShift_eq_of_ge (by linarith)]
    have hpow : (1 + t) ^ (-a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr ha0.le)
    linarith
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by linarith [hlam_ge1 pt.2, sq_nonneg ‖pt.1‖]) _)
  have hlam_cd : ContDiff ℝ ∞ lam :=
    (contDiff_smoothPosShift.rpow_const_of_ne fun t ↦
      (by linarith [one_fourth_le_smoothPosShift t] : 0 < smoothPosShift t).ne').add
      contDiff_const
  have hu_cd : ContDiff ℝ ∞ u :=
    contDiff_const.mul
      (((hlam_cd.comp contDiff_snd).add ((contDiff_norm_sq ℝ).comp contDiff_fst)).rpow_const_of_ne
        fun pt ↦ by
          have hpos : 0 < lam pt.2 + ‖pt.1‖ ^ 2 := by
            linarith [hlam_ge1 pt.2, sq_nonneg ‖pt.1‖]
          exact hpos.ne')
  obtain ⟨hint_u, hconv_eq, hcont_conv⟩ :=
    rieszConv_integrable_and_continuous (N := N) (lam := lam) hα0 hαN hβp hM
      hlam_cont hlam_ge1
  have hconv_ae : ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ (‖pt.1 - y‖ ^ (-α)) * |u (y, pt.2)| ^ p) volume :=
    Eventually.of_forall fun pt ↦ hint_u pt.1 pt.2
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) :=
    (hcont_conv.mul ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦
      Or.inr hq.le)).locallyIntegrable.locallyIntegrableOn _
  have hu_ev : ∀ (x : EuclideanSpace ℝ (Fin N)) {t : ℝ}, 0 ≤ t →
      (fun s ↦ u (x, s)) =ᶠ[𝓝 t]
        fun s ↦ M * ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2) := by
    intro x t ht
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with s hs
    dsimp [u, lam]
    rw [smoothPosShift_eq_of_ge hs.le]
    ring_nf
  have hdt_pos : ∀ x t, 0 ≤ t → 0 < deriv (fun s ↦ u (x, s)) t := by
    intro x t ht
    have hbounds := cor2_time_deriv_bounds (r := 1 + ‖x‖ ^ 2) ha0 hβ0
      (by linarith [sq_nonneg ‖x‖]) ht
    rw [(hu_ev x ht).deriv_eq, deriv_const_mul _ (by
      have h1t : 0 < 1 + t := by linarith
      have hw_pos : 0 < (1 + t) ^ (-a) + (1 + ‖x‖ ^ 2) := by positivity
      exact (Real.differentiableAt_rpow_const_of_ne _ hw_pos.ne').comp t
        (((Real.differentiableAt_rpow_const_of_ne _ h1t.ne').comp t
          ((differentiableAt_id).const_add 1)).add_const _)), hbounds.1]
    have h1t : 0 < 1 + t := by linarith
    positivity
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv (fun r ↦ r ^ (-α)) p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv 2 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : 0 ≤ t := ht.le
    have hlam1t : 1 ≤ lam t := hlam_ge1 t
    have hlam2t : lam t ≤ 2 := hlam_le2 t ht0
    have hbounds := cor2_time_deriv_bounds (r := 1 + ‖x‖ ^ 2) ha0 hβ0
      (by linarith [sq_nonneg ‖x‖]) ht0
    have hw_eq : (1 + t) ^ (-a) + (1 + ‖x‖ ^ 2) = lam t + ‖x‖ ^ 2 := by
      dsimp [lam]; rw [smoothPosShift_eq_of_ge (by linarith)]; ring
    have hdt2 : -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
        iteratedDeriv 2 (fun s ↦ u (x, s)) t := by
      have hev_eq := (hu_ev x ht0).iteratedDeriv_eq 2
      have hconst : iteratedDeriv 2
          (fun s ↦ M * ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t =
          M * iteratedDeriv 2 (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t :=
        iteratedDeriv_const_mul_field (n := 2) M
          (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2))
      rw [hev_eq, hconst]
      calc -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
          = M * (-(a * (a + 1) * β / 2) *
              ((1 + t) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-(β + 2) / 2)) := by rw [hw_eq]; ring
        _ ≤ M * iteratedDeriv 2 (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t :=
            mul_le_mul_of_nonneg_left hbounds.2 hM.le
    have hlap : M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
        (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, t)) x := by
      have hlam_cd_y : ContDiffAt ℝ (2 * 1 : ℕ)
          (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x := by
        have hcd : ContDiff ℝ ⊤
            (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) :=
          (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
            fun y ↦ (by linarith [hlam1t, sq_nonneg ‖y‖] : 0 < lam t + ‖y‖ ^ 2).ne'
        exact (hcd.of_le le_top).contDiffAt
      have hsmul := (iteratedLaplacian_smul_nhds (m := 1) M hlam_cd_y).self_of_nhds
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      have hu_eq_y : (fun y : EuclideanSpace ℝ (Fin N) ↦ u (y, t)) =
          M • fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2)) := by
        ext y; simp only [u, Pi.smul_apply, smul_eq_mul, neg_div]
      rw [hu_eq_y, hsmul]
      have hlow := le_neg_laplacian_lam_add_norm_sq_rpow (by linarith : 0 < lam t) hβ0 x
      calc M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
          = M * (β * ((N : ℝ) - 2 - β) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)) := by ring
        _ ≤ M * ((-1 : ℝ) ^ 1 *
              iteratedLaplacian 1 (fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x) :=
            mul_le_mul_of_nonneg_left hlow hM.le
        _ = (-1 : ℝ) ^ 1 *
              (M * iteratedLaplacian 1 (fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x) := by ring
    have hrhs_le : radialConv (fun r ↦ r ^ (-α)) p u x t * |u (x, t)| ^ q ≤
        M ^ (p + q) * C_rhs * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
      rw [hconv_eq x t, abs_of_pos (hu_pos (x, t))]
      dsimp [u]
      rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by linarith [hlam1t, sq_nonneg ‖x‖]) _),
        rpow_neg_half_mul_rpow (by linarith [hlam1t, sq_nonneg ‖x‖])]
      have hmul : M ^ p * (∫ y : EuclideanSpace ℝ (Fin N),
            ‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
          (M ^ q * (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2)) =
          M ^ (p + q) * ((∫ y : EuclideanSpace ℝ (Fin N),
            ‖x - y‖ ^ (-α) * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) *
            (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2)) := by
        rw [Real.rpow_add hM]; ring
      rw [hmul, mul_assoc]
      have hbound := hrhs_bound hlam1t hlam2t x
      simp only [Nat.cast_one, mul_one] at hbound
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    rw [hM_pow] at hrhs_le
    have hcomb : M * c_lhs * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) =
        -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) +
          M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
      dsimp [c_lhs]; ring
    dsimp only
    linarith [hrhs_le, hcomb, hdt2, hlap]
  exact ⟨u, hu_cd, hu_pos,
    isWeakEvolutionSol_of_classical (by omega) le_rfl (by omega) hp hq hu_cd hconv_ae hconv_loc
      hineq,
    hdt_pos⟩

end Corollary2

end Papers.arxiv_2203_10911

end
