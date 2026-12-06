/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.ConditionalCovarianceDecomp

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# SPSA1-A Scaled Noise Conditional Covariance Limit (`E[V_k V_kᵀ | ℱ_k] → (1/4) c⁻² σ² I`)

Formalization of Fabian's conditional covariance condition `(2.2.2)` for Proposition 2
(, Appendix D, L675–709) of Shiru Li, Yong Xia, and Zi Xu, *Simultaneous
perturbation stochastic approximation: towards one-measurement per iteration*
(`arXiv:2203.03075v1`).

## Main declarations

* `Papers.arxiv_2203_03075.condExp_spsaScaledNoise_mul_tendsto`: almost-sure convergence
  `P[V_k i * V_k j | ℱ_k] → ((1/4) c₀⁻² σ² • 1) i j` for all `i, j : Fin n`.

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L345–352) and Appendix D (, L675–709).

## Formalization Notes

* L697 claims `ĝ ξ̂ᵀ + ξ̂ ĝᵀ + ξ̂ ξ̂ᵀ` is bounded; scaling by `k^{-2γ}` handles its `O(k^γ)`
  growth via `c_k = c₀ k^{-γ}`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

private lemma abs_sq_sub_inv_sq_mul_sq_le {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    |u ^ 2 - (1 + b / u)⁻¹ ^ 2 * u ^ 2| ≤ 2 * b * u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hw_eq : (1 + b / u)⁻¹ = u / (u + b) := by
      have hub : u + b ≠ 0 := by linarith
      field_simp [hu_pos.ne', hub]
    have hub_pos : 0 < u + b := by linarith
    have hdiff_eq : u ^ 2 - (1 + b / u)⁻¹ ^ 2 * u ^ 2 =
        u ^ 2 * ((2 * b * u + b ^ 2) / (u + b) ^ 2) := by
      rw [hw_eq]; field_simp [hub_pos.ne']; ring
    have hnn : 0 ≤ u ^ 2 - (1 + b / u)⁻¹ ^ 2 * u ^ 2 := by rw [hdiff_eq]; positivity
    rw [abs_of_nonneg hnn, hdiff_eq]
    calc u ^ 2 * ((2 * b * u + b ^ 2) / (u + b) ^ 2)
        = ((2 * b * u + b ^ 2) * u ^ 2) / (u + b) ^ 2 := by ring
      _ ≤ 2 * b * u := by
          rw [div_le_iff₀ (sq_pos_of_pos hub_pos)]
          have hrem : 0 ≤ 3 * b ^ 2 * u ^ 2 + 2 * b ^ 3 * u := by positivity
          nlinarith [hrem]

private lemma condExp_spsa_S_ij_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c₀ γ σSq : ℝ} (hc₀ : 0 < c₀)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    (hc_zero : Tendsto c atTop (𝓝 0))
    {xHat ξ gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hΔε_sq_int : ∀ k, Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2) P)
    (hΔf_abs_int : ∀ k,
      Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) P)
    (hΔf_sq_int : ∀ k,
      Integrable (fun ω ↦ (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) ^ 2) P)
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq))
    (hΔf_abs_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω)
      atTop (𝓝 0))
    (hΔf_sq_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 | ℱ k] ω)
      atTop (𝓝 0))
    (i j : Fin n)
    (hS_int : ∀ k : ℕ, Integrable (fun ω ↦ (k : ℝ) ^ (-2 * γ) *
      (1 + spsa1ARhoK (gHat k ω))⁻¹ ^ 2 * (gHat k ω i * gHat k ω j)) P)
    (hce_raw : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 * ((ξ k ω' i)⁻¹ * (ξ k ω' j)⁻¹) | ℱ k] ω)
      atTop (𝓝 (if i = j then σSq else 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
        (1 + spsa1ARhoK (gHat k ω'))⁻¹ ^ 2 * (gHat k ω' i * gHat k ω' j) | ℱ k] ω)
      atTop (𝓝 (((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ)) * (if i = j then σSq else 0))) := by
  let S_ij : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ) ^ (-2 * γ) *
    (1 + spsa1ARhoK (gHat k ω))⁻¹ ^ 2 * (gHat k ω i * gHat k ω j)
  let α_c : ℝ := (1 / 4 : ℝ) * c₀ ^ (-2 : ℤ)
  have hα_c_nn : 0 ≤ α_c := by
    dsimp only [α_c]
    rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    positivity
  let M_ij : ℕ → Ω → ℝ := fun k ω ↦ α_c *
    (((f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) +
      (εPlus k ω - εMinus k ω)) ^ 2 * ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹))
  let E_ij : ℕ → Ω → ℝ := fun k ω ↦ α_c *
    ((εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹))
  have hME_int : ∀ k, Integrable (M_ij k) P ∧ Integrable (E_ij k) P := fun k ↦ by
    have hξ_sign := ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)
    have hξ_prod_m : Measurable (fun ω ↦ (ξ k ω i)⁻¹ * (ξ k ω j)⁻¹) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hξ_meas k)).inv).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hξ_meas k)).inv)
    have hΔy_m : Measurable (fun ω ↦
        (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) +
          (εPlus k ω - εMinus k ω)) :=
      ((hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add
          ((hξ_meas k).const_smul (c k)))).sub
        (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub
          ((hξ_meas k).const_smul (c k))))).add
        ((hε_plus_meas k).sub (hε_minus_meas k))
    have hΔy_sq : Integrable (fun ω ↦
        ((f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) +
          (εPlus k ω - εMinus k ω)) ^ 2) P := by
      refine (((hΔf_sq_int k).const_mul 2).add ((hΔε_sq_int k).const_mul 2)).mono'
        ((hΔy_m.pow_const 2).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) -
        (εPlus k ω - εMinus k ω))]
    refine ⟨?_, ?_⟩
    · refine (hΔy_sq.const_mul α_c).mono
        ((measurable_const.mul ((hΔy_m.pow_const 2).mul hξ_prod_m)).aestronglyMeasurable) ?_
      filter_upwards [hξ_sign] with ω hω
      have hi : |(ξ k ω i)⁻¹| = 1 := by rcases mem_signVectors_iff.mp hω i with h | h <;> simp [h]
      have hj : |(ξ k ω j)⁻¹| = 1 := by rcases mem_signVectors_iff.mp hω j with h | h <;> simp [h]
      dsimp only [M_ij]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_c_nn, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_mul, hi, hj, mul_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg hα_c_nn (sq_nonneg _))]
    · refine ((hΔε_sq_int k).const_mul α_c).mono
        ((measurable_const.mul
          ((((hε_plus_meas k).sub (hε_minus_meas k)).pow_const 2).mul
            hξ_prod_m)).aestronglyMeasurable) ?_
      filter_upwards [hξ_sign] with ω hω
      have hi : |(ξ k ω i)⁻¹| = 1 := by rcases mem_signVectors_iff.mp hω i with h | h <;> simp [h]
      have hj : |(ξ k ω j)⁻¹| = 1 := by rcases mem_signVectors_iff.mp hω j with h | h <;> simp [h]
      dsimp only [E_ij]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_c_nn, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_mul, hi, hj, mul_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg hα_c_nn (sq_nonneg _))]
  have hSM_zero : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[S_ij k | ℱ k] ω - P[M_ij k | ℱ k] ω)
      atTop (𝓝 0) := by
    have hce_le : ∀ k ≥ 1, ∀ᵐ ω ∂P, |P[S_ij k | ℱ k] ω - P[M_ij k | ℱ k] ω| ≤
        α_c * (4 * c k * spsa1ARho n) *
          (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
            1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hck_pos : 0 < c k := hc_pos k
      have hrho_nn : 0 ≤ spsa1ARho n := spsa1ARho_nonneg n
      have hck_eq : c k = c₀ / (k : ℝ) ^ γ := hc_eq k hk
      have hpt : ∀ᵐ ω ∂P, |S_ij k ω - M_ij k ω| ≤ α_c * (4 * c k * spsa1ARho n) *
          (|f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)| +
            (1 + (εPlus k ω - εMinus k ω) ^ 2)) := by
        filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)] with ω hξ_m
        have hξ_i : |(ξ k ω i)⁻¹| = 1 := by
          rcases mem_signVectors_iff.mp hξ_m i with h | h <;> simp [h]
        have hξ_j : |(ξ k ω j)⁻¹| = 1 := by
          rcases mem_signVectors_iff.mp hξ_m j with h | h <;> simp [h]
        set Δf := f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)
        set Δε := εPlus k ω - εMinus k ω
        set Δy := Δf + Δε
        have hg_smul : gHat k ω = (Δy / (2 * c k)) • ξ k ω := by
          rw [hg_eq k ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hξ_m)]
          congr 1; dsimp [Δy, Δf, Δε]; ring
        have hS_eq : S_ij k ω = α_c * ((1 + (2 * c k * spsa1ARho n) / |Δy|)⁻¹ ^ 2 * Δy ^ 2 *
            ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹)) := by
          have hrho_eq : spsa1ARhoK (gHat k ω) = (2 * c k * spsa1ARho n) / |Δy| := by
            rw [hg_smul, show ξ k ω = WithLp.toLp 2 (ξ k ω).ofLp from rfl,
              spsa1ARhoK_smul_signVectors hn hξ_m, abs_div,
              abs_of_pos (by positivity : 0 < 2 * c k)]
            rcases eq_or_ne |Δy| 0 with h0 | hne
            · simp [h0]
            · have hck0 : 2 * c k ≠ 0 := by positivity
              field_simp [hne, hck0]
          have hgi : gHat k ω i = (Δy / (2 * c k)) * (ξ k ω i)⁻¹ := by
            rw [hg_smul, PiLp.smul_apply, smul_eq_mul]
            have hinv : ξ k ω i = (ξ k ω i)⁻¹ := by
              rcases mem_signVectors_iff.mp hξ_m i with h | h <;> simp [h]
            nth_rw 1 [hinv]
          have hgj : gHat k ω j = (Δy / (2 * c k)) * (ξ k ω j)⁻¹ := by
            rw [hg_smul, PiLp.smul_apply, smul_eq_mul]
            have hinv : ξ k ω j = (ξ k ω j)⁻¹ := by
              rcases mem_signVectors_iff.mp hξ_m j with h | h <;> simp [h]
            nth_rw 1 [hinv]
          have hscal : (k : ℝ) ^ (-2 * γ) * (1 / (2 * c k) ^ 2) = α_c := by
            dsimp only [α_c]
            rw [hck_eq, show (-2 * γ) = -(2 * γ) by ring, Real.rpow_neg hk_pos.le,
              _root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
            have hkg : (k : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hk_pos γ).ne'
            have h2g : (k : ℝ) ^ (2 * γ) = ((k : ℝ) ^ γ) ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]; congr 1; ring
            rw [h2g]; field_simp [hc₀.ne', hkg]; ring
          dsimp only [S_ij]; rw [hrho_eq, hgi, hgj]
          calc (k : ℝ) ^ (-2 * γ) * (1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 *
                (Δy / (2 * c k) * (ξ k ω i)⁻¹ * (Δy / (2 * c k) * (ξ k ω j)⁻¹))
              = ((k : ℝ) ^ (-2 * γ) * (1 / (2 * c k) ^ 2)) *
                  ((1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 * Δy ^ 2 *
                    ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹)) := by ring
            _ = α_c * ((1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 * Δy ^ 2 *
                  ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹)) := by rw [hscal]
        rw [hS_eq]
        dsimp only [M_ij]
        change |α_c * ((1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 * Δy ^ 2 *
            ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹)) -
            α_c * (Δy ^ 2 * ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹))| ≤ _
        rw [← mul_sub, abs_mul, abs_of_nonneg hα_c_nn, ← sub_mul, abs_mul, abs_mul, hξ_i, hξ_j,
          mul_one, mul_one, ← sq_abs Δy]
        have hbound := abs_sq_sub_inv_sq_mul_sq_le (abs_nonneg Δy)
          (by positivity : 0 ≤ 2 * c k * spsa1ARho n)
        have hdy_le : |Δy| ≤ |Δf| + (1 + Δε ^ 2) := by
          have h1 := abs_add_le Δf Δε
          have h2 : |Δε| ≤ 1 + Δε ^ 2 := by nlinarith [sq_nonneg (|Δε| - 1), sq_abs Δε]
          linarith
        calc α_c * |(1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 * |Δy| ^ 2 - |Δy| ^ 2|
            = α_c * |(|Δy| ^ 2) - (1 + 2 * c k * spsa1ARho n / |Δy|)⁻¹ ^ 2 * |Δy| ^ 2| := by
              rw [abs_sub_comm]
          _ ≤ α_c * (2 * (2 * c k * spsa1ARho n) * |Δy|) := mul_le_mul_of_nonneg_left hbound hα_c_nn
          _ = α_c * (4 * c k * spsa1ARho n) * |Δy| := by ring
          _ ≤ α_c * (4 * c k * spsa1ARho n) * (|Δf| + (1 + Δε ^ 2)) := by gcongr
      let g₁ : Ω → ℝ := fun ω ↦ |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)|
      let g₂ : Ω → ℝ := fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2
      let g_sum : Ω → ℝ := fun ω ↦ g₁ ω + (1 + g₂ ω)
      let c_k : ℝ := α_c * (4 * c k * spsa1ARho n)
      have hg₁_int : Integrable g₁ P := (hΔf_abs_int k).abs
      have hg₂_int : Integrable g₂ P := hΔε_sq_int k
      have h1g₂_int : Integrable (fun ω ↦ 1 + g₂ ω) P := (integrable_const (1 : ℝ)).add hg₂_int
      have hg_sum_int : Integrable g_sum P := hg₁_int.add h1g₂_int
      have hdom_int : Integrable (fun ω ↦ c_k * g_sum ω) P := hg_sum_int.const_mul c_k
      have hmono := condExp_mono (m := ℱ k) ((hS_int k).sub (hME_int k).1).abs hdom_int hpt
      have hsub := condExp_sub (hS_int k) (hME_int k).1 (ℱ k)
      have hsm := condExp_smul c_k g_sum (ℱ k) (μ := P)
      have ha1 := condExp_add hg₁_int h1g₂_int (ℱ k)
      have ha2 := condExp_add (integrable_const (1 : ℝ)) hg₂_int (ℱ k)
      have hc1 : P[fun _ : Ω ↦ (1 : ℝ) | ℱ k] =ᵐ[P] fun _ ↦ 1 :=
        EventuallyEq.of_eq (condExp_const (ℱ.le k) 1)
      filter_upwards [hsub, norm_condExp_le (S_ij k - M_ij k) (m := ℱ k) (μ := P), hmono, hsm,
        ha1, ha2, hc1] with ω hsub_ω hnorm hmono_ω hsm_ω ha1_ω ha2_ω hc1_ω
      have hsub' : P[S_ij k - M_ij k | ℱ k] ω = P[S_ij k | ℱ k] ω - P[M_ij k | ℱ k] ω := hsub_ω
      have hsm' : P[fun ω' ↦ c_k * g_sum ω' | ℱ k] ω = c_k * P[g_sum | ℱ k] ω := hsm_ω
      have ha1' : P[g_sum | ℱ k] ω = P[g₁ | ℱ k] ω + P[fun ω' ↦ 1 + g₂ ω' | ℱ k] ω := ha1_ω
      have ha2' : P[fun ω' ↦ 1 + g₂ ω' | ℱ k] ω =
          P[fun _ ↦ (1 : ℝ) | ℱ k] ω + P[g₂ | ℱ k] ω := ha2_ω
      rw [← hsub', ← Real.norm_eq_abs]
      refine hnorm.trans (hmono_ω.trans_eq ?_)
      rw [hsm', ha1', ha2', hc1_ω]; dsimp only [c_k, g₁, g₂]; ring
    have hce_all : ∀ᵐ ω ∂P, ∀ k ≥ 1, |P[S_ij k | ℱ k] ω - P[M_ij k | ℱ k] ω| ≤
        α_c * (4 * c k * spsa1ARho n) *
          (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
            1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) := by
      rw [ae_all_iff]; intro k
      by_cases hk : 1 ≤ k
      · exact (hce_le k hk).mono fun _ hω _ ↦ hω
      · exact ae_of_all P fun _ hk' ↦ absurd hk' hk
    filter_upwards [hce_all, hΔf_abs_lim, hσ_lim] with ω hω hΔf hσ
    have hscal : Tendsto (fun k ↦ α_c * (4 * c k * spsa1ARho n)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hc_zero.const_mul 4).mul_const (spsa1ARho n)).const_mul α_c
    have hmaj : Tendsto (fun k ↦ α_c * (4 * c k * spsa1ARho n) *
        (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
          1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hscal.mul ((hΔf.add tendsto_const_nhds).add hσ)
    exact squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      simpa only [Real.norm_eq_abs] using hω k hk) hmaj
  have hME_zero : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[M_ij k | ℱ k] ω - P[E_ij k | ℱ k] ω)
      atTop (𝓝 0) := by
    have hce_m : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, ∀ᵐ ω ∂P,
        |P[M_ij k | ℱ k] ω - P[E_ij k | ℱ k] ω| ≤
          α_c * ((1 + (m : ℝ)) *
            P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 |
              ℱ k] ω +
            (m : ℝ)⁻¹ * P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) := by
      intro m hm k
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hpt : ∀ᵐ ω ∂P, |M_ij k ω - E_ij k ω| ≤ α_c *
          ((1 + (m : ℝ)) * (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) ^ 2 +
            (m : ℝ)⁻¹ * (εPlus k ω - εMinus k ω) ^ 2) := by
        filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)] with ω hξ_m
        have hξ_i : |(ξ k ω i)⁻¹| = 1 := by
          rcases mem_signVectors_iff.mp hξ_m i with h | h <;> simp [h]
        have hξ_j : |(ξ k ω j)⁻¹| = 1 := by
          rcases mem_signVectors_iff.mp hξ_m j with h | h <;> simp [h]
        set Δf := f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)
        set Δε := εPlus k ω - εMinus k ω
        have hcross : 2 * |Δf| * |Δε| ≤ (m : ℝ) * Δf ^ 2 + (m : ℝ)⁻¹ * Δε ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt m * |Δf| - (Real.sqrt m)⁻¹ * |Δε|) ^ 2 := sq_nonneg _
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, inv_pow,
            Real.sq_sqrt hm_pos.le, sq_abs, sq_abs] at hsq
          have hmid : 2 * (Real.sqrt m * |Δf|) * ((Real.sqrt m)⁻¹ * |Δε|) = 2 * |Δf| * |Δε| := by
            have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hs]
          linarith
        dsimp only [M_ij, E_ij]
        rw [← mul_sub, abs_mul, abs_of_nonneg hα_c_nn, ← sub_mul, abs_mul, abs_mul, hξ_i, hξ_j,
          mul_one, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ hα_c_nn
        have hdiff : (Δf + Δε) ^ 2 - Δε ^ 2 = Δf ^ 2 + 2 * Δf * Δε := by ring
        rw [hdiff]
        calc |Δf ^ 2 + 2 * Δf * Δε| ≤ |Δf ^ 2| + |2 * Δf * Δε| := abs_add_le _ _
          _ = Δf ^ 2 + 2 * |Δf| * |Δε| := by
              rw [abs_of_nonneg (sq_nonneg Δf), abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ (1 + (m : ℝ)) * Δf ^ 2 + (m : ℝ)⁻¹ * Δε ^ 2 := by linarith
      let g₁ : Ω → ℝ := fun ω ↦ (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) ^ 2
      let g₂ : Ω → ℝ := fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2
      let g_sum : Ω → ℝ := fun ω ↦ (1 + (m : ℝ)) * g₁ ω + (m : ℝ)⁻¹ * g₂ ω
      have hg₁_int : Integrable g₁ P := hΔf_sq_int k
      have hg₂_int : Integrable g₂ P := hΔε_sq_int k
      have hg_sum_int : Integrable g_sum P :=
        (hg₁_int.const_mul (1 + (m : ℝ))).add (hg₂_int.const_mul ((m : ℝ)⁻¹))
      have hdom_int : Integrable (fun ω ↦ α_c * g_sum ω) P := hg_sum_int.const_mul α_c
      have hmono := condExp_mono (m := ℱ k) ((hME_int k).1.sub (hME_int k).2).abs hdom_int hpt
      have hsub := condExp_sub (hME_int k).1 (hME_int k).2 (ℱ k)
      have hsm := condExp_smul α_c g_sum (ℱ k) (μ := P)
      have hadd := condExp_add (hg₁_int.const_mul (1 + (m : ℝ)))
        (hg₂_int.const_mul ((m : ℝ)⁻¹)) (ℱ k)
      have hsm1 := condExp_smul (1 + (m : ℝ)) g₁ (ℱ k) (μ := P)
      have hsm2 := condExp_smul ((m : ℝ)⁻¹) g₂ (ℱ k) (μ := P)
      filter_upwards [hsub, norm_condExp_le (M_ij k - E_ij k) (m := ℱ k) (μ := P), hmono, hsm,
        hadd, hsm1, hsm2] with ω hsub_ω hnorm hmono_ω hsm_ω hadd_ω hsm1_ω hsm2_ω
      have hsub' : P[M_ij k - E_ij k | ℱ k] ω = P[M_ij k | ℱ k] ω - P[E_ij k | ℱ k] ω := hsub_ω
      have hsm' : P[fun ω' ↦ α_c * g_sum ω' | ℱ k] ω = α_c * P[g_sum | ℱ k] ω := hsm_ω
      have hadd' : P[g_sum | ℱ k] ω =
          P[fun ω' ↦ (1 + (m : ℝ)) * g₁ ω' | ℱ k] ω +
            P[fun ω' ↦ (m : ℝ)⁻¹ * g₂ ω' | ℱ k] ω := hadd_ω
      have hsm1' : P[fun ω' ↦ (1 + (m : ℝ)) * g₁ ω' | ℱ k] ω =
          (1 + (m : ℝ)) * P[g₁ | ℱ k] ω := hsm1_ω
      have hsm2' : P[fun ω' ↦ (m : ℝ)⁻¹ * g₂ ω' | ℱ k] ω = (m : ℝ)⁻¹ * P[g₂ | ℱ k] ω := hsm2_ω
      rw [← hsub', ← Real.norm_eq_abs]
      refine hnorm.trans (hmono_ω.trans_eq ?_)
      rw [hsm', hadd', hsm1', hsm2']
    have hce_all : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ,
        |P[M_ij k | ℱ k] ω - P[E_ij k | ℱ k] ω| ≤
          α_c * ((1 + (m : ℝ)) *
            P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 |
              ℱ k] ω +
            (m : ℝ)⁻¹ * P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) := by
      rw [ae_all_iff]; intro m
      by_cases hm : 1 ≤ m
      · rw [ae_all_iff]; intro _
        rw [ae_all_iff]; intro k
        exact hce_m m hm k
      · exact ae_of_all P fun _ hm' ↦ absurd hm' hm
    filter_upwards [hce_all, hΔf_sq_lim, hσ_lim] with ω hω hΔf hσ
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (α_c * (|σSq| + 1) * (2 / ε))
    let m' := max m 1
    have hm'_ge1 : 1 ≤ m' := le_max_right m 1
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_ge1
    have hm'_bound : α_c * ((m' : ℝ)⁻¹ * (|σSq| + 1)) < ε / 2 := by
      have h1 : α_c * (|σSq| + 1) * (2 / ε) < (m' : ℝ) :=
        hm_gt.trans_le (Nat.cast_le.mpr (le_max_left m 1))
      have h2 : α_c * (|σSq| + 1) < (ε / 2) * (m' : ℝ) := by
        calc α_c * (|σSq| + 1) = (α_c * (|σSq| + 1) * (2 / ε)) * (ε / 2) := by field_simp [hε.ne']
          _ < (m' : ℝ) * (ε / 2) := by gcongr
          _ = (ε / 2) * (m' : ℝ) := mul_comm _ _
      rw [← mul_assoc, mul_comm α_c (m' : ℝ)⁻¹, mul_assoc, ← div_eq_inv_mul, div_lt_iff₀ hm'_pos]
      linarith
    have hterm1 : Tendsto (fun k ↦ α_c * ((1 + (m' : ℝ)) *
        P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 | ℱ k] ω))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hΔf.const_mul (1 + (m' : ℝ))).const_mul α_c
    have hσ_abs : ∀ᶠ k in atTop,
        |P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω| ≤ |σSq| + 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hσ) 1 zero_lt_one] with k hk
      rw [Real.dist_eq] at hk
      have htri := abs_sub_abs_le_abs_sub
        (P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) σSq
      linarith
    filter_upwards [hterm1.eventually (gt_mem_nhds (half_pos hε)), hσ_abs] with k hk1 hk2
    rw [Real.dist_eq, sub_zero]
    have hle := hω m' hm'_ge1 k
    have hk2' : P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω ≤ |σSq| + 1 :=
      (le_abs_self _).trans hk2
    have hsplit : α_c * ((1 + (m' : ℝ)) *
        P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 |
          ℱ k] ω +
        (m' : ℝ)⁻¹ * P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) =
        α_c * ((1 + (m' : ℝ)) *
        P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 |
          ℱ k] ω) +
        α_c * ((m' : ℝ)⁻¹ * P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) := by ring
    have hterm2 : α_c * ((m' : ℝ)⁻¹ * P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) ≤
        α_c * ((m' : ℝ)⁻¹ * (|σSq| + 1)) := by gcongr
    linarith
  have hE_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[E_ij k | ℱ k] ω) atTop
      (𝓝 (α_c * (if i = j then σSq else 0))) := by
    have hce_eq : ∀ k, P[E_ij k | ℱ k] =ᵐ[P] fun ω ↦ α_c *
        P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 * ((ξ k ω' i)⁻¹ * (ξ k ω' j)⁻¹) | ℱ k] ω :=
      fun k ↦ condExp_smul α_c
        (fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 * ((ξ k ω' i)⁻¹ * (ξ k ω' j)⁻¹)) (ℱ k)
    filter_upwards [ae_all_iff.mpr hce_eq, hce_raw] with ω h1 h2
    exact (h2.const_mul α_c).congr fun k ↦ (h1 k).symm
  filter_upwards [hSM_zero, hME_zero, hE_lim] with ω h1 h2 h3
  have hsum := (h1.add h2).add h3
  rw [zero_add, zero_add] at hsum
  exact hsum.congr fun k ↦ by ring

/-- **Conditional covariance convergence of `spsaScaledNoise` (Fabian's condition `(2.2.2)`,
Appendix D L675–709)**: under `HasBoundedSpsaNoiseMoment`, `E[(ε⁺ - ε⁻)² | ℱ_k] → σ²` a.s.,
`HasEquicontinuousSpsaCondVar`, `c_k = c₀ / k^γ`, `x̂_k → xStar` a.s., and `f` `C³` at `xStar`,
for every `i, j : Fin n` we have
`P[V_k i * V_k j | ℱ_k] → ((1/4) c₀⁻² σ² • 1) i j` almost surely. -/
theorem condExp_spsaScaledNoise_mul_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {xStar : EuclideanSpace ℝ (Fin n)} {c₀ γ σSq : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    (h_mom : HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus)
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq))
    (h_condVar : HasEquicontinuousSpsaCondVar P ℱ c ξ εPlus εMinus)
    (hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar))
    (hf_c3 : ContDiffAt ℝ 3 f xStar) :
    ∀ i j : Fin n, ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ spsaScaledNoise P γ xHat gHat ξHat k ω' i *
        spsaScaledNoise P γ xHat gHat ξHat k ω' j | ℱ k] ω)
      atTop (𝓝 ((((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i; exact i.elim0
  have h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus :=
    h_mom.hasBoundedSpsaNoise hf_meas hx_meas hξ_meas hε_plus_meas hε_minus_meas
  obtain ⟨_, _, _, _, hbdd⟩ := id h_noise
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ c₀ * (k : ℝ) ^ (-γ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ c₀ * (k : ℝ) ^ (-γ)) atTop (𝓝 (c₀ * 0)) :=
        (((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul c₀).congr
          fun _ ↦ rfl
      simpa only [mul_zero] using h1
    refine h0.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    rw [hc_eq k hk, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg k)]
  have hce_raw := condExp_deltaEps_sq_mul_inv_xi_tendsto hξ_meas hξ_indep hξ_law hε_plus_meas
    hε_minus_meas hc_zero h_noise hσ_lim h_condVar
  obtain ⟨hΔf_abs_lim, hΔf_sq_lim⟩ := condExp_deltaF_abs_and_sq_tendsto_zero hf_meas hc_zero
    hx_meas hξ_meas hξ_indep hξ_law (fun k ↦ ⟨(hbdd k).2.2.1, (hbdd k).2.2.2.1⟩) hx_conv
    hf_c3.continuousAt
  have hk_neg_2g : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-2 * γ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ)).comp
      tendsto_natCast_atTop_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [show -(2 * γ) = -2 * γ by ring]
  have hmHat_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      spsaDetGradAvg f (c k) (xHat k ω)) atTop (𝓝 (gradient f xStar)) := by
    have hgrad_cont : ContinuousAt (gradient f) xStar := by
      have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) xStar := hf_c3.fderiv_right (m := 2) (by norm_num)
      exact ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt).comp hf1.continuousAt
    filter_upwards [hx_conv] with ω hxω
    have hbias_lim := tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad hf_c3 hxω hc_zero
      (Eventually.of_forall fun k ↦ (hc_pos k).ne')
    have h2 : Tendsto (fun k ↦ (c k ^ 2) • (((c k) ^ 2)⁻¹ •
        (spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)))) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, zero_smul] using (hc_zero.pow 2).smul hbias_lim
    have h2' : Tendsto (fun k ↦ spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω))
        atTop (𝓝 0) := h2.congr fun k ↦ by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (hc_pos k).ne'), one_smul]
    have hgrad_lim : Tendsto (fun k ↦ gradient f (xHat k ω)) atTop (𝓝 (gradient f xStar)) :=
      hgrad_cont.tendsto.comp hxω
    simpa only [sub_add_cancel, zero_add] using h2'.add hgrad_lim
  have hL2_all := fun k ↦ spsa1ADir_L2_integrabilities hf_meas hx_meas hg_meas hξ_meas hξ_law
    hε_plus_meas hε_minus_meas hc_pos hg_eq hξHat_meas hξHat_supp hbdd k
  intro i j
  have hij_step1 := fun k ↦ condExp_spsaScaledNoise_mul_eq_sub hf_meas hγ hx_meas hg_meas
    hξ_meas hξ_indep hξ_law hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond (hL2_all k).1 (hL2_all k).2.1 (hL2_all k).2.2.1
    (((memLp_two_iff_integrable_sq ((hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add
      ((hξ_meas k).const_smul (c k)))).aestronglyMeasurable)).mpr
        (hbdd k).2.2.1).integrable one_le_two)
    (((memLp_two_iff_integrable_sq ((hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub
      ((hξ_meas k).const_smul (c k)))).aestronglyMeasurable)).mpr
        (hbdd k).2.2.2.1).integrable one_le_two)
    (((memLp_two_iff_integrable_sq
      (hε_plus_meas k).aestronglyMeasurable).mpr (hbdd k).1).integrable one_le_two)
    (((memLp_two_iff_integrable_sq
      (hε_minus_meas k).aestronglyMeasurable).mpr (hbdd k).2.1).integrable one_le_two)
    i j
  have hij_bias_zero : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ (-2 * γ) *
        (spsaDetGradAvg f (c k) (xHat k ω) i * spsaDetGradAvg f (c k) (xHat k ω) j))
      atTop (𝓝 0) := by
    filter_upwards [hmHat_lim] with ω hω
    have hi : Tendsto (fun k ↦ spsaDetGradAvg f (c k) (xHat k ω) i) atTop
        (𝓝 (gradient f xStar i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hω).congr fun _ ↦ rfl
    have hj : Tendsto (fun k ↦ spsaDetGradAvg f (c k) (xHat k ω) j) atTop
        (𝓝 (gradient f xStar j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp hω).congr fun _ ↦ rfl
    simpa only [zero_mul] using hk_neg_2g.mul (hi.mul hj)
  obtain ⟨hS_int, _, hD_split, hR_ce_zero⟩ := condExp_spsa1ADir_split_and_rem_zero
    hc₀ hγ hc_pos hc_eq hg_meas hξ_meas hξ_law hg_eq hξHat_supp (fun k ↦ (hL2_all k).1)
    (fun k ↦ (hL2_all k).2.2.2.2.1) (fun k ↦ (hL2_all k).2.2.2.2.2.1)
    (fun k ↦ (hL2_all k).2.2.2.2.2.2.2) hσ_lim hΔf_abs_lim i j
  have hS_lim := condExp_spsa_S_ij_tendsto hn hf_meas hc₀ hc_pos hc_eq hc_zero hx_meas hξ_meas
    hξ_law hε_plus_meas hε_minus_meas hg_eq (fun k ↦ (hL2_all k).2.2.2.2.1)
    (fun k ↦ (hL2_all k).2.2.2.2.2.1) (fun k ↦ (hL2_all k).2.2.2.2.2.2.1) hσ_lim hΔf_abs_lim
    hΔf_sq_lim i j hS_int (hce_raw i j)
  have hD_pull : ∀ k, P[fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
        (spsa1ADir (gHat k ω') (ξHat k ω') i * spsa1ADir (gHat k ω') (ξHat k ω') j) | ℱ k] =ᵐ[P]
      fun ω ↦ (k : ℝ) ^ (-2 * γ) *
        P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') i *
          spsa1ADir (gHat k ω') (ξHat k ω') j | ℱ k] ω := fun k ↦
    condExp_smul ((k : ℝ) ^ (-2 * γ))
      (fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') i * spsa1ADir (gHat k ω') (ξHat k ω') j) (ℱ k)
  filter_upwards [ae_all_iff.mpr hij_step1, ae_all_iff.mpr hD_split, ae_all_iff.mpr hD_pull,
    hS_lim, hR_ce_zero, hij_bias_zero] with ω hstep hsplit hpull hS hR hbias
  have hmain : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-2 * γ) *
      P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') i *
        spsa1ADir (gHat k ω') (ξHat k ω') j | ℱ k] ω)
      atTop (𝓝 ((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * (if i = j then σSq else 0))) := by
    have hsum := hS.add hR
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by rw [← hsplit k, hpull k]
  have hlim' := (hmain.sub hbias).congr fun k ↦ by rw [← mul_sub, ← hstep k]
  rw [sub_zero] at hlim'
  have hval : (((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
      (1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * (if i = j then σSq else 0) := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rwa [hval]

end Papers.arxiv_2203_03075
