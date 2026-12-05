module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13638.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# HARQ-CC Mellin-Barnes Residue Algebra, Binomial Expansion, and Combining Gain

This module formalizes the algebraic and special-function identities for HARQ with Chase combining
(HARQ-CC) from Section III-B.2 and Appendix B of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`):

1. **Appendix B residue coefficients and pole limits (`\eqref{eqn:res}`)**:
   - `harqCCResidueCoeffB` (`B_k`) and `harqCCResidueCoeffC` (`C_k`), together with exact residue
     limits `tendsto_harqCC_residue_phi` at `s = ϕ` and `tendsto_harqCC_residue_mu_alpha` at
     `s = μ * α`.
2. **Binomial-product expansion and dominant-pole exponent minimization
   (`\eqref{eqn:cc_1}`–`\eqref{eqn:cc_int}`)**:
   - `prod_add_rpow_eq_sum_bool` expanding `∏ k, (B * y^(-ϕ/2) + C * y^(-μ*α/2))` over
     `a : Fin M → Bool`.
   - `chaseCombiningExponent` together with `chaseCombiningExponent_min_of_pos` (minimized at
     `a = fun _ ↦ true` when `0 < α * μ - ϕ`) and `chaseCombiningExponent_min_of_neg` (minimized at
     `a = fun _ ↦ false` when `α * μ - ϕ < 0`).
   - `harqCC_asymptotic_algebra_of_pos` and `harqCC_asymptotic_algebra_of_neg` matching the
     dominant residue formula `\eqref{eqn:cc_int}` with
     `chaseCombiningGain * typeIAsymptoticOutage` (`\eqref{eqn:asy cc}`).
3. **Positivity and strict combining-gain bound (`\eqref{eqn:eta}`, L259)**:
   - `chaseCombiningGain_pos` and `chaseCombiningGain_lt_one` proving `0 < η < 1` for `M ≥ 2` via
     Bohr-Mollerup log-Gamma superadditivity.

## Main declarations

* `Papers.«arxiv-2209.13638».harqCCResidueCoeffB`, `Papers.«arxiv-2209.13638».harqCCResidueCoeffC`
* `Papers.«arxiv-2209.13638».tendsto_harqCC_residue_phi`,
  `Papers.«arxiv-2209.13638».tendsto_harqCC_residue_mu_alpha`
* `Papers.«arxiv-2209.13638».prod_add_rpow_eq_sum_bool`
* `Papers.«arxiv-2209.13638».chaseCombiningExponent`,
  `Papers.«arxiv-2209.13638».chaseCombiningExponent_min_of_pos`,
  `Papers.«arxiv-2209.13638».chaseCombiningExponent_min_of_neg`
* `Papers.«arxiv-2209.13638».harqCC_asymptotic_algebra_of_pos`,
  `Papers.«arxiv-2209.13638».harqCC_asymptotic_algebra_of_neg`
* `Papers.«arxiv-2209.13638».chaseCombiningGain_pos`,
  `Papers.«arxiv-2209.13638».chaseCombiningGain_lt_one`

## Source correspondence

* `thz-harq_202107042109.tex`:
  - `\eqref{eqn:eta}` (L240–245, L259): `chaseCombiningGain_pos`, `chaseCombiningGain_lt_one`.
  - `\label{eqn:CC}`, `\eqref{eqn:res}` (L327–352): `harqCCResidueCoeffB`,
    `harqCCResidueCoeffC`, `tendsto_harqCC_residue_phi`, `tendsto_harqCC_residue_mu_alpha`.
  - `\eqref{eqn:cc_1}`–`\eqref{eqn:cc_int}` (L381–432): `prod_add_rpow_eq_sum_bool`,
    `chaseCombiningExponent`, `chaseCombiningExponent_min_of_pos`,
    `chaseCombiningExponent_min_of_neg`, `harqCC_asymptotic_algebra_of_pos`,
    `harqCC_asymptotic_algebra_of_neg`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Nat

namespace Papers.arxiv_2209_13638

/-! ### 1. Appendix B Residue Coefficients and Pole Limits -/

/-- Dominant residue coefficient `B_k` at `s = ϕ` in the Mellin-Barnes expansion of the HARQ-CC
MGF (`\eqref{eqn:res}`). -/
def harqCCResidueCoeffB (α μ ϕ S_0 h_hat h_l : ℝ) : ℝ :=
  Real.Gamma (ϕ / 2) * Real.Gamma (μ - ϕ / α) *
    ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-ϕ)

/-- Unfolding lemma for `harqCCResidueCoeffB`. -/
theorem harqCCResidueCoeffB_def (α μ ϕ S_0 h_hat h_l : ℝ) :
    harqCCResidueCoeffB α μ ϕ S_0 h_hat h_l =
      Real.Gamma (ϕ / 2) * Real.Gamma (μ - ϕ / α) *
        ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-ϕ) := by
  rfl

/-- Dominant residue coefficient `C_k` at `s = μ * α` in the Mellin-Barnes expansion of the
HARQ-CC MGF (`\eqref{eqn:res}`). -/
def harqCCResidueCoeffC (α μ ϕ S_0 h_hat h_l : ℝ) : ℝ :=
  (α / (ϕ - μ * α)) * Real.Gamma (μ * α / 2) *
    ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-(μ * α))

/-- Unfolding lemma for `harqCCResidueCoeffC`. -/
theorem harqCCResidueCoeffC_def (α μ ϕ S_0 h_hat h_l : ℝ) :
    harqCCResidueCoeffC α μ ϕ S_0 h_hat h_l =
      (α / (ϕ - μ * α)) * Real.Gamma (μ * α / 2) *
        ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-(μ * α)) := by
  rfl

private lemma continuousAt_real_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt Real.Gamma x := by
  refine (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma mellin_base_pos {α μ S_0 h_hat h_l ρ t : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hhl : h_l ≠ 0) (hρ : 0 < ρ) (ht : 0 < t) :
    0 < (ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α)) := by
  have h1 : 0 < ρ * h_l ^ 2 * t := by positivity
  have h2 : 0 < μ / (h_hat ^ α * S_0 ^ α) := by positivity
  positivity

private lemma mellin_base_rpow_split {α μ S_0 h_hat h_l ρ t s : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hhl : h_l ≠ 0) (hρ : 0 < ρ) (ht : 0 < t) :
    ((ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-s) =
      ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-s) *
        (ρ * t) ^ (-s / 2) := by
  have hhl2 : 0 < h_l ^ 2 := sq_pos_of_ne_zero hhl
  have hrt : 0 < ρ * t := mul_pos hρ ht
  have hbase : 0 < (h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α)) := by
    positivity
  have h1 : (ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) =
      (h_l ^ 2) ^ (1 / 2 : ℝ) * (ρ * t) ^ (1 / 2 : ℝ) := by
    rw [show ρ * h_l ^ 2 * t = h_l ^ 2 * (ρ * t) by ring,
      Real.mul_rpow hhl2.le hrt.le]
  rw [h1, mul_assoc, mul_comm ((ρ * t) ^ (1 / 2 : ℝ)), ← mul_assoc,
    Real.mul_rpow hbase.le (Real.rpow_nonneg hrt.le _), ← Real.rpow_mul hrt.le]
  congr 2
  ring

/-- Exact residue evaluation at `s = ϕ` (`\eqref{eqn:res}`, L339 & L342):
`-lim_{s → ϕ} (s - ϕ) * (Γ(s/2) Γ(ϕ - s) Γ(μ - s/α) / Γ(1 + ϕ - s)) * A^{-s}` equals
`B_k * (ρ t)^{-ϕ/2}` when `0 < α * μ - ϕ`. -/
theorem tendsto_harqCC_residue_phi {α μ ϕ S_0 h_hat h_l ρ t : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hρ : 0 < ρ) (ht : 0 < t) (hdom : 0 < α * μ - ϕ) :
    Tendsto
      (fun s : ℝ ↦ -(s - ϕ) *
        (Real.Gamma (s / 2) * Real.Gamma (ϕ - s) * Real.Gamma (μ - s / α) /
          Real.Gamma (1 + ϕ - s)) *
        ((ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-s))
      (𝓝[≠] ϕ)
      (𝓝 (harqCCResidueCoeffB α μ ϕ S_0 h_hat h_l * (ρ * t) ^ (-ϕ / 2))) := by
  let A : ℝ := (ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))
  have hA : 0 < A := mellin_base_pos hμ hS hh hhl hρ ht
  have hcont :
      ContinuousAt (fun s : ℝ ↦ Real.Gamma (s / 2) * Real.Gamma (μ - s / α) * A ^ (-s)) ϕ := by
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact (continuousAt_real_gamma_of_pos (half_pos hϕ)).comp
        (f := fun s : ℝ ↦ s / 2) (continuousAt_id.div_const 2)
    · have hpos : 0 < μ - ϕ / α := by
        rw [sub_pos, div_lt_iff₀ hα]
        linarith
      exact (continuousAt_real_gamma_of_pos hpos).comp
        (f := fun s : ℝ ↦ μ - s / α) (continuousAt_const.sub (continuousAt_id.div_const α))
    · exact (Real.continuousAt_const_rpow hA.ne').comp (f := fun s : ℝ ↦ -s) continuousAt_neg
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] ϕ,
      -(s - ϕ) *
        (Real.Gamma (s / 2) * Real.Gamma (ϕ - s) * Real.Gamma (μ - s / α) /
          Real.Gamma (1 + ϕ - s)) * A ^ (-s) =
      Real.Gamma (s / 2) * Real.Gamma (μ - s / α) * A ^ (-s) := by
    have hball : Metric.ball ϕ 1 ∈ 𝓝 ϕ := Metric.ball_mem_nhds ϕ zero_lt_one
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with s hs_ne hs_ball
    have hps_ne : ϕ - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs_ne)
    have hG_ne : Real.Gamma (ϕ - s) ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs_ball
      have habs : |ϕ - s| = (m : ℝ) := by
        rw [hm, abs_neg, Nat.abs_cast]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.cast_zero, neg_zero] at hm
        exact hps_ne hm
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm0)
        rw [abs_sub_comm] at hs_ball
        linarith
    have hG1 : Real.Gamma (1 + ϕ - s) = (ϕ - s) * Real.Gamma (ϕ - s) := by
      rw [show 1 + ϕ - s = (ϕ - s) + 1 by ring, Real.Gamma_add_one hps_ne]
    rw [hG1]
    field_simp [hps_ne, hG_ne]
    ring
  have hlim := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  have heq_val : Real.Gamma (ϕ / 2) * Real.Gamma (μ - ϕ / α) * A ^ (-ϕ) =
      harqCCResidueCoeffB α μ ϕ S_0 h_hat h_l * (ρ * t) ^ (-ϕ / 2) := by
    dsimp [A]
    rw [harqCCResidueCoeffB_def, mellin_base_rpow_split hμ hS hh hhl hρ ht]
    ring
  rwa [heq_val] at hlim

/-- Exact residue evaluation at `s = μ * α` (`\eqref{eqn:res}`, L340 & L342):
`-lim_{s → μ * α} (s - μ * α) * (Γ(s/2) Γ(ϕ - s) Γ(μ - s/α) / Γ(1 + ϕ - s)) * A^{-s}`
equals `C_k * (ρ t)^{-μ α / 2}` when `α * μ - ϕ < 0`. -/
theorem tendsto_harqCC_residue_mu_alpha {α μ ϕ S_0 h_hat h_l ρ t : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hρ : 0 < ρ) (ht : 0 < t) (hdom : α * μ - ϕ < 0) :
    Tendsto
      (fun s : ℝ ↦ -(s - μ * α) *
        (Real.Gamma (s / 2) * Real.Gamma (ϕ - s) * Real.Gamma (μ - s / α) /
          Real.Gamma (1 + ϕ - s)) *
        ((ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-s))
      (𝓝[≠] (μ * α))
      (𝓝 (harqCCResidueCoeffC α μ ϕ S_0 h_hat h_l * (ρ * t) ^ (-(μ * α) / 2))) := by
  let A : ℝ := (ρ * h_l ^ 2 * t) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))
  have hA : 0 < A := mellin_base_pos hμ hS hh hhl hρ ht
  have hϕ_sub : 0 < ϕ - μ * α := by linarith
  have hcont : ContinuousAt
      (fun s : ℝ ↦ (α / (ϕ - s)) * Real.Gamma (s / 2) * Real.Gamma (μ - s / α + 1) * A ^ (-s))
      (μ * α) := by
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) ?_
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) hϕ_sub.ne'
    · exact (continuousAt_real_gamma_of_pos (half_pos (mul_pos hμ hα))).comp
        (f := fun s : ℝ ↦ s / 2) (continuousAt_id.div_const 2)
    · have h1 : 0 < μ - (μ * α) / α + 1 := by
        rw [mul_div_cancel_right₀ _ hα.ne', sub_self, zero_add]
        exact zero_lt_one
      exact (continuousAt_real_gamma_of_pos h1).comp
        (f := fun s : ℝ ↦ μ - s / α + 1)
        ((continuousAt_const.sub (continuousAt_id.div_const α)).add continuousAt_const)
    · exact (Real.continuousAt_const_rpow hA.ne').comp (f := fun s : ℝ ↦ -s) continuousAt_neg
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] (μ * α),
      -(s - μ * α) *
        (Real.Gamma (s / 2) * Real.Gamma (ϕ - s) * Real.Gamma (μ - s / α) /
          Real.Gamma (1 + ϕ - s)) * A ^ (-s) =
      (α / (ϕ - s)) * Real.Gamma (s / 2) * Real.Gamma (μ - s / α + 1) * A ^ (-s) := by
    have hopen : Iio ϕ ∈ 𝓝 (μ * α) := Iio_mem_nhds (by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with s hs_ne hs_lt
    have hps_pos : 0 < ϕ - s := sub_pos.2 hs_lt
    have hps_ne : ϕ - s ≠ 0 := hps_pos.ne'
    have hG_phi_ne : Real.Gamma (ϕ - s) ≠ 0 := (Real.Gamma_pos_of_pos hps_pos).ne'
    have hu_ne : μ - s / α ≠ 0 := by
      intro hu
      have : s = μ * α := by
        have := sub_eq_zero.1 hu
        exact (div_eq_iff hα.ne').1 this.symm
      exact hs_ne this
    have hG1 : Real.Gamma (1 + ϕ - s) = (ϕ - s) * Real.Gamma (ϕ - s) := by
      rw [show 1 + ϕ - s = (ϕ - s) + 1 by ring, Real.Gamma_add_one hps_ne]
    have hG2 : Real.Gamma (μ - s / α + 1) = (μ - s / α) * Real.Gamma (μ - s / α) :=
      Real.Gamma_add_one hu_ne
    rw [hG1, hG2]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp [hps_ne, hG_phi_ne, hα_ne]
    ring
  have hlim := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  have heq_val :
      (α / (ϕ - μ * α)) * Real.Gamma (μ * α / 2) * Real.Gamma (μ - (μ * α) / α + 1) *
        A ^ (-(μ * α)) =
      harqCCResidueCoeffC α μ ϕ S_0 h_hat h_l * (ρ * t) ^ (-(μ * α) / 2) := by
    dsimp [A]
    rw [mul_div_cancel_right₀ _ hα.ne', sub_self, zero_add, Real.Gamma_one, mul_one,
      harqCCResidueCoeffC_def, mellin_base_rpow_split hμ hS hh hhl hρ ht]
    ring
  rwa [heq_val] at hlim

/-! ### 2. Binomial-Product Expansion and Dominant-Pole Exponent Minimization -/

/-- Binomial-product expansion over `Fin M → Bool` (`\eqref{eqn:cc_1}`, L383–389):
`∏ k, (B * y^(-ϕ/2) + C * y^(-μ*α/2))` expands as the sum over `a : Fin M → Bool` of
`(∏ k, if a k then B else C) * y^(-(M * (μ*α/2) + ((ϕ - μ*α)/2) * ∑ k, if a k then 1 else 0))`.
-/
theorem prod_add_rpow_eq_sum_bool (α μ ϕ : ℝ) (M : ℕ) (B C y : ℝ) (hy : 0 < y) :
    ∏ _k : Fin M, (B * y ^ (-ϕ / 2) + C * y ^ (-μ * α / 2)) =
      ∑ a : Fin M → Bool,
        (∏ k : Fin M, (if a k then B else C)) *
          y ^ (-((M : ℝ) * (μ * α / 2) + ((ϕ - μ * α) / 2) *
            (∑ k : Fin M, if a k then (1 : ℝ) else 0))) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Fin.prod_univ_succ, ih,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (M + 1) ↦ Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool, add_mul]
    simp only [Fin.consEquiv_apply, Finset.mul_sum, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmul :
          B * y ^ (-ϕ / 2) *
            ((∏ k : Fin M, if a k = true then B else C) *
              y ^ (-((M : ℝ) * (μ * α / 2) +
                ∑ i : Fin M, ((ϕ - μ * α) / 2) * if a i = true then (1 : ℝ) else 0))) =
          (B * ∏ k : Fin M, if a k = true then B else C) *
            (y ^ (-ϕ / 2) * y ^ (-((M : ℝ) * (μ * α / 2) +
              ∑ i : Fin M, ((ϕ - μ * α) / 2) * if a i = true then (1 : ℝ) else 0))) := by
        ring
      rw [hmul, ← Real.rpow_add hy]
      congr 2
      simp only [← Finset.mul_sum]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hmul :
          C * y ^ (-μ * α / 2) *
            ((∏ k : Fin M, if a k = true then B else C) *
              y ^ (-((M : ℝ) * (μ * α / 2) +
                ∑ i : Fin M, ((ϕ - μ * α) / 2) * if a i = true then (1 : ℝ) else 0))) =
          (C * ∏ k : Fin M, if a k = true then B else C) *
            (y ^ (-μ * α / 2) * y ^ (-((M : ℝ) * (μ * α / 2) +
              ∑ i : Fin M, ((ϕ - μ * α) / 2) * if a i = true then (1 : ℝ) else 0))) := by
        ring
      rw [hmul, ← Real.rpow_add hy]
      congr 2
      simp only [← Finset.mul_sum]
      push_cast
      ring

/-- Exponent `M * (μ * α / 2) + ((ϕ - μ * α) / 2) * ∑_{k = 1}^M a_k` appearing in each
binomial term `a : Fin M → Bool` of `\eqref{eqn:cc_2}` (L394–397). -/
def chaseCombiningExponent (α μ ϕ : ℝ) {M : ℕ} (a : Fin M → Bool) : ℝ :=
  (M : ℝ) * (μ * α / 2) + ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0)

/-- Unfolding lemma for `chaseCombiningExponent`. -/
theorem chaseCombiningExponent_def (α μ ϕ : ℝ) {M : ℕ} (a : Fin M → Bool) :
    chaseCombiningExponent α μ ϕ a =
      (M : ℝ) * (μ * α / 2) + ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0) := by
  rfl

/-- Evaluation of `chaseCombiningExponent` at `a = fun _ ↦ true`. -/
@[simp]
theorem chaseCombiningExponent_true (α μ ϕ : ℝ) (M : ℕ) :
    chaseCombiningExponent α μ ϕ (fun _ : Fin M ↦ true) = ϕ * (M : ℝ) / 2 := by
  rw [chaseCombiningExponent_def]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  ring

/-- Evaluation of `chaseCombiningExponent` at `a = fun _ ↦ false`. -/
@[simp]
theorem chaseCombiningExponent_false (α μ ϕ : ℝ) (M : ℕ) :
    chaseCombiningExponent α μ ϕ (fun _ : Fin M ↦ false) = α * μ * (M : ℝ) / 2 := by
  rw [chaseCombiningExponent_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
  ring

/-- Dominant-exponent minimization in the pointing-error-dominated regime `0 < α * μ - ϕ`
(`\eqref{eqn:cc_2}` → `\eqref{eqn:cc_int}`, L397): `chaseCombiningExponent` is minimized at
`a = fun _ ↦ true` with minimum `ϕ * M / 2`, and strictly larger for every `a ≠ fun _ ↦ true`. -/
theorem chaseCombiningExponent_min_of_pos {α μ ϕ : ℝ} (hdom : 0 < α * μ - ϕ)
    {M : ℕ} (a : Fin M → Bool) :
    ϕ * (M : ℝ) / 2 ≤ chaseCombiningExponent α μ ϕ a ∧
      (chaseCombiningExponent α μ ϕ a = ϕ * (M : ℝ) / 2 ↔ a = fun _ ↦ true) := by
  have hsum_le : (∑ k : Fin M, if a k then (1 : ℝ) else 0) ≤ (M : ℝ) := by
    calc
      (∑ k : Fin M, if a k then (1 : ℝ) else 0) ≤ ∑ _k : Fin M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs <;> norm_num
      _ = (M : ℝ) := by simp
  have hcoeff_neg : (ϕ - μ * α) / 2 < 0 := by linarith
  have hle : ϕ * (M : ℝ) / 2 ≤ chaseCombiningExponent α μ ϕ a := by
    rw [← chaseCombiningExponent_true α μ ϕ M, chaseCombiningExponent_def,
      chaseCombiningExponent_def]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hmul : ((ϕ - μ * α) / 2) * (M : ℝ) ≤
        ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonpos_left hsum_le hcoeff_neg.le
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [← chaseCombiningExponent_true α μ ϕ M, chaseCombiningExponent_def,
      chaseCombiningExponent_def] at heq
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at heq
    have hsum_eq : (∑ k : Fin M, if a k then (1 : ℝ) else 0) = ∑ _k : Fin M, (1 : ℝ) := by
      have h1 : ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0) =
          ((ϕ - μ * α) / 2) * (M : ℝ) := by linarith
      simpa using mul_left_cancel₀ hcoeff_neg.ne h1
    rw [Finset.sum_eq_sum_iff_of_le (fun k _ ↦ by split_ifs <;> norm_num)] at hsum_eq
    funext k
    have hk := hsum_eq k (Finset.mem_univ k)
    cases h : a k <;> simp [h] at hk ⊢
  · rintro rfl
    exact chaseCombiningExponent_true α μ ϕ M

/-- Dominant-exponent minimization in the fading-dominated regime `α * μ - ϕ < 0`
(`\eqref{eqn:cc_2}` → `\eqref{eqn:cc_int}`, L397): `chaseCombiningExponent` is minimized at
`a = fun _ ↦ false` with minimum `α * μ * M / 2`, and strictly larger for every
`a ≠ fun _ ↦ false`. -/
theorem chaseCombiningExponent_min_of_neg {α μ ϕ : ℝ} (hdom : α * μ - ϕ < 0)
    {M : ℕ} (a : Fin M → Bool) :
    α * μ * (M : ℝ) / 2 ≤ chaseCombiningExponent α μ ϕ a ∧
      (chaseCombiningExponent α μ ϕ a = α * μ * (M : ℝ) / 2 ↔ a = fun _ ↦ false) := by
  have hsum_nonneg : 0 ≤ ∑ k : Fin M, if a k then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  have hcoeff_pos : 0 < (ϕ - μ * α) / 2 := by linarith
  have hle : α * μ * (M : ℝ) / 2 ≤ chaseCombiningExponent α μ ϕ a := by
    rw [← chaseCombiningExponent_false α μ ϕ M, chaseCombiningExponent_def,
      chaseCombiningExponent_def]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
    have hmul : 0 ≤ ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0) :=
      mul_nonneg hcoeff_pos.le hsum_nonneg
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [← chaseCombiningExponent_false α μ ϕ M, chaseCombiningExponent_def,
      chaseCombiningExponent_def] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero] at heq
    have hsum_eq : (∑ k : Fin M, if a k then (1 : ℝ) else 0) = 0 := by
      have h1 : ((ϕ - μ * α) / 2) * (∑ k : Fin M, if a k then (1 : ℝ) else 0) = 0 := by linarith
      exact (mul_eq_zero.1 h1).resolve_left hcoeff_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by split_ifs <;> norm_num)] at hsum_eq
    funext k
    have hk := hsum_eq k (Finset.mem_univ k)
    cases h : a k <;> simp [h] at hk ⊢
  · rintro rfl
    exact chaseCombiningExponent_false α μ ϕ M

private lemma base_const_rpow_eq {α μ S_0 h_hat h_l s : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hhl : h_l ≠ 0) :
    ((h_l ^ 2) ^ (1 / 2 : ℝ) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-(1 / α))) ^ (-s) =
      μ ^ (s / α) / (h_hat ^ s * S_0 ^ s * |h_l| ^ s) := by
  have hhl_abs : (h_l ^ 2) ^ (1 / 2 : ℝ) = |h_l| := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have habs_pos : 0 < |h_l| := abs_pos.2 hhl
  have hbase_pos : 0 < μ / (h_hat ^ α * S_0 ^ α) := by positivity
  rw [hhl_abs, Real.mul_rpow habs_pos.le (Real.rpow_nonneg hbase_pos.le _),
    ← Real.rpow_mul hbase_pos.le,
    show -(1 / α) * -s = s / α by field_simp [hα.ne'],
    Real.div_rpow hμ.le (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hS.le _),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hS.le,
    mul_div_cancel₀ _ hα.ne', Real.rpow_neg habs_pos.le]
  ring

/-- Exact algebraic equivalence between the dominant-pole residue formula (`\eqref{eqn:cc_int}`)
and `chaseCombiningGain * typeIAsymptoticOutage` (`\eqref{eqn:asy cc}`) in the
pointing-error-dominated regime `0 < α * μ - ϕ`. -/
theorem harqCC_asymptotic_algebra_of_pos {α μ ϕ S_0 h_hat h_l R ρ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hρ : 0 < ρ) (hdom : 0 < α * μ - ϕ) (M : ℕ) :
    (ϕ / (2 * Real.Gamma μ)) ^ M *
        (harqCCResidueCoeffB α μ ϕ S_0 h_hat h_l ^ M / Real.Gamma (ϕ * (M : ℝ) / 2 + 1)) *
        (((2 : ℝ) ^ R - 1) / ρ) ^ (ϕ * (M : ℝ) / 2) =
      chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ := by
  rw [chaseCombiningGain_of_pos hdom, typeIAsymptoticOutage_of_pos hdom, harqCCResidueCoeffB_def,
    base_const_rpow_eq hα hμ hS hh hhl]
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  have hG_rec : (ϕ / 2) * Real.Gamma (ϕ / 2) = Real.Gamma (ϕ / 2 + 1) :=
    (Real.Gamma_add_one (half_pos hϕ).ne').symm
  have harg : μ - ϕ / α = (α * μ - ϕ) / α := by field_simp [hα.ne']
  have h_rpow_M : (((2 : ℝ) ^ R - 1) / ρ) ^ (ϕ * (M : ℝ) / 2) =
      ((((2 : ℝ) ^ R - 1) ^ (ϕ / 2)) / (ρ ^ (ϕ / 2))) ^ M := by
    rw [Real.div_rpow h2R.le hρ.le,
      show ϕ * (M : ℝ) / 2 = (ϕ / 2) * (M : ℝ) by ring,
      Real.rpow_mul h2R.le, Real.rpow_mul hρ.le,
      Real.rpow_natCast, Real.rpow_natCast, div_pow]
  rw [harg, h_rpow_M, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← mul_pow, ← mul_pow, ← mul_pow]
  congr 2
  have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hh_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have hS_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
  have habs_ne : |h_l| ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
  have hρ_ne : ρ ^ (ϕ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  calc
    ϕ / (2 * Real.Gamma μ) *
        (Real.Gamma (ϕ / 2) * Real.Gamma ((α * μ - ϕ) / α) *
          (μ ^ (ϕ / α) / (h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ))) *
        (((2 : ℝ) ^ R - 1) ^ (ϕ / 2) / ρ ^ (ϕ / 2))
      = ((ϕ / 2) * Real.Gamma (ϕ / 2)) *
          (Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2) /
            (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) := by
        field_simp [hGμ_ne, hh_ne, hS_ne, habs_ne, hρ_ne]
    _ = Real.Gamma (ϕ / 2 + 1) *
          (Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2) /
            (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) := by
        rw [hG_rec]

/-- Exact algebraic equivalence between the dominant-pole residue formula (`\eqref{eqn:cc_int}`)
and `chaseCombiningGain * typeIAsymptoticOutage` (`\eqref{eqn:asy cc}`) in the
fading-dominated regime `α * μ - ϕ < 0`. -/
theorem harqCC_asymptotic_algebra_of_neg {α μ ϕ S_0 h_hat h_l R ρ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hρ : 0 < ρ) (hdom : α * μ - ϕ < 0) (M : ℕ) :
    (ϕ / (2 * Real.Gamma μ)) ^ M *
        (harqCCResidueCoeffC α μ ϕ S_0 h_hat h_l ^ M / Real.Gamma (μ * α * (M : ℝ) / 2 + 1)) *
        (((2 : ℝ) ^ R - 1) / ρ) ^ (μ * α * (M : ℝ) / 2) =
      chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ := by
  rw [chaseCombiningGain_of_neg hdom, typeIAsymptoticOutage_of_neg hdom, harqCCResidueCoeffC_def,
    base_const_rpow_eq hα hμ hS hh hhl]
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  have hG_rec : (μ * α / 2) * Real.Gamma (μ * α / 2) = Real.Gamma (μ * α / 2 + 1) :=
    (Real.Gamma_add_one (half_pos (mul_pos hμ hα)).ne').symm
  have hμ_rpow : μ ^ (μ * α / α) / μ = μ ^ (μ - 1) := by
    rw [mul_div_cancel_right₀ _ hα.ne', Real.rpow_sub hμ, Real.rpow_one]
  have h_rpow_M : (((2 : ℝ) ^ R - 1) / ρ) ^ (μ * α * (M : ℝ) / 2) =
      ((((2 : ℝ) ^ R - 1) ^ (α * μ / 2)) / (ρ ^ (α * μ / 2))) ^ M := by
    rw [Real.div_rpow h2R.le hρ.le,
      show μ * α * (M : ℝ) / 2 = (α * μ / 2) * (M : ℝ) by ring,
      Real.rpow_mul h2R.le, Real.rpow_mul hρ.le,
      Real.rpow_natCast, Real.rpow_natCast, div_pow]
  rw [h_rpow_M, ← mul_div_assoc, div_mul_eq_mul_div,
    div_mul_eq_mul_div (Real.Gamma (μ * α / 2 + 1) ^ M), ← mul_pow, ← mul_pow, ← mul_pow]
  congr 2
  have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hϕ_sub_ne : ϕ - α * μ ≠ 0 := by linarith
  have hϕ_sub_eq : ϕ - μ * α = ϕ - α * μ := by ring
  have hh_ne : h_hat ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have hS_ne : S_0 ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
  have habs_ne : |h_l| ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
  have hρ_ne : ρ ^ (α * μ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hpow_comm : h_hat ^ (μ * α) * S_0 ^ (μ * α) * |h_l| ^ (μ * α) =
      h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ) := by
    rw [mul_comm μ α]
  rw [hϕ_sub_eq, hpow_comm]
  calc
    ϕ / (2 * Real.Gamma μ) *
        (α / (ϕ - α * μ) * Real.Gamma (μ * α / 2) *
          (μ ^ (μ * α / α) / (h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ)))) *
        (((2 : ℝ) ^ R - 1) ^ (α * μ / 2) / ρ ^ (α * μ / 2))
      = ((μ * α / 2) * Real.Gamma (μ * α / 2)) *
          (ϕ * (μ ^ (μ * α / α) / μ) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2) /
            (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ) *
              ρ ^ (α * μ / 2))) := by
        field_simp [hGμ_ne, hϕ_sub_ne, hh_ne, hS_ne, habs_ne, hρ_ne, hμ_ne]
    _ = Real.Gamma (μ * α / 2 + 1) *
          (ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2) /
            (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ) *
              ρ ^ (α * μ / 2))) := by
        rw [hμ_rpow, hG_rec]

/-! ### 3. Strict Combining Gain (`η < 1` for `M ≥ 2`, `\eqref{eqn:eta}`, L259) -/

private lemma log_nat_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ m ∈ Finset.range n, Real.log ((m : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)),
      ih, Finset.sum_range_succ, add_comm]
    push_cast
    rfl

private lemma logGammaSeq_add_le_logGammaSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.BohrMollerup.logGammaSeq a n + Real.BohrMollerup.logGammaSeq b n +
        Real.log (a * b / (a + b)) + Real.log (1 + a * b / (a + b + 1)) ≤
      Real.BohrMollerup.logGammaSeq (a + b) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  have hrange : ∀ f : ℕ → ℝ,
      ∑ m ∈ Finset.range (k + 1 + 1), f m = f 0 + ∑ m ∈ Finset.range (k + 1), f (m + 1) := by
    intro f
    rw [Finset.sum_range_succ', add_comm]
  have hsum_terms :
      ∑ x ∈ Finset.range (k + 1),
        (Real.log ((x : ℝ) + 1) + Real.log (a + b + ((x + 1 : ℕ) : ℝ)) -
          Real.log (a + ((x + 1 : ℕ) : ℝ)) - Real.log (b + ((x + 1 : ℕ) : ℝ))) ≤
      -Real.log (1 + a * b / (a + b + 1)) := by
    rw [Finset.sum_range_succ']
    have hrest :
        ∑ x ∈ Finset.range k,
          (Real.log (((x + 1 : ℕ) : ℝ) + 1) +
            Real.log (a + b + ((x + 1 + 1 : ℕ) : ℝ)) -
            Real.log (a + ((x + 1 + 1 : ℕ) : ℝ)) -
            Real.log (b + ((x + 1 + 1 : ℕ) : ℝ))) ≤ 0 := by
      refine Finset.sum_nonpos fun x _ ↦ ?_
      have hx1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) + 1 := by positivity
      have hx2 : (0 : ℝ) < a + b + ((x + 1 + 1 : ℕ) : ℝ) := by positivity
      have hx3 : (0 : ℝ) < a + ((x + 1 + 1 : ℕ) : ℝ) := by positivity
      have hx4 : (0 : ℝ) < b + ((x + 1 + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_mul hx1.ne' hx2.ne', sub_sub, ← Real.log_mul hx3.ne' hx4.ne', sub_nonpos]
      refine Real.log_le_log (mul_pos hx1 hx2) ?_
      push_cast
      nlinarith
    have hfirst :
        Real.log ((0 : ℝ) + 1) + Real.log (a + b + ((0 + 1 : ℕ) : ℝ)) -
          Real.log (a + ((0 + 1 : ℕ) : ℝ)) - Real.log (b + ((0 + 1 : ℕ) : ℝ)) =
        -Real.log (1 + a * b / (a + b + 1)) := by
      have h1 : (0 : ℝ) < a + 1 := by linarith
      have h2 : (0 : ℝ) < b + 1 := by linarith
      have h3 : (0 : ℝ) < a + b + 1 := by linarith
      have hrat : 1 + a * b / (a + b + 1) = (a + 1) * (b + 1) / (a + b + 1) := by
        field_simp [h3.ne']
        ring
      simp only [zero_add, Real.log_one, Nat.cast_one]
      rw [hrat, Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
    linarith
  have hzero :
      Real.log (a * b / (a + b)) - Real.log (a + (0 : ℕ)) - Real.log (b + (0 : ℕ)) +
        Real.log (a + b + (0 : ℕ)) = 0 := by
    have hab : 0 < a + b := add_pos ha hb
    simp only [Nat.cast_zero, add_zero]
    rw [Real.log_div (mul_pos ha hb).ne' hab.ne', Real.log_mul ha.ne' hb.ne']
    ring
  rw [Real.BohrMollerup.logGammaSeq, Real.BohrMollerup.logGammaSeq,
    Real.BohrMollerup.logGammaSeq, hrange, hrange, hrange, log_nat_factorial_eq_sum (k + 1)]
  have hcombine :
      (a * Real.log ((k.succ : ℕ) : ℝ) +
          ∑ m ∈ Finset.range (k + 1), Real.log ((m : ℝ) + 1) -
          (Real.log (a + (0 : ℕ)) +
            ∑ m ∈ Finset.range (k + 1), Real.log (a + ((m + 1 : ℕ) : ℝ)))) +
        (b * Real.log ((k.succ : ℕ) : ℝ) +
            ∑ m ∈ Finset.range (k + 1), Real.log ((m : ℝ) + 1) -
          (Real.log (b + (0 : ℕ)) +
            ∑ m ∈ Finset.range (k + 1), Real.log (b + ((m + 1 : ℕ) : ℝ)))) +
        Real.log (a * b / (a + b)) + Real.log (1 + a * b / (a + b + 1)) -
      ((a + b) * Real.log ((k.succ : ℕ) : ℝ) +
          ∑ m ∈ Finset.range (k + 1), Real.log ((m : ℝ) + 1) -
        (Real.log (a + b + (0 : ℕ)) +
          ∑ m ∈ Finset.range (k + 1), Real.log (a + b + ((m + 1 : ℕ) : ℝ)))) =
      (∑ x ∈ Finset.range (k + 1),
        (Real.log ((x : ℝ) + 1) + Real.log (a + b + ((x + 1 : ℕ) : ℝ)) -
          Real.log (a + ((x + 1 : ℕ) : ℝ)) - Real.log (b + ((x + 1 : ℕ) : ℝ)))) +
      Real.log (1 + a * b / (a + b + 1)) +
      (Real.log (a * b / (a + b)) - Real.log (a + (0 : ℕ)) - Real.log (b + (0 : ℕ)) +
        Real.log (a + b + (0 : ℕ))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  linarith

private lemma gamma_add_one_mul_lt_gamma_add_add_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.Gamma (a + 1) * Real.Gamma (b + 1) < Real.Gamma (a + b + 1) := by
  have h1 := Real.BohrMollerup.tendsto_log_gamma ha
  have h2 := Real.BohrMollerup.tendsto_log_gamma hb
  have h3 := Real.BohrMollerup.tendsto_log_gamma (add_pos ha hb)
  have hlim :
      Real.log (Real.Gamma a) + Real.log (Real.Gamma b) +
          Real.log (a * b / (a + b)) + Real.log (1 + a * b / (a + b + 1)) ≤
        Real.log (Real.Gamma (a + b)) :=
    le_of_tendsto_of_tendsto (((h1.add h2).add tendsto_const_nhds).add tendsto_const_nhds) h3
      ((eventually_ge_atTop 1).mono fun n hn ↦ logGammaSeq_add_le_logGammaSeq ha hb hn)
  have hlog_pos : 0 < Real.log (1 + a * b / (a + b + 1)) := by
    refine Real.log_pos ?_
    have : 0 < a * b / (a + b + 1) := by positivity
    linarith
  have hlt_log :
      Real.log (Real.Gamma a * Real.Gamma b * (a * b / (a + b))) <
        Real.log (Real.Gamma (a + b)) := by
    rw [Real.log_mul (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)).ne'
        (by positivity),
      Real.log_mul (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne']
    linarith
  have hlt_raw : Real.Gamma a * Real.Gamma b * (a * b / (a + b)) < Real.Gamma (a + b) :=
    (Real.log_lt_log_iff
      (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)) (by positivity))
      (Real.Gamma_pos_of_pos (add_pos ha hb))).1 hlt_log
  have hmul_ab : Real.Gamma a * Real.Gamma b * (a * b) < (a + b) * Real.Gamma (a + b) := by
    have hab : 0 < a + b := add_pos ha hb
    have h1 := mul_lt_mul_of_pos_left hlt_raw hab
    have h_lhs : (a + b) * (Real.Gamma a * Real.Gamma b * (a * b / (a + b))) =
        Real.Gamma a * Real.Gamma b * (a * b) := by
      field_simp [hab.ne']
    rwa [h_lhs] at h1
  rw [Real.Gamma_add_one ha.ne', Real.Gamma_add_one hb.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  linarith

private lemma gamma_add_one_pow_lt_gamma_mul_add_one {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : 2 ≤ M) :
    Real.Gamma (x + 1) ^ M < Real.Gamma ((M : ℝ) * x + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_ofNat, pow_two]
    simpa [two_mul, add_assoc] using gamma_add_one_mul_lt_gamma_add_add_one hx hx
  | succ k ih =>
    have ih' := ih (Nat.le_add_right 2 k)
    have hM_pos : 0 < ((2 + k : ℕ) : ℝ) * x := by positivity
    have hstep := gamma_add_one_mul_lt_gamma_add_add_one hM_pos hx
    have hG_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hexp_eq : ((2 + k : ℕ) : ℝ) * x + x + 1 = ((2 + (k + 1) : ℕ) : ℝ) * x + 1 := by
      push_cast
      ring
    rw [hexp_eq] at hstep
    calc
      Real.Gamma (x + 1) ^ (2 + (k + 1))
        = Real.Gamma (x + 1) ^ (2 + k) * Real.Gamma (x + 1) := pow_succ _ _
      _ < Real.Gamma (((2 + k : ℕ) : ℝ) * x + 1) * Real.Gamma (x + 1) :=
          mul_lt_mul_of_pos_right ih' hG_pos
      _ < Real.Gamma (((2 + (k + 1) : ℕ) : ℝ) * x + 1) := hstep

/-- Positivity of the HARQ-CC combining gain factor `η = chaseCombiningGain α μ ϕ M`
(`\eqref{eqn:eta}`). -/
theorem chaseCombiningGain_pos {α μ ϕ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ)
    (hdom : α * μ - ϕ ≠ 0) (M : ℕ) :
    0 < chaseCombiningGain α μ ϕ M := by
  rcases lt_or_gt_of_ne hdom with hneg | hpos
  · rw [chaseCombiningGain_of_neg hneg]
    have h1 : 0 < Real.Gamma (μ * α / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (μ * α * (M : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  · rw [chaseCombiningGain_of_pos hpos]
    have h1 : 0 < Real.Gamma (ϕ / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (ϕ * (M : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity

/-- Strict combining-gain bound `η < 1` for `M ≥ 2` (`\eqref{eqn:eta}`, L259): for every
`M ≥ 2` and positive parameters `α, μ, ϕ` (`α * μ - ϕ ≠ 0`), `chaseCombiningGain α μ ϕ M < 1`,
certifying that HARQ-CC strictly outperforms Type-I HARQ in high-SNR outage probability. -/
theorem chaseCombiningGain_lt_one {α μ ϕ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ)
    (hdom : α * μ - ϕ ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    chaseCombiningGain α μ ϕ M < 1 := by
  rcases lt_or_gt_of_ne hdom with hneg | hpos
  · rw [chaseCombiningGain_of_neg hneg]
    have h2 : 0 < Real.Gamma (μ * α * (M : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [div_lt_one h2]
    have hlt := gamma_add_one_pow_lt_gamma_mul_add_one (half_pos (mul_pos hμ hα)) hM
    rwa [show (M : ℝ) * (μ * α / 2) + 1 = μ * α * (M : ℝ) / 2 + 1 by ring] at hlt
  · rw [chaseCombiningGain_of_pos hpos]
    have h2 : 0 < Real.Gamma (ϕ * (M : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [div_lt_one h2]
    have hlt := gamma_add_one_pow_lt_gamma_mul_add_one (half_pos hϕ) hM
    rwa [show (M : ℝ) * (ϕ / 2) + 1 = ϕ * (M : ℝ) / 2 + 1 by ring] at hlt

end Papers.arxiv_2209_13638
