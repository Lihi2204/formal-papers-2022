/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_06395.OneDimAsymptotics
public import Papers.arxiv_2210_06395.SphereThree

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Massless $S_R^3$ Spectral Action Asymptotics for `arXiv:2210.06395`

Section 7 (`asyquJTPArev.tex`, L917–966) of Fabio Ciolli and Francesco Fidaleo,
*"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`):

* Exact series transformation `\eqref{esvarg1}` (`sphereThreeMasslessNumber_eq_diff` and
  `sphereThreeMasslessNumber_eq_tsum_genPlanckKernel`, L936–951) expressing the massless $S_R^3$
  particle-number spectral action in terms of `genPlanckKernel`.
* Explicit $q = 0$ closed form `z * h / (2 * sinh^3 (β c ħ / (2 R)))` (`L952`).
* Proposition `\ref{masswr}` (`\eqref{esvarg101}`, L920–931): all-orders Poincaré Euler–Maclaurin
  asymptotic expansion with `O(β^{N+1})` quantitative remainder and explicit leading `β^{-3}` term,
  together with the spectral-action statement on `sphereThreeDiracOp`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_06395

private lemma isAdmissibleActivity_one_of_zero {q β z : ℝ} (h : IsAdmissibleActivity q β 0 z) :
    IsAdmissibleActivity q 1 0 z := by
  rw [isAdmissibleActivity_def] at h ⊢
  simpa using h

private lemma summable_genPlanckKernel_pnat_of_admissible {a b q z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) (m : ℕ) :
    Summable fun k : ℕ+ ↦ genPlanckKernel a q z m (b * (k : ℝ)) := by
  have hC :
      ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), (z⁻¹ * Real.exp (a * x) - q)⁻¹ ≤ C * Real.exp (-a * x) := by
    rcases le_or_gt q 0 with hq | hq
    · refine ⟨z, hz.pos.le, fun x _ ↦ ?_⟩
      simpa only [planckDist_def, one_mul] using planckDist_le_boltzmann hz.pos hq
    · have hden : 0 < 1 - z * q * Real.exp (-1 * 0) := hz.one_sub_mul_exp_pos zero_le_one le_rfl
      refine ⟨z / (1 - z * q * Real.exp (-1 * 0)), div_nonneg hz.pos.le hden.le, fun x hx ↦ ?_⟩
      have hle := planckDist_le_const_mul_boltzmann hz hq zero_le_one (mul_nonneg ha.le hx)
      rw [planckDist_def, one_mul] at hle
      simpa only [neg_mul, one_mul] using hle
  obtain ⟨C, hC0, hC_bd⟩ := hC
  have ha2 : 0 < a / 2 := half_pos ha
  let M : ℝ := (m.factorial : ℝ) / (a / 2) ^ m
  have hM : 0 ≤ M := by positivity
  have hpoly : ∀ x ≥ (0 : ℝ), x ^ m * Real.exp (-(a / 2) * x) ≤ M := fun x hx ↦ by
    have hpow : (a / 2 * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (a / 2 * x) :=
      Real.pow_div_factorial_le_exp _ (mul_nonneg ha2.le hx) m
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mp hpow
    rw [mul_pow] at hmul
    calc x ^ m = (a / 2) ^ m * x ^ m / (a / 2) ^ m := by field_simp [ha2.ne']
      _ ≤ (Real.exp (a / 2 * x) * (m.factorial : ℝ)) / (a / 2) ^ m :=
          div_le_div_of_nonneg_right hmul (pow_pos ha2 m).le
      _ = M * Real.exp (a / 2 * x) := by dsimp only [M]; ring
  have hr1 : Real.exp (-(a / 2) * b) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha2) hb)
  have hgeo_nat : Summable fun n : ℕ ↦ (Real.exp (-(a / 2) * b)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr1
  have hgeo : Summable fun k : ℕ+ ↦ (C * M) * Real.exp (-(a / 2) * (b * (k : ℝ))) := by
    refine ((hgeo_nat.comp_injective PNat.coe_injective).congr fun k ↦ ?_).mul_left (C * M)
    rw [Function.comp_apply, ← Real.exp_nat_mul]
    congr 1; ring
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeo
  · rw [genPlanckKernel_def]
    have hden : 0 < z⁻¹ * Real.exp (a * (b * (k : ℝ))) - q := by
      simpa only [one_mul] using hz.inv_mul_exp_sub_pos zero_le_one (by positivity)
    exact mul_nonneg (pow_nonneg (by positivity) m) (inv_pos.mpr hden).le
  · rw [genPlanckKernel_def]
    have hx0 : 0 ≤ b * (k : ℝ) := by positivity
    have hexp_split :
        Real.exp (-a * (b * (k : ℝ))) =
          Real.exp (-(a / 2) * (b * (k : ℝ))) * Real.exp (-(a / 2) * (b * (k : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (b * (k : ℝ)) ^ m * (z⁻¹ * Real.exp (a * (b * (k : ℝ))) - q)⁻¹
        ≤ (b * (k : ℝ)) ^ m * (C * Real.exp (-a * (b * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hC_bd _ hx0) (pow_nonneg hx0 m)
      _ = C * ((b * (k : ℝ)) ^ m * Real.exp (-(a / 2) * (b * (k : ℝ)))) *
            Real.exp (-(a / 2) * (b * (k : ℝ))) := by rw [hexp_split]; ring
      _ ≤ C * M * Real.exp (-(a / 2) * (b * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly _ hx0) hC0)
            (Real.exp_pos _).le

private lemma pnat_partial_sum_esvarg1 {f : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ((k : ℝ) + 1)) * f (β * ((k : ℝ) + 1 / 2))) =
      (∑ k ∈ Finset.Icc 1 (2 * N + 1),
          ((β / 2 * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) * f (β / 2 * (k : ℝ))) -
        ∑ k ∈ Finset.Icc 1 N, ((β * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) * f (β * (k : ℝ)) := by
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) * ((k : ℝ) + 1)) * f (β * ((k : ℝ) + 1 / 2))
  let A : ℕ → ℝ := fun k ↦ ((β / 2 * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) * f (β / 2 * (k : ℝ))
  let B : ℕ → ℝ := fun k ↦ ((β * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) * f (β * (k : ℝ))
  change (∑ k ∈ Finset.Icc 1 N, u k) =
    (∑ k ∈ Finset.Icc 1 (2 * N + 1), A k) - ∑ k ∈ Finset.Icc 1 N, B k
  induction N with
  | zero =>
      have hA1 : A 1 = 0 := by
        dsimp only [A]
        have hcoef : (β / 2 * ((1 : ℕ) : ℝ)) ^ 2 / β ^ 2 - 1 / 4 = 0 := by
          field_simp [hβ]; ring
        rw [hcoef, zero_mul]
      simp [Finset.Icc_self, hA1]
  | succ N ih =>
      have hIcc_N : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp [Finset.mem_Icc]; omega
      have hIcc_2N1 : Finset.Icc 1 (2 * (N + 1) + 1) =
          insert (2 * N + 3) (insert (2 * N + 2) (Finset.Icc 1 (2 * N + 1))) := by
        ext k; simp [Finset.mem_Icc]; omega
      have hu_eq : u (N + 1) = A (2 * N + 3) := by
        dsimp only [u, A]
        have harg : β * (((N + 1 : ℕ) : ℝ) + 1 / 2) = β / 2 * ((2 * N + 3 : ℕ) : ℝ) := by
          push_cast; ring
        have hcoef : (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)) =
            (β / 2 * ((2 * N + 3 : ℕ) : ℝ)) ^ 2 / β ^ 2 - 1 / 4 := by
          push_cast; field_simp [hβ]; ring
        rw [harg, hcoef]
      have hAB_eq : A (2 * N + 2) = B (N + 1) := by
        dsimp only [A, B]
        have harg : β / 2 * ((2 * N + 2 : ℕ) : ℝ) = β * ((N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [harg]
      rw [hIcc_N, Finset.sum_insert (by simp [Finset.mem_Icc]),
        Finset.sum_insert (by simp [Finset.mem_Icc]), hIcc_2N1,
        Finset.sum_insert (by simp [Finset.mem_Icc]),
        Finset.sum_insert (by simp [Finset.mem_Icc]), ih, hu_eq, hAB_eq]
      ring

private lemma tendsto_sum_Icc_pnat {F : ℕ+ → ℝ} (hF : Summable F) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, F ⟨max k 1, Nat.le_max_right k 1⟩)
      atTop (𝓝 (∑' k : ℕ+, F k)) := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun k ↦ (k : ℕ) - 1
      left_inv := fun n ↦ by simp
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.pos) }
  have hs_nat : Summable fun n : ℕ ↦ ‖F (e n)‖ := (e.summable_iff.mpr hF).norm
  have hhas : HasSum (fun n : ℕ ↦ F (e n)) (∑' k : ℕ+, F k) := by
    rw [← e.tsum_eq]
    exact (e.summable_iff.mpr hF).hasSum
  have hlim := (hasSum_iff_tendsto_nat_of_summable_norm hs_nat).mp hhas
  refine hlim.congr fun N ↦ ?_
  symm
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro n _; simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    exact Subtype.ext (by
      change max k 1 = (k - 1) + 1
      rw [max_eq_left hk.1]
      omega)

/-- Section 7, exact series transformation (`\eqref{esvarg1}`, L948–951) for the massless $S_R^3$
particle-number spectral action, separated into `genPlanckKernel` sums. -/
theorem sphereThreeMasslessNumber_eq_tsum_genPlanckKernel {h c R q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hR : 0 < R) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    sphereThreeMasslessNumber h c R q β z =
      2 * h / β ^ 2 *
          ((∑' k : ℕ+, genPlanckKernel (c * (h / (2 * Real.pi)) / R) q z 2 ((β / 2) * (k : ℝ))) -
            ∑' k : ℕ+, genPlanckKernel (c * (h / (2 * Real.pi)) / R) q z 2 (β * (k : ℝ))) +
        (h / 2) *
          ((∑' k : ℕ+, genPlanckKernel (c * (h / (2 * Real.pi)) / R) q z 0 (β * (k : ℝ))) -
            ∑' k : ℕ+,
              genPlanckKernel (c * (h / (2 * Real.pi)) / R) q z 0 ((β / 2) * (k : ℝ))) := by
  let ħ : ℝ := h / (2 * Real.pi)
  let a : ℝ := c * ħ / R
  have ha : 0 < a := by positivity
  have hz1 : IsAdmissibleActivity q 1 0 z := isAdmissibleActivity_one_of_zero hz
  have hs_g2_half := summable_genPlanckKernel_pnat_of_admissible ha (half_pos hβ) hz1 2
  have hs_g2_full := summable_genPlanckKernel_pnat_of_admissible ha hβ hz1 2
  have hs_g0_half := summable_genPlanckKernel_pnat_of_admissible ha (half_pos hβ) hz1 0
  have hs_g0_full := summable_genPlanckKernel_pnat_of_admissible ha hβ hz1 0
  have hs_lhs : Summable fun k : ℕ+ ↦
      ((k : ℝ) * ((k : ℝ) + 1)) * genPlanckKernel a q z 0 (β * ((k : ℝ) + 1 / 2)) := by
    have hs := summable_genPlanckKernel_pnat_of_admissible ha hβ hz1 2
    have h_le : ∀ k : ℕ+,
        0 ≤ ((k : ℝ) * ((k : ℝ) + 1)) * genPlanckKernel a q z 0 (β * ((k : ℝ) + 1 / 2)) := by
      intro k
      rw [genPlanckKernel_def]
      have hden : 0 < z⁻¹ * Real.exp (a * (β * ((k : ℝ) + 1 / 2))) - q := by
        simpa only [one_mul] using hz1.inv_mul_exp_sub_pos zero_le_one (by positivity)
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (inv_pos.mpr hden).le)
    refine Summable.of_nonneg_of_le h_le (fun k ↦ ?_) (hs.mul_left (2 / β ^ 2))
    have hmono :
        (z⁻¹ * Real.exp (a * (β * ((k : ℝ) + 1 / 2))) - q)⁻¹ ≤
          (z⁻¹ * Real.exp (a * (β * (k : ℝ))) - q)⁻¹ := by
      have hden : 0 < z⁻¹ * Real.exp (a * (β * (k : ℝ))) - q := by
        simpa only [one_mul] using hz1.inv_mul_exp_sub_pos zero_le_one (by positivity)
      refine inv_anti₀ hden ?_
      have hexp : Real.exp (a * (β * (k : ℝ))) ≤ Real.exp (a * (β * ((k : ℝ) + 1 / 2))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hz1.pos).le]
    have hk_le : ((k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
      nlinarith
    rw [genPlanckKernel_def, genPlanckKernel_def, pow_zero, one_mul, mul_pow]
    calc ((k : ℝ) * ((k : ℝ) + 1)) * (z⁻¹ * Real.exp (a * (β * ((k : ℝ) + 1 / 2))) - q)⁻¹
        ≤ (2 * (k : ℝ) ^ 2) * (z⁻¹ * Real.exp (a * (β * ((k : ℝ) + 1 / 2))) - q)⁻¹ :=
          mul_le_mul_of_nonneg_right hk_le (by
            have hden : 0 < z⁻¹ * Real.exp (a * (β * ((k : ℝ) + 1 / 2))) - q := by
              simpa only [one_mul] using hz1.inv_mul_exp_sub_pos zero_le_one (by positivity)
            exact (inv_pos.mpr hden).le)
      _ ≤ (2 * (k : ℝ) ^ 2) * (z⁻¹ * Real.exp (a * (β * (k : ℝ))) - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 2 / β ^ 2 * (β ^ 2 * (k : ℝ) ^ 2 * (z⁻¹ * Real.exp (a * (β * (k : ℝ))) - q)⁻¹) := by
          field_simp [hβ.ne']
  let A : ℕ+ → ℝ := fun k ↦
    (β / 2 * (k : ℝ)) ^ 2 / β ^ 2 * genPlanckKernel a q z 0 (β / 2 * (k : ℝ)) -
      (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β / 2 * (k : ℝ))
  let B : ℕ+ → ℝ := fun k ↦
    (β * (k : ℝ)) ^ 2 / β ^ 2 * genPlanckKernel a q z 0 (β * (k : ℝ)) -
      (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β * (k : ℝ))
  have hA_sum : Summable A := by
    have hA_eq : A = fun k : ℕ+ ↦
        (1 / β ^ 2) * genPlanckKernel a q z 2 ((β / 2) * (k : ℝ)) -
          (1 / 4 : ℝ) * genPlanckKernel a q z 0 ((β / 2) * (k : ℝ)) := by
      ext k; simp only [A, genPlanckKernel_def, pow_zero, one_mul]; ring
    rw [hA_eq]
    exact (hs_g2_half.mul_left _).sub (hs_g0_half.mul_left _)
  have hB_sum : Summable B := by
    have hB_eq : B = fun k : ℕ+ ↦
        (1 / β ^ 2) * genPlanckKernel a q z 2 (β * (k : ℝ)) -
          (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β * (k : ℝ)) := by
      ext k; simp only [B, genPlanckKernel_def, pow_zero, one_mul]; ring
    rw [hB_eq]
    exact (hs_g2_full.mul_left _).sub (hs_g0_full.mul_left _)
  have hlimL := tendsto_sum_Icc_pnat hs_lhs
  have hlimA := (tendsto_sum_Icc_pnat hA_sum).comp
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop)
  have hlimB := tendsto_sum_Icc_pnat hB_sum
  have hlimR := hlimA.sub hlimB
  have hcongr : ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N,
        ((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) : ℝ) *
          (((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) : ℝ) + 1) *
          genPlanckKernel a q z 0
            (β * ((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) + 1 / 2))) =
      (∑ k ∈ Finset.Icc 1 (2 * N + 1), A ⟨max k 1, Nat.le_max_right k 1⟩) -
        ∑ k ∈ Finset.Icc 1 N, B ⟨max k 1, Nat.le_max_right k 1⟩ := fun N ↦ by
    have hp := pnat_partial_sum_esvarg1 (f := genPlanckKernel a q z 0) hβ.ne' N
    have hL_eq :
        (∑ k ∈ Finset.Icc 1 N,
          ((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) : ℝ) *
            (((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) : ℝ) + 1) *
            genPlanckKernel a q z 0
              (β * ((⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) + 1 / 2))) =
          ∑ k ∈ Finset.Icc 1 N,
            ((k : ℝ) * ((k : ℝ) + 1)) * genPlanckKernel a q z 0 (β * ((k : ℝ) + 1 / 2)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : max k 1 = k := max_eq_left (Finset.mem_Icc.mp hk).1
        simp only [hk1]
    have hA_eq :
        (∑ k ∈ Finset.Icc 1 (2 * N + 1), A ⟨max k 1, Nat.le_max_right k 1⟩) =
          ∑ k ∈ Finset.Icc 1 (2 * N + 1),
            ((β / 2 * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) *
              genPlanckKernel a q z 0 (β / 2 * (k : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : max k 1 = k := max_eq_left (Finset.mem_Icc.mp hk).1
        have hp : (⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) = ⟨k, (Finset.mem_Icc.mp hk).1⟩ :=
          Subtype.ext hk1
        rw [hp]
        dsimp only [A]
        change (β / 2 * (k : ℝ)) ^ 2 / β ^ 2 * genPlanckKernel a q z 0 (β / 2 * (k : ℝ)) -
            (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β / 2 * (k : ℝ)) = _
        ring
    have hB_eq :
        (∑ k ∈ Finset.Icc 1 N, B ⟨max k 1, Nat.le_max_right k 1⟩) =
          ∑ k ∈ Finset.Icc 1 N,
            ((β * (k : ℝ)) ^ 2 / β ^ 2 - 1 / 4) * genPlanckKernel a q z 0 (β * (k : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : max k 1 = k := max_eq_left (Finset.mem_Icc.mp hk).1
        have hp : (⟨max k 1, Nat.le_max_right k 1⟩ : ℕ+) = ⟨k, (Finset.mem_Icc.mp hk).1⟩ :=
          Subtype.ext hk1
        rw [hp]
        dsimp only [B]
        change (β * (k : ℝ)) ^ 2 / β ^ 2 * genPlanckKernel a q z 0 (β * (k : ℝ)) -
            (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β * (k : ℝ)) = _
        ring
    rw [hL_eq, hA_eq, hB_eq]
    exact hp
  have heq_tsum := tendsto_nhds_unique (hlimL.congr hcongr) hlimR
  have hS_eq : sphereThreeMasslessNumber h c R q β z =
      2 * h * ∑' k : ℕ+,
        ((k : ℝ) * ((k : ℝ) + 1)) * genPlanckKernel a q z 0 (β * ((k : ℝ) + 1 / 2)) := by
    rw [sphereThreeMasslessNumber_def]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp only [a, ħ]
    rw [genPlanckKernel_def, pow_zero, one_mul, planckDist_def,
      show β * (c * (h / (2 * Real.pi)) / R * ((k : ℝ) + 1 / 2)) =
        c * (h / (2 * Real.pi)) / R * (β * ((k : ℝ) + 1 / 2)) by ring]
  have hA_ts : (∑' k : ℕ+, A k) =
      (1 / β ^ 2) * ∑' k : ℕ+, genPlanckKernel a q z 2 ((β / 2) * (k : ℝ)) -
        (1 / 4 : ℝ) * ∑' k : ℕ+, genPlanckKernel a q z 0 ((β / 2) * (k : ℝ)) := by
    have hA_eq : A = fun k : ℕ+ ↦
        (1 / β ^ 2) * genPlanckKernel a q z 2 ((β / 2) * (k : ℝ)) -
          (1 / 4 : ℝ) * genPlanckKernel a q z 0 ((β / 2) * (k : ℝ)) := by
      ext k; simp only [A, genPlanckKernel_def, pow_zero, one_mul]; ring
    rw [hA_eq, (hs_g2_half.mul_left _).tsum_sub (hs_g0_half.mul_left _), tsum_mul_left,
      tsum_mul_left]
  have hB_ts : (∑' k : ℕ+, B k) =
      (1 / β ^ 2) * ∑' k : ℕ+, genPlanckKernel a q z 2 (β * (k : ℝ)) -
        (1 / 4 : ℝ) * ∑' k : ℕ+, genPlanckKernel a q z 0 (β * (k : ℝ)) := by
    have hB_eq : B = fun k : ℕ+ ↦
        (1 / β ^ 2) * genPlanckKernel a q z 2 (β * (k : ℝ)) -
          (1 / 4 : ℝ) * genPlanckKernel a q z 0 (β * (k : ℝ)) := by
      ext k; simp only [B, genPlanckKernel_def, pow_zero, one_mul]; ring
    rw [hB_eq, (hs_g2_full.mul_left _).tsum_sub (hs_g0_full.mul_left _), tsum_mul_left,
      tsum_mul_left]
  rw [hS_eq, heq_tsum, hA_ts, hB_ts]
  dsimp only [a, ħ]
  ring

/-- Section 7, exact series transformation `\eqref{esvarg1}` (L948–951) in the paper's paired
`g((β/2)k) - g(β k)` and `f(β k) - f((β/2)k)` form with `f(x) = 2h / (z⁻¹ e^{(cħ/R)x} - q)`
and `g(x) = x^2 f(x)`. -/
theorem sphereThreeMasslessNumber_eq_diff {h c R q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hR : 0 < R) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    let a : ℝ := c * (h / (2 * Real.pi)) / R
    let f : ℝ → ℝ := fun x ↦ 2 * h * genPlanckKernel a q z 0 x
    let g : ℝ → ℝ := fun x ↦ x ^ 2 * f x
    sphereThreeMasslessNumber h c R q β z =
      (1 / β ^ 2) * ∑' k : ℕ+, (g (β / 2 * (k : ℝ)) - g (β * (k : ℝ))) +
        (1 / 4) * ∑' k : ℕ+, (f (β * (k : ℝ)) - f (β / 2 * (k : ℝ))) := by
  intro a f g
  have ha : 0 < a := by positivity
  have hz1 : IsAdmissibleActivity q 1 0 z := isAdmissibleActivity_one_of_zero hz
  have hs_g2_half := summable_genPlanckKernel_pnat_of_admissible ha (half_pos hβ) hz1 2
  have hs_g2_full := summable_genPlanckKernel_pnat_of_admissible ha hβ hz1 2
  have hs_g0_half := summable_genPlanckKernel_pnat_of_admissible ha (half_pos hβ) hz1 0
  have hs_g0_full := summable_genPlanckKernel_pnat_of_admissible ha hβ hz1 0
  have hg_eq : ∀ x : ℝ, g x = 2 * h * genPlanckKernel a q z 2 x := fun x ↦ by
    simp only [g, f, genPlanckKernel_def, pow_zero, one_mul]
    ring
  have hf_eq : ∀ x : ℝ, f x = 2 * h * genPlanckKernel a q z 0 x := fun _ ↦ rfl
  have hts_g : (∑' k : ℕ+, (g (β / 2 * (k : ℝ)) - g (β * (k : ℝ)))) =
      2 * h * ((∑' k : ℕ+, genPlanckKernel a q z 2 ((β / 2) * (k : ℝ))) -
        ∑' k : ℕ+, genPlanckKernel a q z 2 (β * (k : ℝ))) := by
    simp_rw [hg_eq, ← mul_sub, tsum_mul_left]
    rw [(hs_g2_half).tsum_sub hs_g2_full]
  have hts_f : (∑' k : ℕ+, (f (β * (k : ℝ)) - f (β / 2 * (k : ℝ)))) =
      2 * h * ((∑' k : ℕ+, genPlanckKernel a q z 0 (β * (k : ℝ))) -
        ∑' k : ℕ+, genPlanckKernel a q z 0 ((β / 2) * (k : ℝ))) := by
    simp_rw [hf_eq, ← mul_sub, tsum_mul_left]
    rw [(hs_g0_full).tsum_sub hs_g0_half]
  rw [hts_g, hts_f, sphereThreeMasslessNumber_eq_tsum_genPlanckKernel hh hc hR hβ hz]
  dsimp only [a]
  ring

/-- Section 7 (`L952`), explicit closed form for massless $S_R^3$ Boltzmann particles (`q = 0`):
`S_Number(β) = z * h / (2 * sinh(β c ħ / (2 R))^3)`. -/
theorem sphereThreeMasslessNumber_zero_eq {h c R β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hR : 0 < R) (hβ : 0 < β) (hz : 0 < z) :
    sphereThreeMasslessNumber h c R 0 β z =
      z * h / (2 * Real.sinh (β * (c * (h / (2 * Real.pi)) / R) / 2) ^ 3) := by
  let a : ℝ := c * (h / (2 * Real.pi)) / R
  have ha : 0 < a := by positivity
  let t : ℝ := β * a / 2
  have ht : 0 < t := by positivity
  let r : ℝ := Real.exp (-t)
  let u : ℝ := r ^ 2
  have hu0 : 0 ≤ u := sq_nonneg r
  have hu1 : u < 1 := by
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    nlinarith
  have hnorm_u : ‖u‖ < 1 := by simpa [Real.norm_of_nonneg hu0] using hu1
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_u).summable
  have hs2 := (hasSum_sq_mul_geometric_of_norm_lt_one hnorm_u).summable
  have hts_sum :
      (∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) * u ^ (k : ℕ)) = 2 * u / (1 - u) ^ 3 := by
    let e_pnat : ℕ ≃ ℕ+ :=
      { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun k ↦ (k : ℕ) - 1
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.pos) }
    have hnat_eq :
        (∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) * u ^ (k : ℕ)) =
          ∑' n : ℕ, ((n : ℝ) ^ 2 * u ^ n + (n : ℝ) * u ^ n) := by
      have h0 : (∑' n : ℕ, ((n : ℝ) ^ 2 * u ^ n + (n : ℝ) * u ^ n)) =
          ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 * u ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * u ^ (n + 1)) := by
        rw [(hs2.add hs1).tsum_eq_zero_add]
        simp
      rw [h0, ← e_pnat.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      change (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * u ^ (n + 1) = _
      push_cast; ring
    rw [hnat_eq, hs2.tsum_add hs1, tsum_sq_mul_geometric_of_norm_lt_one hnorm_u,
      tsum_coe_mul_geometric_of_norm_lt_one hnorm_u]
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
    field_simp [h1u]
    ring
  have hS_eq : sphereThreeMasslessNumber h c R 0 β z =
      2 * z * h * r * ∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) * u ^ (k : ℕ) := by
    rw [sphereThreeMasslessNumber_def, ← tsum_mul_left]
    have hrhs :
        2 * z * h * r * ∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) * u ^ (k : ℕ) =
          ∑' k : ℕ+, (2 * z * h * r) * (((k : ℝ) * ((k : ℝ) + 1)) * u ^ (k : ℕ)) :=
      tsum_mul_left.symm
    rw [hrhs]
    refine tsum_congr fun k ↦ ?_
    rw [planckDist_zero_left]
    have hexp : Real.exp (-β * (c * (h / (2 * Real.pi)) / R * ((k : ℝ) + 1 / 2))) =
        r * u ^ (k : ℕ) := by
      have hu_eq : u = Real.exp (-(2 * t)) := by
        dsimp only [u, r]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hu_eq, ← Real.exp_nat_mul, show r = Real.exp (-t) from rfl, ← Real.exp_add]
      congr 1
      dsimp only [t, a]
      ring
    rw [hexp]
    ring
  rw [hS_eq, hts_sum, Real.sinh_eq]
  have hr_pos : 0 < r := Real.exp_pos _
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hexp_t : Real.exp t = r⁻¹ := by dsimp only [r]; rw [Real.exp_neg, inv_inv]
  have hexp_nt : Real.exp (-t) = r := rfl
  have ht_eq : β * (c * (h / (2 * Real.pi)) / R) / 2 = t := rfl
  have hsinh_ne : (r⁻¹ - r) / 2 ≠ 0 := by
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hr1 : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt1
    linarith
  rw [ht_eq, hexp_t, hexp_nt]
  have hu_r : u = r ^ 2 := rfl
  rw [hu_r] at h1u ⊢
  field_simp [h1u, hr_pos.ne', hsinh_ne]

/-- Explicit coefficient `b_n` (`n ≥ -2`, `0` for `n < -2`) in the Proposition `\ref{masswr}`
(`\eqref{esvarg101}`, L927) asymptotic expansion for massless $S_R^3$ $q$-particles (`q ∈ [-1, 0]`).
-/
def sphereThreeMasslessCoeff (h c R q z : ℝ) (n : ℤ) : ℝ :=
  if -2 ≤ n then
    let a : ℝ := c * (h / (2 * Real.pi)) / R
    let m : ℕ := (n + 2).toNat
    2 * h * (((1 / 2 : ℝ) ^ m - 1) *
        ((riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
          (m.factorial : ℝ))) +
      (if n = -1 then
        -(h / 2) * ∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 0 y
      else 0) +
      (if 0 ≤ n then
        let r : ℕ := n.toNat
        (h / 2) * ((1 - (1 / 2 : ℝ) ^ r) *
          ((riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
            (r.factorial : ℝ)))
      else 0)
  else 0

theorem sphereThreeMasslessCoeff_def (h c R q z : ℝ) (n : ℤ) :
    sphereThreeMasslessCoeff h c R q z n =
      if -2 ≤ n then
        let a : ℝ := c * (h / (2 * Real.pi)) / R
        let m : ℕ := (n + 2).toNat
        2 * h * (((1 / 2 : ℝ) ^ m - 1) *
            ((riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
              (m.factorial : ℝ))) +
          (if n = -1 then
            -(h / 2) * ∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 0 y
          else 0) +
          (if 0 ≤ n then
            let r : ℕ := n.toNat
            (h / 2) * ((1 - (1 / 2 : ℝ) ^ r) *
              ((riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                (r.factorial : ℝ)))
          else 0)
      else 0 := (rfl)

/-- Quantitative `O(β^{N+1})` Euler–Maclaurin remainder for Proposition `\ref{masswr}`
(`\eqref{esvarg101}`, L920–931) on $S_R^3$ (`q ∈ [-1, 0]`, `0 < z`). -/
theorem sphereThreeMasslessNumber_eulerMaclaurin_isBigO {h c R q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hR : 0 < R) (_hq0 : -1 ≤ q) (hq1 : q ≤ 0) (hz : 0 < z)
    (N : ℕ) :
    (fun β : ℝ ↦
      sphereThreeMasslessNumber h c R q β z -
        ((4 * Real.pi * R ^ 3 / (c ^ 3 * (h / (2 * Real.pi)) ^ 2) *
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)) / β ^ 3 +
          ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), sphereThreeMasslessCoeff h c R q z n * β ^ n))
      =O[𝓝[>] 0] fun β : ℝ ↦ β ^ (N + 1) := by
  let ħ : ℝ := h / (2 * Real.pi)
  have hħ : 0 < ħ := by positivity
  let a : ℝ := c * ħ / R
  have ha : 0 < a := by positivity
  have hhalf : Tendsto (fun β : ℝ ↦ β / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Tendsto.mono_left
        (by simpa using ((continuous_id (X := ℝ)).div_const 2).tendsto 0) nhdsWithin_le_nhds)
      (by filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β); exact half_pos hβ)
  have hEM2_full := sum_pnat_genPlanckKernel_eulerMaclaurin ha hq1 hz 2 (N + 2)
  have hEM2_half := (sum_pnat_genPlanckKernel_eulerMaclaurin ha hq1 hz 2 (N + 2)).comp_tendsto
    hhalf
  have hEM0_full := sum_pnat_genPlanckKernel_eulerMaclaurin ha hq1 hz 0 N
  have hEM0_half := (sum_pnat_genPlanckKernel_eulerMaclaurin ha hq1 hz 0 N).comp_tendsto hhalf
  have hpow_half : ∀ M : ℕ, (fun β : ℝ ↦ (β / 2) ^ M) =O[𝓝[>] 0] fun β : ℝ ↦ β ^ M := fun M ↦ by
    refine IsBigO.of_bound ((1 / 2 : ℝ) ^ M) ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [div_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hβ.le M),
      div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
  have hEM2_diff := ((hEM2_half.trans (hpow_half (N + 3))).sub hEM2_full).const_mul_left (2 * h)
  have hO2_div :
      (fun β : ℝ ↦
        2 * h * ((((∑' n : ℕ+, genPlanckKernel a q z 2 (β / 2 * (n : ℝ))) -
            ((∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 2 y) / (β / 2) +
              ∑ m ∈ Finset.range (N + 3),
                (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                  (m.factorial : ℝ) * (β / 2) ^ m))) -
          ((∑' n : ℕ+, genPlanckKernel a q z 2 (β * (n : ℝ))) -
            ((∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 2 y) / β +
              ∑ m ∈ Finset.range (N + 3),
                (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                  (m.factorial : ℝ) * β ^ m))) / β ^ 2) =O[𝓝[>] 0]
        fun β : ℝ ↦ β ^ (N + 1) := by
    have hinv_O : (fun β : ℝ ↦ (β ^ 2)⁻¹) =O[𝓝[>] 0] fun β : ℝ ↦ (β ^ 2)⁻¹ := isBigO_refl _ _
    have hmul := hEM2_diff.mul hinv_O
    refine hmul.congr' (by filter_upwards with β; simp [div_eq_mul_inv]) ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [show N + 2 + 1 = (N + 1) + 2 by omega, pow_add, mul_inv_cancel_right₀ (pow_pos hβ 2).ne']
  have hEM0_diff := ((hEM0_full.sub (hEM0_half.trans (hpow_half (N + 1)))).const_mul_left (h / 2))
  have hcomb := hO2_div.add hEM0_diff
  have hint2_eq :
      2 * h * ∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 2 y =
        4 * Real.pi * R ^ 3 / (c ^ 3 * ħ ^ 2) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q) := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), genPlanckKernel a q z 2 x) =
        a ^ (-2 : ℤ) * ∫ x in Set.Ioi (0 : ℝ), (a * x) ^ 2 / (z⁻¹ * Real.exp (a * x) - q) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [genPlanckKernel_def, mul_pow, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      field_simp [ha.ne']
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ 2 / (z⁻¹ * Real.exp y - q)) 0 ha
    simp only [mul_zero, smul_eq_mul] at hsub
    rw [hcongr, hsub, zpow_neg, zpow_ofNat]
    set I : ℝ := ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)
    have h_eq : h = 2 * Real.pi * ħ := by dsimp only [ħ]; field_simp [Real.pi_ne_zero]
    rw [show a = c * ħ / R from rfl, h_eq]
    field_simp [hc.ne', hħ.ne', hR.ne', Real.pi_ne_zero]
    ring
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  have hadm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr
      ⟨hz, fun hpos ↦ absurd (hpos.trans_le hq1) (lt_irrefl 0)⟩
  have hS := sphereThreeMasslessNumber_eq_tsum_genPlanckKernel hh hc hR hβ hadm
  let c₂ : ℕ → ℝ := fun m ↦
    2 * h * (((1 / 2 : ℝ) ^ m - 1) *
      ((riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
        (m.factorial : ℝ)))
  let c₀ : ℕ → ℝ := fun r ↦
    (h / 2) * ((1 - (1 / 2 : ℝ) ^ r) *
      ((riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
        (r.factorial : ℝ)))
  let I₀ : ℝ := ∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 0 y
  let I₂ : ℝ := ∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z 2 y
  have hsum2_rew :
      (2 * h / β ^ 2 *
          ((∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * (β / 2) ^ m) -
            ∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * β ^ m)) =
        ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), c₂ (n + 2).toNat * β ^ n := by
    have h1 :
        (2 * h / β ^ 2 *
            ((∑ m ∈ Finset.range (N + 3),
                (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                  (m.factorial : ℝ) * (β / 2) ^ m) -
              ∑ m ∈ Finset.range (N + 3),
                (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                  (m.factorial : ℝ) * β ^ m)) =
          ∑ m ∈ Finset.range (N + 3), c₂ m * β ^ ((m : ℤ) - 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c₂]
      rw [div_pow, zpow_sub₀ hβ.ne', zpow_natCast, zpow_two, one_div_pow]
      ring
    rw [h1]
    refine Finset.sum_nbij' (fun m ↦ (m : ℤ) - 2) (fun n ↦ (n + 2).toNat) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro m _; omega
    · intro n hn; rw [Finset.mem_Icc] at hn; omega
    · intro m _; simp
  have hsum0_rew :
      ((h / 2) *
          ((∑ r ∈ Finset.range (N + 1),
              (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                (r.factorial : ℝ) * β ^ r) -
            ∑ r ∈ Finset.range (N + 1),
              (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                (r.factorial : ℝ) * (β / 2) ^ r)) =
        ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), if 0 ≤ n then c₀ n.toNat * β ^ n else 0 := by
    have h1 :
        ((h / 2) *
            ((∑ r ∈ Finset.range (N + 1),
                (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                  (r.factorial : ℝ) * β ^ r) -
              ∑ r ∈ Finset.range (N + 1),
                (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                  (r.factorial : ℝ) * (β / 2) ^ r)) =
          ∑ r ∈ Finset.range (N + 1), c₀ r * β ^ (r : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [c₀]
      rw [div_pow, zpow_natCast, one_div_pow]
      ring
    have h2 :
        (∑ r ∈ Finset.range (N + 1), c₀ r * β ^ (r : ℤ)) =
          ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), if 0 ≤ n then c₀ n.toNat * β ^ n else 0 := by
      refine Finset.sum_nbij' (fun r : ℕ ↦ (r : ℤ)) (fun n : ℤ ↦ n.toNat) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro r _; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; omega
      · intro r _; simp
    have h3 : Finset.Icc (0 : ℤ) (N : ℤ) ⊆ Finset.Icc (-2 : ℤ) (N : ℤ) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    have h4 :
        (∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), if 0 ≤ n then c₀ n.toNat * β ^ n else 0) =
          ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), if 0 ≤ n then c₀ n.toNat * β ^ n else 0 := by
      refine Finset.sum_subset h3 fun n hn hn0 ↦ ?_
      rw [Finset.mem_Icc] at hn hn0
      have hlt : ¬ (0 : ℤ) ≤ n := by omega
      simp [hlt]
    rw [h1, h2, h4]
  have hsum_int0 :
      (∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), if n = -1 then -(h / 2) * I₀ * β ^ n else 0) =
        -(h / 2) * I₀ * β ^ (-1 : ℤ) := by
    rw [Finset.sum_eq_single (-1)]
    · simp
    · intro n _ hn; simp [hn]
    · intro hm; exact False.elim (hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hsum_all :
      (∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), sphereThreeMasslessCoeff h c R q z n * β ^ n) =
        (∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), c₂ (n + 2).toNat * β ^ n) +
          (-(h / 2) * I₀ * β ^ (-1 : ℤ)) +
          (∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), if 0 ≤ n then c₀ n.toNat * β ^ n else 0) := by
    rw [← hsum_int0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 : -2 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [sphereThreeMasslessCoeff_def]
    simp only [hn2, ↓reduceIte]
    dsimp only [c₂, c₀, I₀]
    split_ifs <;> ring
  have hlead_eq :
      (2 * h * (I₂ / (β / 2) - I₂ / β)) / β ^ 2 =
        (4 * Real.pi * R ^ 3 / (c ^ 3 * ħ ^ 2) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)) / β ^ 3 := by
    rw [← hint2_eq]
    dsimp only [I₂]
    field_simp [hβ.ne']
    ring
  have hrest_eq :
      (h / 2) * (I₀ / β - I₀ / (β / 2)) = -(h / 2) * I₀ * β ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    field_simp [hβ.ne']
    ring
  have hdiff_split :
      (2 * h *
          (((∑' n : ℕ+, genPlanckKernel a q z 2 (β / 2 * (n : ℝ))) -
              (I₂ / (β / 2) +
                ∑ m ∈ Finset.range (N + 3),
                  (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                    (m.factorial : ℝ) * (β / 2) ^ m)) -
            ((∑' n : ℕ+, genPlanckKernel a q z 2 (β * (n : ℝ))) -
              (I₂ / β +
                ∑ m ∈ Finset.range (N + 3),
                  (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                    (m.factorial : ℝ) * β ^ m))) / β ^ 2 +
        (h / 2) *
          (((∑' n : ℕ+, genPlanckKernel a q z 0 (β * (n : ℝ))) -
              (I₀ / β +
                ∑ n ∈ Finset.range (N + 1),
                  (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z 0) 0 /
                    (n.factorial : ℝ) * β ^ n)) -
            ((∑' n : ℕ+, genPlanckKernel a q z 0 (β / 2 * (n : ℝ))) -
              (I₀ / (β / 2) +
                ∑ n ∈ Finset.range (N + 1),
                  (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z 0) 0 /
                    (n.factorial : ℝ) * (β / 2) ^ n)))) =
      (2 * h / β ^ 2 *
          ((∑' k : ℕ+, genPlanckKernel a q z 2 ((β / 2) * (k : ℝ))) -
            ∑' k : ℕ+, genPlanckKernel a q z 2 (β * (k : ℝ))) +
        (h / 2) *
          ((∑' k : ℕ+, genPlanckKernel a q z 0 (β * (k : ℝ))) -
            ∑' k : ℕ+, genPlanckKernel a q z 0 ((β / 2) * (k : ℝ)))) -
      ((2 * h * (I₂ / (β / 2) - I₂ / β)) / β ^ 2 +
        ((2 * h / β ^ 2 *
          ((∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * (β / 2) ^ m) -
            ∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * β ^ m)) +
        ((h / 2) * (I₀ / β - I₀ / (β / 2))) +
        ((h / 2) *
          ((∑ r ∈ Finset.range (N + 1),
              (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                (r.factorial : ℝ) * β ^ r) -
            ∑ r ∈ Finset.range (N + 1),
              (riemannZeta (-(r : ℂ))).re * iteratedDeriv r (genPlanckKernel a q z 0) 0 /
                (r.factorial : ℝ) * (β / 2) ^ r)))) := by
    ring
  have hS' : sphereThreeMasslessNumber h c R q β z =
      2 * h / β ^ 2 *
          ((∑' k : ℕ+, genPlanckKernel a q z 2 ((β / 2) * (k : ℝ))) -
            ∑' k : ℕ+, genPlanckKernel a q z 2 (β * (k : ℝ))) +
        (h / 2) *
          ((∑' k : ℕ+, genPlanckKernel a q z 0 (β * (k : ℝ))) -
            ∑' k : ℕ+, genPlanckKernel a q z 0 ((β / 2) * (k : ℝ))) :=
    hS
  change (2 * h *
      (((∑' n : ℕ+, genPlanckKernel a q z 2 (β / 2 * (n : ℝ))) -
          (I₂ / (β / 2) +
            ∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * (β / 2) ^ m)) -
        ((∑' n : ℕ+, genPlanckKernel a q z 2 (β * (n : ℝ))) -
          (I₂ / β +
            ∑ m ∈ Finset.range (N + 3),
              (riemannZeta (-(m : ℂ))).re * iteratedDeriv m (genPlanckKernel a q z 2) 0 /
                (m.factorial : ℝ) * β ^ m))) / β ^ 2 +
    (h / 2) *
      (((∑' n : ℕ+, genPlanckKernel a q z 0 (β * (n : ℝ))) -
          (I₀ / β +
            ∑ n ∈ Finset.range (N + 1),
              (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z 0) 0 /
                (n.factorial : ℝ) * β ^ n)) -
        ((∑' n : ℕ+, genPlanckKernel a q z 0 (β / 2 * (n : ℝ))) -
          (I₀ / (β / 2) +
            ∑ n ∈ Finset.range (N + 1),
              (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z 0) 0 /
                (n.factorial : ℝ) * (β / 2) ^ n)))) =
    sphereThreeMasslessNumber h c R q β z -
      ((4 * Real.pi * R ^ 3 / (c ^ 3 * ħ ^ 2) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)) / β ^ 3 +
        ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), sphereThreeMasslessCoeff h c R q z n * β ^ n)
  rw [hdiff_split, ← hS', hlead_eq, hsum2_rew, hrest_eq, hsum0_rew, ← hsum_all]

/-- Section 7, Proposition `\ref{masswr}` (`\eqref{esvarg101}`, L920–931): all-orders Poincaré
asymptotic expansion `o(β^N)` for every `N : ℕ` for massless $q$-particles (`q ∈ [-1, 0]`)
living on the three-sphere $S_R^3 \subset \mathbb{R}^4$. -/
theorem sphereThreeMasslessNumber_asymptotic {h c R q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hR : 0 < R) (hq0 : -1 ≤ q) (hq1 : q ≤ 0) (hz : 0 < z)
    (N : ℕ) :
    (fun β : ℝ ↦
      sphereThreeMasslessNumber h c R q β z -
        ((4 * Real.pi * R ^ 3 / (c ^ 3 * (h / (2 * Real.pi)) ^ 2) *
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)) / β ^ 3 +
          ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), sphereThreeMasslessCoeff h c R q z n * β ^ n))
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ N := by
  have hO := sphereThreeMasslessNumber_eulerMaclaurin_isBigO hh hc hR hq0 hq1 hz N
  have ho : (fun β : ℝ ↦ β ^ (N + 1)) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ N := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim ((pow_pos hβ N).ne' h0)
    · have hlim : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
      refine hlim.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [pow_succ]
      field_simp [(pow_pos hβ N).ne']
  exact hO.trans_isLittleO ho

/-- Operator spectral-action form of Proposition `\ref{masswr}` (`\eqref{esvarg101}`) for the
concrete massless Dirac Hamiltonian `c ħ |sphereThreeDiracOp R|` on $S_R^3$. -/
theorem spectralAction_sphereThreeDiracOp_massless_asymptotic {R h c q z : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hc : 0 < c) (hq0 : -1 ≤ q) (hq1 : q ≤ 0) (hz : 0 < z)
    (N : ℕ) :
    (fun β : ℝ ↦
      (if hβ : 0 < β then
        let hadm : IsAdmissibleActivity q β 0 z :=
          (isAdmissibleActivity_def q β 0 z).mpr
            ⟨hz, fun hpos ↦ absurd (hpos.trans_le hq1) (lt_irrefl 0)⟩
        let hact := spectralAction_sphereThreeDiracOp_massless hR hh hc hβ hadm
        spectralAction
          (masslessDiracHamiltonian (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
            (c * (h / (2 * Real.pi))))
          (isSelfAdjoint_masslessDiracHamiltonian (sphereThreeDiracOp R)
            (isSelfAdjoint_sphereThreeDiracOp R) (c * (h / (2 * Real.pi))))
          (fNumber h q β z) hact.choose 0 hact.choose_spec.choose
      else 0) -
        ((4 * Real.pi * R ^ 3 / (c ^ 3 * (h / (2 * Real.pi)) ^ 2) *
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp y - q)) / β ^ 3 +
          ∑ n ∈ Finset.Icc (-2 : ℤ) (N : ℤ), sphereThreeMasslessCoeff h c R q z n * β ^ n))
      =o[𝓝[>] 0] fun β : ℝ ↦ β ^ N := by
  refine (sphereThreeMasslessNumber_asymptotic hh hc hR hq0 hq1 hz N).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  simp only [hβ, ↓reduceDIte]
  congr 1
  let hadm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr
      ⟨hz, fun hpos ↦ absurd (hpos.trans_le hq1) (lt_irrefl 0)⟩
  exact
    (spectralAction_sphereThreeDiracOp_massless hR hh hc hβ hadm).choose_spec.choose_spec.2.symm

end Papers.arxiv_2210_06395
