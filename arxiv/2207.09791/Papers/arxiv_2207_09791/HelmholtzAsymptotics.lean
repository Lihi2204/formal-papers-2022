/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_09791.HelmholtzTwoSubdomain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Small-Overlap Helmholtz Asymptotics and Refutation of `\eqref{TaylorRhoHelmholtz}`

Formalization of the small-overlap asymptotic analysis, interior attainment, large-overlap
divergence witness, and refutation of `\eqref{TaylorRhoHelmholtz}` from Section 2.2 of
M. J. Gander and H. Zhang (2022), *Schwarz methods by domain truncation* (`arXiv:2207.09791v1`),
formalized under standard Lean axioms on `Papers.arxiv_2207_09791.HelmholtzTwoSubdomain`.

## Main declarations

* Repaired small-overlap asymptotics, attainment, and refutation:
  `helmholtzTaylorEvanSup_lt_one`,
  `tendsto_helmholtzTaylorRho_test_freq`,
  `tendsto_helmholtzTaylorEvanSup_leading`,
  `exists_max_helmholtzTaylorRho_evanescent`,
  `helmholtzTaylorSup_eq_evanSup_eventually`,
  `tendsto_helmholtzTaylorSup_leading`,
  `not_taylorRhoHelmholtz_paper_asymptotic`.
* Large-overlap divergence and concrete asymptotic witnesses:
  `helmholtzTaylorRho_large_overlap_diverges`,
  `helmholtzAsymptotics_witness_positive`,
  `helmholtzAsymptotics_witness_negative`.

## Source correspondence

* `paper.tex`, Section 2.2 (lines 1454–1530):
  * Figure `\label{SchwarzHelmholtzLsmall}` and Table `\label{TabTaylorHelmholtz}`
    (lines 1457–1530): `helmholtzTaylorRho_large_overlap_diverges`,
    `helmholtzTaylorEvanSup_lt_one`, `exists_max_helmholtzTaylorRho_evanescent`.
  * `\eqref{TaylorRhoHelmholtz}` (lines 1483–1495): repaired sharp second-order test-frequency
    and leading small-overlap asymptotics `tendsto_helmholtzTaylorRho_test_freq`,
    `tendsto_helmholtzTaylorEvanSup_leading`, `helmholtzTaylorSup_eq_evanSup_eventually`,
    `tendsto_helmholtzTaylorSup_leading`, and refutation
    `not_taylorRhoHelmholtz_paper_asymptotic`.

## Formalization Notes

* `\eqref{TaylorRhoHelmholtz}` (`paper.tex`, line 1490) claims
  `\max_k |\rho(k, \omega, L)| = 1 - (8 - 4 \ln 2 - 4 \ln L) L + O(L^2)` as `L \to 0^+`.
  The true asymptotic for every `\omega > 0` has leading term `1 - 2 L \ln(1 / L)` (coefficient `2`
  rather than `4`), with second-order test-frequency behavior
  `1 - 2 L (\ln(1 / L) - 2 \ln \ln(1 / L) + 1 + \ln(8 \omega^2)) + o(L)`. Both the repaired sharp
  leading/test-frequency asymptotics and a disproof of the `O(L^2)` source claim are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter Set Topology Asymptotics

/-! ### 1. Repaired Small-Overlap Asymptotics and Refutation of `\eqref{TaylorRhoHelmholtz}` -/

private noncomputable def evanRhoFn (ω L s : ℝ) : ℝ :=
  ((s ^ 2 + ω ^ 2) ^ 2 * Real.sinh (s * (1 - L) / 2) ^ 2) /
    ((s ^ 2 + ω ^ 2) ^ 2 * Real.sinh (s * (1 + L) / 2) ^ 2 + 4 * s ^ 2 * ω ^ 2)

private lemma lt_sqrt_sq_add_sq {ω s : ℝ} (hω : 0 < ω) (hs : 0 < s) :
    ω < Real.sqrt (ω ^ 2 + s ^ 2) := by
  have h1 := Real.sqrt_lt_sqrt (sq_nonneg ω) (show ω ^ 2 < ω ^ 2 + s ^ 2 by nlinarith)
  rwa [Real.sqrt_sq (le_of_lt hω)] at h1

private lemma evanRhoFn_eq_norm {ω L s : ℝ} (hω : 0 < ω) (hs : 0 < s) :
    evanRhoFn ω L s = ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + s ^ 2)) ω L‖ := by
  rw [norm_helmholtzTaylorRho_evanescent hω (lt_sqrt_sq_add_sq hω hs)]
  have hsq : Real.sqrt (ω ^ 2 + s ^ 2) ^ 2 = ω ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hs' : Real.sqrt (Real.sqrt (ω ^ 2 + s ^ 2) ^ 2 - ω ^ 2) = s := by
    rw [hsq, add_sub_cancel_left, Real.sqrt_sq (le_of_lt hs)]
  rw [hs', show Real.sqrt (ω ^ 2 + s ^ 2) ^ 4 = (s ^ 2 + ω ^ 2) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]; ring]; rfl

private lemma evanSet_eq_image {ω L : ℝ} (hω : 0 < ω) :
    {r : ℝ | ∃ k : ℝ, ω < k ∧ r = ‖helmholtzTaylorRho k ω L‖} =
      {r : ℝ | ∃ s : ℝ, 0 < s ∧ r = evanRhoFn ω L s} := by
  ext r; constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Real.sqrt (k ^ 2 - ω ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith)), ?_⟩
    rw [norm_helmholtzTaylorRho_evanescent hω hk, evanRhoFn]
    have hsq := Real.sq_sqrt (show 0 ≤ k ^ 2 - ω ^ 2 by nlinarith)
    rw [show Real.sqrt (k ^ 2 - ω ^ 2) ^ 2 + ω ^ 2 = k ^ 2 by linarith,
      show (k ^ 2) ^ 2 = k ^ 4 by ring]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Real.sqrt (ω ^ 2 + s ^ 2), lt_sqrt_sq_add_sq hω hs, evanRhoFn_eq_norm hω hs⟩

private lemma sinh_eq_half_exp_mul (x : ℝ) :
    Real.sinh x = Real.exp x / 2 * (1 - Real.exp (-2 * x)) := by
  rw [Real.sinh_eq]
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma evanRhoFn_le_exp_div {ω L s : ℝ} (hω : 0 < ω) (hL0 : 0 < L) (hL1 : L < 1)
    (hs : 0 < s) :
    evanRhoFn ω L s ≤
      Real.exp (-2 * s * L) /
        (1 + 16 * s ^ 2 * ω ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 * Real.exp (-s * (1 + L))) := by
  set a := s * (1 - L) / 2; set b := s * (1 + L) / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hshb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hshb_sq : Real.sinh b ^ 2 < Real.exp (s * (1 + L)) / 4 := by
    have h := pow_lt_pow_left₀ (show Real.sinh b < Real.exp b / 2 by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-b)]) (le_of_lt hshb) two_ne_zero
    rwa [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * b = s * (1 + L) by simp only [b]; ring,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hrat : (Real.sinh a / Real.sinh b) ^ 2 ≤ Real.exp (-2 * s * L) := by
    have hfb : 0 < 1 - Real.exp (-2 * b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hratio : Real.sinh a / Real.sinh b ≤ Real.exp (a - b) := by
      rw [sinh_eq_half_exp_mul a, sinh_eq_half_exp_mul b,
        show Real.exp a / 2 * (1 - Real.exp (-2 * a)) /
            (Real.exp b / 2 * (1 - Real.exp (-2 * b))) =
          Real.exp (a - b) * ((1 - Real.exp (-2 * a)) / (1 - Real.exp (-2 * b))) by
            rw [Real.exp_sub]; field_simp [Real.exp_ne_zero b, ne_of_gt hfb]]
      exact mul_le_of_le_one_right (Real.exp_nonneg _)
        ((div_le_one hfb).mpr (sub_le_sub_left
          (Real.exp_le_exp.mpr (by simp only [a, b]; nlinarith)) 1))
    calc (Real.sinh a / Real.sinh b) ^ 2 ≤ Real.exp (a - b) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (le_of_lt (Real.sinh_pos_iff.mpr ha)) (le_of_lt hshb))
            hratio 2
      _ = Real.exp (-2 * s * L) := by rw [← Real.exp_nat_mul]; congr 1; simp only [a, b]; ring
  set K := (s ^ 2 + ω ^ 2) ^ 2; have hK : 0 < K := by positivity
  have hinv : 4 * Real.exp (-s * (1 + L)) ≤ 1 / Real.sinh b ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hshb), show 4 * Real.exp (-s * (1 + L)) * Real.sinh b ^ 2 =
      Real.exp (-s * (1 + L)) * (4 * Real.sinh b ^ 2) by ring]
    calc Real.exp (-s * (1 + L)) * (4 * Real.sinh b ^ 2)
        ≤ Real.exp (-s * (1 + L)) * Real.exp (s * (1 + L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hA_le : 16 * s ^ 2 * ω ^ 2 / K * Real.exp (-s * (1 + L)) ≤
      4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) :=
    calc 16 * s ^ 2 * ω ^ 2 / K * Real.exp (-s * (1 + L))
        = (4 * s ^ 2 * ω ^ 2 / K) * (4 * Real.exp (-s * (1 + L))) := by ring
      _ ≤ (4 * s ^ 2 * ω ^ 2 / K) * (1 / Real.sinh b ^ 2) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) := by rw [div_mul_div_comm, mul_one]
  rw [show evanRhoFn ω L s =
      (Real.sinh a / Real.sinh b) ^ 2 / (1 + 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2)) by
        simp only [evanRhoFn, a, b, K]; field_simp [ne_of_gt hK, ne_of_gt hshb]]
  exact le_trans (div_le_div_of_nonneg_right hrat (by positivity))
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by linarith))

private lemma one_sub_evanRhoFn_ge_small_s {ω L s : ℝ} (hω : 0 < ω) (hL0 : 0 < L) (hL1 : L < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.exp 1 + 16 * ω ^ 2) ≤ 1 - evanRhoFn ω L s := by
  set a := s * (1 - L) / 2; set b := s * (1 + L) / 2; have ha0 : 0 < a := by positivity
  have hsinh_a : Real.sinh a ≤ a * Real.exp a := by
    rw [Real.sinh_eq]
    have h2 : Real.exp a * Real.exp (-2 * a) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [h2 ▸ mul_le_mul_of_nonneg_left
      (show 1 - 2 * a ≤ Real.exp (-2 * a) by linarith [Real.add_one_le_exp (-2 * a)])
      (Real.exp_nonneg a)]
  have ha_le : a ≤ s / 2 := by simp only [a]; nlinarith
  have ha_half : a ≤ 1 / 2 := by linarith
  have hsinh_a_sq : Real.sinh a ^ 2 ≤ s ^ 2 / 4 * Real.exp 1 := by
    have h := pow_le_pow_left₀ (le_of_lt (Real.sinh_pos_iff.mpr ha0))
      (le_trans hsinh_a (mul_le_mul ha_le (Real.exp_le_exp.mpr ha_half)
        (Real.exp_nonneg _) (by positivity))) 2
    rwa [mul_pow, div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hsh_ab : Real.sinh a ^ 2 ≤ Real.sinh b ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (Real.sinh_pos_iff.mpr ha0))
      (Real.sinh_le_sinh.mpr (by simp only [a, b]; nlinarith)) 2
  set K := (s ^ 2 + ω ^ 2) ^ 2
  have hU_le : K * Real.sinh a ^ 2 ≤ ((1 + ω ^ 2) ^ 2 * Real.exp 1 / 4) * s ^ 2 :=
    calc K * Real.sinh a ^ 2 ≤ (1 + ω ^ 2) ^ 2 * (s ^ 2 / 4 * Real.exp 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
            hsinh_a_sq (sq_nonneg _) (by positivity)
      _ = ((1 + ω ^ 2) ^ 2 * Real.exp 1 / 4) * s ^ 2 := by ring
  have hden_a_pos : 0 < K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2 := by positivity
  have h1 : evanRhoFn ω L s ≤ (K * Real.sinh a ^ 2) / (K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden_a_pos
      (by linarith [mul_le_mul_of_nonneg_left hsh_ab (by positivity : 0 ≤ K)])
  have h2 : 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.exp 1 + 16 * ω ^ 2) ≤
      4 * s ^ 2 * ω ^ 2 / (K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2) :=
    calc 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.exp 1 + 16 * ω ^ 2)
        = (4 * s ^ 2 * ω ^ 2) /
            (((1 + ω ^ 2) ^ 2 * Real.exp 1 / 4) * s ^ 2 + 4 * s ^ 2 * ω ^ 2) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      _ ≤ (4 * s ^ 2 * ω ^ 2) / (K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_a_pos (by linarith)
  have hsub : 1 - (K * Real.sinh a ^ 2) / (K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2) =
      4 * s ^ 2 * ω ^ 2 / (K * Real.sinh a ^ 2 + 4 * s ^ 2 * ω ^ 2) := by
    field_simp [ne_of_gt hden_a_pos]; ring
  linarith

private lemma bddAbove_evanSet {ω L : ℝ} (hω : 0 < ω) (hL : 0 ≤ L) :
    BddAbove {r : ℝ | ∃ k : ℝ, ω < k ∧ r = ‖helmholtzTaylorRho k ω L‖} :=
  ⟨1, fun _ ⟨_, hk, hr⟩ ↦ hr ▸ le_of_lt (norm_helmholtzTaylorRho_evanescent_lt_one hω hk hL)⟩

/-- The evanescent supremum `helmholtzTaylorEvanSup ω L` is strictly less than `1` for `\omega > 0`
and `0 < L < 1`. -/
theorem helmholtzTaylorEvanSup_lt_one {ω L : ℝ} (hω : 0 < ω) (hL0 : 0 < L) (hL1 : L < 1) :
    helmholtzTaylorEvanSup ω L < 1 := by
  set c := 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.exp 1 + 16 * ω ^ 2)
  have hc : 0 < c := by positivity
  set B := max (1 - c) (Real.exp (-2 * L))
  have hB : B < 1 := max_lt (by linarith) (Real.exp_lt_one_iff.mpr (by linarith))
  suffices helmholtzTaylorEvanSup ω L ≤ B from lt_of_le_of_lt this hB
  rw [helmholtzTaylorEvanSup_def, evanSet_eq_image hω]
  refine csSup_le ⟨evanRhoFn ω L 1, 1, zero_lt_one, rfl⟩ ?_
  rintro r ⟨s, hs, rfl⟩
  by_cases hs1 : s ≤ 1
  · exact le_trans (by linarith [one_sub_evanRhoFn_ge_small_s hω hL0 hL1 hs hs1]) (le_max_left _ _)
  · have hge1 : 1 ≤ s := le_of_lt (not_le.mp hs1)
    have h2 : evanRhoFn ω L s ≤ Real.exp (-2 * s * L) :=
      le_trans (evanRhoFn_le_exp_div hω hL0 hL1 hs) (div_le_self (Real.exp_nonneg _)
        (by linarith [show 0 ≤ 16 * s ^ 2 * ω ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 *
          Real.exp (-s * (1 + L)) by positivity]))
    exact le_trans (le_trans h2 (Real.exp_le_exp.mpr (by nlinarith))) (le_max_right _ _)

private lemma tendsto_log_one_div_nhdsGT :
    Tendsto (fun L : ℝ ↦ Real.log (1 / L)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop).congr fun x ↦
      (one_div x).symm)

private lemma exp_neg_testS {ω L : ℝ} (hω : 0 < ω) (hL : 0 < L) (ht : 0 < Real.log (1 / L)) :
    Real.exp (-helmholtzTaylorTestS ω L) = L * Real.log (1 / L) ^ 2 / (8 * ω ^ 2) := by
  rw [helmholtzTaylorTestS_def, show -(Real.log (1 / L) - 2 * Real.log (Real.log (1 / L)) +
      Real.log (8 * ω ^ 2)) = -Real.log (1 / L) + (2 * Real.log (Real.log (1 / L)) +
      -Real.log (8 * ω ^ 2)) by ring, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    show 2 * Real.log (Real.log (1 / L)) = (2 : ℕ) * Real.log (Real.log (1 / L)) by norm_num,
    Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hL), Real.exp_log ht,
    Real.exp_log (by positivity : 0 < 8 * ω ^ 2)]
  field_simp [ne_of_gt hL, ne_of_gt hω]

private lemma tendsto_testS_div_log {ω : ℝ} :
    Tendsto (fun L : ℝ ↦ helmholtzTaylorTestS ω L / Real.log (1 / L)) (𝓝[>] 0) (𝓝 1) := by
  have ht := tendsto_log_one_div_nhdsGT
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      simp only [Function.comp_apply, pow_one, Real.exp_neg, Real.exp_log ht0, div_eq_mul_inv]
  have h1 : Tendsto (fun L : ℝ ↦ 2 * (Real.log (Real.log (1 / L)) / Real.log (1 / L)))
      (𝓝[>] 0) (𝓝 0) := by simpa using (hlog.comp ht).const_mul (2 : ℝ)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add
    ((tendsto_const_nhds (x := Real.log (8 * ω ^ 2))).div_atTop ht)
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
  rw [helmholtzTaylorTestS_def]; field_simp [ne_of_gt hL]

private lemma tendsto_testS_atTop {ω : ℝ} :
    Tendsto (fun L : ℝ ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop :=
  (tendsto_log_one_div_nhdsGT.atTop_mul_pos one_pos (tendsto_testS_div_log (ω := ω))).congr' <| by
    filter_upwards [tendsto_log_one_div_nhdsGT.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
    exact mul_div_cancel₀ _ (ne_of_gt hL)

private lemma tendsto_log_mul_L_nhdsGT :
    Tendsto (fun L : ℝ ↦ Real.log (1 / L) * L) (𝓝[>] 0) (𝓝 0) :=
  ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_one_div_nhdsGT).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with L hL
    have he : Real.exp (-Real.log (1 / L)) = L := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hL), one_div, inv_inv]
    simp only [Function.comp_apply, pow_one, he]

private lemma tendsto_testS_mul_L_nhdsGT {ω : ℝ} :
    Tendsto (fun L : ℝ ↦ helmholtzTaylorTestS ω L * L) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_testS_div_log (ω := ω)).mul tendsto_log_mul_L_nhdsGT; rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_one_div_nhdsGT.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
  field_simp [ne_of_gt hL]

private lemma tendsto_exp_neg_testS_one_add_L {ω : ℝ} :
    Tendsto (fun L : ℝ ↦ Real.exp (-helmholtzTaylorTestS ω L * (1 + L))) (𝓝[>] 0) (𝓝 0) := by
  have h1L : Tendsto (fun L : ℝ ↦ 1 + L) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun L : ℝ ↦ L) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hid; rwa [add_zero] at h
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp ((tendsto_testS_atTop (ω := ω)).atTop_mul_pos one_pos h1L)).congr
      fun L ↦ by simp [neg_mul])

private lemma tendsto_exp_neg_testS_mul_L {ω : ℝ} :
    Tendsto (fun L : ℝ ↦ Real.exp (-helmholtzTaylorTestS ω L * L)) (𝓝[>] 0) (𝓝 1) := by
  have hneg : Tendsto (fun L ↦ -(helmholtzTaylorTestS ω L * L)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_testS_mul_L_nhdsGT (ω := ω)).neg
  have h := (Real.continuous_exp.tendsto 0).comp hneg; rw [Real.exp_zero] at h
  exact h.congr fun L ↦ by simp [neg_mul]

private lemma one_sub_evanRhoFn_le_upper {ω L s : ℝ} (hω : 0 < ω) (hL0 : 0 < L) (hL1 : L < 1)
    (hs : 0 < s) :
    1 - evanRhoFn ω L s ≤
      2 * s * L + 4 * s * L * Real.exp (-s * (1 - L)) / (1 - Real.exp (-s * (1 + L))) +
        16 * ω ^ 2 * Real.exp (-s) / s ^ 2 *
          (Real.exp (-s * L) / (1 - Real.exp (-s * (1 + L))) ^ 2) := by
  set a := s * (1 - L) / 2; set b := s * (1 + L) / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hshb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  set K := (s ^ 2 + ω ^ 2) ^ 2; have hK : 0 < K := by positivity
  have hsplit : 1 - evanRhoFn ω L s ≤
      (1 - (Real.sinh a / Real.sinh b) ^ 2) + 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) := by
    have hsub : 1 - evanRhoFn ω L s =
        (K * (Real.sinh b ^ 2 - Real.sinh a ^ 2) + 4 * s ^ 2 * ω ^ 2) /
          (K * Real.sinh b ^ 2 + 4 * s ^ 2 * ω ^ 2) := by
      simp only [evanRhoFn, a, b, K]
      field_simp [ne_of_gt (by positivity : 0 < K * Real.sinh b ^ 2 + 4 * s ^ 2 * ω ^ 2)]; ring
    have hsh : Real.sinh a ^ 2 ≤ Real.sinh b ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.sinh_pos_iff.mpr ha))
        (Real.sinh_le_sinh.mpr (by simp only [a, b]; nlinarith)) 2
    calc 1 - evanRhoFn ω L s
        ≤ (K * (Real.sinh b ^ 2 - Real.sinh a ^ 2) + 4 * s ^ 2 * ω ^ 2) /
            (K * Real.sinh b ^ 2) := by
          rw [hsub]; exact div_le_div_of_nonneg_left (by nlinarith) (by positivity)
            (le_add_of_nonneg_right (by positivity))
      _ = (1 - (Real.sinh a / Real.sinh b) ^ 2) + 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) := by
          field_simp [ne_of_gt hK, ne_of_gt hshb]
  have hfb : 0 < 1 - Real.exp (-2 * b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hfb' : 0 < 1 - Real.exp (-s * (1 + L)) := by
    rwa [show -2 * b = -s * (1 + L) by simp only [b]; ring] at hfb
  set u := (1 - Real.exp (-2 * a)) / (1 - Real.exp (-2 * b))
  have hu0 : 0 ≤ u :=
    div_nonneg (le_of_lt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) (le_of_lt hfb)
  have hu1 : u ≤ 1 :=
    (div_le_one hfb).mpr (sub_le_sub_left (Real.exp_le_exp.mpr (by simp only [a, b]; nlinarith)) 1)
  have hrat_eq : Real.sinh a / Real.sinh b = Real.exp (-s * L) * u := by
    rw [sinh_eq_half_exp_mul a, sinh_eq_half_exp_mul b,
      show -s * L = a - b by simp only [a, b]; ring, Real.exp_sub]
    simp only [u]; field_simp [Real.exp_ne_zero b, ne_of_gt hfb]
  have hterm1 : 1 - (Real.sinh a / Real.sinh b) ^ 2 ≤
      2 * s * L + 4 * s * L * Real.exp (-s * (1 - L)) / (1 - Real.exp (-s * (1 + L))) := by
    rw [hrat_eq, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-s * L) = -2 * s * L by ring]
    set v := Real.exp (-2 * s * L)
    have h1v : 1 - v ≤ 2 * s * L := by linarith [Real.add_one_le_exp (-2 * s * L)]
    have h1u : 1 - u ≤ 2 * s * L * Real.exp (-s * (1 - L)) / (1 - Real.exp (-s * (1 + L))) := by
      have hu_sub : 1 - u = (Real.exp (-2 * a) - Real.exp (-2 * b)) / (1 - Real.exp (-2 * b)) := by
        simp only [u]; rw [one_sub_div (ne_of_gt hfb)]; ring
      have hfac : Real.exp (-s * (1 - L)) - Real.exp (-s * (1 + L)) =
          Real.exp (-s * (1 - L)) * (1 - Real.exp (-2 * s * L)) := by
        have hmul : Real.exp (-s * (1 - L)) * Real.exp (-2 * s * L) = Real.exp (-s * (1 + L)) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [hu_sub, show -2 * a = -s * (1 - L) by simp only [a]; ring,
        show -2 * b = -s * (1 + L) by simp only [b]; ring, hfac]
      exact div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left h1v (Real.exp_nonneg (-s * (1 - L)))])
        (le_of_lt hfb')
    have hquad : 1 - v * u ^ 2 ≤ (1 - v) + 2 * (1 - u) := by
      have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have h2 : v * (1 - u) * (1 + u) ≤ (1 - u) * 2 :=
        calc v * (1 - u) * (1 + u) ≤ 1 * (1 - u) * (1 + u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (Real.exp_le_one_iff.mpr (by nlinarith)) h1u0) (by linarith)
          _ ≤ (1 - u) * 2 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) h1u0
      linarith [show 1 - v * u ^ 2 = (1 - v) + v * (1 - u) * (1 + u) by ring]
    linarith [mul_le_mul_of_nonneg_left h1u (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * (2 * s * L * Real.exp (-s * (1 - L)) / (1 - Real.exp (-s * (1 + L)))) =
        4 * s * L * Real.exp (-s * (1 - L)) / (1 - Real.exp (-s * (1 + L))) by ring]
  have hterm2 : 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) ≤
      16 * ω ^ 2 * Real.exp (-s) / s ^ 2 *
        (Real.exp (-s * L) / (1 - Real.exp (-s * (1 + L))) ^ 2) := by
    have hshb_sq : Real.sinh b ^ 2 =
        Real.exp (s * (1 + L)) / 4 * (1 - Real.exp (-s * (1 + L))) ^ 2 := by
      rw [sinh_eq_half_exp_mul b, show -2 * b = -s * (1 + L) by simp only [b]; ring, mul_pow,
        div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * b = s * (1 + L) by simp only [b]; ring,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h1 : 4 * s ^ 2 * ω ^ 2 / (K * Real.sinh b ^ 2) ≤
        4 * s ^ 2 * ω ^ 2 / (s ^ 4 * Real.sinh b ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right (by
        simp only [K]; rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg s) (by linarith [sq_nonneg ω]) 2) (sq_nonneg _))
    refine le_trans h1 (le_of_eq ?_); rw [hshb_sq]
    have hexp_inv : (Real.exp (s * (1 + L)))⁻¹ = Real.exp (-s) * Real.exp (-s * L) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hstep : 4 * s ^ 2 * ω ^ 2 /
        (s ^ 4 * (Real.exp (s * (1 + L)) / 4 * (1 - Real.exp (-s * (1 + L))) ^ 2)) =
        16 * ω ^ 2 * (Real.exp (s * (1 + L)))⁻¹ / s ^ 2 / (1 - Real.exp (-s * (1 + L))) ^ 2 := by
      field_simp [ne_of_gt hs, ne_of_gt hfb', Real.exp_ne_zero (s * (1 + L))]; ring
    rw [hstep, hexp_inv]; ring
  linarith

private lemma tendsto_testS_exp_sub_one_div_L (ω : ℝ) :
    Tendsto (fun L : ℝ ↦
      (1 - Real.exp (-2 * helmholtzTaylorTestS ω L * L)) / L - 2 * helmholtzTaylorTestS ω L)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_log_one_div_nhdsGT
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  have hq : Tendsto (fun L ↦ 2 * helmholtzTaylorTestS ω L *
      (2 * (helmholtzTaylorTestS ω L * L))) (𝓝[>] 0) (𝓝 0) := by
    have ht2L : Tendsto (fun L ↦ Real.log (1 / L) ^ 2 * L) (𝓝[>] 0) (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).congr' <| by
        filter_upwards [self_mem_nhdsWithin] with L hL
        have he : Real.exp (-Real.log (1 / L)) = L := by
          rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hL), one_div, inv_inv]
        simp only [Function.comp_apply, he]
    have h := (((tendsto_testS_div_log (ω := ω)).pow 2).const_mul (4 : ℝ)).mul ht2L
    rw [one_pow, mul_one, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
    field_simp [ne_of_gt hL]; ring
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [self_mem_nhdsWithin, hs_top.eventually (eventually_gt_atTop (0 : ℝ))]
    with L hLmem hspos
  have hL : 0 < L := Set.mem_Ioi.mp hLmem
  set x := 2 * helmholtzTaylorTestS ω L * L; have hx : 0 < x := by positivity
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h3 : x - x ^ 2 ≤ 1 - Real.exp (-x) := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
    have hc : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by linarith
    have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    nlinarith [mul_le_mul_of_nonneg_left he (le_of_lt hx)]
  have hexp_eq : Real.exp (-2 * helmholtzTaylorTestS ω L * L) = Real.exp (-x) := by
    congr 1; simp only [x]; ring
  rw [Real.norm_eq_abs, abs_le, hexp_eq]
  constructor
  · have hd : 2 * helmholtzTaylorTestS ω L - 2 * helmholtzTaylorTestS ω L * x ≤
        (1 - Real.exp (-x)) / L := (le_div_iff₀ hL).mpr <| by
      have : (2 * helmholtzTaylorTestS ω L - 2 * helmholtzTaylorTestS ω L * x) * L =
          x - x ^ 2 := by simp only [x]; ring
      linarith
    have hx_eq : 2 * helmholtzTaylorTestS ω L * (2 * (helmholtzTaylorTestS ω L * L)) =
        2 * helmholtzTaylorTestS ω L * x := by simp only [x]; ring
    linarith
  · have hd : (1 - Real.exp (-x)) / L ≤ 2 * helmholtzTaylorTestS ω L :=
      (div_le_iff₀ hL).mpr <| by
        have : 2 * helmholtzTaylorTestS ω L * L = x := rfl
        linarith
    have hnn : 0 ≤ 2 * helmholtzTaylorTestS ω L * (2 * (helmholtzTaylorTestS ω L * L)) := by
      positivity
    linarith

private lemma tendsto_testS_up_lim (ω : ℝ) :
    Tendsto (fun L : ℝ ↦
      4 * helmholtzTaylorTestS ω L * Real.exp (-helmholtzTaylorTestS ω L * (1 - L)) /
          (1 - Real.exp (-helmholtzTaylorTestS ω L * (1 + L))) +
        2 * (Real.log (1 / L) / helmholtzTaylorTestS ω L) ^ 2 *
          (Real.exp (-helmholtzTaylorTestS ω L * L) /
            (1 - Real.exp (-helmholtzTaylorTestS ω L * (1 + L))) ^ 2)) (𝓝[>] 0) (𝓝 2) := by
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  have hexp_sL : Tendsto (fun L ↦ Real.exp (helmholtzTaylorTestS ω L * L)) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (tendsto_testS_mul_L_nhdsGT (ω := ω))
    rwa [Real.exp_zero] at h
  have h1sub : Tendsto (fun L ↦ 1 - Real.exp (-helmholtzTaylorTestS ω L * (1 + L)))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_testS_one_add_L (ω := ω))
    rwa [sub_zero] at h
  have hrat : Tendsto (fun L ↦ Real.log (1 / L) / helmholtzTaylorTestS ω L) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_testS_div_log (ω := ω)).inv₀ one_ne_zero; rw [inv_one] at h
    exact h.congr fun L ↦ inv_div _ _
  have hs_exp : Tendsto (fun L ↦ helmholtzTaylorTestS ω L * Real.exp (-helmholtzTaylorTestS ω L))
      (𝓝[>] 0) (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs_top).congr fun L ↦ by simp [pow_one]
  have ht1 : Tendsto (fun L ↦
      4 * helmholtzTaylorTestS ω L * Real.exp (-helmholtzTaylorTestS ω L * (1 - L)) /
        (1 - Real.exp (-helmholtzTaylorTestS ω L * (1 + L)))) (𝓝[>] 0) (𝓝 0) := by
    have hnum := (hs_exp.const_mul (4 : ℝ)).mul hexp_sL; rw [mul_zero, zero_mul] at hnum
    have hdiv := hnum.div h1sub one_ne_zero; rw [zero_div] at hdiv
    exact hdiv.congr fun L ↦ by
      simp only [Pi.div_apply]
      rw [show -helmholtzTaylorTestS ω L * (1 - L) =
        -helmholtzTaylorTestS ω L + helmholtzTaylorTestS ω L * L by ring, Real.exp_add]; ring
  have ht2 := ((hrat.pow 2).const_mul (2 : ℝ)).mul
    ((tendsto_exp_neg_testS_mul_L (ω := ω)).div (h1sub.pow 2) (by norm_num))
  rw [show (2 : ℝ) * (1 ^ 2) * (1 / 1 ^ 2) = 2 by norm_num] at ht2
  have hsum := ht1.add ht2; rwa [zero_add] at hsum

private lemma tendsto_testS_low_num (ω : ℝ) :
    Tendsto (fun L : ℝ ↦
      2 * (Real.log (1 / L) / helmholtzTaylorTestS ω L) ^ 2 /
        (1 + ω ^ 2 / helmholtzTaylorTestS ω L ^ 2) ^ 2 *
        Real.exp (-helmholtzTaylorTestS ω L * L) -
        2 * helmholtzTaylorTestS ω L *
          (16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
            helmholtzTaylorTestS ω L ^ 2)) (𝓝[>] 0) (𝓝 2) := by
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  have hrat : Tendsto (fun L ↦ Real.log (1 / L) / helmholtzTaylorTestS ω L) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_testS_div_log (ω := ω)).inv₀ one_ne_zero; rw [inv_one] at h
    exact h.congr fun L ↦ inv_div _ _
  have hs2_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L ^ 2) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0)
      (by filter_upwards [hs_top.eventually (eventually_ge_atTop (1 : ℝ))] with L hL; nlinarith)
      hs_top
  have hωs : Tendsto (fun L ↦ 1 + ω ^ 2 / helmholtzTaylorTestS ω L ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ω ^ 2)).div_atTop hs2_top)
    rwa [add_zero] at h
  have hsA0 : Tendsto (fun L ↦ 2 * helmholtzTaylorTestS ω L *
      (16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
        helmholtzTaylorTestS ω L ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_exp_neg_testS_one_add_L (ω := ω)).const_mul (32 * ω ^ 2)).div_atTop hs_top
    refine h.congr' ?_
    filter_upwards [hs_top.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
    field_simp [ne_of_gt hL]; ring
  have h1 := ((((hrat.pow 2).const_mul (2 : ℝ)).div (hωs.pow 2) (by norm_num)).mul
    (tendsto_exp_neg_testS_mul_L (ω := ω))).sub hsA0
  rwa [show 2 * (1 : ℝ) ^ 2 / 1 ^ 2 * 1 - 0 = 2 by norm_num] at h1

private lemma tendsto_testS_low_lim (ω : ℝ) :
    Tendsto (fun L : ℝ ↦
      ((1 - Real.exp (-2 * helmholtzTaylorTestS ω L * L)) / L - 2 * helmholtzTaylorTestS ω L) +
        (2 * (Real.log (1 / L) / helmholtzTaylorTestS ω L) ^ 2 /
          (1 + ω ^ 2 / helmholtzTaylorTestS ω L ^ 2) ^ 2 *
          Real.exp (-helmholtzTaylorTestS ω L * L) -
          2 * helmholtzTaylorTestS ω L *
            (16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
              helmholtzTaylorTestS ω L ^ 2)) /
        (1 + 16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
          helmholtzTaylorTestS ω L ^ 2)) (𝓝[>] 0) (𝓝 2) := by
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  have hs2_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L ^ 2) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0)
      (by filter_upwards [hs_top.eventually (eventually_ge_atTop (1 : ℝ))] with L hL; nlinarith)
      hs_top
  have hA0 : Tendsto (fun L ↦ 16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
      helmholtzTaylorTestS ω L ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_exp_neg_testS_one_add_L (ω := ω)).const_mul (16 * ω ^ 2)).div_atTop
      hs2_top
  have hdenB : Tendsto (fun L ↦ 1 + 16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
      helmholtzTaylorTestS ω L ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hA0; rwa [add_zero] at h
  have hB := (tendsto_testS_low_num ω).div hdenB one_ne_zero; rw [div_one] at hB
  have hsum := (tendsto_testS_exp_sub_one_div_L ω).add hB; rwa [zero_add] at hsum

private lemma testS_lower_pointwise {ω L : ℝ} (hω : 0 < ω) (hL : 0 < L) (hL1 : L < 1)
    (hlt : 0 < Real.log (1 / L)) (hspos : 0 < helmholtzTaylorTestS ω L)
    (hnum_pos : 0 ≤
      2 * (Real.log (1 / L) / helmholtzTaylorTestS ω L) ^ 2 /
        (1 + ω ^ 2 / helmholtzTaylorTestS ω L ^ 2) ^ 2 *
        Real.exp (-helmholtzTaylorTestS ω L * L) -
        2 * helmholtzTaylorTestS ω L *
          (16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
            helmholtzTaylorTestS ω L ^ 2)) :
    ((1 - Real.exp (-2 * helmholtzTaylorTestS ω L * L)) / L - 2 * helmholtzTaylorTestS ω L) +
      (2 * (Real.log (1 / L) / helmholtzTaylorTestS ω L) ^ 2 /
        (1 + ω ^ 2 / helmholtzTaylorTestS ω L ^ 2) ^ 2 *
        Real.exp (-helmholtzTaylorTestS ω L * L) -
        2 * helmholtzTaylorTestS ω L *
          (16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
            helmholtzTaylorTestS ω L ^ 2)) /
      (1 + 16 * ω ^ 2 * Real.exp (-helmholtzTaylorTestS ω L * (1 + L)) /
        helmholtzTaylorTestS ω L ^ 2) ≤
      (1 - ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + helmholtzTaylorTestS ω L ^ 2)) ω L‖) / L -
        2 * helmholtzTaylorTestS ω L := by
  set s0 := helmholtzTaylorTestS ω L
  rw [← evanRhoFn_eq_norm hω hspos]
  have hfe := evanRhoFn_le_exp_div hω hL hL1 hspos
  set A := 16 * s0 ^ 2 * ω ^ 2 / (s0 ^ 2 + ω ^ 2) ^ 2 * Real.exp (-s0 * (1 + L))
  set Abar := 16 * ω ^ 2 * Real.exp (-s0 * (1 + L)) / s0 ^ 2
  have hA0 : 0 < A := by positivity
  have hA_le : A ≤ Abar := by
    simp only [A, Abar]
    have hs4 : s0 ^ 4 ≤ (s0 ^ 2 + ω ^ 2) ^ 2 := by
      rw [show s0 ^ 4 = (s0 ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg s0) (by linarith [sq_nonneg ω]) 2
    have h1 : 16 * s0 ^ 2 * ω ^ 2 / (s0 ^ 2 + ω ^ 2) ^ 2 ≤ 16 * s0 ^ 2 * ω ^ 2 / s0 ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs4
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-s0 * (1 + L)))
    have h3 : 16 * s0 ^ 2 * ω ^ 2 / s0 ^ 4 * Real.exp (-s0 * (1 + L)) =
        16 * ω ^ 2 * Real.exp (-s0 * (1 + L)) / s0 ^ 2 := by field_simp [ne_of_gt hspos]
    linarith
  have hA_eq : A / L = 2 * (Real.log (1 / L) / s0) ^ 2 / (1 + ω ^ 2 / s0 ^ 2) ^ 2 *
      Real.exp (-s0 * L) := by
    simp only [A]
    rw [show -s0 * (1 + L) = -s0 + -s0 * L by ring, Real.exp_add, exp_neg_testS hω hL hlt]
    have hd1 : 1 + ω ^ 2 / s0 ^ 2 ≠ 0 := by positivity
    have hd2 : s0 ^ 2 + ω ^ 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hL, ne_of_gt hω, ne_of_gt hspos, hd1, hd2]; ring
  have h1e_le : (1 - Real.exp (-2 * s0 * L)) / L ≤ 2 * s0 := by
    rw [div_le_iff₀ hL]; linarith [Real.add_one_le_exp (-2 * s0 * L)]
  have h1sub : ((1 - Real.exp (-2 * s0 * L)) + A) / (1 + A) ≤ 1 - evanRhoFn ω L s0 := by
    have h : 1 - Real.exp (-2 * s0 * L) / (1 + A) =
        ((1 - Real.exp (-2 * s0 * L)) + A) / (1 + A) := by
      field_simp [ne_of_gt (show 0 < 1 + A by linarith)]; ring
    linarith
  have hdivL : ((1 - Real.exp (-2 * s0 * L)) / L + A / L) / (1 + A) ≤
      (1 - evanRhoFn ω L s0) / L := by
    rw [show ((1 - Real.exp (-2 * s0 * L)) / L + A / L) / (1 + A) =
        (((1 - Real.exp (-2 * s0 * L)) + A) / (1 + A)) / L by
      field_simp [ne_of_gt hL, ne_of_gt (show 0 < 1 + A by linarith)]]
    exact div_le_div_of_nonneg_right h1sub (le_of_lt hL)
  have hrew : ((1 - Real.exp (-2 * s0 * L)) / L + A / L) / (1 + A) -
      (1 - Real.exp (-2 * s0 * L)) / L =
      (A / L - (1 - Real.exp (-2 * s0 * L)) / L * A) / (1 + A) := by
    field_simp [ne_of_gt (show 0 < 1 + A by linarith)]; ring
  have hnum : A / L - 2 * s0 * Abar ≤ A / L - (1 - Real.exp (-2 * s0 * L)) / L * A := by
    have : (1 - Real.exp (-2 * s0 * L)) / L * A ≤ 2 * s0 * Abar :=
      mul_le_mul h1e_le hA_le (le_of_lt hA0) (by positivity)
    linarith
  have hpos : 0 ≤ A / L - 2 * s0 * Abar := by rw [hA_eq]; exact hnum_pos
  have h2 : (A / L - 2 * s0 * Abar) / (1 + Abar) ≤ (A / L - 2 * s0 * Abar) / (1 + A) :=
    div_le_div_of_nonneg_left hpos (by linarith) (by linarith)
  have h3 : (A / L - 2 * s0 * Abar) / (1 + A) ≤
      (A / L - (1 - Real.exp (-2 * s0 * L)) / L * A) / (1 + A) :=
    div_le_div_of_nonneg_right hnum (by linarith)
  rw [← hA_eq]; linarith

/-- Exact second-order asymptotic at the explicit test frequency
`k_0(\omega, L) = \sqrt{\omega^2 + s_0(\omega, L)^2}`:
`(1 - |\rho(k_0, \omega, L)|) / L - 2 s_0(\omega, L) \to 2` as `L \to 0^+`. -/
theorem tendsto_helmholtzTaylorRho_test_freq {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun L : ℝ ↦
      (1 - ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + helmholtzTaylorTestS ω L ^ 2)) ω L‖) / L -
        2 * helmholtzTaylorTestS ω L) (𝓝[>] 0) (𝓝 2) := by
  have ht := tendsto_log_one_div_nhdsGT
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_testS_low_lim ω)
    (tendsto_testS_up_lim ω) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
      ht.eventually (eventually_gt_atTop (0 : ℝ)), hs_top.eventually (eventually_gt_atTop (0 : ℝ)),
      (tendsto_testS_low_num ω).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))]
      with L hLmem hL1 hlt hspos hnum
    exact testS_lower_pointwise hω (Set.mem_Ioi.mp hLmem) hL1.2 hlt hspos (le_of_lt hnum)
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
      ht.eventually (eventually_gt_atTop (0 : ℝ)), hs_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hLmem hL1 hlt hspos
    have hLpos : 0 < L := Set.mem_Ioi.mp hLmem
    rw [← evanRhoFn_eq_norm hω hspos]
    have hup := one_sub_evanRhoFn_le_upper hω hLpos hL1.2 hspos
    set s0 := helmholtzTaylorTestS ω L
    rw [exp_neg_testS hω hLpos hlt] at hup
    have hsimp : 16 * ω ^ 2 * (L * Real.log (1 / L) ^ 2 / (8 * ω ^ 2)) / s0 ^ 2 =
        2 * (Real.log (1 / L) / s0) ^ 2 * L := by field_simp [ne_of_gt hω, ne_of_gt hspos]; ring
    rw [hsimp] at hup
    have hdiv : (1 - evanRhoFn ω L s0) / L ≤
        2 * s0 + (4 * s0 * Real.exp (-s0 * (1 - L)) / (1 - Real.exp (-s0 * (1 + L))) +
          2 * (Real.log (1 / L) / s0) ^ 2 *
            (Real.exp (-s0 * L) / (1 - Real.exp (-s0 * (1 + L))) ^ 2)) := by
      rw [div_le_iff₀ hLpos]
      have heq : (2 * s0 + (4 * s0 * Real.exp (-s0 * (1 - L)) / (1 - Real.exp (-s0 * (1 + L))) +
          2 * (Real.log (1 / L) / s0) ^ 2 *
            (Real.exp (-s0 * L) / (1 - Real.exp (-s0 * (1 + L))) ^ 2))) * L =
          2 * s0 * L + 4 * s0 * L * Real.exp (-s0 * (1 - L)) / (1 - Real.exp (-s0 * (1 + L))) +
            2 * (Real.log (1 / L) / s0) ^ 2 * L *
              (Real.exp (-s0 * L) / (1 - Real.exp (-s0 * (1 + L))) ^ 2) := by ring
      linarith
    linarith

private lemma tendsto_evan_mid_atTop {ω δ : ℝ} (hω : 0 < ω) (hδ0 : 0 < δ) :
    Tendsto (fun L : ℝ ↦
      (16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.log (1 / L) ^ 2) *
        Real.exp (-(1 - δ / 2) * Real.log (1 / L))) / (2 * L * Real.log (1 / L)))
      (𝓝[>] 0) atTop := by
  have ht := tendsto_log_one_div_nhdsGT
  have hcore : Tendsto (fun t : ℝ ↦ t ^ 3 * Real.exp (-(δ / 2 * t))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < δ / 2))).div_const ((δ / 2) ^ 3)
    rw [zero_div] at h
    exact h.congr fun t ↦ by
      simp only [Function.comp_apply, id_eq, mul_pow]
      field_simp [ne_of_gt hδ0]
  have hinv : Tendsto (fun L : ℝ ↦
      (Real.log (1 / L) ^ 3 * Real.exp (-(δ / 2 * Real.log (1 / L))))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcore.comp ht) (by filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
                          exact mul_pos (pow_pos hL 3) (Real.exp_pos _)))
  have hprod := hinv.const_mul_atTop (by positivity : 0 < 8 * ω ^ 2 / (1 + ω ^ 2) ^ 2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hlt
  have hLpos : 0 < L := Set.mem_Ioi.mp hL
  have hexp : Real.exp (-(1 - δ / 2) * Real.log (1 / L)) / L =
      (Real.exp (-(δ / 2 * Real.log (1 / L))))⁻¹ := by
    set t := Real.log (1 / L)
    have hL_eq : L = Real.exp (-t) := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hLpos), one_div, inv_inv]
    rw [hL_eq, ← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
  have hstep : 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.log (1 / L) ^ 2) *
        Real.exp (-(1 - δ / 2) * Real.log (1 / L)) / (2 * L * Real.log (1 / L)) =
      (8 * ω ^ 2 / (1 + ω ^ 2) ^ 2) *
        ((Real.exp (-(1 - δ / 2) * Real.log (1 / L)) / L) * (Real.log (1 / L) ^ 3)⁻¹) := by
    field_simp [ne_of_gt hLpos, ne_of_gt hlt]; ring
  rw [hstep, hexp, mul_inv]; ring

private lemma evanRhoFn_lower_mid_s {ω L t δ s : ℝ} (hω : 0 < ω) (hLpos : 0 < L) (hL1 : L < 1)
    (hLδ : L ≤ δ / 2) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (htpos : 0 < t) (hs_gt1 : 1 < s)
    (hst : s ≤ (1 - δ) * t) (hu_le : 2 * L * t ≤ 1 / 4)
    (hmid4 : 4 ≤ (16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * t ^ 2) * Real.exp (-(1 - δ / 2) * t)) /
      (2 * L * t)) :
    2 * (1 - 2 * δ) * (L * t) ≤ 1 - evanRhoFn ω L s := by
  have hs : 0 < s := by linarith
  have hfe := evanRhoFn_le_exp_div hω hLpos hL1 hs
  set A := 16 * s ^ 2 * ω ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 * Real.exp (-s * (1 + L))
  have hA0 : 0 < A := by positivity
  have hmain : A / (1 + A) ≤ 1 - evanRhoFn ω L s := by
    have h1e : 0 ≤ 1 - Real.exp (-2 * s * L) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h1 : 1 - Real.exp (-2 * s * L) / (1 + A) =
        ((1 - Real.exp (-2 * s * L)) + A) / (1 + A) := by
      field_simp [ne_of_gt (show 0 < 1 + A by linarith)]; ring
    have h2 : A / (1 + A) ≤ ((1 - Real.exp (-2 * s * L)) + A) / (1 + A) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hB_le : 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * t ^ 2) * Real.exp (-(1 - δ / 2) * t) ≤ A := by
    have hsq_le : (s ^ 2 + ω ^ 2) ^ 2 ≤ (1 + ω ^ 2) ^ 2 * s ^ 4 := by
      rw [show (1 + ω ^ 2) ^ 2 * s ^ 4 = ((1 + ω ^ 2) * s ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [show 1 ≤ s ^ 2 by nlinarith, sq_nonneg ω]) 2
    have hs_le_t : s ≤ t := by nlinarith
    have hfrac : 1 / ((1 + ω ^ 2) ^ 2 * t ^ 2) ≤ s ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 :=
      calc 1 / ((1 + ω ^ 2) ^ 2 * t ^ 2) ≤ 1 / ((1 + ω ^ 2) ^ 2 * s ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        _ = s ^ 2 / ((1 + ω ^ 2) ^ 2 * s ^ 4) := by field_simp [ne_of_gt hs]
        _ ≤ s ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hsq_le
    have hexp_arg : s * (1 + L) ≤ (1 - δ / 2) * t :=
      calc s * (1 + L) ≤ ((1 - δ) * t) * (1 + δ / 2) :=
            mul_le_mul hst (by linarith) (by positivity) (by nlinarith)
        _ = (1 - δ / 2 - δ ^ 2 / 2) * t := by ring
        _ ≤ (1 - δ / 2) * t := by nlinarith [sq_nonneg δ, htpos]
    have hexp_le : Real.exp (-(1 - δ / 2) * t) ≤ Real.exp (-s * (1 + L)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * t ^ 2) * Real.exp (-(1 - δ / 2) * t)
        = (16 * ω ^ 2) * (1 / ((1 + ω ^ 2) ^ 2 * t ^ 2)) * Real.exp (-(1 - δ / 2) * t) := by ring
      _ ≤ (16 * ω ^ 2) * (s ^ 2 / (s ^ 2 + ω ^ 2) ^ 2) * Real.exp (-s * (1 + L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hexp_le
            (Real.exp_nonneg _) (by positivity)
      _ = A := by simp only [A]; ring
  have hA_ge : 4 * (2 * L * t) ≤ A := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * L * t)).mp hmid4]
  have hAdiv : 2 * L * t ≤ A / (1 + A) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [hA_ge, hu_le, mul_pos hLpos htpos]
  have h_le : 2 * (1 - 2 * δ) * (L * t) ≤ 2 * L * t := by
    nlinarith only [hδ0, mul_pos hLpos htpos]
  linarith

private lemma evanRhoFn_lower_large_s {ω L t δ s : ℝ} (hω : 0 < ω) (hLpos : 0 < L) (hL1 : L < 1)
    (hδ0 : 0 < δ) (h1mδ : 0 < 1 - δ) (htpos : 0 < t) (h2Lt : 2 * L * t ≤ δ / 2)
    (hs_gt : (1 - δ) * t < s) :
    2 * (1 - 2 * δ) * (L * t) ≤ 1 - evanRhoFn ω L s := by
  have hs : 0 < s := by nlinarith only [hs_gt, h1mδ, htpos]
  have hf1 : evanRhoFn ω L s ≤ Real.exp (-2 * s * L) :=
    le_trans (evanRhoFn_le_exp_div hω hLpos hL1 hs) (div_le_self (Real.exp_nonneg _)
      (by linarith [show 0 ≤ 16 * s ^ 2 * ω ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 *
        Real.exp (-s * (1 + L)) by positivity]))
  set x := 2 * (1 - δ) * t * L
  have hx : 0 ≤ x := by positivity
  have hx_le : x ≤ δ :=
    calc x = (1 - δ) * (2 * L * t) := by ring
      _ ≤ 1 * (δ / 2) := mul_le_mul (by linarith) h2Lt (by positivity) zero_le_one
      _ ≤ δ := by linarith
  have h1 : Real.exp (-2 * s * L) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by nlinarith only [hs_gt, hLpos])
  have h2 : x * (1 - x) ≤ 1 - Real.exp (-x) := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
    have hc : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    nlinarith [mul_le_mul_of_nonneg_left he hx]
  have h3 : 2 * (1 - 2 * δ) * (L * t) ≤ x * (1 - x) :=
    calc 2 * (1 - 2 * δ) * (L * t) ≤ 2 * (1 - δ) ^ 2 * (L * t) := by
          nlinarith only [sq_nonneg δ, mul_pos hLpos htpos]
      _ = x * (1 - δ) := by simp only [x]; ring
      _ ≤ x * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) hx
  linarith

/-- Sharp repaired leading small-overlap asymptotic of the evanescent supremum
`helmholtzTaylorEvanSup ω L`: `(1 - M(\omega, L)) / (L \ln(1 / L)) \to 2` as `L \to 0^+`. -/
theorem tendsto_helmholtzTaylorEvanSup_leading {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun L : ℝ ↦ (1 - helmholtzTaylorEvanSup ω L) / (L * Real.log (1 / L)))
      (𝓝[>] 0) (𝓝 2) := by
  have ht := tendsto_log_one_div_nhdsGT
  have hs_top : Tendsto (fun L ↦ helmholtzTaylorTestS ω L) (𝓝[>] 0) atTop := tendsto_testS_atTop
  have hup_lim : Tendsto (fun L : ℝ ↦
      (1 - ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + helmholtzTaylorTestS ω L ^ 2)) ω L‖) /
        (L * Real.log (1 / L))) (𝓝[>] 0) (𝓝 2) := by
    have h1 := (tendsto_helmholtzTaylorRho_test_freq hω).div_atTop ht
    have h2 := (tendsto_testS_div_log (ω := ω)).const_mul (2 : ℝ); rw [mul_one] at h2
    have hsum := h1.add h2; rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hlt
    field_simp [ne_of_gt (Set.mem_Ioi.mp hL), ne_of_gt hlt]; ring
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ := min (ε / 8) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have h1mδ : 0 < 1 - δ := by linarith
  set cω : ℝ := 16 * ω ^ 2 / ((1 + ω ^ 2) ^ 2 * Real.exp 1 + 16 * ω ^ 2)
  have hcω : 0 < cω := by positivity
  have hup_ev : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      (1 - ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + helmholtzTaylorTestS ω L ^ 2)) ω L‖) /
        (L * Real.log (1 / L)) < 2 + ε :=
    hup_lim.eventually (Iio_mem_nhds (by linarith))
  have hLt_small : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      2 * L * Real.log (1 / L) ≤ min cω (min (1 / 4) (δ / 2)) := by
    have h : Tendsto (fun L : ℝ ↦ 2 * L * Real.log (1 / L)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := tendsto_log_mul_L_nhdsGT.const_mul (2 : ℝ); rw [mul_zero] at h0
      exact h0.congr fun L ↦ by ring
    exact h.eventually (Iic_mem_nhds (lt_min hcω (lt_min (by norm_num) (by linarith))))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < min (1 / 2) (δ / 2) by positivity),
    ht.eventually (eventually_gt_atTop (2 : ℝ)), hs_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hLt_small, (tendsto_evan_mid_atTop hω hδ0).eventually (eventually_ge_atTop (4 : ℝ)), hup_ev]
    with L hLmem hLsm hlt hspos hLt hmid4 hup
  have hLpos : 0 < L := Set.mem_Ioi.mp hLmem
  have hL1 : L < 1 := by linarith [lt_of_lt_of_le hLsm.2 (min_le_left _ _)]
  have hLδ : L ≤ δ / 2 := le_of_lt (lt_of_lt_of_le hLsm.2 (min_le_right _ _))
  set t := Real.log (1 / L); have htpos : 0 < t := by linarith
  have hupper_M : (1 - helmholtzTaylorEvanSup ω L) / (L * t) < 2 + ε := by
    have hmem : ‖helmholtzTaylorRho (Real.sqrt (ω ^ 2 + helmholtzTaylorTestS ω L ^ 2)) ω L‖ ≤
        helmholtzTaylorEvanSup ω L :=
      le_csSup (bddAbove_evanSet hω (le_of_lt hLpos)) ⟨_, lt_sqrt_sq_add_sq hω hspos, rfl⟩
    have hd := div_le_div_of_nonneg_right (sub_le_sub_left hmem 1) (by positivity : 0 ≤ L * t)
    linarith
  have hlower_M : 2 * (1 - 2 * δ) * (L * t) ≤ 1 - helmholtzTaylorEvanSup ω L := by
    suffices helmholtzTaylorEvanSup ω L ≤ 1 - 2 * (1 - 2 * δ) * (L * t) by linarith
    rw [helmholtzTaylorEvanSup_def, evanSet_eq_image hω]
    refine csSup_le ⟨evanRhoFn ω L 1, 1, zero_lt_one, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    suffices 2 * (1 - 2 * δ) * (L * t) ≤ 1 - evanRhoFn ω L s by linarith
    by_cases hs1 : s ≤ 1
    · have h1 := one_sub_evanRhoFn_ge_small_s hω hLpos hL1 hs hs1
      have h2 : 2 * L * t ≤ cω := le_trans hLt (min_le_left _ _); nlinarith
    · by_cases hst : s ≤ (1 - δ) * t
      · exact evanRhoFn_lower_mid_s hω hLpos hL1 hLδ hδ0 hδ4 htpos (not_le.mp hs1) hst
          (le_trans (le_trans hLt (min_le_right _ _)) (min_le_left _ _)) hmid4
      · exact evanRhoFn_lower_large_s hω hLpos hL1 hδ0 h1mδ htpos
          (le_trans (le_trans hLt (min_le_right _ _)) (min_le_right _ _)) (not_le.mp hst)
  have hlower_div : 2 - ε < (1 - helmholtzTaylorEvanSup ω L) / (L * t) := by
    have hd := (le_div_iff₀ (by positivity : 0 < L * t)).mpr hlower_M
    have : δ ≤ ε / 8 := min_le_left _ _; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_helmholtzTaylorEvanSup_one {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun L : ℝ ↦ helmholtzTaylorEvanSup ω L) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ ↦ 1 - helmholtzTaylorEvanSup ω L) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_helmholtzTaylorEvanSup_leading hω).mul tendsto_log_mul_L_nhdsGT
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_log_one_div_nhdsGT.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hlt
    field_simp [ne_of_gt (Set.mem_Ioi.mp hL), ne_of_gt hlt]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0; rw [sub_zero] at hsub
  exact hsub.congr fun L ↦ by ring

/-- For `\omega > 0` and sufficiently small `L > 0`, `helmholtzTaylorEvanSup ω L` is attained
at an interior evanescent frequency `k > \omega`. -/
theorem exists_max_helmholtzTaylorRho_evanescent {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ k : ℝ, ω < k ∧
      ‖helmholtzTaylorRho k ω L‖ = helmholtzTaylorEvanSup ω L := by
  have hgap : ω ^ 2 / (ω ^ 2 + 16) < 1 := by rw [div_lt_one (by positivity)]; linarith
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    (tendsto_helmholtzTaylorEvanSup_one hω).eventually (Ioi_mem_nhds hgap)]
    with L hLmem hL1 hMgt
  have hLpos : 0 < L := Set.mem_Ioi.mp hLmem
  set M := helmholtzTaylorEvanSup ω L; have hMpos : 0 < M := lt_trans (by positivity) hMgt
  set g : ℝ → ℝ := fun s ↦
    if s = 0 then ω ^ 2 * (1 - L) ^ 2 / (ω ^ 2 * (1 + L) ^ 2 + 16) else evanRhoFn ω L s
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · have hlim_gt : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
        simp only [g, ↓reduceIte]
        have hk : Tendsto (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ω ^ 2)) (𝓝[>] 0) (𝓝[≠] ω) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by have hc : Continuous (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ω ^ 2)) := by fun_prop
                simpa [Real.sqrt_sq (le_of_lt hω)] using
                  (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with t ht
                have hgt : ω < Real.sqrt (t ^ 2 + ω ^ 2) :=
                  Real.lt_sqrt_of_sq_lt (by nlinarith [Set.mem_Ioi.mp ht])
                exact ne_of_gt hgt)
        refine ((tendsto_norm_helmholtzTaylorRho_resonance (L := L) hω).comp hk).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        have hgt : ω < Real.sqrt (t ^ 2 + ω ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by nlinarith)
        simp only [Function.comp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt htpos))]
        rw [norm_helmholtzTaylorRho_evanescent hω hgt, evanRhoFn,
          Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ω ^ 2), add_sub_cancel_right,
          Real.sqrt_sq (le_of_lt htpos),
          show Real.sqrt (t ^ 2 + ω ^ 2) ^ 4 = (t ^ 2 + ω ^ 2) ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
      rw [ContinuousWithinAt, show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_eq_or_lt],
        nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds g 0, hlim_gt⟩
    · have hcont_at : ContinuousAt (evanRhoFn ω L) s := by
        refine ContinuousAt.div ?_ ?_ (by positivity) <;> fun_prop
      exact (hcont_at.congr (by filter_upwards [Ioi_mem_nhds hs_pos] with t ht
                                simp [g, ne_of_gt ht])).continuousWithinAt
  have hR_ex : ∃ R : ℝ, 0 < R ∧ Real.exp (-2 * R * L) < M := by
    have hlim : Tendsto (fun R : ℝ ↦ Real.exp (-2 * R * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_mul_const hLpos)
    obtain ⟨R, hR⟩ :=
      ((hlim.eventually (Iio_mem_nhds hMpos)).and (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨R, hR.2, hR.1⟩
  obtain ⟨R, hRpos, hRexp⟩ := hR_ex
  obtain ⟨smax, hsmax_mem, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_of_lt hRpos)) (hg_cont.mono Icc_subset_Ici_self)
  have hM_le : M ≤ g smax := by
    have hle : M ≤ max (g smax) (Real.exp (-2 * R * L)) := by
      rw [show M = sSup {r : ℝ | ∃ s : ℝ, 0 < s ∧ r = evanRhoFn ω L s} by
        simp only [M, helmholtzTaylorEvanSup_def, evanSet_eq_image hω]]
      refine csSup_le ⟨evanRhoFn ω L 1, 1, zero_lt_one, rfl⟩ ?_
      rintro r ⟨s, hs, rfl⟩
      by_cases hsR : s ≤ R
      · rw [show evanRhoFn ω L s = g s by simp [g, ne_of_gt hs]]
        exact le_trans (hsmax ⟨le_of_lt hs, hsR⟩) (le_max_left _ _)
      · have hgt : R < s := not_le.mp hsR
        have h2 : evanRhoFn ω L s ≤ Real.exp (-2 * s * L) :=
          le_trans (evanRhoFn_le_exp_div hω hLpos hL1.2 hs) (div_le_self (Real.exp_nonneg _)
            (by linarith [show 0 ≤ 16 * s ^ 2 * ω ^ 2 / (s ^ 2 + ω ^ 2) ^ 2 *
              Real.exp (-s * (1 + L)) by positivity]))
        exact le_trans (le_trans h2 (Real.exp_le_exp.mpr (by nlinarith))) (le_max_right _ _)
    rcases le_max_iff.mp hle with h | h
    · exact h
    · linarith
  have hsmax_pos : 0 < smax := by
    rcases eq_or_lt_of_le hsmax_mem.1 with h0 | hpos
    · exfalso
      have hg0 : g 0 ≤ ω ^ 2 / (ω ^ 2 + 16) := by
        simp only [g, ↓reduceIte]
        have h1 : (1 - L) ^ 2 ≤ 1 := by nlinarith [hL1.2]
        have h2 : 1 ≤ (1 + L) ^ 2 := by nlinarith
        calc ω ^ 2 * (1 - L) ^ 2 / (ω ^ 2 * (1 + L) ^ 2 + 16)
            ≤ ω ^ 2 * 1 / (ω ^ 2 * (1 + L) ^ 2 + 16) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)) (by positivity)
          _ ≤ ω ^ 2 / (ω ^ 2 + 16) := by
              rw [mul_one]
              exact div_le_div_of_nonneg_left (sq_nonneg ω) (by positivity) (by nlinarith)
      rw [← h0] at hM_le; linarith
    · exact hpos
  have hg_le_M : g smax ≤ M := by
    rw [show g smax = evanRhoFn ω L smax by simp [g, ne_of_gt hsmax_pos],
      evanRhoFn_eq_norm hω hsmax_pos]
    exact le_csSup (bddAbove_evanSet hω (le_of_lt hLpos)) ⟨_, lt_sqrt_sq_add_sq hω hsmax_pos, rfl⟩
  refine ⟨Real.sqrt (ω ^ 2 + smax ^ 2), lt_sqrt_sq_add_sq hω hsmax_pos, ?_⟩
  rw [← evanRhoFn_eq_norm hω hsmax_pos, show evanRhoFn ω L smax = g smax by
    simp [g, ne_of_gt hsmax_pos]]
  exact le_antisymm hg_le_M hM_le

/-- For `\omega > 0` and sufficiently small `L > 0`, `helmholtzTaylorSup ω L` equals
`helmholtzTaylorEvanSup ω L`. -/
theorem helmholtzTaylorSup_eq_evanSup_eventually {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), helmholtzTaylorSup ω L = helmholtzTaylorEvanSup ω L := by
  have hprop_lt : 1 - 1 / (ω ^ 2 + 4) < 1 := by linarith [show 0 < 1 / (ω ^ 2 + 4) by positivity]
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (lt_min one_pos (one_div_pos.mpr (sq_pos_of_pos hω))),
    (tendsto_helmholtzTaylorEvanSup_one hω).eventually (Ioi_mem_nhds hprop_lt)]
    with L hLmem hLmin hMgt
  have hLpos : 0 < L := Set.mem_Ioi.mp hLmem
  have hL1 : L ≤ 1 := le_of_lt (lt_of_lt_of_le hLmin.2 (min_le_left _ _))
  have hLω : L ≤ 1 / ω ^ 2 := le_of_lt (lt_of_lt_of_le hLmin.2 (min_le_right _ _))
  have hmem_le : ∀ k : ℝ, k ^ 2 ≠ ω ^ 2 →
      ‖helmholtzTaylorRho k ω L‖ ≤ helmholtzTaylorEvanSup ω L := fun k hk ↦ by
    by_cases hlt : |k| < ω
    · exact le_trans (norm_helmholtzTaylorRho_propagating_le hω hlt (le_of_lt hLpos) hL1 hLω)
        (le_of_lt hMgt)
    · have hgt : ω < |k| := (lt_or_eq_of_le (not_lt.mp hlt)).resolve_right fun heq ↦
        hk (by rw [← sq_abs k, ← heq])
      have heven : ‖helmholtzTaylorRho k ω L‖ = ‖helmholtzTaylorRho |k| ω L‖ := by
        rcases le_total 0 k with hk0 | hk0
        · rw [abs_of_nonneg hk0]
        · rw [abs_of_nonpos hk0, helmholtzTaylorRho_neg_left]
      rw [heven]
      exact le_csSup (bddAbove_evanSet hω (le_of_lt hLpos)) ⟨|k|, hgt, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ k : ℝ, k ^ 2 ≠ ω ^ 2 ∧ r = ‖helmholtzTaylorRho k ω L‖} :=
    ⟨helmholtzTaylorEvanSup ω L, fun _ ⟨k, hk, hr⟩ ↦ hr ▸ hmem_le k hk⟩
  apply le_antisymm
  · rw [helmholtzTaylorSup_def]
    exact csSup_le ⟨‖helmholtzTaylorRho (ω + 1) ω L‖, ω + 1, by nlinarith, rfl⟩
      (fun _ ⟨k, hk, hr⟩ ↦ hr ▸ hmem_le k hk)
  · rw [helmholtzTaylorEvanSup_def, helmholtzTaylorSup_def]
    exact csSup_le_csSup hbdd ⟨‖helmholtzTaylorRho (ω + 1) ω L‖, ω + 1, by linarith, rfl⟩
      (fun _ ⟨k, hk, hr⟩ ↦ ⟨k, by nlinarith, hr⟩)

/-- Sharp repaired leading small-overlap asymptotic of `helmholtzTaylorSup ω L`:
`(1 - \sup_{k^2 \ne \omega^2} |\rho(k, \omega, L)|) / (L \ln(1 / L)) \to 2` as `L \to 0^+`. -/
theorem tendsto_helmholtzTaylorSup_leading {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun L : ℝ ↦ (1 - helmholtzTaylorSup ω L) / (L * Real.log (1 / L)))
      (𝓝[>] 0) (𝓝 2) :=
  (tendsto_helmholtzTaylorEvanSup_leading hω).congr' <| by
    filter_upwards [helmholtzTaylorSup_eq_evanSup_eventually hω] with L hL; rw [hL]

/-- Refutation of the source formula `1 - (8 - 4 \ln 2 - 4 \ln L) L + O(L^2)`: for every
`\omega > 0`, the discrepancy is not `O(L^2)` as `L \to 0^+`. -/
theorem not_taylorRhoHelmholtz_paper_asymptotic {ω : ℝ} (hω : 0 < ω) :
    ¬ ((fun L : ℝ ↦ helmholtzTaylorSup ω L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L))
      =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ 2)) := by
  have ht := tendsto_log_one_div_nhdsGT
  have hdiff : Tendsto (fun L : ℝ ↦
      (helmholtzTaylorSup ω L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L)) /
        (L * Real.log (1 / L))) (𝓝[>] 0) (𝓝 2) := by
    have h4 := (tendsto_const_nhds (x := (4 : ℝ))).add
      ((tendsto_const_nhds (x := 8 - 4 * Real.log 2)).div_atTop ht)
    rw [add_zero] at h4
    have hsub := h4.sub (tendsto_helmholtzTaylorSup_leading hω)
    rw [show (4 : ℝ) - 2 = 2 by norm_num] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hlt
    have hlog : Real.log (1 / L) = -Real.log L := by rw [one_div, Real.log_inv]
    field_simp [ne_of_gt (Set.mem_Ioi.mp hL), ne_of_gt hlt]
    linear_combination 4 * L * hlog
  intro hbigO
  rw [Asymptotics.isBigO_iff] at hbigO; obtain ⟨C, hC⟩ := hbigO
  have hCL : Tendsto (fun L : ℝ ↦ C * L) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_id : Tendsto (fun L : ℝ ↦ L) (𝓝 0) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C
    rwa [mul_zero] at h
  have hzero : Tendsto (fun L : ℝ ↦ C * L / Real.log (1 / L)) (𝓝[>] 0) (𝓝 0) := hCL.div_atTop ht
  have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      (helmholtzTaylorSup ω L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L)) /
        (L * Real.log (1 / L)) ≤ C * L / Real.log (1 / L) := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop (0 : ℝ)), hC]
      with L hLmem hlt hbound
    have hL : 0 < L := Set.mem_Ioi.mp hLmem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L)] at hbound
    calc (helmholtzTaylorSup ω L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L)) /
          (L * Real.log (1 / L))
        ≤ (C * L ^ 2) / (L * Real.log (1 / L)) :=
          div_le_div_of_nonneg_right (le_trans (le_abs_self _) hbound) (by positivity)
      _ = C * L / Real.log (1 / L) := by field_simp [ne_of_gt hL, ne_of_gt hlt]
  linarith [le_of_tendsto_of_tendsto hdiff hzero hev]

/-! ### 2. Large-Overlap Divergence and Asymptotic Witnesses -/

/-- Large-overlap divergence witness with outer radiation Robin conditions (`\omega = 20`,
`L = 1 / 3`): there exists a propagating mode `0 < k < 20` with
`1 < ‖helmholtzTaylorRho k 20 (1 / 3)‖`. -/
theorem helmholtzTaylorRho_large_overlap_diverges :
    ∃ k : ℝ, 0 < k ∧ k < 20 ∧ 1 < ‖helmholtzTaylorRho k 20 (1 / 3)‖ := by
  set μ : ℝ := 3 * Real.pi / 2; have hμ_pos : 0 < μ := by positivity
  have hμ_lt : μ < 6 := by simp only [μ]; linarith [Real.pi_lt_four]
  set k : ℝ := Real.sqrt (20 ^ 2 - μ ^ 2)
  have hk2 : k ^ 2 = 20 ^ 2 - μ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hk_lt : k < 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  refine ⟨k, hk_pos, hk_lt, ?_⟩
  rw [norm_helmholtzTaylorRho_propagating (by norm_num : (0 : ℝ) < 20)
    (by rw [abs_of_pos hk_pos]; exact hk_lt),
    show Real.sqrt (20 ^ 2 - k ^ 2) = μ by
      rw [show 20 ^ 2 - k ^ 2 = μ ^ 2 by linarith, Real.sqrt_sq (le_of_lt hμ_pos)],
    show μ * (1 - 1 / 3) / 2 = Real.pi / 2 by simp only [μ]; ring,
    show μ * (1 + 1 / 3) / 2 = Real.pi by simp only [μ]; ring,
    Real.sin_pi_div_two, Real.sin_pi, one_pow, zero_pow two_ne_zero, mul_one, mul_zero, zero_add,
    one_lt_div (by positivity),
    show k ^ 4 = (400 - μ ^ 2) ^ 2 by rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk2]; norm_num]
  nlinarith

/-- Concrete positive asymptotic witness at `\omega = 1`: evanescent supremum contraction at
`L = 1 / 2`, eventual interior attainment for small overlap `L > 0`, and sharp leading
`2 L \ln(1 / L)` convergence rate. -/
theorem helmholtzAsymptotics_witness_positive :
    helmholtzTaylorEvanSup 1 (1 / 2) < 1 ∧
    (∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ k : ℝ, 1 < k ∧
      ‖helmholtzTaylorRho k 1 L‖ = helmholtzTaylorEvanSup 1 L) ∧
    Tendsto (fun L : ℝ ↦ (1 - helmholtzTaylorSup 1 L) / (L * Real.log (1 / L)))
      (𝓝[>] 0) (𝓝 2) :=
  ⟨helmholtzTaylorEvanSup_lt_one one_pos (by norm_num) (by norm_num),
   exists_max_helmholtzTaylorRho_evanescent one_pos,
   tendsto_helmholtzTaylorSup_leading one_pos⟩

/-- Concrete negative asymptotic witness: large-overlap divergence at `(\omega, L) = (20, 1 / 3)`
and failure of the `1 - (8 - 4 \ln 2 - 4 \ln L) L + O(L^2)` asymptotic formula at `\omega = 1`. -/
theorem helmholtzAsymptotics_witness_negative :
    (∃ k : ℝ, 0 < k ∧ k < 20 ∧ 1 < ‖helmholtzTaylorRho k 20 (1 / 3)‖) ∧
    ¬ ((fun L : ℝ ↦ helmholtzTaylorSup 1 L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L))
      =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ 2)) :=
  ⟨helmholtzTaylorRho_large_overlap_diverges,
   not_taylorRhoHelmholtz_paper_asymptotic one_pos⟩

end Papers.arxiv_2207_09791
