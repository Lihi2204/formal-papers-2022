/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.BranchingOperator
public import Papers.arxiv_2204_10748.BranchingLimit
public import Papers.arxiv_2204_10748.HarmonicOperator
public import Papers.arxiv_2204_10748.HarmonicDiscretization
public import Papers.arxiv_2204_10748.QuasiEigenmodes
public import Papers.arxiv_2204_10748.CompactnessBounds
public import Papers.arxiv_2204_10748.QuasiModes
public import Papers.arxiv_2204_10748.EigenvectorConvergence
public import Papers.arxiv_2204_10748.Models

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spectral Convergence and Spectral Gap

Formalizes the main spectral convergence theorems and corollaries of Chazottes–Collet–Méléard
(`arXiv:2204.10748v1`) under standard Lean axioms:

* Uniform lower-index divergence (`BirthDeathRates.exists_eventually_lt_rhoSeq`) and
  **Theorem `\label{liminf}`** (`BirthDeathRates.setS2_subset_accSpectrumSet`,
  `BirthDeathRates.setS1_subset_accSpectrumSet`, `BirthDeathRates.union_subset_accSpectrumSet`,
  `BirthDeathRates.accSpectrumSet_eq_union`), establishing $G = S_1 \cup S_2$.
* **Theorem `\label{prsquelafin}`**: asymptotic spectral separation and eigenvector convergence
  on the symmetric difference $S_1 \triangle S_2$ (`BirthDeathRates.prsquelafin_symmDiff_sep_succ`,
  `BirthDeathRates.prsquelafin_symmDiff_sep_pred`, `BirthDeathRates.prsquelafin_symmDiff_difsym`,
  `BirthDeathRates.prsquelafin_symmDiff_setS1`, `BirthDeathRates.prsquelafin_symmDiff_setS2`),
  and asymptotic double multiplicity on $S_1 \cap S_2$
  (`BirthDeathRates.prsquelafin_inter_pos_index`, `BirthDeathRates.prsquelafin_inter_madmin`,
  `BirthDeathRates.prsquelafin_inter_subseq`, `BirthDeathRates.prsquelafin_inter_madmax`).
* **Theorem `\label{main-theorem}`** (`BirthDeathRates.tendsto_rhoSeq_etaSeq`,
  `BirthDeathRates.tendsto_opLK_eigenvalue`): pointwise convergence
  $\lim_{K \to +\infty} \rho_j^{(K)} = \eta_j$ for every $j \in \mathbb{N}$.
* **Corollary `\label{trou}`** (`BirthDeathRates.tendsto_spectralGap`,
  `BirthDeathRates.tendsto_spectralGap_eq_min_rates`) and concrete model applications
  (`logisticRates_tendsto_spectralGap`, `logisticRates_etaSeq_double`,
  `cubicRates_tendsto_spectralGap`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2204_10748

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 0. Local Helpers, Orthogonality Preservation & Finite-Dimensional Counting Bound -/

section Helpers

private lemma tendsto_pnat_coe_realS : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨Nat.ceil (max b 1), by positivity⟩, fun K hK ↦
    (le_max_left b 1).trans ((Nat.le_ceil _).trans (by exact_mod_cast hK))⟩

private lemma tendsto_strictMono_pnat_atTopS {K : ℕ → ℕ+} (hK : StrictMono K) :
    Tendsto K atTop atTop := by
  have hge : ∀ p : ℕ, p + 1 ≤ (K p : ℕ) := fun p ↦ by
    induction p with
    | zero => exact (K 0).pos
    | succ q ih => have : (K q : ℕ) < (K (q + 1) : ℕ) := hK (Nat.lt_succ_self q); omega
  exact tendsto_atTop_atTop.mpr fun b ↦
    ⟨(b : ℕ), fun p hp ↦ by change (b : ℕ) ≤ (K p : ℕ); have := hge p; omega⟩

private lemma tendsto_mul_exp_neg_log_sqS {a : ℝ} (ha : 0 < a) :
    Tendsto (fun K : ℕ+ ↦ (K : ℝ) * Real.exp (-a * (Real.log (K : ℝ)) ^ 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_pnat_coe_realS
  have hprod : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ) * (a * Real.log (K : ℝ) + (-1 : ℝ)))
      atTop atTop :=
    hlog.atTop_mul_atTop₀ ((hlog.const_mul_atTop ha).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)).congr fun K ↦ ?_
  simp only [Function.comp_apply]
  rw [show -(Real.log (K : ℝ) * (a * Real.log (K : ℝ) + -1)) =
      Real.log (K : ℝ) + (-a * (Real.log (K : ℝ)) ^ 2) by ring,
    Real.exp_add, Real.exp_log (Nat.cast_pos.mpr K.pos)]

private lemma memℓp_two_iff_summable_norm_sqS {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma summable_norm_sq_l2SeqS (u : l2Seq) : Summable (fun n : ℕ+ ↦ ‖u n‖ ^ 2) :=
  memℓp_two_iff_summable_norm_sqS.mp (lp.memℓp u)

private lemma summable_mask_norm_sqS (P : ℕ+ → Prop) [DecidablePred P] (u : l2Seq) :
    Summable (fun n : ℕ+ ↦ if P n then ‖u n‖ ^ 2 else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp) (summable_norm_sq_l2SeqS u)

private lemma summable_mask_star_mulS (P : ℕ+ → Prop) [DecidablePred P] (u v : l2Seq) :
    Summable (fun n : ℕ+ ↦ if P n then starRingEnd ℂ (u n) * v n else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ+ ↦ ‖u n‖ ^ 2 + ‖v n‖ ^ 2)
    ((summable_norm_sq_l2SeqS u).add (summable_norm_sq_l2SeqS v)) fun n ↦ ?_
  split_ifs
  · rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖u n‖ - ‖v n‖), norm_nonneg (u n), norm_nonneg (v n)]
  · rw [norm_zero]; positivity

private lemma norm_sq_l2Seq_eq_tsumS (u : l2Seq) : ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u n‖ ^ 2 := by
  have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u).tsum_eq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma inner_l2Seq_eq_tsumS (u v : l2Seq) :
    ⟪u, v⟫_ℂ = ∑' n : ℕ+, starRingEnd ℂ (u n) * v n := by
  simpa only [RCLike.inner_apply, mul_comm] using
    (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ+ ↦ ℂ) u v).tsum_eq.symm

private lemma norm_tsum_mask_star_mul_le (P : ℕ+ → Prop) [DecidablePred P] (u v : l2Seq) :
    ‖∑' n : ℕ+, if P n then starRingEnd ℂ (u n) * v n else 0‖ ≤
      Real.sqrt (∑' n : ℕ+, if P n then ‖u n‖ ^ 2 else 0) *
        Real.sqrt (∑' n : ℕ+, if P n then ‖v n‖ ^ 2 else 0) := by
  let uP : l2Seq := ⟨fun n ↦ if P n then u n else 0, memℓp_two_iff_summable_norm_sqS.mpr <|
    (summable_mask_norm_sqS P u).congr fun _ ↦ by split_ifs <;> simp⟩
  let vP : l2Seq := ⟨fun n ↦ if P n then v n else 0, memℓp_two_iff_summable_norm_sqS.mpr <|
    (summable_mask_norm_sqS P v).congr fun _ ↦ by split_ifs <;> simp⟩
  have hin : ⟪uP, vP⟫_ℂ = ∑' n : ℕ+, if P n then starRingEnd ℂ (u n) * v n else 0 :=
    (inner_l2Seq_eq_tsumS uP vP).trans (tsum_congr fun n ↦ by
      change starRingEnd ℂ (if P n then u n else 0) * (if P n then v n else 0) = _
      split_ifs <;> simp)
  have hu : ‖uP‖ ^ 2 = ∑' n : ℕ+, if P n then ‖u n‖ ^ 2 else 0 :=
    (norm_sq_l2Seq_eq_tsumS uP).trans (tsum_congr fun n ↦ by
      change ‖if P n then u n else 0‖ ^ 2 = _; split_ifs <;> simp)
  have hv : ‖vP‖ ^ 2 = ∑' n : ℕ+, if P n then ‖v n‖ ^ 2 else 0 :=
    (norm_sq_l2Seq_eq_tsumS vP).trans (tsum_congr fun n ↦ by
      change ‖if P n then v n else 0‖ ^ 2 = _; split_ifs <;> simp)
  rw [← hin, ← hu, ← hv, Real.sqrt_sq (norm_nonneg uP), Real.sqrt_sq (norm_nonneg vP)]
  exact norm_inner_le_norm uP vP

private lemma norm_sq_sub_truncGe {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (u : l2Seq) :
    ‖u - truncGe N₂ u‖ ^ 2 = ‖truncLt N₁ u‖ ^ 2 +
      ∑' n : ℕ+, if N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂ then ‖u n‖ ^ 2 else 0 := by
  have h1 := summable_mask_norm_sqS (fun n : ℕ+ ↦ (n : ℕ) < N₁) u
  have h2 := summable_mask_norm_sqS (fun n : ℕ+ ↦ N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂) u
  rw [norm_sq_l2Seq_eq_tsumS, truncLt_norm_sq, ← h1.tsum_add h2]
  exact tsum_congr fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, truncGe_apply]; split_ifs <;> first | omega | simp

private lemma norm_sq_sub_truncLt {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (u : l2Seq) :
    ‖u - truncLt N₁ u‖ ^ 2 =
      (∑' n : ℕ+, if N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂ then ‖u n‖ ^ 2 else 0) +
        ‖truncGe N₂ u‖ ^ 2 := by
  have h1 := summable_mask_norm_sqS (fun n : ℕ+ ↦ N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂) u
  have h2 := summable_mask_norm_sqS (fun n : ℕ+ ↦ N₂ ≤ (n : ℕ)) u
  rw [norm_sq_l2Seq_eq_tsumS, truncGe_norm_sq, ← h1.tsum_add h2]
  exact tsum_congr fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, truncLt_apply]; split_ifs <;> first | omega | simp

private lemma extract_strictMono_of_frequently {P : ℕ → Prop} (h : ∃ᶠ p in atTop, P p) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ r : ℕ, P (sub r) := by
  have hex : ∀ N : ℕ, ∃ p, N ≤ p ∧ P p := fun N ↦ by
    obtain ⟨p, hpP, hpN⟩ := (h.and_eventually (eventually_ge_atTop N)).exists
    exact ⟨p, hpN, hpP⟩
  let sub : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  refine ⟨sub, strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (hex (sub r + 1)).choose_spec.1, fun r ↦ ?_⟩
  cases r with
  | zero => exact (hex 0).choose_spec.2
  | succ q => exact (hex (sub q + 1)).choose_spec.2

private lemma extract_strictMono_tendsto_zero {f : ℕ → ℝ} (hf0 : ∀ p, 0 ≤ f p)
    (h : ∀ δ > (0 : ℝ), ∃ᶠ p in atTop, f p < δ) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (fun r ↦ f (sub r)) atTop (𝓝 0) := by
  have hex : ∀ (r N : ℕ), ∃ p, N ≤ p ∧ f p < ((r : ℝ) + 1)⁻¹ := fun r N ↦ by
    obtain ⟨p, hp, hpN⟩ :=
      ((h ((r : ℝ) + 1)⁻¹ (by positivity)).and_eventually (eventually_ge_atTop N)).exists
    exact ⟨p, hpN, hp⟩
  let sub : ℕ → ℕ := Nat.rec (hex 0 0).choose fun r prev ↦ (hex (r + 1) (prev + 1)).choose
  have hbd : ∀ r, f (sub r) ≤ ((r : ℝ) + 1)⁻¹ := fun r ↦ by
    cases r with
    | zero => exact (hex 0 0).choose_spec.2.le
    | succ q => exact (hex (q + 1) (sub q + 1)).choose_spec.2.le
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨sub, strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (hex (r + 1) (sub r + 1)).choose_spec.1,
    squeeze_zero (fun r ↦ hf0 (sub r)) hbd hinv⟩

private lemma tendsto_middle_norm_sq_phiVec (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar)) :
    Tendsto (fun p ↦ ∑' n : ℕ+,
        if nLeft (K p) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K p) then
          ‖R.phiVec (K p) j n‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρStar := ge_of_tendsto' hρ fun p ↦ (R.rhoSeq_pos (K p) j).le
  obtain ⟨a, ha, K₀, hmid⟩ := R.strucvp_middle_norm_sq_lt_le (by linarith : 0 < ρStar + 1)
  have hbd_lim : Tendsto (fun p ↦ R.xStar *
      ((K p : ℝ) * Real.exp (-2 * a * (Real.log (K p : ℝ)) ^ 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_mul_exp_neg_log_sqS (by positivity : 0 < 2 * a)).comp hK).const_mul
      R.xStar
    rw [mul_zero] at h1
    exact h1.congr fun _ ↦ by simp only [Function.comp_apply, show -(2 * a) = -2 * a by ring]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity) ?_ hbd_lim
  filter_upwards [hK.eventually (eventually_ge_atTop K₀),
    hρ.eventually (Iio_mem_nhds (lt_add_one ρStar)),
    hK.eventually R.eventually_nLeft_lt_nRight] with p hKp hρp ⟨_, _, hnR_fl⟩
  have hnR_le : (R.nRight (K p) : ℝ) ≤ (K p : ℝ) * R.xStar :=
    (Nat.cast_le.mpr hnR_fl.le).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) R.xStar_pos.le))
  have heig : R.calLK (K p) ⟨R.phiVec (K p) j, R.phiVec_mem_calLK_domain (K p) j⟩ =
      (-(R.rhoSeq (K p) j) : ℂ) • R.phiVec (K p) j := by
    simpa only [Complex.ofReal_neg] using R.calLK_phiVec (K p) j
  exact ((hmid (K p) hKp hρp ⟨R.phiVec (K p) j, R.phiVec_mem_calLK_domain (K p) j⟩
    (R.norm_phiVec (K p) j) heig).trans
    (mul_le_mul_of_nonneg_right hnR_le (Real.exp_pos _).le)).trans_eq (by ring)

private lemma inner_add_inner_eq_zero_of_decoupe {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : Tendsto (fun p ↦ R.rhoSeq (K p) i₁) atTop (𝓝 ρ₁))
    (hρ₂ : Tendsto (fun p ↦ R.rhoSeq (K p) i₂) atTop (𝓝 ρ₂))
    {φ₁ φ₂ : l2Seq} {ψ₁ ψ₂ : l2Fun}
    (hφ₁ : Tendsto (fun p ↦ truncLt (nLeft (K p)) (R.phiVec (K p) i₁)) atTop (𝓝 φ₁))
    (hφ₂ : Tendsto (fun p ↦ truncLt (nLeft (K p)) (R.phiVec (K p) i₂)) atTop (𝓝 φ₂))
    (hψ₁ : Tendsto (fun p ↦ R.embedQ (K p) (truncGe (R.nRight (K p)) (R.phiVec (K p) i₁)))
      atTop (𝓝 ψ₁))
    (hψ₂ : Tendsto (fun p ↦ R.embedQ (K p) (truncGe (R.nRight (K p)) (R.phiVec (K p) i₂)))
      atTop (𝓝 ψ₂)) :
    ⟪φ₁, φ₂⟫_ℂ + ⟪ψ₁, ψ₂⟫_ℂ = 0 := by
  let mid : ℕ → ℂ := fun p ↦ ∑' n : ℕ+,
    if nLeft (K p) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K p) then
      starRingEnd ℂ (R.phiVec (K p) i₁ n) * R.phiVec (K p) i₂ n else 0
  have hmid_lim : Tendsto mid atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hprod : Tendsto (fun p ↦
        Real.sqrt (∑' n : ℕ+, if nLeft (K p) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K p) then
            ‖R.phiVec (K p) i₁ n‖ ^ 2 else 0) *
          Real.sqrt (∑' n : ℕ+, if nLeft (K p) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K p) then
            ‖R.phiVec (K p) i₂ n‖ ^ 2 else 0)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using
        ((R.tendsto_middle_norm_sq_phiVec i₁ hK hρ₁).sqrt).mul
          ((R.tendsto_middle_norm_sq_phiVec i₂ hK hρ₂).sqrt)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ norm_tsum_mask_star_mul_le _ (R.phiVec (K p) i₁) (R.phiVec (K p) i₂)) hprod
  have hR_lim : Tendsto (fun p ↦
      ⟪truncGe (R.nRight (K p)) (R.phiVec (K p) i₁),
        truncGe (R.nRight (K p)) (R.phiVec (K p) i₂)⟫_ℂ) atTop (𝓝 ⟪ψ₁, ψ₂⟫_ℂ) :=
    (hψ₁.inner hψ₂).congr fun p ↦ (R.embedQ (K p)).inner_map_map _ _
  have hzero_lim : Tendsto (fun p ↦
      ⟪truncLt (nLeft (K p)) (R.phiVec (K p) i₁),
        truncLt (nLeft (K p)) (R.phiVec (K p) i₂)⟫_ℂ + mid p +
      ⟪truncGe (R.nRight (K p)) (R.phiVec (K p) i₁),
        truncGe (R.nRight (K p)) (R.phiVec (K p) i₂)⟫_ℂ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hK.eventually R.eventually_nLeft_lt_nRight] with p ⟨_, hnLR, _⟩
    have hsplit := inner_eq_truncLt_add_middle_add_truncGe hnLR.le
      (R.phiVec (K p) i₁) (R.phiVec (K p) i₂)
    rw [(R.orthonormal_phiVec (K p)).2 hne] at hsplit; exact hsplit
  simpa only [add_zero] using
    tendsto_nhds_unique (((hφ₁.inner hφ₂).add hmid_lim).add hR_lim) hzero_lim

private lemma eq_smul_normEigenvectorM0_of_opM0_eq {m : ℕ+} {φ : R.opM0.domain}
    (hφ : R.opM0 φ = (-((m : ℝ) * R.rate2) : ℂ) • (φ : l2Seq)) :
    ∃ c : ℂ, (φ : l2Seq) = c • R.normEigenvectorM0 m := by
  refine ⟨R.m0HilbertBasis.repr (φ : l2Seq) m, ?_⟩
  apply R.m0HilbertBasis.repr.injective; ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← R.m0HilbertBasis_apply m,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hk : k = m
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero, HilbertBasis.repr_apply_apply,
      R.m0HilbertBasis_apply k]
    have hsym := R.isSelfAdjoint_opM0.isFormalAdjoint
      ⟨R.normEigenvectorM0 k, R.normEigenvectorM0_mem_opM0_domain k⟩ φ
    rw [R.opM0_normEigenvectorM0 k, hφ, inner_smul_left, inner_smul_right] at hsym
    have hconj : starRingEnd ℂ (-((k : ℝ) * R.rate2) : ℂ) = (-((k : ℝ) * R.rate2) : ℂ) := by
      rw [show (-((k : ℝ) * R.rate2) : ℂ) = ((-((k : ℝ) * R.rate2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal]
    rw [hconj] at hsym
    have hdiff : ((-((k : ℝ) * R.rate2) : ℂ) - (-((m : ℝ) * R.rate2) : ℂ)) *
        ⟪R.normEigenvectorM0 k, (φ : l2Seq)⟫_ℂ = 0 := by linear_combination hsym
    refine (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ hk ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    exact PNat.coe_injective (Nat.cast_injective (by nlinarith [R.rate2_pos] : (k : ℝ) = (m : ℝ)))

private lemma eq_smul_hoEigenfunLp_of_opHO_eq {k : ℕ} {ψ : R.opHO.domain}
    (hψ : R.opHO ψ = (-((k : ℝ) * R.rate1) : ℂ) • (ψ : l2Fun)) :
    ∃ c : ℂ, (ψ : l2Fun) = c • R.hoEigenfunLp k := by
  refine ⟨R.hoHilbertBasis.repr (ψ : l2Fun) k, ?_⟩
  apply R.hoHilbertBasis.repr.injective; ext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, R.hoEigenfunLp_def k,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hn : n = k
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_zero, HilbertBasis.repr_apply_apply,
      R.hoHilbertBasis_apply n]
    have hin := R.inner_hoEigenfunLp_opHO ψ n
    rw [hψ, inner_smul_right] at hin
    have hdiff : ((-(n : ℝ) * R.rate1 : ℂ) - (-((k : ℝ) * R.rate1) : ℂ)) *
        ⟪R.hoEigenfunLp n, (ψ : l2Fun)⟫_ℂ = 0 := by linear_combination -hin
    refine (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ hn ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    exact Nat.cast_injective (by nlinarith [R.rate1_pos] : (n : ℝ) = (k : ℝ))

private lemma sum_inner_orthonormal_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} {n : ℕ} {e : α → H} (he : Orthonormal ℂ e)
    {idx : Fin n → α} (hidx : Function.Injective idx) {u v : H}
    (hu : u = 0 ∨ ∃ (a : Fin n) (c : ℂ), u = c • e (idx a))
    (hv : v = 0 ∨ ∃ (b : Fin n) (c : ℂ), v = c • e (idx b)) :
    ∑ a : Fin n, ⟪⟪e (idx a), u⟫_ℂ, ⟪e (idx a), v⟫_ℂ⟫_ℂ = ⟪u, v⟫_ℂ := by
  classical
  rcases hu with rfl | ⟨a₁, c₁, rfl⟩
  · simp
  · rcases hv with rfl | ⟨a₂, c₂, rfl⟩
    · simp
    · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) (idx a₁) (idx a₂)]
      have hterm : ∀ a : Fin n,
          ⟪⟪e (idx a), c₁ • e (idx a₁)⟫_ℂ, ⟪e (idx a), c₂ • e (idx a₂)⟫_ℂ⟫_ℂ =
          if a = a₁ ∧ a = a₂ then starRingEnd ℂ c₁ * c₂ else 0 := by
        intro a
        rw [inner_smul_right, inner_smul_right,
          (orthonormal_iff_ite.mp he) (idx a) (idx a₁),
          (orthonormal_iff_ite.mp he) (idx a) (idx a₂)]
        by_cases h1 : a = a₁
        · subst h1
          by_cases h2 : a = a₂
          · subst h2; simp [RCLike.inner_apply, mul_comm]
          · simp [h2, hidx.eq_iff]
        · simp [h1, hidx.eq_iff]
      simp_rw [hterm]
      by_cases h12 : a₁ = a₂
      · subst h12; simp [Finset.sum_ite_eq']
      · simp only [hidx.eq_iff, h12, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun a _ ↦
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) h12

private lemma not_exists_orthonormal_pairs_in_finite_span {n₂ n₁ m : ℕ} (hm : n₂ + n₁ < m)
    (idx₂ : Fin n₂ → ℕ+) (hidx₂ : Function.Injective idx₂)
    (idx₁ : Fin n₁ → ℕ) (hidx₁ : Function.Injective idx₁)
    (φ : Fin m → l2Seq) (ψ : Fin m → l2Fun)
    (hφ_span : ∀ r : Fin m,
      φ r = 0 ∨ ∃ (a : Fin n₂) (c : ℂ), φ r = c • R.normEigenvectorM0 (idx₂ a))
    (hψ_span : ∀ r : Fin m,
      ψ r = 0 ∨ ∃ (b : Fin n₁) (c : ℂ), ψ r = c • R.hoEigenfunLp (idx₁ b))
    (hnorm : ∀ r : Fin m, ‖φ r‖ ^ 2 + ‖ψ r‖ ^ 2 = 1)
    (horth : ∀ {r s : Fin m}, r ≠ s → ⟪φ r, φ s⟫_ℂ + ⟪ψ r, ψ s⟫_ℂ = 0) : False := by
  have horthHO : Orthonormal ℂ R.hoEigenfunLp := by
    have heq : R.hoEigenfunLp = (R.hoHilbertBasis : ℕ → l2Fun) := funext R.hoEigenfunLp_def
    exact heq ▸ R.hoHilbertBasis.orthonormal
  let w : Fin m → EuclideanSpace ℂ (Fin n₂ ⊕ Fin n₁) := fun r ↦
    WithLp.toLp 2 (Sum.elim
      (fun a ↦ ⟪R.normEigenvectorM0 (idx₂ a), φ r⟫_ℂ)
      (fun b ↦ ⟪R.hoEigenfunLp (idx₁ b), ψ r⟫_ℂ))
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro r s
    have hinner_w : ⟪w r, w s⟫_ℂ = ⟪φ r, φ s⟫_ℂ + ⟪ψ r, ψ s⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [sum_inner_orthonormal_proj R.orthonormal_normEigenvectorM0 hidx₂ (hφ_span r) (hφ_span s),
        sum_inner_orthonormal_proj horthHO hidx₁ (hψ_span r) (hψ_span s)]
    rw [hinner_w]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      change (‖φ r‖ : ℂ) ^ 2 + (‖ψ r‖ : ℂ) ^ 2 = 1
      exact_mod_cast hnorm r
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      exact horth hrs
  have hle := hw_orth.linearIndependent.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hle
  omega

private lemma exists_subseq_decoupe_fin (k : ℕ) (idx : Fin k → ℕ)
    {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {B : ℝ} (hB : ∀ r : Fin k, ∀ p : ℕ, R.rhoSeq (K p) (idx r) ≤ B) :
    ∃ (sub : ℕ → ℕ) (ρ : Fin k → ℝ) (φ : Fin k → l2Seq) (ψ : Fin k → l2Fun),
      StrictMono sub ∧
      (∀ r : Fin k, 0 ≤ ρ r ∧ ρ r ≤ B) ∧
      (∀ r : Fin k, Tendsto (fun ℓ ↦ R.rhoSeq (K (sub ℓ)) (idx r)) atTop (𝓝 (ρ r))) ∧
      (∀ r : Fin k, Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) (idx r)))
        atTop (𝓝 (φ r))) ∧
      (∀ r : Fin k, φ r = 0 ∨ (∃ h : φ r ∈ R.opM0.domain,
        R.opM0 ⟨φ r, h⟩ = (-ρ r : ℂ) • φ r ∧ ρ r ∈ R.setS2)) ∧
      (∀ r : Fin k, Tendsto (fun ℓ ↦
          R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) (idx r))))
        atTop (𝓝 (ψ r))) ∧
      (∀ r : Fin k, ψ r = 0 ∨ (∃ h : ψ r ∈ R.opHO.domain,
        R.opHO ⟨ψ r, h⟩ = (-ρ r : ℂ) • ψ r ∧ ρ r ∈ R.setS1)) ∧
      (∀ r : Fin k, ‖φ r‖ ^ 2 + ‖ψ r‖ ^ 2 = 1) := by
  induction k with
  | zero =>
    exact ⟨id, Fin.elim0, Fin.elim0, Fin.elim0, strictMono_id,
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | succ k ih =>
    obtain ⟨sub₁, ρ₁, φ₁, ψ₁, hsub₁, hρ₁_mem, hρ₁, hφ₁, hφ₁_case, hψ₁, hψ₁_case, hmass₁⟩ :=
      ih (idx ∘ Fin.castSucc) (fun r p ↦ hB r.castSucc p)
    obtain ⟨ρLast, hρLast_mem, sub₂, hsub₂, hρLast⟩ := isCompact_Icc.tendsto_subseq
      (fun ℓ ↦ ⟨(R.rhoSeq_pos (K (sub₁ ℓ)) (idx (Fin.last k))).le, hB (Fin.last k) (sub₁ ℓ)⟩ :
        ∀ ℓ, R.rhoSeq (K (sub₁ ℓ)) (idx (Fin.last k)) ∈ Set.Icc (0 : ℝ) B)
    have hK₁₂ : Tendsto (K ∘ sub₁ ∘ sub₂) atTop atTop :=
      hK.comp (hsub₁.comp hsub₂).tendsto_atTop
    obtain ⟨sub₃, φLast, ψLast, hsub₃, hφLast, hφLast_case, hψLast, hψLast_case, hmassLast⟩ :=
      R.decoupe_phiVec (idx (Fin.last k)) hK₁₂ hρLast
    let sub : ℕ → ℕ := sub₁ ∘ sub₂ ∘ sub₃
    have h23 : Tendsto (sub₂ ∘ sub₃) atTop atTop := (hsub₂.comp hsub₃).tendsto_atTop
    refine ⟨sub, Fin.lastCases ρLast ρ₁, Fin.lastCases φLast φ₁, Fin.lastCases ψLast ψ₁,
      hsub₁.comp (hsub₂.comp hsub₃), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hρLast_mem
      · exact hρ₁_mem i
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hρLast.comp hsub₃.tendsto_atTop
      · exact (hρ₁ i).comp h23
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hφLast
      · exact (hφ₁ i).comp h23
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hφLast_case
      · exact hφ₁_case i
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hψLast
      · exact (hψ₁ i).comp h23
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hψLast_case
      · exact hψ₁_case i
    · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      · exact hmassLast
      · exact hmass₁ i

end Helpers

/-! ### 1. Propositions L1211, L1227 and Theorem `\label{liminf}` -/

section Liminf

/-- For every real threshold $B$, there exist a fixed eigenvalue index $J \in \mathbb{N}$ and a
cutoff $K_0 \in \mathbb{Z}_{>0}$ such that $\rho_J^{(K)} > B$ for all $K \ge K_0$. -/
theorem exists_eventually_lt_rhoSeq (B : ℝ) :
    ∃ J : ℕ, ∃ K₀ : ℕ+, ∀ K : ℕ+, K₀ ≤ K → B < R.rhoSeq K J := by
  let B₀ : ℝ := max B 0
  let n₂ : ℕ := Nat.floor (B₀ / R.rate2) + 1
  let n₁ : ℕ := Nat.floor (B₀ / R.rate1) + 1
  let J : ℕ := n₂ + n₁
  refine ⟨J, ?_⟩
  by_contra hnot; push Not at hnot
  let seq : ℕ → ℕ+ := Nat.rec (hnot 1).choose fun _ prev ↦ (hnot (prev + 1)).choose
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun p ↦
    lt_of_lt_of_le (PNat.lt_add_right (seq p) 1) (hnot (seq p + 1)).choose_spec.1
  have hseq_top : Tendsto seq atTop atTop := tendsto_strictMono_pnat_atTopS hseq_mono
  have hseq_le : ∀ p : ℕ, R.rhoSeq (seq p) J ≤ B₀ := fun p ↦ by
    have hp : R.rhoSeq (seq p) J ≤ B := by
      cases p with
      | zero => exact (hnot 1).choose_spec.2
      | succ q => exact (hnot (seq q + 1)).choose_spec.2
    exact hp.trans (le_max_left B 0)
  obtain ⟨sub, ρ, φ, ψ, hsub, hρ_mem, hρ, hφ, hφ_case, hψ, hψ_case, hmass⟩ :=
    R.exists_subseq_decoupe_fin (J + 1) (fun r ↦ r.1) hseq_top
      (fun r p ↦ ((R.rhoSeq_strictMono (seq p)).monotone (Nat.lt_succ_iff.mp r.2)).trans
        (hseq_le p))
  refine R.not_exists_orthonormal_pairs_in_finite_span (n₂ := n₂) (n₁ := n₁) (m := J + 1)
    (by omega) (fun a ↦ ⟨a.1 + 1, Nat.succ_pos _⟩)
    (fun _ _ h ↦ Fin.ext (by have h' := congrArg PNat.val h; simp only [PNat.mk_coe] at h'; omega))
    (fun b ↦ b.1) (fun _ _ h ↦ Fin.ext h) φ ψ ?_ ?_ hmass ?_
  · intro r
    rcases hφ_case r with h0 | ⟨hdom, heig, hS2⟩
    · exact Or.inl h0
    · obtain ⟨m₀, hm₀⟩ := R.mem_setS2.mp hS2
      have hm₀_lt : (m₀ : ℕ) < n₂ := by
        have hdiv : (m₀ : ℝ) ≤ B₀ / R.rate2 := (le_div_iff₀ R.rate2_pos).mpr (hm₀ ▸ (hρ_mem r).2)
        have hlt : (m₀ : ℝ) < (n₂ : ℝ) := by
          have := Nat.lt_floor_add_one (B₀ / R.rate2); push_cast [n₂] at this ⊢; linarith
        exact_mod_cast hlt
      let a : Fin n₂ := ⟨(m₀ : ℕ) - 1, by have := m₀.pos; omega⟩
      have ha_eq : (⟨a.1 + 1, Nat.succ_pos _⟩ : ℕ+) = m₀ :=
        PNat.coe_injective (by simp only [PNat.mk_coe, a]; have := m₀.pos; omega)
      have heig' : R.opM0 ⟨φ r, hdom⟩ = (-((m₀ : ℝ) * R.rate2) : ℂ) • φ r := by
        rwa [← hm₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
      obtain ⟨c, hc⟩ := R.eq_smul_normEigenvectorM0_of_opM0_eq heig'
      exact Or.inr ⟨a, c, ha_eq.symm ▸ hc⟩
  · intro r
    rcases hψ_case r with h0 | ⟨hdom, heig, hS1⟩
    · exact Or.inl h0
    · obtain ⟨k₀, hk₀⟩ := R.mem_setS1.mp hS1
      have hk₀_lt : k₀ < n₁ := by
        have hdiv : (k₀ : ℝ) ≤ B₀ / R.rate1 := (le_div_iff₀ R.rate1_pos).mpr (hk₀ ▸ (hρ_mem r).2)
        have hlt : (k₀ : ℝ) < (n₁ : ℝ) := by
          have := Nat.lt_floor_add_one (B₀ / R.rate1); push_cast [n₁] at this ⊢; linarith
        exact_mod_cast hlt
      have heig' : R.opHO ⟨ψ r, hdom⟩ = (-((k₀ : ℝ) * R.rate1) : ℂ) • ψ r := by
        rwa [← hk₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
      obtain ⟨c, hc⟩ := R.eq_smul_hoEigenfunLp_of_opHO_eq heig'
      exact Or.inr ⟨⟨k₀, hk₀_lt⟩, c, hc⟩
  · intro r s hrs
    exact R.inner_add_inner_eq_zero_of_decoupe (Fin.val_ne_of_ne hrs)
      (hseq_top.comp hsub.tendsto_atTop) (hρ r) (hρ s) (hφ r) (hφ s) (hψ r) (hψ s)

private lemma mem_accSpectrumSet_of_exists_rhoSeq_tendsto {ρ : ℝ}
    (h : ∃ j : ℕ+ → ℕ, Tendsto (fun K : ℕ+ ↦ R.rhoSeq K (j K)) atTop (𝓝 ρ)) :
    ρ ∈ R.accSpectrumSet := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨J, K₀, hJ⟩ := R.exists_eventually_lt_rhoSeq (ρ + 1)
  have hε : Tendsto (fun K : ℕ+ ↦ |R.rhoSeq K (j K) - ρ|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hj
  refine R.mem_accSpectrumSet_of_exists_index_bound (J := J) hε ?_
  filter_upwards [eventually_ge_atTop K₀, hj.eventually (Iio_mem_nhds (lt_add_one ρ))] with
    K hK hlt
  refine ⟨j K, ?_, le_rfl⟩
  by_contra hge; push Not at hge
  linarith [(R.rhoSeq_strictMono K).monotone hge, hJ K hK]

/-- **Proposition (Section 5.1, line 1211):** every eigenvalue of $-\mathcal{M}_0$ is an
accumulation point of the discrete spectrum, i.e. $S_2 \subseteq G$. -/
theorem setS2_subset_accSpectrumSet : R.setS2 ⊆ R.accSpectrumSet :=
  fun _ hρ ↦ R.mem_accSpectrumSet_of_exists_rhoSeq_tendsto (R.exists_rhoSeq_tendsto_of_mem_setS2 hρ)

/-- **Proposition (Section 5.1, line 1227):** every eigenvalue of $-\mathcal{H}$ is an
accumulation point of the discrete spectrum, i.e. $S_1 \subseteq G$. -/
theorem setS1_subset_accSpectrumSet : R.setS1 ⊆ R.accSpectrumSet :=
  fun _ hρ ↦ R.mem_accSpectrumSet_of_exists_rhoSeq_tendsto (R.exists_rhoSeq_tendsto_of_mem_setS1 hρ)

/-- **Theorem `\label{liminf}` (Section 3.3, lines 750–756):** $S_1 \cup S_2 \subseteq G$. -/
theorem union_subset_accSpectrumSet : R.setS1 ∪ R.setS2 ⊆ R.accSpectrumSet :=
  Set.union_subset R.setS1_subset_accSpectrumSet R.setS2_subset_accSpectrumSet

/-- Complete characterization of the spectral accumulation set: $G = S_1 \cup S_2$. -/
theorem accSpectrumSet_eq_union : R.accSpectrumSet = R.setS1 ∪ R.setS2 :=
  Set.Subset.antisymm R.accSpectrumSet_subset_union R.union_subset_accSpectrumSet

end Liminf

/-! ### 2. Theorem `\label{prsquelafin}` (Simple and Double Asymptotic Eigenvalues) -/

section Prsquelafin

private lemma not_tendsto_two_of_mem_symmDiff {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ₁ : Tendsto (fun p ↦ R.rhoSeq (K p) i₁) atTop (𝓝 ρStar))
    (hρ₂ : Tendsto (fun p ↦ R.rhoSeq (K p) i₂) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ symmDiff R.setS1 R.setS2) : False := by
  obtain ⟨M₁, hM₁⟩ := R.bddAbove_rhoSeq i₁
  obtain ⟨M₂, hM₂⟩ := R.bddAbove_rhoSeq i₂
  let idx : Fin 2 → ℕ := ![i₁, i₂]
  have hB : ∀ r : Fin 2, ∀ p : ℕ, R.rhoSeq (K p) (idx r) ≤ max M₁ M₂ := fun r p ↦ by
    fin_cases r
    · exact (hM₁ (K p)).trans (le_max_left _ _)
    · exact (hM₂ (K p)).trans (le_max_right _ _)
  obtain ⟨sub, ρ, φ, ψ, hsub, _, hρ, hφ, hφ_case, hψ, hψ_case, hmass⟩ :=
    R.exists_subseq_decoupe_fin 2 idx hK hB
  have hρ_eq : ∀ r : Fin 2, ρ r = ρStar := fun r ↦ by
    fin_cases r
    · exact tendsto_nhds_unique (hρ 0) (hρ₁.comp hsub.tendsto_atTop)
    · exact tendsto_nhds_unique (hρ 1) (hρ₂.comp hsub.tendsto_atTop)
  have horth : ∀ {r s : Fin 2}, r ≠ s → ⟪φ r, φ s⟫_ℂ + ⟪ψ r, ψ s⟫_ℂ = 0 := by
    intro r s hrs
    have hidx_ne : idx r ≠ idx s := by
      fin_cases r <;> fin_cases s <;> simp [idx, hne, hne.symm] at hrs ⊢
    exact R.inner_add_inner_eq_zero_of_decoupe hidx_ne (hK.comp hsub.tendsto_atTop)
      (hρ r) (hρ s) (hφ r) (hφ s) (hψ r) (hψ s)
  rcases hmem with ⟨hS1, hnS2⟩ | ⟨hS2, hnS1⟩
  · obtain ⟨k₀, hk₀⟩ := R.mem_setS1.mp hS1
    refine R.not_exists_orthonormal_pairs_in_finite_span (n₂ := 0) (n₁ := 1) (m := 2)
      (by omega) Fin.elim0 (fun a ↦ Fin.elim0 a) (fun _ ↦ k₀) (fun _ _ _ ↦ Subsingleton.elim _ _)
      φ ψ ?_ ?_ hmass horth
    · intro r; rcases hφ_case r with h0 | ⟨_, _, h2⟩
      · exact Or.inl h0
      · exact absurd (hρ_eq r ▸ h2) hnS2
    · intro r; rcases hψ_case r with h0 | ⟨hdom, heig, _⟩
      · exact Or.inl h0
      · have heig' : R.opHO ⟨ψ r, hdom⟩ = (-((k₀ : ℝ) * R.rate1) : ℂ) • ψ r := by
          rwa [hρ_eq r, ← hk₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
        obtain ⟨c, hc⟩ := R.eq_smul_hoEigenfunLp_of_opHO_eq heig'
        exact Or.inr ⟨0, c, hc⟩
  · obtain ⟨m₀, hm₀⟩ := R.mem_setS2.mp hS2
    refine R.not_exists_orthonormal_pairs_in_finite_span (n₂ := 1) (n₁ := 0) (m := 2)
      (by omega) (fun _ ↦ m₀) (fun _ _ _ ↦ Subsingleton.elim _ _) Fin.elim0 (fun b ↦ Fin.elim0 b)
      φ ψ ?_ ?_ hmass horth
    · intro r; rcases hφ_case r with h0 | ⟨hdom, heig, _⟩
      · exact Or.inl h0
      · have heig' : R.opM0 ⟨φ r, hdom⟩ = (-((m₀ : ℝ) * R.rate2) : ℂ) • φ r := by
          rwa [hρ_eq r, ← hm₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
        obtain ⟨c, hc⟩ := R.eq_smul_normEigenvectorM0_of_opM0_eq heig'
        exact Or.inr ⟨0, c, hc⟩
    · intro r; rcases hψ_case r with h0 | ⟨_, _, h1⟩
      · exact Or.inl h0
      · exact absurd (hρ_eq r ▸ h1) hnS1

/-- **Theorem `\label{prsquelafin}`, Part 1 (upper separation):** if
$\rho_j^{(K_p)} \to \rho_* \in S_1 \triangle S_2$, then $\rho_{j+1}^{(K_p)}$ stays bounded away
from $\rho_*$. -/
theorem prsquelafin_symmDiff_sep_succ (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ symmDiff R.setS1 R.setS2) :
    ∃ δ > (0 : ℝ), ∀ᶠ p in atTop, δ ≤ |R.rhoSeq (K p) (j + 1) - ρStar| := by
  by_contra hnot; push Not at hnot
  obtain ⟨sub, hsub, hlim⟩ := extract_strictMono_tendsto_zero (fun _ ↦ abs_nonneg _) hnot
  have hρ_succ : Tendsto (fun r ↦ R.rhoSeq (K (sub r)) (j + 1)) atTop (𝓝 ρStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim)
  exact R.not_tendsto_two_of_mem_symmDiff (Nat.ne_of_lt (Nat.lt_succ_self j))
    (hK.comp hsub.tendsto_atTop) (hρ.comp hsub.tendsto_atTop) hρ_succ hmem

/-- **Theorem `\label{prsquelafin}`, Part 1 (lower separation):** if $j > 0$ and
$\rho_j^{(K_p)} \to \rho_* \in S_1 \triangle S_2$, then $\rho_{j-1}^{(K_p)}$ stays bounded away
from $\rho_*$. -/
theorem prsquelafin_symmDiff_sep_pred {j : ℕ} (hj : 0 < j) {K : ℕ → ℕ+}
    (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ symmDiff R.setS1 R.setS2) :
    ∃ δ > (0 : ℝ), ∀ᶠ p in atTop, δ ≤ |R.rhoSeq (K p) (j - 1) - ρStar| := by
  by_contra hnot; push Not at hnot
  obtain ⟨sub, hsub, hlim⟩ := extract_strictMono_tendsto_zero (fun _ ↦ abs_nonneg _) hnot
  have hρ_pred : Tendsto (fun r ↦ R.rhoSeq (K (sub r)) (j - 1)) atTop (𝓝 ρStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim)
  exact R.not_tendsto_two_of_mem_symmDiff (by omega : j - 1 ≠ j)
    (hK.comp hsub.tendsto_atTop) hρ_pred (hρ.comp hsub.tendsto_atTop) hmem

/-- **Theorem `\label{prsquelafin}`, equation `\eqref{difsym}` (Section 3.3, line 796):**
for $j > 0$ and $\rho_* \in S_1 \triangle S_2$, both neighboring eigenvalues remain uniformly
separated from $\rho_*$. -/
theorem prsquelafin_symmDiff_difsym {j : ℕ} (hj : 0 < j) {K : ℕ → ℕ+}
    (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ symmDiff R.setS1 R.setS2) :
    ∃ δ > (0 : ℝ), ∀ᶠ p in atTop,
      δ ≤ min |R.rhoSeq (K p) (j + 1) - ρStar| |R.rhoSeq (K p) (j - 1) - ρStar| := by
  obtain ⟨δ₁, hδ₁, h1⟩ := R.prsquelafin_symmDiff_sep_succ j hK hρ hmem
  obtain ⟨δ₂, hδ₂, h2⟩ := R.prsquelafin_symmDiff_sep_pred hj hK hρ hmem
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [h1, h2] with p hp1 hp2
  exact le_min ((min_le_left _ _).trans hp1) ((min_le_right _ _).trans hp2)

/-- **Theorem `\label{prsquelafin}`, Part 1(a) (Section 3.3, line 801):** if
$\rho_j^{(K_p)} \to \rho_* \in S_1 \setminus S_2$, then along a subsequence
$Q_{K_{p_\ell}} \phi_j^{(K_{p_\ell})} \to \varphi_*$ in $L^2(\mathbb{R}; \mathbb{C})$ for a
normalized eigenfunction $\varphi_*$ of $\mathcal{H}$ with eigenvalue $-\rho_*$. -/
theorem prsquelafin_symmDiff_setS1 (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS1 \ R.setS2) :
    ∃ (sub : ℕ → ℕ) (φStar : R.opHO.domain),
      StrictMono sub ∧ ‖(φStar : l2Fun)‖ = 1 ∧
      R.opHO φStar = (-ρStar : ℂ) • (φStar : l2Fun) ∧
      Tendsto (fun ℓ ↦ R.embedQ (K (sub ℓ)) (R.phiVec (K (sub ℓ)) j))
        atTop (𝓝 (φStar : l2Fun)) := by
  obtain ⟨sub, φL, ψR, hsub, hφL, hφL_case, hψR, hψR_case, hmass⟩ := R.decoupe_phiVec j hK hρ
  have hφL0 : φL = 0 := hφL_case.resolve_right fun ⟨_, _, hS2⟩ ↦ hmem.2 hS2
  subst hφL0
  have hψR_norm : ‖ψR‖ = 1 := by
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hmass; nlinarith [norm_nonneg ψR]
  obtain ⟨hdom, heig, _⟩ := hψR_case.resolve_left (norm_pos_iff.mp (by linarith))
  have hK_sub : Tendsto (K ∘ sub) atTop atTop := hK.comp hsub.tendsto_atTop
  have hρ_sub : Tendsto (fun ℓ ↦ R.rhoSeq ((K ∘ sub) ℓ) j) atTop (𝓝 ρStar) :=
    hρ.comp hsub.tendsto_atTop
  have hdiff_sq : Tendsto (fun ℓ ↦
      ‖R.phiVec (K (sub ℓ)) j - truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2)
      atTop (𝓝 0) := by
    have hL := (tendsto_zero_iff_norm_tendsto_zero.mp hφL).pow 2
    rw [zero_pow two_ne_zero] at hL
    have hsum : Tendsto (fun ℓ ↦
        ‖truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2 +
        ∑' n : ℕ+, if nLeft (K (sub ℓ)) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K (sub ℓ)) then
          ‖R.phiVec (K (sub ℓ)) j n‖ ^ 2 else 0) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using
        hL.add (R.tendsto_middle_norm_sq_phiVec j hK_sub hρ_sub)
    refine hsum.congr' ?_
    filter_upwards [hK_sub.eventually R.eventually_nLeft_lt_nRight] with ℓ ⟨_, hnLR, _⟩
    exact (norm_sq_sub_truncGe hnLR.le (R.phiVec (K (sub ℓ)) j)).symm
  have hdiff_Q : Tendsto (fun ℓ ↦
      R.embedQ (K (sub ℓ)) (R.phiVec (K (sub ℓ)) j) -
        R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun ℓ ↦
        Real.sqrt (‖R.phiVec (K (sub ℓ)) j -
          truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hdiff_sq.sqrt
    refine hsqrt.congr fun ℓ ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg _), ← map_sub, (R.embedQ (K (sub ℓ))).norm_map]
  refine ⟨sub, ⟨ψR, hdom⟩, hsub, hψR_norm, heig, ?_⟩
  simpa only [zero_add, sub_add_cancel] using hdiff_Q.add hψR

private lemma normEigenvectorM0_im_eq_zero (m n : ℕ+) :
    (R.normEigenvectorM0 m n).im = 0 := by
  rw [R.normEigenvectorM0_def m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    R.eigenvectorM0_apply m n,
    show ((‖R.eigenvectorM0 m‖ : ℂ)⁻¹) = (((‖R.eigenvectorM0 m‖)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma normEigenvectorM0_one_re_ne_zero (m : ℕ+) :
    (R.normEigenvectorM0 m 1).re ≠ 0 := by
  intro hre
  let v : l2Seq := R.normEigenvectorM0 m
  have hv1 : v 1 = 0 := Complex.ext hre (R.normEigenvectorM0_im_eq_zero m 1)
  have hrec : ∀ n : ℕ+, R.formalM0 (fun r ↦ v r) n = (-((m : ℝ) * R.rate2) : ℂ) * v n := fun n ↦ by
    have h1 := congrArg (fun u : l2Seq ↦ u n) (R.opM0_normEigenvectorM0 m)
    rwa [R.opM0_apply ⟨v, R.normEigenvectorM0_mem_opM0_domain m⟩ n, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at h1
  have hv_all : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) = k + 1 → v n = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n hn
      match k with
      | 0 => exact (PNat.coe_injective (by simpa using hn) : n = 1) ▸ hv1
      | 1 =>
        have h1 := hrec 1
        rw [R.formalM0_one, hv1, mul_zero, sub_zero, mul_zero] at h1
        have hcoeff : (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 *
            derivWithin R.d (Set.Ici 0) 0 * 2) : ℂ) ≠ 0 := by
          rw [ne_eq, Complex.ofReal_eq_zero]
          have hb := R.derivWithin_b_zero_pos; have hd := R.derivWithin_d_zero_pos
          exact (Real.sqrt_pos.mpr (by positivity)).ne'
        exact (PNat.coe_injective (by simpa using hn) : n = 2) ▸
          (mul_eq_zero.mp h1).resolve_left hcoeff
      | r + 2 =>
        let p : ℕ+ := ⟨r + 2, Nat.succ_pos _⟩
        have hp_gt : (1 : ℕ+) < p := by change (1 : ℕ) < r + 2; omega
        have hp0 : v p = 0 := ih (r + 1) (by omega) p (by simp [p])
        have hpm0 : v (p - 1) = 0 :=
          ih r (by omega) (p - 1)
            (by rw [PNat.sub_coe, ite_eq_left_iff.mpr fun h ↦ absurd hp_gt h]; simp [p])
        have hstep := hrec p
        rw [R.formalM0_of_one_lt _ hp_gt, hp0, hpm0, mul_zero, mul_zero, mul_zero,
          add_zero, sub_zero] at hstep
        have hcoeff : (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 *
            derivWithin R.d (Set.Ici 0) 0 * (p : ℝ) * ((p : ℝ) + 1)) : ℂ) ≠ 0 := by
          rw [ne_eq, Complex.ofReal_eq_zero]
          have hb := R.derivWithin_b_zero_pos; have hd := R.derivWithin_d_zero_pos
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.pos
          exact (Real.sqrt_pos.mpr (by positivity)).ne'
        exact (PNat.coe_injective (by rw [hn, PNat.add_coe]; rfl) : n = p + 1) ▸
          (mul_eq_zero.mp hstep).resolve_left hcoeff
  have hv0 : v = 0 := by
    ext n; rw [lp.coeFn_zero, Pi.zero_apply]
    exact hv_all ((n : ℕ) - 1) n (by have := n.pos; omega)
  have hnorm1 : ‖v‖ = 1 := R.norm_normEigenvectorM0 m
  rw [hv0, norm_zero] at hnorm1; norm_num at hnorm1

/-- **Theorem `\label{prsquelafin}`, Part 1(b) (Section 3.3, line 804):** if
$\rho_j^{(K_p)} \to \rho_* \in S_2 \setminus S_1$, then the full sequence of eigenvectors
$\phi_j^{(K_p)}$ converges in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ to the uniquely sign-normalized
unit eigenvector $\phi_*$ of $\mathcal{M}_0$ with eigenvalue $-\rho_*$. -/
theorem prsquelafin_symmDiff_setS2 (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS2 \ R.setS1) :
    ∃ (φStar : R.opM0.domain),
      ‖(φStar : l2Seq)‖ = 1 ∧
      R.opM0 φStar = (-ρStar : ℂ) • (φStar : l2Seq) ∧
      Tendsto (fun p ↦ R.phiVec (K p) j) atTop (𝓝 (φStar : l2Seq)) := by
  obtain ⟨m, hm⟩ := R.mem_setS2.mp hmem.1
  let vStar : l2Seq :=
    if 0 < (R.normEigenvectorM0 m 1).re then R.normEigenvectorM0 m else -R.normEigenvectorM0 m
  have hvStar_dom : vStar ∈ R.opM0.domain := by
    dsimp only [vStar]; split_ifs
    · exact R.normEigenvectorM0_mem_opM0_domain m
    · exact R.opM0.domain.neg_mem (R.normEigenvectorM0_mem_opM0_domain m)
  have hvStar_norm : ‖vStar‖ = 1 := by
    dsimp only [vStar]; split_ifs <;> simp [R.norm_normEigenvectorM0]
  have hvStar_eig : R.opM0 ⟨vStar, hvStar_dom⟩ = (-ρStar : ℂ) • vStar := by
    have hm' : (-ρStar : ℂ) = (-((m : ℝ) * R.rate2) : ℂ) := by rw [← hm]; push_cast; rfl
    by_cases hpos : 0 < (R.normEigenvectorM0 m 1).re
    · have hv_eq : vStar = R.normEigenvectorM0 m := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
      have hsub : (⟨vStar, hvStar_dom⟩ : R.opM0.domain) =
          ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ := Subtype.ext hv_eq
      rw [hsub, hv_eq, hm']; exact R.opM0_normEigenvectorM0 m
    · have hv_eq : vStar = -R.normEigenvectorM0 m := ite_eq_right_iff.mpr fun h ↦ absurd h hpos
      have hsub : (⟨vStar, hvStar_dom⟩ : R.opM0.domain) =
          -⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ := Subtype.ext hv_eq
      rw [hsub, LinearPMap.map_neg, R.opM0_normEigenvectorM0 m, hv_eq, hm', smul_neg]
  have hvStar_im1 : (vStar 1).im = 0 := by
    dsimp only [vStar]; split_ifs
    · exact R.normEigenvectorM0_im_eq_zero m 1
    · rw [lp.coeFn_neg, Pi.neg_apply, Complex.neg_im, R.normEigenvectorM0_im_eq_zero m 1, neg_zero]
  have hvStar_re1 : 0 < (vStar 1).re := by
    dsimp only [vStar]; split_ifs with hpos
    · exact hpos
    · rw [lp.coeFn_neg, Pi.neg_apply, Complex.neg_re]
      push Not at hpos
      exact neg_pos.mpr (lt_of_le_of_ne hpos (R.normEigenvectorM0_one_re_ne_zero m))
  refine ⟨⟨vStar, hvStar_dom⟩, hvStar_norm, hvStar_eig, ?_⟩
  by_contra hntend
  rw [Metric.tendsto_atTop] at hntend; push Not at hntend
  obtain ⟨ε, hε, hfreq⟩ := hntend
  obtain ⟨sub₁, hsub₁, hfar⟩ := extract_strictMono_of_frequently (Filter.frequently_atTop.mpr
    fun N ↦ by obtain ⟨p, hpN, hp⟩ := hfreq N; exact ⟨p, hpN, by rwa [dist_eq_norm] at hp⟩)
  have hK₁ : Tendsto (K ∘ sub₁) atTop atTop := hK.comp hsub₁.tendsto_atTop
  have hρ₁ : Tendsto (fun r ↦ R.rhoSeq ((K ∘ sub₁) r) j) atTop (𝓝 ρStar) :=
    hρ.comp hsub₁.tendsto_atTop
  obtain ⟨sub₂, w, ψR, hsub₂, hw_lim, hw_case, hψR_lim, hψR_case, hmass⟩ :=
    R.decoupe_phiVec j hK₁ hρ₁
  have hψR0 : ψR = 0 := hψR_case.resolve_right fun ⟨_, _, hS1⟩ ↦ hmem.2 hS1
  subst hψR0
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hmass; nlinarith [norm_nonneg w]
  obtain ⟨hw_dom, hw_eig, _⟩ := hw_case.resolve_left (norm_pos_iff.mp (by linarith))
  let sub : ℕ → ℕ := sub₁ ∘ sub₂
  have hK_sub : Tendsto (K ∘ sub) atTop atTop := hK.comp (hsub₁.comp hsub₂).tendsto_atTop
  have hρ_sub : Tendsto (fun ℓ ↦ R.rhoSeq ((K ∘ sub) ℓ) j) atTop (𝓝 ρStar) :=
    hρ.comp (hsub₁.comp hsub₂).tendsto_atTop
  have hR_norm_sq : Tendsto (fun ℓ ↦
      ‖truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hψR_lim).pow 2
    rw [zero_pow two_ne_zero] at h1
    exact h1.congr fun ℓ ↦ by
      change ‖R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j))‖ ^ 2 =
        _
      rw [(R.embedQ (K (sub ℓ))).norm_map]
  have hdiff_sq : Tendsto (fun ℓ ↦
      ‖R.phiVec (K (sub ℓ)) j - truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun ℓ ↦
        (∑' n : ℕ+, if nLeft (K (sub ℓ)) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K (sub ℓ)) then
          ‖R.phiVec (K (sub ℓ)) j n‖ ^ 2 else 0) +
        ‖truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using
        (R.tendsto_middle_norm_sq_phiVec j hK_sub hρ_sub).add hR_norm_sq
    refine hsum.congr' ?_
    filter_upwards [hK_sub.eventually R.eventually_nLeft_lt_nRight] with ℓ ⟨_, hnLR, _⟩
    exact (norm_sq_sub_truncLt hnLR.le (R.phiVec (K (sub ℓ)) j)).symm
  have hdiff_lim : Tendsto (fun ℓ ↦
      R.phiVec (K (sub ℓ)) j - truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun ℓ ↦
        Real.sqrt (‖R.phiVec (K (sub ℓ)) j -
          truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hdiff_sq.sqrt
    exact hsqrt.congr fun ℓ ↦ Real.sqrt_sq (norm_nonneg _)
  have hphi_to_w : Tendsto (fun ℓ ↦ R.phiVec (K (sub ℓ)) j) atTop (𝓝 w) := by
    simpa only [zero_add, sub_add_cancel, Function.comp_apply, sub] using hdiff_lim.add hw_lim
  have hw_eig' : R.opM0 ⟨w, hw_dom⟩ = (-((m : ℝ) * R.rate2) : ℂ) • w := by
    rwa [← hm, Complex.ofReal_mul, Complex.ofReal_natCast] at hw_eig
  obtain ⟨c', hc'⟩ := R.eq_smul_normEigenvectorM0_of_opM0_eq hw_eig'
  dsimp only at hc'
  have ⟨c, hc⟩ : ∃ c : ℂ, w = c • vStar := by
    dsimp only [vStar]; split_ifs
    · exact ⟨c', hc'⟩
    · exact ⟨-c', by rw [neg_smul, smul_neg, neg_neg, hc']⟩
  have hcnorm : ‖c‖ = 1 := by
    have h1 := hw_norm; rwa [hc, norm_smul, hvStar_norm, mul_one] at h1
  have hcoord1 : Tendsto (fun ℓ ↦ R.phiVec (K (sub ℓ)) j 1) atTop (𝓝 (w 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hphi_to_w)
    simpa only [lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (R.phiVec (K (sub ℓ)) j - w) 1
  have hw1_im : (w 1).im = 0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hcoord1)
      (tendsto_const_nhds.congr fun ℓ ↦ (R.phiVec_im_eq_zero (K (sub ℓ)) j 1).symm)
  have hw1_re : 0 ≤ (w 1).re :=
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hcoord1)
      fun ℓ ↦ (R.phiVec_one_re_pos (K (sub ℓ)) j).le
  have hw1_eq : w 1 = c * vStar 1 := by rw [hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hw1_eq, Complex.mul_im, hvStar_im1, mul_zero, zero_add] at hw1_im
  have hcim : c.im = 0 := (mul_eq_zero.mp hw1_im).resolve_right hvStar_re1.ne'
  rw [hw1_eq, Complex.mul_re, hvStar_im1, mul_zero, sub_zero] at hw1_re
  have hcre_nonneg : 0 ≤ c.re := nonneg_of_mul_nonneg_left hw1_re hvStar_re1
  have hcre_sq : c.re ^ 2 = 1 := by
    have hnsq := Complex.normSq_eq_norm_sq c
    rwa [Complex.normSq_apply, hcim, mul_zero, add_zero, ← sq, hcnorm, one_pow] at hnsq
  have hc1 : c = 1 := Complex.ext (by simp; nlinarith) (by simp [hcim])
  have hw_eq : w = vStar := by rw [hc, hc1, one_smul]
  have hdist0 : Tendsto (fun ℓ ↦ ‖R.phiVec (K (sub ℓ)) j - vStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hw_eq ▸ hphi_to_w)
  obtain ⟨ℓ, hℓ⟩ := (hdist0.eventually (Iio_mem_nhds hε)).exists
  dsimp only [sub, Function.comp_apply] at hℓ
  linarith [hfar (sub₂ ℓ)]

/-- If $\rho_j^{(K_p)} \to \rho_* \in S_1 \cap S_2$, then necessarily $j > 0$ (since
$0 \notin S_2$ and $\rho_0^{(K)} \to 0$). -/
theorem prsquelafin_inter_pos_index {j : ℕ} {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS1 ∩ R.setS2) : 0 < j := by
  by_contra hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact R.zero_notMem_setS2 ((tendsto_nhds_unique hρ (R.tendsto_rhoSeq_zero.comp hK)) ▸ hmem.2)

/-- **Theorem `\label{prsquelafin}`, equation `\eqref{madmin}` (Section 3.3, line 816):**
if $\rho_j^{(K_p)} \to \rho_* \in S_1 \cap S_2$, then the distance from $\rho_*$ to the nearest
neighboring eigenvalue $\rho_{j \pm 1}^{(K_p)}$ has $\liminf$ equal to $0$. -/
theorem prsquelafin_inter_madmin (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS1 ∩ R.setS2) :
    ∀ δ > (0 : ℝ), ∃ᶠ p in atTop,
      min |R.rhoSeq (K p) (j + 1) - ρStar| |R.rhoSeq (K p) (j - 1) - ρStar| < δ := by
  by_contra hnot; push Not at hnot
  obtain ⟨δ, hδ, hsep_ev⟩ := hnot
  have hj_pos : 0 < j := R.prsquelafin_inter_pos_index hK hρ hmem
  obtain ⟨ψ, hψ_dom, hψ_norm, hψ_qu, hψ_tail⟩ := R.prop_quasi_S1 hmem.1
  obtain ⟨v, hv_dom, hv_norm, hv_qu, hv_tail⟩ := R.prop_quasi_S2 hmem.2
  let ω : ℕ → ℝ := fun p ↦ -(R.rhoSeq (K p) j)
  have hinv : Tendsto (fun p : ℕ ↦ ((p : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hρ_diff : Tendsto (fun p ↦ |R.rhoSeq (K p) j - ρStar|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hρ
  have hqu_shift : ∀ (u : ℕ+ → l2Seq) (hu_dom : ∀ M : ℕ+, u M ∈ (R.calLK M).domain),
      (∀ M, ‖u M‖ = 1) →
      Tendsto (fun M : ℕ+ ↦ ‖R.calLK M ⟨u M, hu_dom M⟩ + (ρStar : ℂ) • u M‖) atTop (𝓝 0) →
      Tendsto (fun p ↦ ‖R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ - (ω p : ℂ) • u (K p)‖ +
        ((p : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    intro u hu_dom hu_norm hu_qu
    have hbd : Tendsto (fun p ↦
        ‖R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ + (ρStar : ℂ) • u (K p)‖ +
          |R.rhoSeq (K p) j - ρStar| + ((p : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using ((hu_qu.comp hK).add hρ_diff).add hinv
    refine squeeze_zero (fun _ ↦ by positivity) (fun p ↦ ?_) hbd
    have hsplit : R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ - (ω p : ℂ) • u (K p) =
        (R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ + (ρStar : ℂ) • u (K p)) +
          ((R.rhoSeq (K p) j - ρStar : ℝ) : ℂ) • u (K p) := by
      dsimp only [ω]; push_cast; rw [sub_smul, neg_smul, sub_neg_eq_add]; abel
    have hle : ‖R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ - (ω p : ℂ) • u (K p)‖ ≤
        ‖R.calLK (K p) ⟨u (K p), hu_dom (K p)⟩ + (ρStar : ℂ) • u (K p)‖ +
          |R.rhoSeq (K p) j - ρStar| := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm (K p), mul_one]
    linarith
  let ε₁ : ℕ → ℝ := fun p ↦
    ‖R.calLK (K p) ⟨ψ (K p), hψ_dom (K p)⟩ - (ω p : ℂ) • ψ (K p)‖ + ((p : ℝ) + 1)⁻¹
  let ε₂ : ℕ → ℝ := fun p ↦
    ‖R.calLK (K p) ⟨v, hv_dom (K p)⟩ - (ω p : ℂ) • v‖ + ((p : ℝ) + 1)⁻¹
  have hε₁_lim : Tendsto ε₁ atTop (𝓝 0) := hqu_shift ψ hψ_dom hψ_norm hψ_qu
  have hε₂_lim : Tendsto ε₂ atTop (𝓝 0) :=
    hqu_shift (fun _ ↦ v) hv_dom (fun _ ↦ hv_norm) hv_qu
  have hinner_zero : Tendsto (fun p ↦ ‖⟪ψ (K p), v⟫_ℂ‖) atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun p ↦
        Real.sqrt (∑' n : ℕ+, if (n : ℕ) < R.nRight (K p) then ‖ψ (K p) n‖ ^ 2 else 0) +
          Real.sqrt (∑' n : ℕ+, if nLeft (K p) < (n : ℕ) then ‖v n‖ ^ 2 else 0)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, add_zero, Function.comp_apply] using
        ((hψ_tail.comp hK).sqrt).add ((hv_tail.comp hK).sqrt)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_lim
    filter_upwards [hK.eventually R.eventually_nLeft_lt_nRight] with p ⟨_, hnLR, _⟩
    have hs1 := summable_mask_star_mulS (fun n : ℕ+ ↦ (n : ℕ) ≤ nLeft (K p)) (ψ (K p)) v
    have hs2 := summable_mask_star_mulS (fun n : ℕ+ ↦ nLeft (K p) < (n : ℕ)) (ψ (K p)) v
    have hsplit : ⟪ψ (K p), v⟫_ℂ =
        (∑' n : ℕ+, if (n : ℕ) ≤ nLeft (K p) then starRingEnd ℂ (ψ (K p) n) * v n else 0) +
        (∑' n : ℕ+, if nLeft (K p) < (n : ℕ) then starRingEnd ℂ (ψ (K p) n) * v n else 0) := by
      rw [inner_l2Seq_eq_tsumS, ← hs1.tsum_add hs2]
      exact tsum_congr fun n ↦ by split_ifs <;> first | omega | ring
    have hmask_le_one : ∀ (P : ℕ+ → Prop) [DecidablePred P] (u : l2Seq), ‖u‖ = 1 →
        Real.sqrt (∑' n : ℕ+, if P n then ‖u n‖ ^ 2 else 0) ≤ 1 := by
      intro P _ u hu
      have hle := (summable_mask_norm_sqS P u).tsum_le_tsum
        (fun _ ↦ by split_ifs <;> simp) (summable_norm_sq_l2SeqS u)
      rw [← norm_sq_l2Seq_eq_tsumS, hu, one_pow] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one
    have hleft : ‖∑' n : ℕ+, if (n : ℕ) ≤ nLeft (K p) then
        starRingEnd ℂ (ψ (K p) n) * v n else 0‖ ≤
        Real.sqrt (∑' n : ℕ+, if (n : ℕ) < R.nRight (K p) then ‖ψ (K p) n‖ ^ 2 else 0) := by
      have hψ_le : ∑' n : ℕ+, (if (n : ℕ) ≤ nLeft (K p) then ‖ψ (K p) n‖ ^ 2 else 0) ≤
          ∑' n : ℕ+, if (n : ℕ) < R.nRight (K p) then ‖ψ (K p) n‖ ^ 2 else 0 :=
        (summable_mask_norm_sqS _ _).tsum_le_tsum (fun n ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · omega
          · positivity
          · exact le_rfl) (summable_mask_norm_sqS _ _)
      exact (norm_tsum_mask_star_mul_le _ (ψ (K p)) v).trans <|
        (mul_le_mul (Real.sqrt_le_sqrt hψ_le) (hmask_le_one _ v hv_norm)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have hright : ‖∑' n : ℕ+, if nLeft (K p) < (n : ℕ) then
        starRingEnd ℂ (ψ (K p) n) * v n else 0‖ ≤
        Real.sqrt (∑' n : ℕ+, if nLeft (K p) < (n : ℕ) then ‖v n‖ ^ 2 else 0) :=
      (norm_tsum_mask_star_mul_le _ (ψ (K p)) v).trans <|
        (mul_le_mul_of_nonneg_right (hmask_le_one _ (ψ (K p)) (hψ_norm (K p)))
          (Real.sqrt_nonneg _)).trans_eq (one_mul _)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hleft hright)
  have hev := hsep_ev.and <|
    (hρ_diff.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4))).and <|
    (hε₁_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 32))).and <|
    (hε₂_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 32))).and <|
    (hinner_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨p, hsep_p, hρ_p, hε₁_p, hε₂_p, hin_p⟩ := hev.exists
  have hsep_all : ∀ i : ℕ, i ≠ j → δ / 2 ≤ |R.rhoSeq (K p) i - R.rhoSeq (K p) j| := by
    intro i hi
    have hρj_abs := abs_lt.mp hρ_p
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hi_le : R.rhoSeq (K p) i ≤ R.rhoSeq (K p) (j - 1) :=
        (R.rhoSeq_strictMono (K p)).monotone (by omega)
      have hpred_lt : R.rhoSeq (K p) (j - 1) < R.rhoSeq (K p) j :=
        R.rhoSeq_strictMono (K p) (by omega)
      have hpred_sep : δ ≤ |R.rhoSeq (K p) (j - 1) - ρStar| := hsep_p.trans (min_le_right _ _)
      have hpred_le : R.rhoSeq (K p) (j - 1) ≤ ρStar - δ := by
        rcases le_or_gt 0 (R.rhoSeq (K p) (j - 1) - ρStar) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hpred_sep; linarith
        · rw [abs_of_neg hneg] at hpred_sep; linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have hsucc_le : R.rhoSeq (K p) (j + 1) ≤ R.rhoSeq (K p) i :=
        (R.rhoSeq_strictMono (K p)).monotone (by omega)
      have hj_lt : R.rhoSeq (K p) j < R.rhoSeq (K p) (j + 1) :=
        R.rhoSeq_strictMono (K p) (Nat.lt_succ_self j)
      have hsucc_sep : δ ≤ |R.rhoSeq (K p) (j + 1) - ρStar| := hsep_p.trans (min_le_left _ _)
      have hsucc_ge : ρStar + δ ≤ R.rhoSeq (K p) (j + 1) := by
        rcases le_or_gt 0 (R.rhoSeq (K p) (j + 1) - ρStar) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hsucc_sep; linarith
        · rw [abs_of_neg hneg] at hsucc_sep; linarith
      rw [abs_of_pos (by linarith)]; linarith
  have hspec_eq_j : ∀ lam : ℝ, (lam : ℂ) ∈ (R.calLK (K p)).spectrum →
      |ω p - lam| < δ / 2 → lam = -(R.rhoSeq (K p) j) := by
    intro lam hlam hclose
    rw [R.calLK_spectrum_eq (K p)] at hlam
    obtain ⟨i, hi⟩ := hlam
    have hlam_eq : lam = -(R.rhoSeq (K p) i) :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using hi.symm)
    by_cases hij : i = j
    · exact hij ▸ hlam_eq
    · exfalso
      have h2 : |ω p - lam| = |R.rhoSeq (K p) i - R.rhoSeq (K p) j| := by
        dsimp only [ω]; rw [hlam_eq]; ring_nf
      linarith [hsep_all i hij]
  have hgap : ∀ ε : ℝ, ε < δ / 4 →
      ∀ lam ∈ Set.Icc (ω p - ε) (ω p + ε), ∀ μ : ℝ,
        (lam : ℂ) ∈ (R.calLK (K p)).spectrum → (μ : ℂ) ∈ (R.calLK (K p)).spectrum →
        lam ≠ μ → δ / 2 ≤ |lam - μ| := by
    intro ε hε_lt lam hlam_mem μ hlam_sp hμ_sp hne
    have hlam_le : |ω p - lam| ≤ ε :=
      abs_le.mpr ⟨by linarith [hlam_mem.2], by linarith [hlam_mem.1]⟩
    have hlam_eq := hspec_eq_j lam hlam_sp (by linarith)
    rw [R.calLK_spectrum_eq (K p)] at hμ_sp
    obtain ⟨i, hi⟩ := hμ_sp
    have hμ_eq : μ = -(R.rhoSeq (K p) i) :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using hi.symm)
    have habs : |lam - μ| = |R.rhoSeq (K p) i - R.rhoSeq (K p) j| := by
      rw [hlam_eq, hμ_eq]; ring_nf
    rw [habs]; exact hsep_all i fun h ↦ hne (by rw [hlam_eq, hμ_eq, h])
  obtain ⟨lam₁, e₁, hlam₁_sp, he₁_norm, he₁_eig, hlam₁_close, he₁_dist⟩ :=
    exists_eigenpair_norm_sub_le_of_local_gap (R.isSelfAdjoint_calLK (K p))
      (R.hasCompactResolvent_calLK (K p)) (R.calLK_eigenspace_finrank_le_one (K p))
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)) (by linarith)
      (hgap (ε₁ p) (by linarith)) (hψ_norm (K p)) (le_add_of_nonneg_right (by positivity))
  obtain ⟨lam₂, e₂, hlam₂_sp, he₂_norm, he₂_eig, hlam₂_close, he₂_dist⟩ :=
    exists_eigenpair_norm_sub_le_of_local_gap (R.isSelfAdjoint_calLK (K p))
      (R.hasCompactResolvent_calLK (K p)) (R.calLK_eigenspace_finrank_le_one (K p))
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)) (by linarith)
      (hgap (ε₂ p) (by linarith)) hv_norm (le_add_of_nonneg_right (by positivity))
  obtain ⟨c₁, hc₁⟩ := R.eq_smul_phiVec_of_calLK_eq (K p) j
    (by simpa only [hspec_eq_j lam₁ hlam₁_sp (by linarith), Complex.ofReal_neg] using he₁_eig)
  obtain ⟨c₂, hc₂⟩ := R.eq_smul_phiVec_of_calLK_eq (K p) j
    (by simpa only [hspec_eq_j lam₂ hlam₂_sp (by linarith), Complex.ofReal_neg] using he₂_eig)
  have hc₁_norm : ‖c₁‖ = 1 := by
    have := he₁_norm; rwa [hc₁, norm_smul, R.norm_phiVec (K p) j, mul_one] at this
  have hc₂_norm : ‖c₂‖ = 1 := by
    have := he₂_norm; rwa [hc₂, norm_smul, R.norm_phiVec (K p) j, mul_one] at this
  have hinner_e : ‖⟪(e₁ : l2Seq), (e₂ : l2Seq)⟫_ℂ‖ = 1 := by
    rw [hc₁, hc₂, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      R.norm_phiVec (K p) j]
    simp [hc₁_norm, hc₂_norm]
  have hd₁ : ‖ψ (K p) - (e₁ : l2Seq)‖ < 1 / 4 :=
    lt_of_le_of_lt he₁_dist ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have hd₂ : ‖v - (e₂ : l2Seq)‖ < 1 / 4 :=
    lt_of_le_of_lt he₂_dist ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have hinner_diff : ‖⟪ψ (K p), v⟫_ℂ - ⟪(e₁ : l2Seq), (e₂ : l2Seq)⟫_ℂ‖ < 1 / 2 := by
    have hdecomp : ⟪ψ (K p), v⟫_ℂ - ⟪(e₁ : l2Seq), (e₂ : l2Seq)⟫_ℂ =
        ⟪ψ (K p) - (e₁ : l2Seq), v⟫_ℂ + ⟪(e₁ : l2Seq), v - (e₂ : l2Seq)⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hdecomp]
    calc ‖⟪ψ (K p) - (e₁ : l2Seq), v⟫_ℂ + ⟪(e₁ : l2Seq), v - (e₂ : l2Seq)⟫_ℂ‖
        ≤ ‖⟪ψ (K p) - (e₁ : l2Seq), v⟫_ℂ‖ + ‖⟪(e₁ : l2Seq), v - (e₂ : l2Seq)⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ ‖ψ (K p) - (e₁ : l2Seq)‖ * ‖v‖ + ‖(e₁ : l2Seq)‖ * ‖v - (e₂ : l2Seq)‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ < 1 / 2 := by rw [hv_norm, he₁_norm, mul_one, one_mul]; linarith
  have hrev := norm_sub_norm_le ⟪(e₁ : l2Seq), (e₂ : l2Seq)⟫_ℂ ⟪ψ (K p), v⟫_ℂ
  rw [norm_sub_rev, hinner_e] at hrev
  linarith

/-- **Theorem `\label{prsquelafin}`, Part 2(a) (Section 3.3, lines 809–812):** if
$\rho_j^{(K_p)} \to \rho_* \in S_1 \cap S_2$, then along some subsequence either
$\rho_{j+1}^{(K_{p_\ell})} \to \rho_*$ or $\rho_{j-1}^{(K_{p_\ell})} \to \rho_*$. -/
theorem prsquelafin_inter_subseq (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS1 ∩ R.setS2) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      (Tendsto (fun ℓ ↦ R.rhoSeq (K (sub ℓ)) (j + 1)) atTop (𝓝 ρStar) ∨
        Tendsto (fun ℓ ↦ R.rhoSeq (K (sub ℓ)) (j - 1)) atTop (𝓝 ρStar)) := by
  have hor : (∀ δ > (0 : ℝ), ∃ᶠ p in atTop, |R.rhoSeq (K p) (j + 1) - ρStar| < δ) ∨
      (∀ δ > (0 : ℝ), ∃ᶠ p in atTop, |R.rhoSeq (K p) (j - 1) - ρStar| < δ) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨δ₁, hδ₁, h1⟩, ⟨δ₂, hδ₂, h2⟩⟩ := hboth
    have hev : ∀ᶠ p in atTop,
        min δ₁ δ₂ ≤ min |R.rhoSeq (K p) (j + 1) - ρStar| |R.rhoSeq (K p) (j - 1) - ρStar| := by
      filter_upwards [h1, h2] with p hp1 hp2
      exact le_min ((min_le_left _ _).trans hp1) ((min_le_right _ _).trans hp2)
    obtain ⟨p, hlt, hge⟩ :=
      ((R.prsquelafin_inter_madmin j hK hρ hmem (min δ₁ δ₂) (lt_min hδ₁ hδ₂)).and_eventually
        hev).exists
    linarith
  rcases hor with hsucc | hpred
  · obtain ⟨sub, hsub, hlim⟩ := extract_strictMono_tendsto_zero (fun _ ↦ abs_nonneg _) hsucc
    exact ⟨sub, hsub, Or.inl (tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hlim))⟩
  · obtain ⟨sub, hsub, hlim⟩ := extract_strictMono_tendsto_zero (fun _ ↦ abs_nonneg _) hpred
    exact ⟨sub, hsub, Or.inr (tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hlim))⟩

/-- **Theorem `\label{prsquelafin}`, equation `\eqref{madmax}` (Section 3.3, line 820):**
if $\rho_j^{(K_p)} \to \rho_* \in S_1 \cap S_2$, then $\rho_{j-1}^{(K_p)}$ and
$\rho_{j+1}^{(K_p)}$ cannot both converge to $\rho_*$ along any subsequence. -/
theorem prsquelafin_inter_madmax (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar))
    (hmem : ρStar ∈ R.setS1 ∩ R.setS2) :
    ∃ δ > (0 : ℝ), ∀ᶠ p in atTop,
      δ ≤ max |R.rhoSeq (K p) (j + 1) - ρStar| |R.rhoSeq (K p) (j - 1) - ρStar| := by
  have hj_pos : 0 < j := R.prsquelafin_inter_pos_index hK hρ hmem
  by_contra hnot; push Not at hnot
  obtain ⟨sub₀, hsub₀, hmax_lim⟩ :=
    extract_strictMono_tendsto_zero (fun _ ↦ le_max_of_le_left (abs_nonneg _)) hnot
  have hρ_succ : Tendsto (fun r ↦ R.rhoSeq (K (sub₀ r)) (j + 1)) atTop (𝓝 ρStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ by rw [Real.norm_eq_abs]; exact le_max_left _ _) hmax_lim
  have hρ_pred : Tendsto (fun r ↦ R.rhoSeq (K (sub₀ r)) (j - 1)) atTop (𝓝 ρStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ by rw [Real.norm_eq_abs]; exact le_max_right _ _) hmax_lim
  have hρ_mid : Tendsto (fun r ↦ R.rhoSeq (K (sub₀ r)) j) atTop (𝓝 ρStar) :=
    hρ.comp hsub₀.tendsto_atTop
  have hK₀ : Tendsto (K ∘ sub₀) atTop atTop := hK.comp hsub₀.tendsto_atTop
  obtain ⟨M, hM⟩ := R.bddAbove_rhoSeq (j + 1)
  let idx : Fin 3 → ℕ := ![j - 1, j, j + 1]
  have hB : ∀ r : Fin 3, ∀ q : ℕ, R.rhoSeq ((K ∘ sub₀) q) (idx r) ≤ M := fun r q ↦ by
    have hle : idx r ≤ j + 1 := by fin_cases r <;> simp [idx]; omega
    exact ((R.rhoSeq_strictMono ((K ∘ sub₀) q)).monotone hle).trans (hM _)
  obtain ⟨sub, ρ, φ, ψ, hsub, _, hρ_fin, hφ, hφ_case, hψ, hψ_case, hmass⟩ :=
    R.exists_subseq_decoupe_fin 3 idx hK₀ hB
  have hρ_eq : ∀ r : Fin 3, ρ r = ρStar := fun r ↦ by
    fin_cases r
    · exact tendsto_nhds_unique (hρ_fin 0) (hρ_pred.comp hsub.tendsto_atTop)
    · exact tendsto_nhds_unique (hρ_fin 1) (hρ_mid.comp hsub.tendsto_atTop)
    · exact tendsto_nhds_unique (hρ_fin 2) (hρ_succ.comp hsub.tendsto_atTop)
  obtain ⟨k₀, hk₀⟩ := R.mem_setS1.mp hmem.1
  obtain ⟨m₀, hm₀⟩ := R.mem_setS2.mp hmem.2
  refine R.not_exists_orthonormal_pairs_in_finite_span (n₂ := 1) (n₁ := 1) (m := 3)
    (by omega) (fun _ ↦ m₀) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ k₀) (fun _ _ _ ↦ Subsingleton.elim _ _) φ ψ ?_ ?_ hmass ?_
  · intro r; rcases hφ_case r with h0 | ⟨hdom, heig, _⟩
    · exact Or.inl h0
    · have heig' : R.opM0 ⟨φ r, hdom⟩ = (-((m₀ : ℝ) * R.rate2) : ℂ) • φ r := by
        rwa [hρ_eq r, ← hm₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
      obtain ⟨c, hc⟩ := R.eq_smul_normEigenvectorM0_of_opM0_eq heig'
      exact Or.inr ⟨0, c, hc⟩
  · intro r; rcases hψ_case r with h0 | ⟨hdom, heig, _⟩
    · exact Or.inl h0
    · have heig' : R.opHO ⟨ψ r, hdom⟩ = (-((k₀ : ℝ) * R.rate1) : ℂ) • ψ r := by
        rwa [hρ_eq r, ← hk₀, Complex.ofReal_mul, Complex.ofReal_natCast] at heig
      obtain ⟨c, hc⟩ := R.eq_smul_hoEigenfunLp_of_opHO_eq heig'
      exact Or.inr ⟨0, c, hc⟩
  · intro r s hrs
    have hidx_ne : idx r ≠ idx s := by
      fin_cases r <;> fin_cases s <;> simp [idx] at hrs ⊢ <;> omega
    exact R.inner_add_inner_eq_zero_of_decoupe hidx_ne (hK₀.comp hsub.tendsto_atTop)
      (hρ_fin r) (hρ_fin s) (hφ r) (hφ s) (hψ r) (hψ s)

end Prsquelafin

/-! ### 3. Theorem `\label{main-theorem}` (Pointwise Spectral Convergence) -/

section MainTheorem

private lemma tendsto_of_bdd_of_subseq_eq {f : ℕ+ → ℝ} {M L : ℝ}
    (hf0 : ∀ K : ℕ+, 0 ≤ f K) (hfM : ∀ K : ℕ+, f K ≤ M)
    (huniq : ∀ (K : ℕ → ℕ+) (y : ℝ), StrictMono K →
      Tendsto (fun p ↦ f (K p)) atTop (𝓝 y) → y = L) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hntend
  rw [Metric.tendsto_atTop] at hntend; push Not at hntend
  obtain ⟨ε, hε, hfreq⟩ := hntend
  let K₁ : ℕ → ℕ+ := Nat.rec (hfreq 1).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hK₁_mono : StrictMono K₁ := strictMono_nat_of_lt_succ fun p ↦
    lt_of_lt_of_le (PNat.lt_add_right (K₁ p) 1) (hfreq (K₁ p + 1)).choose_spec.1
  have hK₁_far : ∀ p : ℕ, ε ≤ |f (K₁ p) - L| := fun p ↦ by
    have h : ε ≤ dist (f (K₁ p)) L := by
      cases p with
      | zero => exact (hfreq 1).choose_spec.2
      | succ q => exact (hfreq (K₁ q + 1)).choose_spec.2
    rwa [Real.dist_eq] at h
  obtain ⟨y, _, sub, hsub, hy⟩ := isCompact_Icc.tendsto_subseq
    (fun p ↦ ⟨hf0 (K₁ p), hfM (K₁ p)⟩ : ∀ p, f (K₁ p) ∈ Set.Icc (0 : ℝ) M)
  have hy_eq : y = L := huniq (K₁ ∘ sub) y (hK₁_mono.comp hsub) hy
  have hdist0 : Tendsto (fun ℓ ↦ |f (K₁ (sub ℓ)) - L|) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (hy_eq ▸ hy)).congr fun _ ↦ Real.norm_eq_abs _
  obtain ⟨ℓ, hℓ⟩ := (hdist0.eventually (Iio_mem_nhds hε)).exists
  linarith [hK₁_far (sub ℓ)]

/-- **Theorem `\label{main-theorem}` (Section 1.2, lines 386–392; proof Section 3.3,
lines 829–858):** for every fixed $j \in \mathbb{N}$, the $j$-th discrete eigenvalue satisfies
$\lim_{K \to +\infty} \rho_j^{(K)} = \eta_j$. -/
theorem tendsto_rhoSeq_etaSeq (j : ℕ) :
    Tendsto (fun K : ℕ+ ↦ R.rhoSeq K j) atTop (𝓝 (R.etaSeq j)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [R.etaSeq_zero]; exact R.tendsto_rhoSeq_zero
    | succ m =>
      obtain ⟨M, hM⟩ := R.bddAbove_rhoSeq (m + 1)
      refine tendsto_of_bdd_of_subseq_eq (fun K ↦ (R.rhoSeq_pos K (m + 1)).le) hM ?_
      intro K ηStar hK_mono hη
      have hK : Tendsto K atTop atTop := tendsto_strictMono_pnat_atTopS hK_mono
      have hρm : Tendsto (fun p ↦ R.rhoSeq (K p) m) atTop (𝓝 (R.etaSeq m)) :=
        (ih m (Nat.lt_succ_self m)).comp hK
      have hη_mem : ηStar ∈ R.setS1 ∪ R.setS2 :=
        R.mem_union_of_tendsto_rhoSeq (m + 1) hK hη
      have hη_ge : R.etaSeq m ≤ ηStar :=
        le_of_tendsto_of_tendsto hρm hη (Eventually.of_forall fun p ↦
          (R.rhoSeq_strictMono (K p) (Nat.lt_succ_self m)).le)
      have hη_le : ηStar ≤ R.nextInUnion (R.etaSeq m) := by
        by_contra hgt; push Not at hgt
        let y : ℝ := R.nextInUnion (R.etaSeq m)
        have hy_gt : R.etaSeq m < y := R.lt_nextInUnion
        obtain ⟨idx, hidx⟩ := R.exists_rhoSeq_tendsto_of_mem_union (R.nextInUnion_mem (R.etaSeq m))
        let ε : ℝ := min (y - R.etaSeq m) (ηStar - y) / 2
        have hε : 0 < ε := by positivity
        have hev :=
          (hρm.eventually (Iio_mem_nhds (by linarith : R.etaSeq m < R.etaSeq m + ε))).and <|
            ((hidx.comp hK).eventually (Ioo_mem_nhds (by linarith : y - ε < y)
              (by linarith : y < y + ε))).and
            (hη.eventually (Ioi_mem_nhds (by linarith : ηStar - ε < ηStar)))
        obtain ⟨p, hp1, ⟨hp2l, hp2u⟩, hp3⟩ := hev.exists
        have hε1 : ε ≤ (y - R.etaSeq m) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hε2 : ε ≤ (ηStar - y) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        dsimp only [Function.comp_apply] at hp2l hp2u
        have hi1 : m < idx (K p) := (R.rhoSeq_strictMono (K p)).lt_iff_lt.mp (by linarith)
        have hi2 : idx (K p) < m + 1 := (R.rhoSeq_strictMono (K p)).lt_iff_lt.mp (by linarith)
        omega
      have htwo : ηStar = R.etaSeq m ∨ ηStar = R.nextInUnion (R.etaSeq m) := by
        rcases eq_or_lt_of_le hη_ge with hEq | hLt
        · exact Or.inl hEq.symm
        · exact Or.inr (le_antisymm hη_le (R.nextInUnion_le_of_lt (R.etaSeq_nonneg m) hη_mem hLt))
      classical
      rw [R.etaSeq_succ m]
      by_cases hinter : R.etaSeq m ∈ R.setS1 ∩ R.setS2
      · have hm_pos : 0 < m := R.prsquelafin_inter_pos_index hK hρm hinter
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hρk : Tendsto (fun p ↦ R.rhoSeq (K p) k) atTop (𝓝 (R.etaSeq k)) :=
          (ih k (by omega)).comp hK
        rcases eq_or_lt_of_le (R.etaSeq_monotone (Nat.le_succ k)) with hk_eq | hk_lt
        · have hnot_lt : ¬ (R.etaSeq k < R.etaSeq (k + 1)) := by linarith
          simp only [hinter, hnot_lt, and_false, ↓reduceIte]
          refine htwo.resolve_left fun hEq ↦ ?_
          obtain ⟨δ, hδ, hmax⟩ := R.prsquelafin_inter_madmax (k + 1) hK hρm hinter
          have h1 : Tendsto (fun p ↦ |R.rhoSeq (K p) (k + 1 + 1) - R.etaSeq (k + 1)|) atTop (𝓝 0) :=
            (tendsto_iff_norm_sub_tendsto_zero.mp (hEq ▸ hη)).congr fun _ ↦ Real.norm_eq_abs _
          have h2 : Tendsto (fun p ↦ |R.rhoSeq (K p) k - R.etaSeq (k + 1)|) atTop (𝓝 0) :=
            (tendsto_iff_norm_sub_tendsto_zero.mp (hk_eq ▸ hρk)).congr fun _ ↦ Real.norm_eq_abs _
          obtain ⟨p, hmax_p, hp1, hp2⟩ := (hmax.and
            ((h1.eventually (Iio_mem_nhds hδ)).and (h2.eventually (Iio_mem_nhds hδ)))).exists
          rw [show k + 1 - 1 = k by omega] at hmax_p
          linarith [max_lt hp1 hp2]
        · simp only [hinter, hk_lt, and_self, ↓reduceIte]
          refine htwo.resolve_right fun hEq ↦ ?_
          have hgap1 : 0 < R.etaSeq (k + 1) - R.etaSeq k := sub_pos.mpr hk_lt
          have hgap2 : 0 < ηStar - R.etaSeq (k + 1) := by
            rw [hEq]; exact sub_pos.mpr R.lt_nextInUnion
          let δ : ℝ := min (R.etaSeq (k + 1) - R.etaSeq k) (ηStar - R.etaSeq (k + 1)) / 2
          have hδ : 0 < δ := by positivity
          have hev1 : ∀ᶠ p in atTop, δ ≤ |R.rhoSeq (K p) (k + 1 + 1) - R.etaSeq (k + 1)| := by
            filter_upwards [hη.eventually (Ioi_mem_nhds (by
              have : δ ≤ (ηStar - R.etaSeq (k + 1)) / 2 :=
                div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
              linarith : R.etaSeq (k + 1) + δ < ηStar))] with p hp
            rw [abs_of_pos (by linarith)]; linarith
          have hev2 : ∀ᶠ p in atTop, δ ≤ |R.rhoSeq (K p) k - R.etaSeq (k + 1)| := by
            filter_upwards [hρk.eventually (Iio_mem_nhds (by
              have : δ ≤ (R.etaSeq (k + 1) - R.etaSeq k) / 2 :=
                div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
              linarith : R.etaSeq k < R.etaSeq (k + 1) - δ))] with p hp
            rw [abs_of_neg (by linarith)]; linarith
          obtain ⟨p, hlt, hp1, hp2⟩ :=
            ((R.prsquelafin_inter_madmin (k + 1) hK hρm hinter δ hδ).and_eventually
              (hev1.and hev2)).exists
          rw [show k + 1 - 1 = k by omega] at hlt
          linarith [le_min hp1 hp2]
      · simp only [hinter, false_and, ↓reduceIte]
        have hsymm : R.etaSeq m ∈ symmDiff R.setS1 R.setS2 :=
          (R.etaSeq_mem m).elim (fun h1 ↦ Or.inl ⟨h1, fun h2 ↦ hinter ⟨h1, h2⟩⟩)
            (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ hinter ⟨h1, h2⟩⟩)
        refine htwo.resolve_left fun hEq ↦ ?_
        obtain ⟨δ, hδ, hsep⟩ := R.prsquelafin_symmDiff_sep_succ m hK hρm hsymm
        have h0 : Tendsto (fun p ↦ |R.rhoSeq (K p) (m + 1) - R.etaSeq m|) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp (hEq ▸ hη)).congr fun _ ↦ Real.norm_eq_abs _
        obtain ⟨p, hp1, hp2⟩ := (hsep.and (h0.eventually (Iio_mem_nhds hδ))).exists
        linarith

/-- Explicit operator-spectrum formulation of **Theorem `\label{main-theorem}`** (Section 1.2,
line 388): for every $j \in \mathbb{N}$, $-\rho_j^{(K)} \in \sigma(L_K)$ for all $K \ge 1$ and
$-\rho_j^{(K)} \to -\eta_j$ as $K \to +\infty$. -/
theorem tendsto_opLK_eigenvalue (j : ℕ) :
    (∀ K : ℕ+, (-(R.rhoSeq K j) : ℂ) ∈ (R.opLK K).spectrum) ∧
    Tendsto (fun K : ℕ+ ↦ (-(R.rhoSeq K j) : ℂ)) atTop (𝓝 (-(R.etaSeq j) : ℂ)) := by
  refine ⟨fun K ↦ ?_, ?_⟩
  · rw [R.opLK_spectrum_eq_range K]; exact ⟨j, rfl⟩
  · have h := (Complex.continuous_ofReal.tendsto _).comp (R.tendsto_rhoSeq_etaSeq j).neg
    simpa only [Function.comp_def, Complex.ofReal_neg] using h

end MainTheorem

/-! ### 4. Corollary `\label{trou}` (Spectral Gap Convergence) -/

section SpectralGap

/-- **Corollary `\label{trou}` (Section 1.2, lines 395–400)** in terms of `R.rate2` and
`R.rate1`: $\rho_1^{(K)} - \rho_0^{(K)} \to \min(b'(0) - d'(0), d'(x_*) - b'(x_*))$. -/
theorem tendsto_spectralGap_eq_min_rates :
    Tendsto (fun K : ℕ+ ↦ R.rhoSeq K 1 - R.rhoSeq K 0) atTop (𝓝 (min R.rate2 R.rate1)) := by
  have h := (R.tendsto_rhoSeq_etaSeq 1).sub (R.tendsto_rhoSeq_etaSeq 0)
  simpa only [R.etaSeq_one, R.etaSeq_zero, sub_zero, min_comm] using h

/-- **Corollary `\label{trou}` (Section 1.2, lines 395–400):** the spectral gap
$\rho_1^{(K)} - \rho_0^{(K)}$ converges to $\min\{b'(0) - d'(0),\, d'(x_*) - b'(x_*)\}$. -/
theorem tendsto_spectralGap :
    Tendsto (fun K : ℕ+ ↦ R.rhoSeq K 1 - R.rhoSeq K 0) atTop
      (𝓝 (min (derivWithin R.b (Set.Ici 0) 0 - derivWithin R.d (Set.Ici 0) 0)
        (deriv R.d R.xStar - deriv R.b R.xStar))) := by
  simpa only [R.rate2_def, R.rate1_def] using R.tendsto_spectralGap_eq_min_rates

end SpectralGap

end BirthDeathRates

/-! ### 5. Concrete Model Applications (Section 1.2, line 403) -/

section ConcreteModels

/-- In the logistic birth-and-death model ($b(x) = \lambda x$, $d(x) = x(\mu + x)$ with
$0 < \mu < \lambda$), the spectral gap converges to $\lambda - \mu$. -/
theorem logisticRates_tendsto_spectralGap {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    Tendsto (fun K : ℕ+ ↦
        (logisticRates hμ hlam).rhoSeq K 1 - (logisticRates hμ hlam).rhoSeq K 0)
      atTop (𝓝 (lam - μ)) := by
  simpa only [logisticRates_rate2, logisticRates_rate1, min_self] using
    (logisticRates hμ hlam).tendsto_spectralGap_eq_min_rates

private lemma logisticRates_nextInUnion_mul {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) (m : ℕ) :
    (logisticRates hμ hlam).nextInUnion ((m : ℝ) * (lam - μ)) = ((m : ℝ) + 1) * (lam - μ) := by
  have hpos : 0 < lam - μ := sub_pos.mpr hlam
  rw [BirthDeathRates.nextInUnion_def, logisticRates_rate1, logisticRates_rate2, min_self,
    mul_div_cancel_right₀ _ hpos.ne', Nat.floor_natCast]
  push_cast; rfl

private lemma logisticRates_mem_inter {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam)
    {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) * (lam - μ)) ∈ (logisticRates hμ hlam).setS1 ∩ (logisticRates hμ hlam).setS2 :=
  ⟨(BirthDeathRates.mem_setS1 _).mpr ⟨m, by rw [logisticRates_rate1]⟩,
   (BirthDeathRates.mem_setS2 _).mpr ⟨⟨m, hm⟩, by rw [logisticRates_rate2]; rfl⟩⟩

/-- In the logistic birth-and-death model ($0 < \mu < \lambda$), every positive limiting eigenvalue
$(k + 1)(\lambda - \mu)$ occurs as an asymptotic double eigenvalue (Section 1.2, line 403). -/
theorem logisticRates_etaSeq_double {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) (k : ℕ) :
    (logisticRates hμ hlam).etaSeq (2 * k + 1) = (k + 1 : ℝ) * (lam - μ) ∧
    (logisticRates hμ hlam).etaSeq (2 * k + 2) = (k + 1 : ℝ) * (lam - μ) := by
  classical
  have hpos : 0 < lam - μ := sub_pos.mpr hlam
  induction k with
  | zero =>
    have h1 : (logisticRates hμ hlam).etaSeq 1 = (0 + 1 : ℝ) * (lam - μ) := by
      rw [BirthDeathRates.etaSeq_one, logisticRates_rate1, logisticRates_rate2, min_self]; ring
    refine ⟨by simpa only [mul_zero, zero_add, Nat.cast_zero] using h1, ?_⟩
    change (logisticRates hμ hlam).etaSeq (1 + 1) = _
    rw [(logisticRates hμ hlam).etaSeq_succ 1]
    have hmem1 : (logisticRates hμ hlam).etaSeq 1 ∈
        (logisticRates hμ hlam).setS1 ∩ (logisticRates hμ hlam).setS2 := by
      simpa only [h1, Nat.cast_one, zero_add] using logisticRates_mem_inter hμ hlam Nat.one_pos
    have hlt : (logisticRates hμ hlam).etaSeq 0 < (logisticRates hμ hlam).etaSeq 1 := by
      rw [BirthDeathRates.etaSeq_zero, h1]; linarith
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem1, hlt⟩ h, h1, Nat.cast_zero]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hodd : (logisticRates hμ hlam).etaSeq (2 * (k + 1) + 1) =
        ((k + 1 : ℕ) + 1 : ℝ) * (lam - μ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
        (logisticRates hμ hlam).etaSeq_succ (2 * k + 2)]
      have hnot_lt : ¬ ((logisticRates hμ hlam).etaSeq (2 * k + 1) <
          (logisticRates hμ hlam).etaSeq (2 * k + 2)) := by rw [ih1, ih2]; exact lt_irrefl _
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot_lt, ih2,
        show ((k : ℝ) + 1) * (lam - μ) = (((k + 1 : ℕ) : ℝ) * (lam - μ)) by push_cast; rfl,
        logisticRates_nextInUnion_mul hμ hlam (k + 1)]
    refine ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hodd, ?_⟩
    rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega,
      (logisticRates hμ hlam).etaSeq_succ (2 * (k + 1) + 1)]
    have hmem : (logisticRates hμ hlam).etaSeq (2 * (k + 1) + 1) ∈
        (logisticRates hμ hlam).setS1 ∩ (logisticRates hμ hlam).setS2 := by
      rw [hodd, show (((k + 1 : ℕ) + 1 : ℝ) * (lam - μ)) = (((k + 2 : ℕ) : ℝ) * (lam - μ)) by
        push_cast; ring]
      exact logisticRates_mem_inter hμ hlam (Nat.succ_pos _)
    have hlt : (logisticRates hμ hlam).etaSeq (2 * (k + 1)) <
        (logisticRates hμ hlam).etaSeq (2 * (k + 1) + 1) := by
      rw [hodd, show 2 * (k + 1) = 2 * k + 2 by omega, ih2]; push_cast; nlinarith
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem, hlt⟩ h, hodd, Nat.cast_add, Nat.cast_one]

/-- In the cubic-death model ($b(x) = \lambda x$, $d(x) = x(\mu + x^2)$ with $0 < \mu < \lambda$),
where $b'(0) - d'(0) = \lambda - \mu < 2(\lambda - \mu) = d'(x_*) - b'(x_*)$, the spectral gap
converges to $\lambda - \mu$. -/
theorem cubicRates_tendsto_spectralGap {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    Tendsto (fun K : ℕ+ ↦
        (cubicRates hμ hlam).rhoSeq K 1 - (cubicRates hμ hlam).rhoSeq K 0)
      atTop (𝓝 (lam - μ)) := by
  have hpos : 0 < lam - μ := sub_pos.mpr hlam
  have hmin : min (lam - μ) (2 * (lam - μ)) = lam - μ := min_eq_left (by linarith)
  simpa only [cubicRates_rate2, cubicRates_rate1, hmin] using
    (cubicRates hμ hlam).tendsto_spectralGap_eq_min_rates

end ConcreteModels

end Papers.arxiv_2204_10748

end
