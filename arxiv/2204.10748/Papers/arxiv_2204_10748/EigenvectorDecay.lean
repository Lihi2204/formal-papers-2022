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
public import Papers.arxiv_2204_10748.DiscreteDirichlet
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.MaximumPrinciple

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail Exponential Decay and Eventual Sign Constancy of Eigenvectors

This module formalizes the cut-off indices and Theorem `thm-eig` from Section 4 (lines 876–976) of
Chazottes–Collet–Méléard (`arXiv:2204.10748`):

* Cut-off indices `BirthDeathRates.nLeft` ($n_\ell(K) = \lfloor (\log K)^2 \rfloor$) and
  `BirthDeathRates.nRight` ($n_r(K) = \lfloor K x_* - K^{2/3} \log K \rfloor$) together with their
  asymptotic ordering and scaling limits;
* Tail exponential decay and eventual strict sign constancy of every normalized eigenvector of
  $\mathcal{L}_K$ (`BirthDeathRates.eigenvector_exp_decay_of_real`,
  `BirthDeathRates.eigenvector_exp_decay_and_const_sign`,
  `BirthDeathRates.eigenvector_exp_decay_all`, `BirthDeathRates.phiVec_exp_decay`,
  `BirthDeathRates.phiVec_exp_decay_and_const_sign`).

The uniform middle-zone decay bound (Proposition `strucvp`, lines 890–930) is proved in
`Papers.«arxiv-2204.10748».MiddleZoneDecay`.

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.nLeft`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.nRight`: cut-off indices separating the branching,
  forbidden middle, and harmonic zones.
* `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_nLeft_atTop`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eventually_nLeft_lt_nRight`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eventually_nRight_ge_third`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_nLeft_div_K`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eventually_nLeft_div_K_lt`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eventually_nRight_div_K_tendsto`: asymptotic bounds
  and scaling limits for `nLeft` and `nRight`.
* `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvector_eq_zero_of_apply_eq_zero_of_succ`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_tail_dominance_and_ratio_le_half`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvector_exp_decay_of_real`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvector_exp_decay_and_const_sign`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvector_exp_decay_all`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.phiVec_exp_decay`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.phiVec_exp_decay_and_const_sign`: tail geometric decay
  $O(2^{-n})$ and eventual nonvanishing / constant sign of eigenvectors.

## Source correspondence

* Section 4 (line 885): `BirthDeathRates.nLeft`, `BirthDeathRates.nRight`, and asymptotic bounds.
* Section 4, Theorem `thm-eig` (lines 932–975):
  `BirthDeathRates.eigenvector_exp_decay_of_real`,
  `BirthDeathRates.eigenvector_exp_decay_and_const_sign`,
  `BirthDeathRates.eigenvector_exp_decay_all`, `BirthDeathRates.phiVec_exp_decay`,
  `BirthDeathRates.phiVec_exp_decay_and_const_sign`.

## Formalization notes

None (the routine typographic slips $+\rho$ and $\mu_{n+1}$ in the intermediate proof display of
Theorem `thm-eig`, line 948, are resolved directly from the exact eigenvalue equation without
affecting the theorem statement).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal LinearPMap

namespace Papers.arxiv_2204_10748

section LocalHelpers

private lemma tendsto_pnat_coe_real : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⟨Nat.ceil (max b 1), by positivity⟩, fun K hK ↦ ?_⟩
  have h1 : (Nat.ceil (max b 1) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact (le_max_left b 1).trans ((Nat.le_ceil _).trans h1)

private lemma tendsto_log_div_rpow_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ p) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero

private lemma tendsto_log_sq_div_self :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  have h := (tendsto_log_div_rpow_pos (p := (1 / 2 : ℝ)) (by norm_num)).pow 2
  rw [zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]
  norm_num

private lemma tendsto_rpow_two_thirds_mul_log_div :
    Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3) * Real.log x / x) atTop (𝓝 0) := by
  refine (tendsto_log_div_rpow_pos (p := (1 / 3 : ℝ)) (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  have hx13 : x ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hx.ne', hx13]
  rw [mul_assoc, mul_comm (x ^ ((1 : ℝ) / 3)), hpow]

private lemma tendsto_rpow_two_thirds_mul_log_atTop :
    Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3) * Real.log x) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 3)).atTop_mul_atTop₀ Real.tendsto_log_atTop

private lemma tendsto_nat_floor_atTop {f : ℕ+ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun K : ℕ+ ↦ Nat.floor (f K)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf ⊢
  intro N
  obtain ⟨K₀, hK₀⟩ := hf (N : ℝ)
  exact ⟨K₀, fun K hK ↦ Nat.le_floor (hK₀ K hK)⟩

private lemma pnat_coe_l2_le_norm (v : l2Seq) (n : ℕ+) : ‖v n‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by norm_num) v n

private lemma tendsto_l2Seq_norm_zero (v : l2Seq) :
    Tendsto (fun k : ℕ ↦ ‖v ⟨k + 1, Nat.succ_pos k⟩‖) atTop (𝓝 0) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun n : ℕ+ ↦ ‖v n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff h2).mp (lp.memℓp v)
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ by simp
      right_inv := fun n ↦ PNat.eq (by
        change ((n : ℕ) - 1) + 1 = (n : ℕ)
        exact Nat.sub_add_cancel n.pos) }
  have hnat : Summable (fun k : ℕ ↦ ‖v ⟨k + 1, Nat.succ_pos k⟩‖ ^ 2) :=
    (e.summable_iff (f := fun n : ℕ+ ↦ ‖v n‖ ^ 2)).mpr hsum
  have hsq : Tendsto (fun k : ℕ ↦ ‖v ⟨k + 1, Nat.succ_pos k⟩‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hnat.tendsto_cofinite_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private def mkPNat (k : ℕ) (hk : 0 < k) : ℕ+ := ⟨k, hk⟩

private lemma pnat_sub_one_valE {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  simp [PNat.sub_coe, hn]

private lemma pnat_sub_one_add_oneE {n : ℕ+} (hn : 1 < n) : (n - 1) + 1 = n := by
  apply PNat.eq
  rw [PNat.add_coe, pnat_sub_one_valE hn]
  have h1 : 1 < (n : ℕ) := hn
  change ((n : ℕ) - 1) + 1 = (n : ℕ)
  omega

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 1. Cut-off Indices `nLeft` and `nRight` -/

section CutoffIndices

/-- Left cut-off index $n_\ell(K) = \lfloor (\log K)^2 \rfloor$ (Section 4, line 885). -/
def nLeft (K : ℕ+) : ℕ := Nat.floor ((Real.log (K : ℝ)) ^ 2)

lemma nLeft_def (K : ℕ+) : nLeft K = Nat.floor ((Real.log (K : ℝ)) ^ 2) := by rfl

/-- Right cut-off index $n_r(K) = \lfloor K x_* - K^{2/3} \log K \rfloor$
(Section 4, line 885). -/
def nRight (K : ℕ+) : ℕ :=
  Nat.floor ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ))

lemma nRight_def (K : ℕ+) :
    R.nRight K = Nat.floor ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ)) := by
  rfl

/-- The left cut-off index $n_\ell(K)$ diverges to $+\infty$ as $K \to \infty$. -/
theorem tendsto_nLeft_atTop : Tendsto nLeft atTop atTop := by
  refine tendsto_nat_floor_atTop ?_
  have hlog : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_pnat_coe_real
  simpa only [sq] using hlog.atTop_mul_atTop₀ hlog

/-- The rescaled left cut-off $n_\ell(K) / K$ converges to $0$ as $K \to \infty$. -/
theorem tendsto_nLeft_div_K :
    Tendsto (fun K : ℕ+ ↦ (nLeft K : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun K : ℕ+ ↦ (Real.log (K : ℝ)) ^ 2 / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_log_sq_div_self.comp tendsto_pnat_coe_real
  refine squeeze_zero (fun K ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun K ↦ ?_)
    hupper
  exact div_le_div_of_nonneg_right (Nat.floor_le (sq_nonneg _)) (Nat.cast_nonneg _)

/-- For every $\varepsilon > 0$, eventually $n_\ell(K) / K < \varepsilon$. -/
theorem eventually_nLeft_div_K_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ+ in atTop, (nLeft K : ℝ) / (K : ℝ) < ε :=
  tendsto_nLeft_div_K.eventually (Iio_mem_nhds hε)

/-- The rescaled right cut-off $n_r(K) / K$ converges to $x_*$ as $K \to \infty$. -/
theorem eventually_nRight_div_K_tendsto :
    Tendsto (fun K : ℕ+ ↦ (R.nRight K : ℝ) / (K : ℝ)) atTop (𝓝 R.xStar) := by
  have hterm : Tendsto (fun K : ℕ+ ↦ (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ))
      atTop (𝓝 0) :=
    tendsto_rpow_two_thirds_mul_log_div.comp tendsto_pnat_coe_real
  have hinv : Tendsto (fun K : ℕ+ ↦ ((K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real
  have hhi : Tendsto (fun K : ℕ+ ↦ R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ))
      atTop (𝓝 R.xStar) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hterm
  have hlo : Tendsto (fun K : ℕ+ ↦
      R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ) - ((K : ℝ))⁻¹)
      atTop (𝓝 R.xStar) := by
    simpa only [sub_zero] using hhi.sub hinv
  have hpos_arg : ∀ᶠ K : ℕ+ in atTop,
      0 ≤ (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) := by
    filter_upwards [hterm.eventually (Iio_mem_nhds R.xStar_pos)] with K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hlt := (div_lt_iff₀ hKpos).mp hK
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hpos_arg] with K _
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hfl :=
      Nat.sub_one_lt_floor ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ))
    have h1 : ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) - 1) / (K : ℝ) ≤
        (R.nRight K : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right hfl.le hKpos.le
    have hrew : ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) - 1) / (K : ℝ) =
        R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ) - ((K : ℝ))⁻¹ := by
      field_simp [hKpos.ne']
    exact hrew ▸ h1
  · filter_upwards [hpos_arg] with K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hfl : (R.nRight K : ℝ) ≤
        (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) :=
      Nat.floor_le hK
    have h1 := div_le_div_of_nonneg_right hfl hKpos.le
    have hrew : ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ)) / (K : ℝ) =
        R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ) := by
      field_simp [hKpos.ne']
    exact hrew ▸ h1

/-- Eventually $4 \le n_\ell(K) < n_r(K) < \lfloor K x_* \rfloor$. -/
theorem eventually_nLeft_lt_nRight :
    ∀ᶠ K : ℕ+ in atTop,
      4 ≤ nLeft K ∧ nLeft K < R.nRight K ∧ R.nRight K < Nat.floor ((K : ℝ) * R.xStar) := by
  have h1 : ∀ᶠ K : ℕ+ in atTop, 4 ≤ nLeft K :=
    tendsto_nLeft_atTop.eventually (eventually_ge_atTop 4)
  have h2 : ∀ᶠ K : ℕ+ in atTop, (nLeft K : ℝ) / (K : ℝ) < R.xStar / 2 :=
    eventually_nLeft_div_K_lt (half_pos R.xStar_pos)
  have h3 : ∀ᶠ K : ℕ+ in atTop, R.xStar / 2 < (R.nRight K : ℝ) / (K : ℝ) :=
    R.eventually_nRight_div_K_tendsto.eventually (Ioi_mem_nhds (half_lt_self R.xStar_pos))
  have h4 : ∀ᶠ K : ℕ+ in atTop,
      2 ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) :=
    (tendsto_rpow_two_thirds_mul_log_atTop.comp tendsto_pnat_coe_real).eventually
      (eventually_ge_atTop 2)
  have h5 : ∀ᶠ K : ℕ+ in atTop,
      0 ≤ (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) := by
    have hterm := tendsto_rpow_two_thirds_mul_log_div.comp tendsto_pnat_coe_real
    filter_upwards [hterm.eventually (Iio_mem_nhds R.xStar_pos)] with K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    linarith [(div_lt_iff₀ hKpos).mp hK]
  filter_upwards [h1, h2, h3, h4, h5] with K hK1 hK2 hK3 hK4 hK5
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hlt1 : nLeft K < R.nRight K := by
    have hreal : (nLeft K : ℝ) < (R.nRight K : ℝ) := by
      have hdiv : (nLeft K : ℝ) / (K : ℝ) < (R.nRight K : ℝ) / (K : ℝ) := hK2.trans hK3
      exact (div_lt_div_iff_of_pos_right hKpos).mp hdiv
    exact_mod_cast hreal
  have hlt2 : R.nRight K < Nat.floor ((K : ℝ) * R.xStar) := by
    have hfl : (R.nRight K : ℝ) + 1 ≤ (K : ℝ) * R.xStar := by
      have hle := Nat.floor_le hK5
      change (R.nRight K : ℝ) ≤ _ at hle
      linarith
    have hnat : R.nRight K + 1 ≤ Nat.floor ((K : ℝ) * R.xStar) :=
      Nat.le_floor (by exact_mod_cast hfl)
    omega
  exact ⟨hK1, hlt1, hlt2⟩

/-- Eventually $\lfloor K x_* / 3 \rfloor \le n_r(K)$. -/
theorem eventually_nRight_ge_third :
    ∀ᶠ K : ℕ+ in atTop, Nat.floor ((K : ℝ) * R.xStar / 3) ≤ R.nRight K := by
  have hterm : Tendsto (fun K : ℕ+ ↦ (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ))
      atTop (𝓝 0) :=
    tendsto_rpow_two_thirds_mul_log_div.comp tendsto_pnat_coe_real
  filter_upwards [hterm.eventually (Iio_mem_nhds (by linarith [R.xStar_pos] : 0 < R.xStar / 2))]
    with K hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hlt := (div_lt_iff₀ hKpos).mp hK
  refine Nat.floor_mono ?_
  linarith [mul_pos hKpos R.xStar_pos]

end CutoffIndices

/-! ### 2. Tail Exponential Decay and Eventual Sign Constancy (Theorem `thm-eig`) -/

section TailExponentialDecay

/-- Any eigenvector of `R.calLK K` vanishing at two consecutive sites `n` and `n + 1` vanishes
identically, by backward propagation of the second-order Jacobi recurrence. -/
theorem eigenvector_eq_zero_of_apply_eq_zero_of_succ (K : ℕ+) {μ : ℂ}
    {φ : (R.calLK K).domain} (hφ : R.calLK K φ = μ • (φ : l2Seq))
    {n : ℕ+} (hn : (φ : l2Seq) n = 0) (hn1 : (φ : l2Seq) (n + 1) = 0) :
    (φ : l2Seq) = 0 := by
  have hpt : ∀ m : ℕ+, R.formalLK K (fun j ↦ (φ : l2Seq) j) m = μ * (φ : l2Seq) m := fun m ↦ by
    have hm := congrArg (fun u : l2Seq ↦ u m) hφ
    simpa only [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hm
  have hdown : ∀ k : ℕ, ∀ m : ℕ+, (m : ℕ) = k + 1 →
      (φ : l2Seq) m = 0 → (φ : l2Seq) (m + 1) = 0 → (φ : l2Seq) 1 = 0 := by
    intro k
    induction k with
    | zero =>
      intro m hm hzm _
      have hm1 : m = 1 := PNat.eq hm
      exact hm1 ▸ hzm
    | succ k ih =>
      intro m hm hzm hzm1
      have h1m : (1 : ℕ+) < m := by change 1 < (m : ℕ); omega
      have hstep := hpt m
      rw [R.formalLK_of_one_lt K _ h1m, hzm, hzm1] at hstep
      simp only [mul_zero, zero_add, sub_zero] at hstep
      have hprev : (φ : l2Seq) (m - 1) = 0 :=
        (mul_eq_zero.mp hstep).resolve_left (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K (m - 1)) (R.muRate_pos K m))).ne')
      have hval : ((m - 1 : ℕ+) : ℕ) = k + 1 := by rw [pnat_sub_one_valE h1m]; omega
      exact ih (m - 1) hval hprev (by rwa [pnat_sub_one_add_oneE h1m])
  have h1 : (φ : l2Seq) 1 = 0 :=
    hdown ((n : ℕ) - 1) n (Nat.sub_add_cancel n.pos).symm hn hn1
  exact R.eigenvector_eq_zero_of_apply_one_eq_zero K hφ h1

/-- For any fixed `K : ℕ+` and real shift `ρ`, there exists a threshold `r₀ > 1` beyond which
the effective potential strictly exceeds `ρ` and the tail contraction ratio is at most `1 / 2`. -/
theorem exists_tail_dominance_and_ratio_le_half (K : ℕ+) (ρ : ℝ) :
    ∃ r₀ : ℕ+, 1 < r₀ ∧ ∀ n : ℕ+, r₀ ≤ n →
      ρ < R.potentialV K n ∧
      Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) /
        (R.lambdaRate K n + R.muRate K n - ρ -
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))) ≤ 1 / 2 := by
  obtain ⟨C_d, hCd, hmu_ratio⟩ := R.exists_muRate_succ_le_mul
  let ε : ℝ := min (1 / (16 * C_d)) (1 / 64)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) ε hε
  let d0 : ℝ := derivWithin R.d (Set.Ici 0) 0
  have hd0 : 0 < d0 := R.derivWithin_d_zero_pos
  let N₁ : ℕ :=
    max (max (K : ℕ) 2)
      (max (Nat.ceil (max M 1 * (K : ℝ))) (Nat.ceil (4 * max ρ 0 / d0) + 1))
  let r₀ : ℕ+ := ⟨N₁, by omega⟩
  refine ⟨r₀, ?_, fun n hn ↦ ?_⟩
  · change 1 < N₁; omega
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hmu_pos : 0 < R.muRate K n := R.muRate_pos K n
    have h1n : (1 : ℕ+) < n := lt_of_lt_of_le (show (1 : ℕ+) < r₀ by change 1 < N₁; omega) hn
    have hKn : (K : ℕ) ≤ n := by
      have : (r₀ : ℕ) ≤ (n : ℕ) := hn
      change N₁ ≤ (n : ℕ) at this
      omega
    have hx_ge : max M 1 ≤ (n : ℝ) / K := by
      rw [le_div_iff₀ hKpos]
      have hceil : (Nat.ceil (max M 1 * (K : ℝ)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hn : N₁ ≤ (n : ℕ))
      exact (Nat.le_ceil _).trans hceil
    have hx_pos : 0 < (n : ℝ) / K := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      hx_ge
    have hlam_le : R.lambdaRate K n ≤ ε * R.muRate K n := by
      have hm := hM ((n : ℝ) / K) ((le_max_left M 1).trans hx_ge)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_pos (R.b_pos hx_pos) (R.d_pos hx_pos)).le] at hm
      have hrat : R.lambdaRate K n / R.muRate K n ≤ ε := by
        rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
        exact hm.le
      exact (div_le_iff₀ hmu_pos).mp hrat
    have hsqrt1 : Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) ≤ R.muRate K n / 4 := by
      have hεC : ε * C_d ≤ 1 / 16 := by
        calc ε * C_d ≤ (1 / (16 * C_d)) * C_d :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hCd.le
          _ = 1 / 16 := by field_simp [hCd.ne']
      have hsq : R.lambdaRate K n * R.muRate K (n + 1) ≤ (R.muRate K n / 4) ^ 2 := by
        calc R.lambdaRate K n * R.muRate K (n + 1)
            ≤ (ε * R.muRate K n) * (C_d * R.muRate K n) :=
              mul_le_mul hlam_le (hmu_ratio K n hKn) (R.muRate_pos _ _).le (by positivity)
          _ = (ε * C_d) * R.muRate K n ^ 2 := by ring
          _ ≤ (1 / 16) * R.muRate K n ^ 2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg _)
          _ = (R.muRate K n / 4) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt2 : Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) ≤ R.muRate K n / 8 := by
      have hlam_pred : R.lambdaRate K (n - 1) ≤ R.lambdaRate K n :=
        R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valE h1n]; omega)
      have hsq : R.lambdaRate K (n - 1) * R.muRate K n ≤ (R.muRate K n / 8) ^ 2 := by
        calc R.lambdaRate K (n - 1) * R.muRate K n
            ≤ (ε * R.muRate K n) * R.muRate K n :=
              mul_le_mul_of_nonneg_right (hlam_pred.trans hlam_le) hmu_pos.le
          _ = ε * R.muRate K n ^ 2 := by ring
          _ ≤ (1 / 64) * R.muRate K n ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ = (R.muRate K n / 8) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hρ_lt : ρ < R.muRate K n / 4 := by
      have hceil_lt : 4 * max ρ 0 / d0 < (n : ℝ) := by
        have hnat : Nat.ceil (4 * max ρ 0 / d0) + 1 ≤ (n : ℕ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hn : N₁ ≤ (n : ℕ))
        have hreal : (Nat.ceil (4 * max ρ 0 / d0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith [Nat.le_ceil (4 * max ρ 0 / d0)]
      have hmul : 4 * max ρ 0 < d0 * (n : ℝ) := by
        have h1 := (div_lt_iff₀ hd0).mp hceil_lt
        linarith
      have hmu_ge : d0 * (n : ℝ) ≤ R.muRate K n := R.derivWithin_d_zero_mul_le_muRate K n
      linarith [le_max_left ρ 0]
    refine ⟨?_, ?_⟩
    · rw [R.potentialV_of_one_lt K h1n]
      linarith [R.lambdaRate_pos K n]
    · have hden_pos : 0 < R.lambdaRate K n + R.muRate K n - ρ -
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) := by
        linarith [R.lambdaRate_pos K n]
      rw [div_le_iff₀ hden_pos]
      linarith [R.lambdaRate_pos K n]

private lemma real_eigenvector_tail_pos_decay (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (hnorm : ‖(φ : l2Seq)‖ = 1)
    (heig : R.calLK K φ = (-(ρ : ℂ)) • (φ : l2Seq))
    (hreal : ∀ n : ℕ+, ((φ : l2Seq) n).im = 0)
    {r₀ : ℕ+} (hr₀_gt : 1 < r₀)
    (hr₀ : ∀ n : ℕ+, r₀ ≤ n →
      ρ < R.potentialV K n ∧
      Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) /
        (R.lambdaRate K n + R.muRate K n - ρ -
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))) ≤ 1 / 2)
    (hpos0 : 0 < ((φ : l2Seq) r₀).re) :
    (∀ n : ℕ+, r₀ ≤ n → 0 < ((φ : l2Seq) n).re) ∧
    (∀ n : ℕ+, r₀ ≤ n → ‖(φ : l2Seq) n‖ ≤ (2 : ℝ) ^ (r₀ : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ)) := by
  let u : ℕ → ℝ := fun k ↦ if h : 0 < k then ((φ : l2Seq) (mkPNat k h)).re else 0
  let α : ℕ → ℝ := fun k ↦
    if h : 0 < k then Real.sqrt (R.lambdaRate K (mkPNat k h) * R.muRate K (mkPNat k h + 1)) else 0
  let β : ℕ → ℝ := fun k ↦
    if h : 0 < k then R.lambdaRate K (mkPNat k h) + R.muRate K (mkPNat k h) - ρ else 0
  have hu_eq : ∀ n : ℕ+, u (n : ℕ) = ((φ : l2Seq) n).re := fun n ↦ by
    simp only [u, n.pos, ↓reduceDIte]
    rfl
  have hα_pos : ∀ k : ℕ, 1 ≤ k → 0 < α k := fun k hk ↦ by
    have h0 : 0 < k := by omega
    simp only [α, h0, ↓reduceDIte]
    exact Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _))
  have hα_pred : ∀ (k : ℕ) (hk : 1 < k),
      α (k - 1) =
        Real.sqrt (R.lambdaRate K (mkPNat k (by omega) - 1) *
          R.muRate K (mkPNat k (by omega))) := by
    intro k hk
    have h0 : 0 < k - 1 := by omega
    let nk : ℕ+ := mkPNat k (by omega)
    have h1nk : (1 : ℕ+) < nk := hk
    simp only [α, h0, ↓reduceDIte]
    have h1 : mkPNat (k - 1) h0 = nk - 1 := by
      apply Subtype.ext
      change k - 1 = ((nk - 1 : ℕ+) : ℕ)
      rw [pnat_sub_one_valE h1nk]
      rfl
    have h2 : mkPNat (k - 1) h0 + 1 = nk := by
      apply Subtype.ext
      change (k - 1) + 1 = k
      omega
    rw [h2, h1]
  have hdom : ∀ k : ℕ, (r₀ : ℕ) ≤ k → α k + α (k - 1) < β k := fun k hk ↦ by
    have h1k : 1 < k := lt_of_lt_of_le (hr₀_gt : 1 < (r₀ : ℕ)) hk
    have h0 : 0 < k := by omega
    have hge : r₀ ≤ mkPNat k h0 := hk
    have hV := (hr₀ (mkPNat k h0) hge).1
    rw [R.potentialV_of_one_lt K (show (1 : ℕ+) < mkPNat k h0 from h1k)] at hV
    rw [hα_pred k h1k]
    simp only [α, β, h0, ↓reduceDIte]
    linarith
  have hrec : ∀ k : ℕ, 1 < k → α k * u (k + 1) + α (k - 1) * u (k - 1) - β k * u k = 0 := by
    intro k hk
    have h0 : 0 < k := by omega
    let n : ℕ+ := mkPNat k h0
    have h1n : (1 : ℕ+) < n := hk
    have hpt := congrArg (fun v : l2Seq ↦ (v n).re) heig
    simp only [R.calLK_apply, R.formalLK_of_one_lt K _ h1n, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hpt
    have hsub1 : mkPNat (k - 1) (by omega) = n - 1 := by
      apply Subtype.ext
      change k - 1 = ((n - 1 : ℕ+) : ℕ)
      rw [pnat_sub_one_valE h1n]
      rfl
    have hadd1 : mkPNat (k + 1) (by omega) = n + 1 := by
      apply Subtype.ext
      rfl
    rw [hα_pred k hk]
    simp only [α, β, u, h0, show 0 < k + 1 by omega, show 0 < k - 1 by omega, ↓reduceDIte]
    change Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
        ((φ : l2Seq) (mkPNat (k + 1) (by omega))).re +
      Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) *
        ((φ : l2Seq) (mkPNat (k - 1) (by omega))).re -
      (R.lambdaRate K n + R.muRate K n - ρ) * ((φ : l2Seq) n).re = 0
    rw [hadd1, hsub1]
    linarith
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_l2Seq_norm_zero (φ : l2Seq))
      simp only [u, Nat.succ_pos, ↓reduceDIte, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  have hno_inc : ∀ m : ℕ, (r₀ : ℕ) ≤ m → ¬ (0 < u (m + 1) ∧ u m ≤ u (m + 1)) := by
    intro m hm ⟨hpos_m1, hle_m⟩
    have h1m : 1 < m := lt_of_lt_of_le (hr₀_gt : 1 < (r₀ : ℕ)) hm
    have hmono_ge : ∀ k : ℕ, u (m + 1) ≤ u (m + 1 + k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstrict := strictMonoOn_of_recurrence_nonneg (n₁ := m) (n₂ := m + 1 + k) h1m
          (fun j hj1 _ ↦ hα_pos j (by omega))
          (fun j hj1 _ ↦ hdom j (by omega))
          (fun j hj1 _ ↦ (hrec j (by omega)).ge)
          hpos_m1 hle_m (m + 1 + k) (by omega) le_rfl
        exact ih.trans hstrict.2.le
    have hlim : Tendsto (fun k : ℕ ↦ u (m + 1 + k)) atTop (𝓝 0) :=
      (hu_tend.comp (tendsto_add_atTop_nat (m + 1))).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [add_comm]
    have hle0 : u (m + 1) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hmono_ge)
    exact hpos_m1.not_ge hle0
  have hno_dec_neg : ∀ m : ℕ, (r₀ : ℕ) ≤ m → ¬ (u (m + 1) < 0 ∧ u (m + 1) ≤ u m) := by
    intro m hm ⟨hneg_m1, hle_m⟩
    have h1m : 1 < m := lt_of_lt_of_le (hr₀_gt : 1 < (r₀ : ℕ)) hm
    have hanti_le : ∀ k : ℕ, u (m + 1 + k) ≤ u (m + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstrict := strictAntiOn_of_recurrence_nonpos (n₁ := m) (n₂ := m + 1 + k) h1m
          (fun j hj1 _ ↦ hα_pos j (by omega))
          (fun j hj1 _ ↦ hdom j (by omega))
          (fun j hj1 _ ↦ (hrec j (by omega)).le)
          hneg_m1 hle_m (m + 1 + k) (by omega) le_rfl
        exact hstrict.2.le.trans ih
    have hlim : Tendsto (fun k : ℕ ↦ u (m + 1 + k)) atTop (𝓝 0) :=
      (hu_tend.comp (tendsto_add_atTop_nat (m + 1))).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [add_comm]
    have hge0 : 0 ≤ u (m + 1) :=
      le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hanti_le)
    exact hneg_m1.not_ge hge0
  have hstep_pos : ∀ m : ℕ, (r₀ : ℕ) ≤ m → 0 < u m → 0 < u (m + 1) ∧ u (m + 1) < u m := by
    intro m hm hpm
    have hlt : u (m + 1) < u m := by
      by_contra! hge
      exact hno_inc m hm ⟨hpm.trans_le hge, hge⟩
    refine ⟨?_, hlt⟩
    rcases lt_trichotomy (u (m + 1)) 0 with hneg | hzero | hpos
    · exact absurd ⟨hneg, hlt.le⟩ (hno_dec_neg m hm)
    · have h1m1 : 1 < m + 1 := by have : 1 < (r₀ : ℕ) := hr₀_gt; omega
      have hreq := hrec (m + 1) h1m1
      rw [Nat.add_sub_cancel, hzero, mul_zero, sub_zero] at hreq
      have hα1 : 0 < α (m + 1) := hα_pos (m + 1) (by omega)
      have hα0 : 0 < α m := hα_pos m (by have : 1 < (r₀ : ℕ) := hr₀_gt; omega)
      have hneg2 : u (m + 2) < 0 := by nlinarith
      exact absurd ⟨hneg2, by linarith⟩ (hno_dec_neg (m + 1) (by omega))
    · exact hpos
  have hall_pos : ∀ k : ℕ, 0 < u ((r₀ : ℕ) + k) ∧ u ((r₀ : ℕ) + k + 1) < u ((r₀ : ℕ) + k) := by
    intro k
    induction k with
    | zero =>
      have h0 : 0 < u (r₀ : ℕ) := by rwa [hu_eq r₀]
      exact ⟨h0, (hstep_pos (r₀ : ℕ) le_rfl h0).2⟩
    | succ k ih =>
      have hp := (hstep_pos ((r₀ : ℕ) + k) (by omega) ih.1).1
      exact ⟨hp, (hstep_pos ((r₀ : ℕ) + k + 1) (by omega) hp).2⟩
  have hgeom : ∀ k : ℕ, u ((r₀ : ℕ) + k) ≤ (2 : ℝ)⁻¹ ^ k * u (r₀ : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let m : ℕ := (r₀ : ℕ) + k + 1
      have hm_ge : (r₀ : ℕ) ≤ m := by omega
      have h1m : 1 < m := lt_of_lt_of_le (hr₀_gt : 1 < (r₀ : ℕ)) hm_ge
      have hdec : u (m + 1) ≤ u m := (hall_pos (k + 1)).2.le
      have hle_ratio : u m ≤ α (m - 1) / (β m - α m) * u (m - 1) :=
        le_div_mul_of_antitone_of_add_sub_nonneg
          (hα_pos (m - 1) (by omega)) (hα_pos m (by omega))
          (by linarith [hdom m hm_ge]) hdec
          (by linarith [hrec m h1m])
      have hrat_half : α (m - 1) / (β m - α m) ≤ (2 : ℝ)⁻¹ := by
        have h0 : 0 < m := by omega
        have hrat := (hr₀ (mkPNat m h0) hm_ge).2
        rw [hα_pred m h1m]
        simp only [α, β, h0, ↓reduceDIte]
        simpa only [one_div] using hrat
      have hprev_pos : 0 ≤ u (m - 1) := by
        have : m - 1 = (r₀ : ℕ) + k := by omega
        rw [this]
        exact (hall_pos k).1.le
      have hstep : u m ≤ (2 : ℝ)⁻¹ * u ((r₀ : ℕ) + k) := by
        have hsub : m - 1 = (r₀ : ℕ) + k := by omega
        calc u m ≤ α (m - 1) / (β m - α m) * u (m - 1) := hle_ratio
          _ ≤ (2 : ℝ)⁻¹ * u (m - 1) := mul_le_mul_of_nonneg_right hrat_half hprev_pos
          _ = (2 : ℝ)⁻¹ * u ((r₀ : ℕ) + k) := by rw [hsub]
      calc u ((r₀ : ℕ) + (k + 1)) = u m := rfl
        _ ≤ (2 : ℝ)⁻¹ * u ((r₀ : ℕ) + k) := hstep
        _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ k * u (r₀ : ℕ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (k + 1) * u (r₀ : ℕ) := by rw [pow_succ']; ring
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hsub : (n : ℕ) = (r₀ : ℕ) + ((n : ℕ) - (r₀ : ℕ)) := by
      have : (r₀ : ℕ) ≤ (n : ℕ) := hn; omega
    rw [← hu_eq n, hsub]
    exact (hall_pos ((n : ℕ) - (r₀ : ℕ))).1
  · have hsub : (n : ℕ) = (r₀ : ℕ) + ((n : ℕ) - (r₀ : ℕ)) := by
      have : (r₀ : ℕ) ≤ (n : ℕ) := hn; omega
    have hpos_n : 0 < ((φ : l2Seq) n).re := by
      rw [← hu_eq n, hsub]; exact (hall_pos ((n : ℕ) - (r₀ : ℕ))).1
    have hnorm_n : ‖(φ : l2Seq) n‖ = ((φ : l2Seq) n).re := by
      have hre_eq : (φ : l2Seq) n = (((φ : l2Seq) n).re : ℂ) :=
        Complex.ext (by simp) (by simp [hreal n])
      conv_lhs => rw [hre_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg hpos_n.le]
    have hu0_le : u (r₀ : ℕ) ≤ 1 := by
      rw [hu_eq r₀]
      exact (le_abs_self _).trans
        ((Complex.abs_re_le_norm _).trans ((pnat_coe_l2_le_norm (φ : l2Seq) r₀).trans hnorm.le))
    have hpow_eq : (2 : ℝ) ^ (r₀ : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ) =
        (2 : ℝ)⁻¹ ^ ((n : ℕ) - (r₀ : ℕ)) := by
      conv_lhs => rw [hsub]
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    rw [hnorm_n, ← hu_eq n, hpow_eq]
    calc u (n : ℕ) = u ((r₀ : ℕ) + ((n : ℕ) - (r₀ : ℕ))) := by conv_lhs => rw [hsub]
      _ ≤ (2 : ℝ)⁻¹ ^ ((n : ℕ) - (r₀ : ℕ)) * u (r₀ : ℕ) := hgeom ((n : ℕ) - (r₀ : ℕ))
      _ ≤ (2 : ℝ)⁻¹ ^ ((n : ℕ) - (r₀ : ℕ)) * 1 :=
          mul_le_mul_of_nonneg_left hu0_le (by positivity)
      _ = (2 : ℝ)⁻¹ ^ ((n : ℕ) - (r₀ : ℕ)) := mul_one _

/-- **Theorem `thm-eig` (real-valued case, Section 4, lines 932–975).** Every real-valued
normalized eigenvector $\phi \in \mathrm{Dom}(\mathcal{L}_K)$ with $\mathcal{L}_K \phi = -\rho \phi$
satisfies $|\phi(n)| \le C \, 2^{-n}$ and has strictly constant sign for all sufficiently large
$n$. -/
theorem eigenvector_exp_decay_of_real (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (hnorm : ‖(φ : l2Seq)‖ = 1)
    (heig : R.calLK K φ = (-(ρ : ℂ)) • (φ : l2Seq))
    (hreal : ∀ n : ℕ+, ((φ : l2Seq) n).im = 0) :
    ∃ C > 0, ∃ r : ℕ+,
      (∀ n : ℕ+, r ≤ n → ‖(φ : l2Seq) n‖ ≤ C * (2 : ℝ)⁻¹ ^ (n : ℕ)) ∧
      ((∀ n : ℕ+, r ≤ n → 0 < ((φ : l2Seq) n).re) ∨
       (∀ n : ℕ+, r ≤ n → ((φ : l2Seq) n).re < 0)) := by
  obtain ⟨r₀, hr₀_gt, hr₀⟩ := R.exists_tail_dominance_and_ratio_le_half K ρ
  have hneg_eig : R.calLK K (-φ) = (-(ρ : ℂ)) • ((-φ : (R.calLK K).domain) : l2Seq) := by
    change (R.calLK K).toFun (-φ) = (-(ρ : ℂ)) • (-(φ : l2Seq))
    rw [map_neg, LinearPMap.toFun_eq_coe, heig, smul_neg]
  have hneg_norm : ‖((-φ : (R.calLK K).domain) : l2Seq)‖ = 1 := by
    change ‖-(φ : l2Seq)‖ = 1; rw [norm_neg, hnorm]
  have hneg_real : ∀ n : ℕ+, (((-φ : (R.calLK K).domain) : l2Seq) n).im = 0 := fun n ↦ by
    change (-(φ : l2Seq) n).im = 0; simp [hreal n]
  have hne_zero_pair : ((φ : l2Seq) r₀).re ≠ 0 ∨ ((φ : l2Seq) (r₀ + 1)).re ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : (φ : l2Seq) r₀ = 0 := Complex.ext hboth.1 (hreal r₀)
    have h1 : (φ : l2Seq) (r₀ + 1) = 0 := Complex.ext hboth.2 (hreal (r₀ + 1))
    have hzero := R.eigenvector_eq_zero_of_apply_eq_zero_of_succ K heig h0 h1
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hchoose : ∃ r : ℕ+, r₀ ≤ r ∧ ((φ : l2Seq) r).re ≠ 0 := by
    rcases hne_zero_pair with h0 | h1
    · exact ⟨r₀, le_rfl, h0⟩
    · exact ⟨r₀ + 1, by change (r₀ : ℕ) ≤ (r₀ : ℕ) + 1; omega, h1⟩
  obtain ⟨r, hr_ge, hr_ne⟩ := hchoose
  have hr_gt : 1 < r := lt_of_lt_of_le hr₀_gt hr_ge
  have hr_cond : ∀ n : ℕ+, r ≤ n →
      ρ < R.potentialV K n ∧
      Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) /
        (R.lambdaRate K n + R.muRate K n - ρ -
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))) ≤ 1 / 2 :=
    fun n hn ↦ hr₀ n (hr_ge.trans hn)
  rcases lt_or_gt_of_ne hr_ne with hneg | hpos
  · have hpos_neg : 0 < (((-φ : (R.calLK K).domain) : l2Seq) r).re := by
      change 0 < (-(φ : l2Seq) r).re; simp [hneg]
    obtain ⟨hsign, hdec⟩ :=
      R.real_eigenvector_tail_pos_decay K hneg_norm hneg_eig hneg_real hr_gt hr_cond hpos_neg
    refine ⟨(2 : ℝ) ^ (r : ℕ), by positivity, r, fun n hn ↦ ?_, Or.inr fun n hn ↦ ?_⟩
    · simpa only [Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply, norm_neg] using hdec n hn
    · have h := hsign n hn
      change 0 < (-(φ : l2Seq) n).re at h
      simp only [Complex.neg_re] at h
      linarith
  · obtain ⟨hsign, hdec⟩ :=
      R.real_eigenvector_tail_pos_decay K hnorm heig hreal hr_gt hr_cond hpos
    exact ⟨(2 : ℝ) ^ (r : ℕ), by positivity, r, hdec, Or.inl hsign⟩

/-- **Theorem `thm-eig` (general complex case, Section 4, lines 932–975).** Every normalized
eigenvector $\phi \in \mathrm{Dom}(\mathcal{L}_K)$ with $\mathcal{L}_K \phi = -\rho \phi$ decays
at least as fast as $C \, 2^{-n}$ and is eventually nonvanishing of constant complex phase (strictly
positive after multiplication by a unit modulus scalar $\theta$). -/
theorem eigenvector_exp_decay_and_const_sign (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (hnorm : ‖(φ : l2Seq)‖ = 1)
    (heig : R.calLK K φ = (-(ρ : ℂ)) • (φ : l2Seq)) :
    ∃ C > 0, ∃ r : ℕ+,
      (∀ n : ℕ+, r ≤ n → ‖(φ : l2Seq) n‖ ≤ C * (2 : ℝ)⁻¹ ^ (n : ℕ)) ∧
      (∀ n : ℕ+, r ≤ n → (φ : l2Seq) n ≠ 0) ∧
      (∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ n : ℕ+, r ≤ n →
        0 < (θ * (φ : l2Seq) n).re ∧ (θ * (φ : l2Seq) n).im = 0) := by
  have heig' : R.calLK K φ = ((-ρ : ℝ) : ℂ) • (φ : l2Seq) := by
    simpa only [Complex.ofReal_neg] using heig
  have hconj := R.calLK_conj_eigenvector K (μ := -ρ) hnorm heig'
  set c : ℂ := star ((φ : l2Seq) 1) / (‖(φ : l2Seq) 1‖ : ℂ)
  obtain ⟨hw_dom, hw_eig, hw_norm, hw_real, _⟩ := hconj
  have hφ0 : (φ : l2Seq) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hφ1 : (φ : l2Seq) 1 ≠ 0 := fun h1 ↦
    hφ0 (R.eigenvector_eq_zero_of_apply_one_eq_zero K heig h1)
  have hc_norm : ‖c‖ = 1 := by
    have hpos : 0 < ‖(φ : l2Seq) 1‖ := norm_pos_iff.mpr hφ1
    simp only [c, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne']
  have hw_eig' : R.calLK K ⟨c • (φ : l2Seq), hw_dom⟩ = (-(ρ : ℂ)) • (c • (φ : l2Seq)) := by
    simpa only [Complex.ofReal_neg] using hw_eig
  obtain ⟨C, hC, r, hdec, hsign⟩ :=
    R.eigenvector_exp_decay_of_real K hw_norm hw_eig' hw_real
  have hdec_φ : ∀ n : ℕ+, r ≤ n → ‖(φ : l2Seq) n‖ ≤ C * (2 : ℝ)⁻¹ ^ (n : ℕ) := fun n hn ↦ by
    have h := hdec n hn
    change ‖(c • (φ : l2Seq)) n‖ ≤ _ at h
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hc_norm, one_mul] using h
  have hphase : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ n : ℕ+, r ≤ n →
      0 < (θ * (φ : l2Seq) n).re ∧ (θ * (φ : l2Seq) n).im = 0 := by
    rcases hsign with hpos | hneg
    · refine ⟨c, hc_norm, fun n hn ↦ ?_⟩
      exact ⟨by simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hpos n hn,
        by simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hw_real n⟩
    · refine ⟨-c, by rw [norm_neg, hc_norm], fun n hn ↦ ?_⟩
      have h1 := hneg n hn
      have h2 := hw_real n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
      exact ⟨by rw [neg_mul, Complex.neg_re]; linarith,
        by rw [neg_mul, Complex.neg_im, h2, neg_zero]⟩
  obtain ⟨θ, hθ_norm, hθ⟩ := hphase
  refine ⟨C, hC, r, hdec_φ, fun n hn h0 ↦ ?_, ⟨θ, hθ_norm, hθ⟩⟩
  have hpos := (hθ n hn).1
  rw [h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Global exponential decay bound for any normalized eigenvector of `R.calLK K`, directly matching
the hypothesis of `BirthDeathRates.neg_inner_calLK_eq_dirichlet` and
`BirthDeathRates.sobmodif_bound`. -/
theorem eigenvector_exp_decay_all (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (hnorm : ‖(φ : l2Seq)‖ = 1)
    (heig : R.calLK K φ = (-(ρ : ℂ)) • (φ : l2Seq)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ) := by
  obtain ⟨C₀, hC₀, r₀, hdec, _, _⟩ := R.eigenvector_exp_decay_and_const_sign K hnorm heig
  let C : ℝ := max C₀ ((2 : ℝ) ^ (r₀ : ℕ))
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), (2 : ℝ)⁻¹, ⟨by norm_num, by norm_num⟩,
    fun n ↦ ?_⟩
  rcases le_or_gt r₀ n with hge | hlt
  · exact (hdec n hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hle1 : ‖(φ : l2Seq) n‖ ≤ 1 := (pnat_coe_l2_le_norm (φ : l2Seq) n).trans hnorm.le
    have hpow_ge : 1 ≤ (2 : ℝ) ^ (r₀ : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ) := by
      have hpow_le : (2 : ℝ)⁻¹ ^ (r₀ : ℕ) ≤ (2 : ℝ)⁻¹ ^ (n : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
      calc (1 : ℝ) = (2 : ℝ) ^ (r₀ : ℕ) * (2 : ℝ)⁻¹ ^ (r₀ : ℕ) := by
            rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        _ ≤ (2 : ℝ) ^ (r₀ : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact hle1.trans (hpow_ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Every canonical real eigenbasis vector `R.phiVec K j` satisfies the global exponential decay
bound needed for `BirthDeathRates.sobmodif_bound`. -/
theorem phiVec_exp_decay (K : ℕ+) (j : ℕ) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖R.phiVec K j n‖ ≤ C * r ^ (n : ℕ) :=
  R.eigenvector_exp_decay_all K (φ := ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩)
    (R.norm_phiVec K j) (R.calLK_phiVec K j)

/-- Every canonical real eigenbasis vector `R.phiVec K j` decays as $O(2^{-n})$ and has strictly
constant sign for all sufficiently large $n$. -/
theorem phiVec_exp_decay_and_const_sign (K : ℕ+) (j : ℕ) :
    ∃ C > 0, ∃ r : ℕ+,
      (∀ n : ℕ+, r ≤ n → ‖R.phiVec K j n‖ ≤ C * (2 : ℝ)⁻¹ ^ (n : ℕ)) ∧
      ((∀ n : ℕ+, r ≤ n → 0 < (R.phiVec K j n).re) ∨
       (∀ n : ℕ+, r ≤ n → (R.phiVec K j n).re < 0)) :=
  R.eigenvector_exp_decay_of_real K (φ := ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩)
    (R.norm_phiVec K j) (R.calLK_phiVec K j) (R.phiVec_im_eq_zero K j)

end TailExponentialDecay

end BirthDeathRates

end Papers.arxiv_2204_10748

end
