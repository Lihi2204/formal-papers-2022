module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.QProcessErgodicity

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# General Ratio Limits and Exponential Generating Functions of the MQP

This module formalizes Theorem 20 (`main.tex` lines 1436–1521, Eqs. (4.24)–(4.27)) of Azam A.
Imomov's paper *"On conditioned limit structure of the Markov Branching Process without finite
second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».mqpPGF_div_one_one_eq_exp_integral`,
  `Papers.«arxiv-2201.01941».theorem20`,
  `Papers.«arxiv-2201.01941».theorem20_schroeder_zero_counterexample`: general MQP
  transition-probability and PGF ratio limits (Eqs. (4.24)–(4.26)), invariant measure
  $\{\omega_j\}$ (Eq. (4.27)), and generalized Schröder functional equation.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2:
  - Theorem 20, Eqs. (4.24)–(4.27) (`lines 1436–1521`): `mqpPGF_div_one_one_eq_exp_integral`,
    `theorem20`, `theorem20_schroeder_zero_counterexample`.

## Formalization notes

- In Theorem 20 (`main.tex` lines 1515–1519), the quotient form of the generalized Schröder
  functional equation $\mathcal{W}(\widehat{F}(t; s)) = \frac{\widehat{F}(t; s)}{G(t; s)}
  \mathcal{W}(s)$ is stated for $0 \le s < 1$, whereas at $s = 0$ and $t > 0$ we have
  $G(t; 0) = 0$ and $\mathcal{W}(0) = 0$ ($0 / 0$ indeterminacy on the right-hand side) while
  $\mathcal{W}(\widehat{F}(t; 0)) > 0$ (`theorem20_schroeder_zero_counterexample`). `theorem20`
  proves both the cross-multiplied identity $G(t; s) \mathcal{W}(\widehat{F}(t; s)) =
  \widehat{F}(t; s) \mathcal{W}(s)$ on $[0, 1)$ and the quotient identity on $(0, 1)$. (In
  `main.tex` lines 1461, 1475, and 1482, $\mathcal{U}$ is also misprinted for $\mathcal{W}$.)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. General MQP Ratio Limits, Exponential GF, and Generalized Schröder Equation -/

section TheoremTwenty

/-- Exponential integral representation of the time-dependent MQP ratio generating function
$\mathcal{W}_i(t; s) = G_i(t; s) / \mathcal{Q}_{11}(t)$ (Eq. (4.24)): for all $i \ge 1$,
$t \ge 0$, and $s \in [0, 1)$,
$\frac{G_i(t; s)}{\mathcal{Q}_{11}(t)} = \widehat{F}(t; s)^{i - 1} s
\exp(\int_0^s \frac{h(\widehat{F}(t; x)) - h(x)}{\widehat{f}(x)}\,dx)$. -/
theorem mqpPGF_div_one_one_eq_exp_integral {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpPGF a i t s / mqpTransitionProb a 1 1 t =
      (mbpScaledPGF a t s) ^ (i - 1) * s *
        Real.exp (∫ x in (0 : ℝ)..s,
          (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t x) -
            mqpReducedInfinitesimalPGF a x) / mbpScaledInfinitesimalPGF a x) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  rw [mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩, mul_div_assoc, mul_assoc ((mbpScaledPGF a t s) ^ (i - 1))]
  congr 1
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [mqpSinglePGF_zero_right]
  · have hqs_ltq : q * s < q := mul_lt_of_lt_one_right hq0 hs.2
    have hqs_lt1 : q * s < 1 := hqs_ltq.trans_le hq1
    have hf_qs_pos : 0 < mbpInfinitesimalPGF a (q * s) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har (mul_nonneg hq0.le hs.1) hqs_ltq
    have hf_F0_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t 0) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩)
        (mbpPGF_lt_extinctionProb ha ht le_rfl hq0)
    have hf_Fqs_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t (q * s)) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨mul_nonneg hq0.le hs.1, hqs_lt1.le⟩)
        (mbpPGF_lt_extinctionProb ha ht (mul_nonneg hq0.le hs.1) hqs_ltq)
    have h_ratio_eq : mqpSinglePGF a t s / mqpTransitionProb a 1 1 t =
        s * (a 0 / mbpInfinitesimalPGF a (q * s) *
          (mbpInfinitesimalPGF a (mbpPGF a t (q * s)) / mbpInfinitesimalPGF a (mbpPGF a t 0))) := by
      have hd := (hasDerivAt_mbpPGF_right ha ht (mul_nonneg hq0.le hs.1) hqs_lt1 hqs_ltq.ne).deriv
      have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
      have hf_qs_ne : mbpInfinitesimalPGF a (q * s) ≠ 0 := hf_qs_pos.ne'
      have hf_F0_ne : mbpInfinitesimalPGF a (mbpPGF a t 0) ≠ 0 := hf_F0_pos.ne'
      rw [mqpSinglePGF_eq ha ht hs, mqpTransitionProb_of_pos a le_rfl le_rfl t,
        mbpTransitionProb_one_one_eq ha ht]
      simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, one_mul]
      dsimp only [q] at hd hf_qs_ne hf_F0_ne ⊢
      rw [show deriv (mbpPGF a t) (mbpExtinctionProb a * s) = _ from hd]
      field_simp [hβt_ne, hf_qs_ne, hf_F0_ne, har.a_zero_pos.ne']
    let Φ : ℝ → ℝ := fun x ↦
      (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t x) -
        mqpReducedInfinitesimalPGF a x) / mbpScaledInfinitesimalPGF a x
    have hF_qx : ContinuousOn (fun x : ℝ ↦ mbpPGF a t (q * x)) (Icc 0 s) :=
      (continuousOn_mbpPGF_space har t hqs_lt1).comp (continuousOn_const.mul continuousOn_id)
        fun x (hx : x ∈ Icc 0 s) ↦ ⟨mul_nonneg hq0.le hx.1, mul_le_mul_of_nonneg_left hx.2 hq0.le⟩
    have hcont_Φ : ContinuousOn Φ (Icc 0 s) := by
      have hF_c : ContinuousOn (fun x : ℝ ↦ mbpScaledPGF a t x) (Icc 0 s) :=
        (hF_qx.div_const q).congr fun x _ ↦ mbpScaledPGF_apply a t x
      have hnum_c : ContinuousOn (fun x : ℝ ↦
          mqpReducedInfinitesimalPGF a (mbpScaledPGF a t x) - mqpReducedInfinitesimalPGF a x)
          (Icc 0 s) :=
        ((continuousOn_mqpReducedInfinitesimalPGF ha).comp hF_c fun x (hx : x ∈ Icc 0 s) ↦
          ⟨by linarith [mbpScaledPGF_nonneg har t ⟨hx.1, hx.2.trans hs.2.le⟩],
            mbpScaledPGF_le_one ha ht ⟨hx.1, hx.2.trans hs.2.le⟩⟩).sub
          ((continuousOn_mqpReducedInfinitesimalPGF ha).mono
            fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs.2.le⟩)
      exact hnum_c.div ((continuousOn_mbpScaledInfinitesimalPGF har).mono
        fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs.2.le⟩)
        fun x (hx : x ∈ Icc 0 s) ↦
          (mbpScaledInfinitesimalPGF_pos har ⟨hx.1, hx.2.trans_lt hs.2⟩).ne'
    let G : ℝ → ℝ := fun x ↦
      Real.log (mbpInfinitesimalPGF a (mbpPGF a t (q * x))) -
        Real.log (mbpInfinitesimalPGF a (q * x))
    have hG_cont : ContinuousOn G (Icc 0 s) := by
      have h1 := ((continuousOn_mbpInfinitesimalPGF har).comp hF_qx fun x (hx : x ∈ Icc 0 s) ↦
        ⟨by linarith [mbpPGF_nonneg har t ⟨mul_nonneg hq0.le hx.1,
            (mul_le_of_le_one_right hq0.le (hx.2.trans hs.2.le)).trans hq1⟩],
          mbpPGF_le_one har t ⟨mul_nonneg hq0.le hx.1,
            (mul_le_of_le_one_right hq0.le (hx.2.trans hs.2.le)).trans hq1⟩⟩).log
        fun x (hx : x ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
          (mbpPGF_nonneg har t ⟨mul_nonneg hq0.le hx.1,
            (mul_le_of_le_one_right hq0.le (hx.2.trans hs.2.le)).trans hq1⟩)
          (mbpPGF_lt_extinctionProb ha ht (mul_nonneg hq0.le hx.1)
            (mul_lt_of_lt_one_right hq0 (hx.2.trans_lt hs.2)))).ne'
      have h2 := (continuousOn_mbpInfinitesimalPGF_mul_extinctionProb har hs.2.le).log
        fun x (hx : x ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
          (mul_nonneg hq0.le hx.1) (mul_lt_of_lt_one_right hq0 (hx.2.trans_lt hs.2))).ne'
      exact h1.sub h2
    have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) s, HasDerivAt G (Φ x) x := fun x hx ↦ by
      have hqx_nn : 0 ≤ q * x := mul_nonneg hq0.le hx.1.le
      have hqx_ltq : q * x < q := mul_lt_of_lt_one_right hq0 (hx.2.trans hs.2)
      have hqx_lt1 : q * x < 1 := hqx_ltq.trans_le hq1
      have hFqx_nn : 0 ≤ mbpPGF a t (q * x) := mbpPGF_nonneg har t ⟨hqx_nn, hqx_lt1.le⟩
      have hFqx_ltq : mbpPGF a t (q * x) < q := mbpPGF_lt_extinctionProb ha ht hqx_nn hqx_ltq
      have hfqx_pos : 0 < mbpInfinitesimalPGF a (q * x) :=
        mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hqx_nn hqx_ltq
      have hfFqx_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t (q * x)) :=
        mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hFqx_nn hFqx_ltq
      have hd_qx : HasDerivAt (fun z : ℝ ↦ q * z) q x := by
        simpa using (hasDerivAt_id' x).const_mul q
      have hd_Fqx : HasDerivAt (fun z : ℝ ↦ mbpPGF a t (q * z))
          (mbpInfinitesimalPGF a (mbpPGF a t (q * x)) / mbpInfinitesimalPGF a (q * x) * q) x :=
        HasDerivAt.comp x (hasDerivAt_mbpPGF_right ha ht hqx_nn hqx_lt1 hqx_ltq.ne) hd_qx
      have hd1 := (HasDerivAt.comp (h₂ := mbpInfinitesimalPGF a) x
        (hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith, hFqx_ltq.trans_le hq1⟩))
        hd_Fqx).log hfFqx_pos.ne'
      have hd2 := (HasDerivAt.comp (h₂ := mbpInfinitesimalPGF a) x
        (hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith, hqx_lt1⟩))
        hd_qx).log hfqx_pos.ne'
      refine (hd1.sub hd2).congr_deriv ?_
      simp only [Function.comp_apply, Φ]
      rw [mqpReducedInfinitesimalPGF_def, mqpReducedInfinitesimalPGF_def,
        mbpScaledInfinitesimalPGF_apply, mbpScaledPGF_apply]
      change mbpInfinitesimalPGFDeriv a (mbpPGF a t (q * x)) *
          (mbpInfinitesimalPGF a (mbpPGF a t (q * x)) / mbpInfinitesimalPGF a (q * x) * q) /
          mbpInfinitesimalPGF a (mbpPGF a t (q * x)) -
        mbpInfinitesimalPGFDeriv a (q * x) * q / mbpInfinitesimalPGF a (q * x) =
        (mbpInfinitesimalPGFDeriv a (q * (mbpPGF a t (q * x) / q)) -
          mbpInfinitesimalPGFDeriv a q -
          (mbpInfinitesimalPGFDeriv a (q * x) - mbpInfinitesimalPGFDeriv a q)) /
          (mbpInfinitesimalPGF a (q * x) / q)
      rw [mul_div_cancel₀ _ hq0.ne']
      field_simp [hq0.ne', hfqx_pos.ne', hfFqx_pos.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hG_cont hG_deriv
      (hcont_Φ.intervalIntegrable_of_Icc hs.1)
    have hGs_sub_G0 : G s - G 0 = Real.log (a 0 / mbpInfinitesimalPGF a (q * s) *
        (mbpInfinitesimalPGF a (mbpPGF a t (q * s)) / mbpInfinitesimalPGF a (mbpPGF a t 0))) := by
      dsimp only [G]
      simp only [mul_zero, mbpInfinitesimalPGF_zero]
      rw [← Real.log_div hf_Fqs_pos.ne' hf_qs_pos.ne',
        ← Real.log_div hf_F0_pos.ne' har.a_zero_pos.ne',
        ← Real.log_div (div_pos hf_Fqs_pos hf_qs_pos).ne' (div_pos hf_F0_pos har.a_zero_pos).ne']
      congr 1; field_simp [hf_qs_pos.ne', hf_F0_pos.ne', har.a_zero_pos.ne']
    rw [h_ratio_eq, hftc, hGs_sub_G0,
      Real.exp_log (mul_pos (div_pos har.a_zero_pos hf_qs_pos) (div_pos hf_Fqs_pos hf_F0_pos))]

private lemma mqpRatioLimitPGF_eq_mul_deriv {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ mqpRatioLimit a j * s ^ j) ∧
      mqpRatioLimitPGF a s =
        s * (a 0 / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
          mbpDecayBase a ^ mbpIntegralTransform a (mbpExtinctionProb a * s)) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hqs_abs : |q * s| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hq0.le hs.1)]
    exact (mul_lt_of_lt_one_right hq0 hs.2).trans_le hq1
  obtain ⟨hsumm_d, hd_tsum⟩ := hasDerivAt_mbpRatioPGF_tsum ha hqs_abs
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * mbpRatioLimit a j * (q * s) ^ (j - 1)) =
      a 0 / mbpInfinitesimalPGF a (q * s) * mbpDecayBase a ^ mbpIntegralTransform a (q * s) :=
    hd_tsum.unique (hasDerivAt_mbpRatioPGF ha (mul_nonneg hq0.le hs.1)
      (mul_lt_of_lt_one_right hq0 hs.2))
  have hhas : HasSum (fun j : ℕ ↦ mqpRatioLimit a j * s ^ j)
      (s * (a 0 / mbpInfinitesimalPGF a (q * s) *
        mbpDecayBase a ^ mbpIntegralTransform a (q * s))) := by
    have hmul := (htsum_eq ▸ hsumm_d.hasSum).mul_left s
    refine hmul.congr_fun fun j ↦ ?_
    rcases j with _ | m
    · simp
    · rw [mqpRatioLimit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ s m]; dsimp only [q]; ring
  exact ⟨hhas.summable, by rw [mqpRatioLimitPGF_def, hhas.tsum_eq]⟩

/-- Theorem 20 (general MQP ratio limits): under `HasFiniteBranchingMean a` alone (covering
subcritical, critical, and supercritical regimes without moment or regular-variation hypotheses):
1. $\lim_{t \to +\infty} \frac{\mathcal{Q}_{ij}(t)}{\mathcal{Q}_{11}(t)} = \omega_j$ for all
   $i, j \ge 1$ (Eq. (4.25));
2. $\lim_{t \to +\infty} \frac{G_i(t; s)}{\mathcal{Q}_{11}(t)} = \mathcal{W}(s)$ for all
   $i \ge 1$ and $s \in [0, 1)$ (Eq. (4.24));
3. $\{\omega_j\}$ is an invariant measure for the MQP (Eq. (4.27));
4. $\mathcal{W}(s) = \sum_{j=0}^\infty \omega_j s^j$ converges for all $s \in [0, 1)$ and equals
   $s \exp(\int_0^s \frac{|h(x)|}{\widehat{f}(x)}\,dx)$ (Eq. (4.26));
5. $G(t; s) \mathcal{W}(\widehat{F}(t; s)) = \widehat{F}(t; s) \mathcal{W}(s)$ for all
   $t \ge 0$ and $s \in [0, 1)$, and
   $\mathcal{W}(\widehat{F}(t; s)) = \frac{\widehat{F}(t; s)}{G(t; s)} \mathcal{W}(s)$ for all
   $t \ge 0$ and $s \in (0, 1)$ (generalized Schröder functional equation). -/
theorem theorem20 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    (∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mqpTransitionProb a i j t / mqpTransitionProb a 1 1 t)
        atTop (𝓝 (mqpRatioLimit a j))) ∧
    (∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ mqpPGF a i t s / mqpTransitionProb a 1 1 t)
        atTop (𝓝 (mqpRatioLimitPGF a s))) ∧
    IsMQPInvariantMeasure a (mqpRatioLimit a) ∧
    (∀ s ∈ Ico (0 : ℝ) 1,
      Summable (fun j : ℕ ↦ mqpRatioLimit a j * s ^ j) ∧
        mqpRatioLimitPGF a s =
          s * Real.exp (∫ x in (0 : ℝ)..s,
            |mqpReducedInfinitesimalPGF a x| / mbpScaledInfinitesimalPGF a x)) ∧
    (∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mqpSinglePGF a t s * mqpRatioLimitPGF a (mbpScaledPGF a t s) =
        mbpScaledPGF a t s * mqpRatioLimitPGF a s) ∧
    (∀ t ≥ 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      mqpRatioLimitPGF a (mbpScaledPGF a t s) =
        mbpScaledPGF a t s / mqpSinglePGF a t s * mqpRatioLimitPGF a s) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hpart1 : ∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mqpTransitionProb a i j t / mqpTransitionProb a 1 1 t)
        atTop (𝓝 (mqpRatioLimit a j)) := fun i hi j hj ↦ by
    let c : ℝ := (j : ℝ) * q ^ ((j : ℤ) - (i : ℤ)) / (i : ℝ)
    have hlim := (tendsto_mbpTransitionProb_div_one_one ha hi hj).const_mul c
    have htarget : c * ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j) =
        mqpRatioLimit a j := by
      have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      have hj0 : j ≠ 0 := by omega
      have hq_pow : q ^ ((j : ℤ) - (i : ℤ)) * mbpExtinctionProb a ^ (i - 1) =
          mbpExtinctionProb a ^ (j - 1) := by
        dsimp only [q]
        rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_natCast]; congr 1; omega
      rw [mqpRatioLimit_def]; simp only [hj0, ↓reduceIte]
      dsimp only [c]
      calc (j : ℝ) * q ^ ((j : ℤ) - (i : ℤ)) / (i : ℝ) *
            ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j)
          = (j : ℝ) * (q ^ ((j : ℤ) - (i : ℤ)) * mbpExtinctionProb a ^ (i - 1)) *
              mbpRatioLimit a j := by field_simp [hi0]
        _ = (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j := by rw [hq_pow]
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
    have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
    rw [mqpTransitionProb_of_pos a hi hj t, mqpTransitionProb_of_pos a le_rfl le_rfl t]
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, one_mul]
    dsimp only [c, q]; field_simp [hi0, hβt_ne, hp11_ne]
  have hpart4 : ∀ s ∈ Ico (0 : ℝ) 1,
      Summable (fun j : ℕ ↦ mqpRatioLimit a j * s ^ j) ∧
        mqpRatioLimitPGF a s =
          s * Real.exp (∫ x in (0 : ℝ)..s,
            |mqpReducedInfinitesimalPGF a x| / mbpScaledInfinitesimalPGF a x) := by
    intro s hs
    obtain ⟨hsumm, hW_eq⟩ := mqpRatioLimitPGF_eq_mul_deriv ha hs
    refine ⟨hsumm, ?_⟩
    rw [hW_eq]; congr 1
    have hqs_ltq : q * s < q := mul_lt_of_lt_one_right hq0 hs.2
    have hqs_lt1 : q * s < 1 := hqs_ltq.trans_le hq1
    have hf_qs_pos : 0 < mbpInfinitesimalPGF a (q * s) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har (mul_nonneg hq0.le hs.1) hqs_ltq
    have hfq_eq : mbpInfinitesimalPGFDeriv a q = Real.log (mbpDecayBase a) := by
      rw [mbpDecayBase_def, Real.log_exp]
    have hcont_int : ContinuousOn
        (fun x : ℝ ↦ |mqpReducedInfinitesimalPGF a x| / mbpScaledInfinitesimalPGF a x)
        (Icc 0 s) :=
      ((continuousOn_mqpReducedInfinitesimalPGF ha).mono
        fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs.2.le⟩).abs.div
        ((continuousOn_mbpScaledInfinitesimalPGF har).mono
          fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs.2.le⟩)
        fun x (hx : x ∈ Icc 0 s) ↦
          (mbpScaledInfinitesimalPGF_pos har ⟨hx.1, hx.2.trans_lt hs.2⟩).ne'
    let G : ℝ → ℝ := fun x ↦
      Real.log (mbpDecayBase a) * mbpIntegralTransform a (q * x) -
        Real.log (mbpInfinitesimalPGF a (q * x) / a 0)
    have hG0 : G 0 = 0 := by
      simp [G, mbpIntegralTransform_zero, mbpInfinitesimalPGF_zero, div_self har.a_zero_pos.ne']
    have hcont_G : ContinuousOn G (Icc 0 s) := by
      have hM_c : ContinuousOn (mbpIntegralTransform a) (Icc 0 (q * s)) := by
        have hp := intervalIntegral.continuousOn_primitive_interval'
          ((continuousOn_inv_mbpInfinitesimalPGF har (mul_nonneg hq0.le hs.1)
            hqs_ltq).2.intervalIntegrable_of_Icc (μ := volume) (mul_nonneg hq0.le hs.1))
          (left_mem_uIcc (a := (0 : ℝ)) (b := q * s))
        rw [uIcc_of_le (mul_nonneg hq0.le hs.1)] at hp
        exact hp.congr fun u _ ↦ mbpIntegralTransform_def a u
      have h1 : ContinuousOn
          (fun x : ℝ ↦ Real.log (mbpDecayBase a) * mbpIntegralTransform a (q * x)) (Icc 0 s) :=
        continuousOn_const.mul (hM_c.comp (continuousOn_const.mul continuousOn_id)
          fun x (hx : x ∈ Icc 0 s) ↦
            ⟨mul_nonneg hq0.le hx.1, mul_le_mul_of_nonneg_left hx.2 hq0.le⟩)
      have h2 := ((continuousOn_mbpInfinitesimalPGF_mul_extinctionProb har hs.2.le).div_const
        (a 0)).log fun x (hx : x ∈ Icc 0 s) ↦ (div_pos
          (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har (mul_nonneg hq0.le hx.1)
            (mul_lt_of_lt_one_right hq0 (hx.2.trans_lt hs.2))) har.a_zero_pos).ne'
      exact h1.sub h2
    have hderiv_G : ∀ x ∈ Ioo (0 : ℝ) s,
        HasDerivAt G (|mqpReducedInfinitesimalPGF a x| / mbpScaledInfinitesimalPGF a x) x :=
      fun x hx ↦ by
        have hqx_nn : 0 ≤ q * x := mul_nonneg hq0.le hx.1.le
        have hqx_ltq : q * x < q := mul_lt_of_lt_one_right hq0 (hx.2.trans hs.2)
        have hqx_lt1 : q * x < 1 := hqx_ltq.trans_le hq1
        have hfqx_pos : 0 < mbpInfinitesimalPGF a (q * x) :=
          mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hqx_nn hqx_ltq
        have hd_qx : HasDerivAt (fun z : ℝ ↦ q * z) q x := by
          simpa using (hasDerivAt_id' x).const_mul q
        have hd_M := HasDerivAt.comp x
          (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hqx_nn hqx_ltq).2.1 hd_qx
        have hd_f := ((HasDerivAt.comp (h₂ := mbpInfinitesimalPGF a) x
          (hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith, hqx_lt1⟩))
          hd_qx).div_const (a 0)).log (div_pos hfqx_pos har.a_zero_pos).ne'
        have hh_nonpos : mqpReducedInfinitesimalPGF a x ≤ 0 := by
          rw [mqpReducedInfinitesimalPGF_def, sub_nonpos]
          exact (strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha).monotoneOn
            ⟨hqx_nn, hqx_lt1.le⟩ ⟨hq0.le, hq1⟩ hqx_ltq.le
        refine ((hd_M.const_mul (Real.log (mbpDecayBase a))).sub hd_f).congr_deriv ?_
        simp only [Function.comp_apply]
        rw [abs_of_nonpos hh_nonpos, mqpReducedInfinitesimalPGF_def,
          mbpScaledInfinitesimalPGF_apply, ← hfq_eq]
        dsimp only [q]; field_simp [hq0.ne', hfqx_pos.ne', har.a_zero_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont_G hderiv_G
      (hcont_int.intervalIntegrable_of_Icc hs.1), hG0, sub_zero]
    dsimp only [G]
    rw [Real.exp_sub, Real.exp_log (div_pos hf_qs_pos har.a_zero_pos),
      ← Real.rpow_def_of_pos (mbpDecayBase_pos a), div_div_eq_mul_div]
    ring
  have hpart2 : ∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ mqpPGF a i t s / mqpTransitionProb a 1 1 t)
        atTop (𝓝 (mqpRatioLimitPGF a s)) := by
    intro i hi s hs
    have hlim1 : Tendsto (fun t : ℝ ↦ mqpSinglePGF a t s / mqpTransitionProb a 1 1 t)
        atTop (𝓝 (mqpRatioLimitPGF a s)) := by
      have h_eq : (fun t : ℝ ↦ mqpSinglePGF a t s / mqpTransitionProb a 1 1 t) =ᶠ[atTop]
          fun t : ℝ ↦
            ∑' j : ℕ, (mqpTransitionProb a 1 j t / mqpTransitionProb a 1 1 t) * s ^ j := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        rw [mqpSinglePGF_def, mqpPGF_def, ← tsum_div_const]
        exact tsum_congr fun j ↦ (div_mul_eq_mul_div _ _ _).symm
      rw [mqpRatioLimitPGF_def]
      refine (tendsto_tsum_of_dominated_convergence (hpart4 s hs).1 (fun j ↦ ?_) ?_).congr'
        h_eq.symm
      · rcases eq_or_ne j 0 with rfl | hj
        · simp
        · exact (hpart1 1 le_rfl j (Nat.one_le_iff_ne_zero.mpr hj)).mul_const (s ^ j)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht j
        have hQ11_pos : 0 < mqpTransitionProb a 1 1 t := mqpTransitionProb_one_one_pos ha ht.le
        rw [Real.norm_of_nonneg (mul_nonneg
          (div_nonneg (mqpTransitionProb_nonneg ha 1 j t) hQ11_pos.le) (pow_nonneg hs.1 j))]
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
          have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
          have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
          have hrat_eq : mqpTransitionProb a 1 j t / mqpTransitionProb a 1 1 t =
              (j : ℝ) * mbpExtinctionProb a ^ (j - 1) *
                (mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) := by
            rw [mqpTransitionProb_of_pos a le_rfl hj1 t,
              mqpTransitionProb_of_pos a le_rfl le_rfl t]
            simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, one_mul,
              show (j : ℤ) - (1 : ℤ) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
            field_simp [hβt_ne, hp11_ne]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs.1 j)
          rw [hrat_eq, mqpRatioLimit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
          exact mul_le_mul_of_nonneg_left
            (mbpTransitionProb_div_one_one_le_mbpRatioLimit ha hj1 ht)
            (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq0.le _))
    have hprod := (tendsto_mbpScaledPGF_pow_pred ha i hs.1 hs.2).mul hlim1
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩, mul_div_assoc]
  have hpart3 : IsMQPInvariantMeasure a (mqpRatioLimit a) := by
    have heq : mqpRatioLimit a = fun j : ℕ ↦
        if j = 0 then 0 else (1 : ℝ) * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) *
          mbpRatioLimit a j := by
      ext j; rw [mqpRatioLimit_def]; split_ifs <;> ring
    rw [heq]
    exact isMQPInvariantMeasure_const_mul_nat_mul_pow_mul_mbpRatioLimit ha zero_le_one
  have hpart5 : ∀ t ≥ 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      mqpRatioLimitPGF a (mbpScaledPGF a t s) =
        mbpScaledPGF a t s / mqpSinglePGF a t s * mqpRatioLimitPGF a s := by
    intro t ht s hs
    let w : ℝ := q * s
    have hw_pos : 0 < w := mul_pos hq0 hs.1
    have hw_ltq : w < q := mul_lt_of_lt_one_right hq0 hs.2
    have hw_lt1 : w < 1 := hw_ltq.trans_le hq1
    have hFw_nn : 0 ≤ mbpPGF a t w := mbpPGF_nonneg har t ⟨hw_pos.le, hw_lt1.le⟩
    have hFw_ltq : mbpPGF a t w < q := mbpPGF_lt_extinctionProb ha ht hw_pos.le hw_ltq
    have hsc_mem : mbpScaledPGF a t s ∈ Ico (0 : ℝ) 1 := by
      refine ⟨mbpScaledPGF_nonneg har t ⟨hs.1.le, hs.2.le⟩, ?_⟩
      rw [mbpScaledPGF_apply, div_lt_one hq0]; exact hFw_ltq
    have hq_Fhat : mbpExtinctionProb a * mbpScaledPGF a t s = mbpPGF a t w := by
      rw [mbpScaledPGF_apply, mul_div_cancel₀ _ hq0.ne']
    have hM_add : mbpIntegralTransform a (mbpPGF a t w) = mbpIntegralTransform a w + t := by
      have h_int_eq := integral_inv_mbpInfinitesimalPGF_eq ha ht hw_pos.le hw_lt1 hw_ltq.ne
      let u_max : ℝ := max w (mbpPGF a t w)
      have hint_all := (continuousOn_inv_mbpInfinitesimalPGF har (le_max_of_le_left hw_pos.le)
          (max_lt hw_ltq hFw_ltq)).2
        |>.intervalIntegrable_of_Icc (μ := volume) (hw_pos.le.trans (le_max_left _ _))
      have h1 : IntervalIntegrable (fun u : ℝ ↦ 1 / mbpInfinitesimalPGF a u) volume 0 w :=
        hint_all.mono_set (by
          rw [uIcc_of_le (hw_pos.le.trans (le_max_left _ _)), uIcc_of_le hw_pos.le]
          exact Icc_subset_Icc_right (le_max_left _ _))
      have h2 : IntervalIntegrable (fun u : ℝ ↦ 1 / mbpInfinitesimalPGF a u)
          volume w (mbpPGF a t w) :=
        hint_all.mono_set (uIcc_subset_uIcc
          (by
            rw [uIcc_of_le (hw_pos.le.trans (le_max_left _ _))]
            exact ⟨hw_pos.le, le_max_left _ _⟩)
          (by
            rw [uIcc_of_le (hw_pos.le.trans (le_max_left _ _))]
            exact ⟨hFw_nn, le_max_right _ _⟩))
      rw [mbpIntegralTransform_def, mbpIntegralTransform_def,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, h_int_eq]
    have hd := (hasDerivAt_mbpPGF_right ha ht hw_pos.le hw_lt1 hw_ltq.ne).deriv
    have hfw_pos : 0 < mbpInfinitesimalPGF a w :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw_pos.le hw_ltq
    have hfFw_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t w) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hFw_nn hFw_ltq
    have hG_eq : mqpSinglePGF a t s =
        s / mbpDecayBase a ^ t *
          (mbpInfinitesimalPGF a (mbpPGF a t w) / mbpInfinitesimalPGF a w) := by
      rw [mqpSinglePGF_eq ha ht ⟨hs.1.le, hs.2⟩]
      change s / mbpDecayBase a ^ t * deriv (mbpPGF a t) w = _
      rw [hd]
    have hG_pos : 0 < mqpSinglePGF a t s := by
      rw [hG_eq]
      exact mul_pos (div_pos hs.1 (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t))
        (div_pos hfFw_pos hfw_pos)
    have hβ_add : mbpDecayBase a ^ (mbpIntegralTransform a w + t) =
        mbpDecayBase a ^ mbpIntegralTransform a w * mbpDecayBase a ^ t :=
      Real.rpow_add (mbpDecayBase_pos a) _ _
    have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
    have hfw_ne : mbpInfinitesimalPGF a w ≠ 0 := hfw_pos.ne'
    have hfFw_ne : mbpInfinitesimalPGF a (mbpPGF a t w) ≠ 0 := hfFw_pos.ne'
    rw [(mqpRatioLimitPGF_eq_mul_deriv ha hsc_mem).2,
      (mqpRatioLimitPGF_eq_mul_deriv ha ⟨hs.1.le, hs.2⟩).2]
    change mbpScaledPGF a t s * (a 0 / mbpInfinitesimalPGF a (q * mbpScaledPGF a t s) *
        mbpDecayBase a ^ mbpIntegralTransform a (q * mbpScaledPGF a t s)) =
      mbpScaledPGF a t s / mqpSinglePGF a t s *
        (s * (a 0 / mbpInfinitesimalPGF a w * mbpDecayBase a ^ mbpIntegralTransform a w))
    rw [hq_Fhat, hM_add, hβ_add, hG_eq]
    field_simp [hs.1.ne', hβt_ne, hfFw_ne, hfw_ne, har.a_zero_pos.ne', hG_pos.ne']
  have hpart5_mul : ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mqpSinglePGF a t s * mqpRatioLimitPGF a (mbpScaledPGF a t s) =
        mbpScaledPGF a t s * mqpRatioLimitPGF a s := by
    intro t ht s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hW0 : mqpRatioLimitPGF a 0 = 0 := by rw [(hpart4 0 ⟨le_rfl, zero_lt_one⟩).2, zero_mul]
      simp [mqpSinglePGF_zero_right, hW0]
    · have hquot := hpart5 t ht s ⟨hs_pos, hs.2⟩
      have hG_ne : mqpSinglePGF a t s ≠ 0 := by
        have hpos : 0 < mqpSinglePGF a t s := by
          rw [mqpSinglePGF_eq_exp_integral ha ht hs]
          exact mul_pos hs_pos (Real.exp_pos _)
        exact hpos.ne'
      rw [hquot]
      field_simp [hG_ne]
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5_mul, hpart5⟩

/-- Boundary counterexample at $s = 0$ for the quotient form of the generalized Schröder equation
in Theorem 20 (`main.tex` lines 1515–1519): on `a = binaryMBPRates 2 1` at $t = 1$ and $s = 0$,
$G(1; 0) = 0$ and $\mathcal{W}(0) = 0$ produce $0 / 0$ on the right-hand side, whereas
$\widehat{F}(1; 0) > 0$ and $\mathcal{W}(\widehat{F}(1; 0)) > 0$. -/
theorem theorem20_schroeder_zero_counterexample :
    let a : ℕ → ℝ := binaryMBPRates 2 1
    HasFiniteBranchingMean a ∧
      mqpSinglePGF a 1 0 = 0 ∧
      mqpRatioLimitPGF a 0 = 0 ∧
      0 < mbpScaledPGF a 1 0 ∧
      0 < mqpRatioLimitPGF a (mbpScaledPGF a 1 0) ∧
      mqpRatioLimitPGF a (mbpScaledPGF a 1 0) ≠
        mbpScaledPGF a 1 0 / mqpSinglePGF a 1 0 * mqpRatioLimitPGF a 0 := by
  intro a
  have ha := hasFiniteBranchingMean_binaryMBPRates two_pos zero_lt_one
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hF_pos : 0 < mbpScaledPGF a 1 0 := by
    rw [mbpScaledPGF_apply, mul_zero]
    refine div_pos ?_ hq0
    rw [mbpPGF_zero_right]
    exact mbpTransitionProb_pos ha le_rfl 0 zero_lt_one
  have hF_mem : mbpScaledPGF a 1 0 ∈ Ico (0 : ℝ) 1 := by
    refine ⟨hF_pos.le, ?_⟩
    rw [mbpScaledPGF_apply, div_lt_one hq0, mul_zero]
    exact mbpPGF_lt_extinctionProb ha zero_le_one le_rfl hq0
  have hW_eq := ((theorem20 ha).2.2.2.1 (mbpScaledPGF a 1 0) hF_mem).2
  have hW_pos : 0 < mqpRatioLimitPGF a (mbpScaledPGF a 1 0) := by
    rw [hW_eq]; exact mul_pos hF_pos (Real.exp_pos _)
  have hG0 : mqpSinglePGF a 1 0 = 0 := mqpSinglePGF_zero_right a 1
  have hW0 : mqpRatioLimitPGF a 0 = 0 := by
    rw [((theorem20 ha).2.2.2.1 0 ⟨le_rfl, zero_lt_one⟩).2, zero_mul]
  refine ⟨ha, hG0, hW0, hF_pos, hW_pos, ?_⟩
  rw [hG0, hW0, div_zero, zero_mul]
  exact hW_pos.ne'

end TheoremTwenty

end Papers.arxiv_2201_01941
