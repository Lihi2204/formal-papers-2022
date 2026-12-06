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

public import «Papers».arxiv_2201_01941.ProcessDefs

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Auxiliary Asymptotic Decay of Generating Functions and Logarithmic Integrability

This module formalizes the finite-variance specialization of regular variation, the generating
function decay representations, and the Sevastyanov–Yang $x \log x$ integrability theory of
Sections 1, 2.1, and 4 (Eq. (1.7) specialization, Lemma 1, Eqs. (2.1)–(2.12), and Eq. (4.16)) of
Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching Process without
finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.hasCriticalRegularVariation_of_summable_second_moment`: finite
  second-moment specialization of Eq. (1.7) with $\nu = 1$ and $L(x) \to f''(1) / 2 > 0$.
- `Papers.arxiv_2201_01941.mbpDecayBase_lt_one_iff_not_isCriticalMBP`,
  `Papers.arxiv_2201_01941.lemma1_noncritical`,
  `Papers.arxiv_2201_01941.lemma1_critical`: Lemma 1(i)–(ii) (Eqs. (2.1)–(2.2)) for $R(t; s)$.
- `mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation` (in
  `Papers.arxiv_2201_01941`),
  `Papers.arxiv_2201_01941.mbpIntegralTransform_eq_integral_rpow`,
  `Papers.arxiv_2201_01941.integral_rpow_mbpRemainder_eq`,
  `Papers.arxiv_2201_01941.intervalIntegrable_rpow_mul_slowlyVarying_inv`,
  `Papers.arxiv_2201_01941.tendsto_mbpRemainder_rpow_mul_slowlyVarying`,
  `Papers.arxiv_2201_01941.isCriticalNormingSeq_mbpCriticalNorming`: Eqs. (2.3), (2.4), (2.7),
  and (2.9) in the critical regularly varying regime.
- `Papers.arxiv_2201_01941.hasMQPLogCondition_iff_summable_scaled`,
  `Papers.arxiv_2201_01941.hasMQPLogCondition_of_hasXLogXCondition`,
  `Papers.arxiv_2201_01941.hasMQPLogCondition_of_isSupercriticalMBP`,
  `Papers.arxiv_2201_01941.integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition`,
  `Papers.arxiv_2201_01941.tendsto_mbpAsymptoticFactorTime`,
  `Papers.arxiv_2201_01941.tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition`: logarithmic
  moment equivalences, Sevastyanov–Yang integrability (Eqs. (2.11)–(2.12), (4.16)), and
  convergence $\mathcal{A}(t; s) \to \mathcal{A}(s)$ (Eq. (2.10)).
- `Papers.arxiv_2201_01941.mbpAsymptoticFactor_pos`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactor_zero_pos`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactor_extinctionProb`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactor_neg`,
  `Papers.arxiv_2201_01941.integral_mbpAsymptoticFactor_zero_eq_log`,
  `Papers.arxiv_2201_01941.eq_2_11_sign_counterexample`,
  `Papers.arxiv_2201_01941.tendsto_mbpAsymptoticFactor_div_sub_nhdsLT`: sign properties of
  $\mathcal{A}(s)$, Eq. (2.11) integral identity and sign counterexample, and local normalization
  $\mathcal{A}(s) / (q - s) \to 1$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 1, lines 254–258 (finite-variance specialization of Eq. (1.7)):
    `hasCriticalRegularVariation_of_summable_second_moment`.
  - Section 2, Lemma 1 & Eqs. (2.1)–(2.12): `mbpDecayBase_lt_one_iff_not_isCriticalMBP`,
    `lemma1_noncritical`,
    `mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation`,
    `mbpIntegralTransform_eq_integral_rpow`, `integral_rpow_mbpRemainder_eq`,
    `intervalIntegrable_rpow_mul_slowlyVarying_inv`,
    `tendsto_mbpRemainder_rpow_mul_slowlyVarying`,
    `isCriticalNormingSeq_mbpCriticalNorming`, `lemma1_critical`,
    `integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition`,
    `tendsto_mbpAsymptoticFactorTime`, `tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition`,
    `mbpAsymptoticFactor_pos`, `mbpAsymptoticFactor_zero_pos`,
    `mbpAsymptoticFactor_extinctionProb`, `mbpAsymptoticFactor_neg`,
    `integral_mbpAsymptoticFactor_zero_eq_log`, `eq_2_11_sign_counterexample`,
    `tendsto_mbpAsymptoticFactor_div_sub_nhdsLT`.
  - Section 4, Eq. (4.16): `hasMQPLogCondition_iff_summable_scaled`,
    `hasMQPLogCondition_of_hasXLogXCondition`, `hasMQPLogCondition_of_isSupercriticalMBP`.

## Formalization notes

- In Eq. (2.11), convexity of $f$ gives $f(q - x) > |\ln \beta| x$ on $(0, q)$, so the positive
  integral equal to $\ln(q / \mathcal{A}(0))$ has numerator $f(q - x) - |\ln \beta| x$
  (`integral_mbpAsymptoticFactor_zero_eq_log`), negating the printed numerator
  $|\ln \beta| x - f(q - x)$ (`eq_2_11_sign_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Finite-variance specialization and Lemma 1 (Eqs. (1.7), (2.1)–(2.9)) -/

section LemmaOne

/-- If a critical Markov branching process has finite second factorial moment
$\sum_{j=0}^\infty j (j - 1) a_j < \infty$, then $f''(1) > 0$, $f''(s) \to f''(1)$ as
$s \uparrow 1$, and `HasCriticalRegularVariation a 1 L` holds for
$L(x) = f(1 - 1 / x) x^2$ ($x > 1$, and $a_0$ for $x \le 1$) with
$L(x) \to f''(1) / 2$ as $x \to +\infty$. -/
theorem hasCriticalRegularVariation_of_summable_second_moment {a : ℕ → ℝ}
    (hcrit : IsCriticalMBP a)
    (hsumm : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * a j)) :
    let L : ℝ → ℝ := fun x ↦
      if 1 < x then mbpInfinitesimalPGF a (1 - 1 / x) * x ^ 2 else a 0
    0 < mbpInfinitesimalPGFDeriv2 a 1 ∧
      Tendsto (mbpInfinitesimalPGFDeriv2 a) (𝓝[<] 1) (𝓝 (mbpInfinitesimalPGFDeriv2 a 1)) ∧
      HasCriticalRegularVariation a 1 L ∧
      Tendsto L atTop (𝓝 (mbpInfinitesimalPGFDeriv2 a 1 / 2)) := by
  intro L
  have ha := hcrit.hasFiniteBranchingMean; have har := ha.isMarkovBranchingRates
  have hcoeff_nn : ∀ j : ℕ, 0 ≤ (j : ℝ) * ((j : ℝ) - 1) * a j := fun j ↦ by
    rcases j with _ | _ | k <;> [simp; simp; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k + 2))))
      (har.nonneg_of_ne_one (by omega))]
  have hpos2 : 0 < mbpInfinitesimalPGFDeriv2 a 1 := by
    obtain ⟨m, hm2, ham⟩ := har.exists_ge_two_pos
    have hsum1 : HasSum (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * a j * (1 : ℝ) ^ (j - 2))
        (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * a j) := by simpa using hsumm.hasSum
    rw [mbpInfinitesimalPGFDeriv2_apply, hsum1.tsum_eq]
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact (mul_pos (mul_pos (by linarith) (sub_pos.mpr hm1)) ham).trans_le
      (hsumm.le_tsum m fun j _ ↦ hcoeff_nn j)
  have hcont2 : ContinuousOn (mbpInfinitesimalPGFDeriv2 a) (Icc (-1 : ℝ) 1) := by
    rw [mbpInfinitesimalPGFDeriv2_def]
    refine continuousOn_tsum
      (fun j ↦ (continuous_const.mul (continuous_pow (j - 2))).continuousOn) hsumm.abs
      fun j s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * ((j : ℝ) - 1) * a j), abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hs))
  have htend2 : Tendsto (mbpInfinitesimalPGFDeriv2 a) (𝓝[<] 1)
      (𝓝 (mbpInfinitesimalPGFDeriv2 a 1)) :=
    (hcont2 1 (by norm_num)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)
  have hmono2 : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      mbpInfinitesimalPGFDeriv2 a u ≤ mbpInfinitesimalPGFDeriv2 a v := fun {u v} hu huv hv1 ↦ by
    rw [mbpInfinitesimalPGFDeriv2_apply, mbpInfinitesimalPGFDeriv2_apply]
    exact (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hcoeff_nn j) (pow_nonneg hu _))
      (fun j ↦ mul_le_of_le_one_right (hcoeff_nn j) (pow_le_one₀ hu (huv.trans hv1)))
      hsumm).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (hcoeff_nn j))
      (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hcoeff_nn j) (pow_nonneg (hu.trans huv) _))
        (fun j ↦ mul_le_of_le_one_right (hcoeff_nn j) (pow_le_one₀ (hu.trans huv) hv1)) hsumm)
  have hpinch : ∀ s ∈ Ico (0 : ℝ) 1,
      mbpInfinitesimalPGFDeriv2 a s / 2 ≤ mbpInfinitesimalPGF a s / (1 - s) ^ 2 ∧
        mbpInfinitesimalPGF a s / (1 - s) ^ 2 ≤ mbpInfinitesimalPGFDeriv2 a 1 / 2 := fun s hs ↦ by
    let r : ℝ := mbpInfinitesimalPGF a s / (1 - s) ^ 2
    let Φ : ℝ → ℝ := fun u ↦ mbpInfinitesimalPGF a u - r * (1 - u) ^ 2
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hΦ_cont : ContinuousOn Φ (Icc s 1) :=
      ((continuousOn_mbpInfinitesimalPGF har).mono
        (Icc_subset_Icc (by linarith [hs.1]) le_rfl)).sub
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    have hΦ_eq : Φ s = Φ 1 := by
      dsimp only [Φ, r]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1s.ne'), sub_self, mbpInfinitesimalPGF_one har,
        sub_self, zero_pow (by omega), mul_zero, sub_zero]
    have hΦ_deriv : ∀ u ∈ Ioo s 1,
        HasDerivAt Φ (mbpInfinitesimalPGFDeriv a u + 2 * r * (1 - u)) u := fun u hu ↦ by
      have hd1 := hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith [hs.1, hu.1], hu.2⟩)
      have hd2 : HasDerivAt (fun u : ℝ ↦ r * (1 - u) ^ 2) (-2 * r * (1 - u)) u :=
        ((((hasDerivAt_id' u).const_sub (1 : ℝ)).pow 2).const_mul r).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (by ring)
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hs.2 hΦ_cont hΦ_eq hΦ_deriv
    obtain ⟨d, hd, hd_eq⟩ := exists_hasDerivAt_eq_slope (mbpInfinitesimalPGFDeriv a)
      (mbpInfinitesimalPGFDeriv2 a) hc.2
      ((continuousOn_mbpInfinitesimalPGFDeriv ha).mono
        (Icc_subset_Icc (by linarith [hs.1, hc.1]) le_rfl))
      fun u hu ↦ hasDerivAt_mbpInfinitesimalPGFDeriv har
        (abs_lt.mpr ⟨by linarith [hs.1, hc.1, hu.1], hu.2⟩)
    rw [mbpInfinitesimalPGFDeriv_one ha, hcrit.branchingMean_eq_zero, zero_sub] at hd_eq
    have h1c : 0 < 1 - c := sub_pos.mpr hc.2
    have hr_eq : r = mbpInfinitesimalPGFDeriv2 a d / 2 := by
      have hfc : -mbpInfinitesimalPGFDeriv a c = 2 * r * (1 - c) := by linarith
      rw [hfc, mul_div_cancel_right₀ _ h1c.ne'] at hd_eq; linarith
    exact ⟨by linarith [hmono2 hs.1 (hc.1.trans hd.1).le hd.2.le],
      by linarith [hmono2 (hs.1.trans (hc.1.trans hd.1).le) hd.2.le le_rfl]⟩
  have htend_L : Tendsto L atTop (𝓝 (mbpInfinitesimalPGFDeriv2 a 1 / 2)) := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun x hx ↦
          sub_lt_self 1 (one_div_pos.mpr hx))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hlo_lim : Tendsto (fun x : ℝ ↦ mbpInfinitesimalPGFDeriv2 a (1 - 1 / x) / 2) atTop
        (𝓝 (mbpInfinitesimalPGFDeriv2 a 1 / 2)) := (htend2.comp hmap).div_const 2
    have hLx : ∀ {x : ℝ}, 1 < x → 1 - 1 / x ∈ Ico (0 : ℝ) 1 ∧
        L x = mbpInfinitesimalPGF a (1 - 1 / x) / (1 - (1 - 1 / x)) ^ 2 := fun {x} hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans hx
      refine ⟨⟨sub_nonneg.mpr (div_le_one_of_le₀ hx.le hx0.le),
        sub_lt_self 1 (one_div_pos.mpr hx0)⟩, ?_⟩
      dsimp only [L]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, sub_sub_cancel]
      field_simp [hx0.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (Filter.mem_of_superset (eventually_gt_atTop (1 : ℝ)) fun x hx ↦ by
        change mbpInfinitesimalPGFDeriv2 a (1 - 1 / x) / 2 ≤ L x
        rw [(hLx hx).2]; exact (hpinch _ (hLx hx).1).1)
      (Filter.mem_of_superset (eventually_gt_atTop (1 : ℝ)) fun x hx ↦ by
        change L x ≤ mbpInfinitesimalPGFDeriv2 a 1 / 2
        rw [(hLx hx).2]; exact (hpinch _ (hLx hx).1).2)
  have hL_meas : Measurable L := by
    let g : ℝ → ℝ := fun x ↦ mbpInfinitesimalPGF a (1 - 1 / max 1 x) * x ^ 2
    have hg_cont : Continuous g := by
      refine (((continuousOn_mbpInfinitesimalPGF har).comp_continuous
        (continuous_const.sub (continuous_const.div (continuous_const.max continuous_id)
          fun x ↦ (zero_lt_one.trans_le (le_max_left 1 x)).ne')) ?_).mul (continuous_id.pow 2))
      intro x; have hm : (1 : ℝ) ≤ max 1 x := le_max_left 1 x
      have hpos : (0 : ℝ) < max 1 x := zero_lt_one.trans_le hm
      change -1 ≤ 1 - 1 / max 1 x ∧ 1 - 1 / max 1 x ≤ 1
      exact ⟨by linarith [div_le_one_of_le₀ hm hpos.le], by linarith [one_div_pos.mpr hpos]⟩
    have heq_L : L = fun x : ℝ ↦ if 1 < x then g x else a 0 := by
      ext x; dsimp only [L, g]; split_ifs with hx <;> [rw [max_eq_right hx.le]; rfl]
    rw [heq_L]; exact Measurable.ite measurableSet_Ioi hg_cont.measurable measurable_const
  refine ⟨hpos2, htend2, ?_, htend_L⟩; rw [hasCriticalRegularVariation_iff]
  refine ⟨zero_lt_one, le_rfl,
    Asymptotics.IsSlowlyVarying.of_tendsto_nhds (half_pos hpos2) htend_L, hL_meas, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · dsimp only [L]; norm_num
  · have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hgt1 : 1 < 1 / (1 - s) := (one_lt_div h1s).mpr (by linarith)
    dsimp only [L]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt1 h), one_div_one_div,
      sub_sub_cancel, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [h1s.ne']

/-- Equivalence between $\beta < 1$ and non-criticality $\neg \mathrm{IsCriticalMBP}\;a$. -/
theorem mbpDecayBase_lt_one_iff_not_isCriticalMBP {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpDecayBase a < 1 ↔ ¬ IsCriticalMBP a := by
  rw [mbpDecayBase_lt_one_iff ha, isCriticalMBP_iff, not_and_or]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (not_not.mpr ha)⟩

/-- Exact non-critical factorization $R(t; s) = \mathcal{A}(t; s) \beta^t$ for any finite-mean
Markov branching process, $t \ge 0$, and $s \in [0, 1)$. -/
theorem lemma1_noncritical {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRemainder a t s = mbpAsymptoticFactorTime a t s * mbpDecayBase a ^ t := by
  have har := ha.isMarkovBranchingRates; let q : ℝ := mbpExtinctionProb a
  rcases eq_or_ne s q with rfl | hsq
  · dsimp only [q]
    rw [mbpRemainder_def, mbpAsymptoticFactorTime_def, mbpPGF_mbpExtinctionProb ha ht]; ring
  · have htraj : ∀ τ ∈ Icc (0 : ℝ) t,
        mbpPGF a τ s ∈ Ico (0 : ℝ) 1 ∧ mbpPGF a τ s ≠ q := fun τ hτ ↦
      mbpPGF_mem_Ico_and_ne_extinctionProb ha hτ.1 hs0 hs1 hsq
    let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
    let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}
    have hU_open : IsOpen U := by
      have heq : U = Ioo (-1 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' {0}ᶜ := by ext x; simp [U]
      rw [heq]; exact ((continuousOn_mbpInfinitesimalPGF har).mono
        Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
    have hIco_sub : Ico (0 : ℝ) 1 \ {q} ⊆ U := fun x hx ↦ ⟨⟨by linarith [hx.1.1], hx.1.2⟩,
      mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hx.1.1 hx.1.2 hx.2⟩
    have hcont_g : ContinuousOn g U :=
      (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
        fun x (hx : x ∈ U) (hsub : x - q = 0) ↦ by
          rw [sub_eq_zero.mp hsub] at hx
          exact hx.2 (mbpInfinitesimalPGF_mbpExtinctionProb har)).sub
        (ContinuousOn.div continuousOn_const ((continuousOn_mbpInfinitesimalPGF har).mono
          fun _ hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩) fun _ (hx : _ ∈ U) ↦ hx.2)
    have huIcc_sub : ∀ τ ∈ Icc (0 : ℝ) t, uIcc s (mbpPGF a τ s) ⊆ U := fun τ hτ x hx ↦ by
      refine hIco_sub ?_
      have hx_mem : x ∈ Icc (min s (mbpPGF a τ s)) (max s (mbpPGF a τ s)) := hx
      rcases lt_or_gt_of_ne hsq with hlt | hgt
      · have hF_lt := mbpPGF_lt_extinctionProb ha hτ.1 hs0 hlt
        exact ⟨⟨(le_min hs0 (mbpPGF_nonneg har τ ⟨hs0, hs1.le⟩)).trans hx_mem.1,
          (hx_mem.2.trans_lt (max_lt hlt hF_lt)).trans_le (mbpExtinctionProb_le_one har)⟩,
          (hx_mem.2.trans_lt (max_lt hlt hF_lt)).ne⟩
      · have hF_gt := extinctionProb_lt_mbpPGF ha hτ.1 hgt hs1
        exact ⟨⟨(mbpExtinctionProb_pos har).le.trans ((lt_min hgt hF_gt).trans_le hx_mem.1).le,
          hx_mem.2.trans_lt (max_lt hs1 (mbpPGF_lt_one_of_lt_one ha hτ.1 hs0 hs1))⟩,
          ((lt_min hgt hF_gt).trans_le hx_mem.1).ne'⟩
    let φ : ℝ → ℝ := fun τ ↦ Real.log (mbpPGF a τ s - q) - ∫ u in s..(mbpPGF a τ s), g u
    have hs_Icc : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hs1.le⟩
    have hcont_F : ContinuousOn (fun τ : ℝ ↦ mbpPGF a τ s) (Icc 0 t) :=
      (continuousOn_mbpPGF_Ici har hs_Icc).mono fun _ hτ ↦ hτ.1
    have hprim_at : ∀ τ ∈ Icc (0 : ℝ) t,
        HasDerivAt (fun y : ℝ ↦ ∫ u in s..y, g u) (g (mbpPGF a τ s)) (mbpPGF a τ s) :=
      fun τ hτ ↦ intervalIntegral.integral_hasDerivAt_right
        ((hcont_g.mono (huIcc_sub τ hτ)).intervalIntegrable)
        (hcont_g.stronglyMeasurableAtFilter hU_open _ (hIco_sub (htraj τ hτ)))
        (hcont_g.continuousAt (hU_open.mem_nhds (hIco_sub (htraj τ hτ))))
    have hcont_φ : ContinuousOn φ (Icc 0 t) :=
      (ContinuousOn.log (hcont_F.sub continuousOn_const)
        fun τ hτ ↦ sub_ne_zero.mpr (htraj τ hτ).2).sub
        fun τ hτ ↦ (hprim_at τ hτ).continuousAt.tendsto.comp (hcont_F τ hτ)
    have hφ_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt φ (mbpInfinitesimalPGFDeriv a q) τ :=
      fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc (0 : ℝ) t := ⟨hτ.1.le, hτ.2.le⟩
        have hd_F := hasDerivAt_mbpPGF har hτ.1 hs_Icc
        have hq_ne : mbpPGF a τ s - q ≠ 0 := sub_ne_zero.mpr (htraj τ hτ_Icc).2
        have hf_ne : mbpInfinitesimalPGF a (mbpPGF a τ s) ≠ 0 := (hIco_sub (htraj τ hτ_Icc)).2
        refine (((hd_F.sub_const q).log hq_ne).sub ((hprim_at τ hτ_Icc).comp τ hd_F)).congr_deriv
          ?_
        dsimp only [g]; field_simp [hf_ne, hq_ne]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_φ hφ_deriv
      (Continuous.intervalIntegrable continuous_const 0 t)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
    rw [show φ 0 = Real.log (s - q) by simp [φ, mbpPGF_zero_time, intervalIntegral.integral_same]]
      at hftc
    have hFt_ne : mbpPGF a t s - q ≠ 0 := sub_ne_zero.mpr (htraj t ⟨ht, le_rfl⟩).2
    have hlog_sub : Real.log (|mbpPGF a t s - q| / |s - q|) =
        (∫ u in s..(mbpPGF a t s), g u) + t * mbpInfinitesimalPGFDeriv a q := by
      rw [Real.log_div (abs_ne_zero.mpr hFt_ne) (abs_ne_zero.mpr (sub_ne_zero.mpr hsq)),
        Real.log_abs, Real.log_abs]; linarith
    have habs_ratio : |mbpPGF a t s - q| / |s - q| = mbpRemainder a t s / (q - s) := by
      rcases lt_or_gt_of_ne hsq with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr (mbpPGF_lt_extinctionProb ha ht hs0 hlt)),
          abs_of_neg (sub_neg.mpr hlt), neg_sub, neg_sub, mbpRemainder_def]
      · rw [abs_of_pos (sub_pos.mpr (extinctionProb_lt_mbpPGF ha ht hgt hs1)),
          abs_of_pos (sub_pos.mpr hgt), mbpRemainder_def,
          ← neg_sub q (mbpPGF a t s), ← neg_sub q s, neg_div_neg_eq]
    have hpow_eq : mbpDecayBase a ^ t = Real.exp (t * mbpInfinitesimalPGFDeriv a q) := by
      rw [mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    have hexp_eq : mbpRemainder a t s / (q - s) =
        Real.exp (∫ u in s..(mbpPGF a t s), g u) * mbpDecayBase a ^ t := by
      rw [← habs_ratio, ← Real.exp_log (div_pos (abs_pos.mpr hFt_ne)
        (abs_pos.mpr (sub_ne_zero.mpr hsq))), hlog_sub, Real.exp_add, hpow_eq]
    rw [mbpAsymptoticFactorTime_def]
    calc mbpRemainder a t s = (q - s) * (mbpRemainder a t s / (q - s)) :=
          (mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hsq))).symm
      _ = ((q - s) * Real.exp (∫ u in s..(mbpPGF a t s), g u)) * mbpDecayBase a ^ t := by
          rw [hexp_eq]; ring

/-- Under `HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`, the extinction
probability is $q = 1$ and `IsCriticalMBP a` holds. -/
theorem mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation
    {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    mbpExtinctionProb a = 1 ∧ IsCriticalMBP a := by
  have har := ha.isMarkovBranchingRates; rw [hasCriticalRegularVariation_iff] at hrv
  rcases hrv with ⟨hν0, _hν1, hL_sv, hL_meas, hf_rep⟩
  have hsub_pos : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun u (hu : u < 1) ↦ sub_pos.mpr hu)
    simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hinv_top : Tendsto (fun u : ℝ ↦ 1 / (1 - u)) (𝓝[<] 1) atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsub_pos
  have hq1 : mbpExtinctionProb a = 1 := by
    by_contra hq_ne
    have hq_lt1 : mbpExtinctionProb a < 1 := lt_of_le_of_ne (mbpExtinctionProb_le_one har) hq_ne
    obtain ⟨u, ⟨hu_max, hu1⟩, hLu⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsLT (max_lt zero_lt_one hq_lt1))
        (hinv_top.eventually hL_sv.eventually_pos))
    have hf_neg := mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har
      ((le_max_right 0 _).trans_lt hu_max) hu1
    have hf_pos : 0 < mbpInfinitesimalPGF a u := by
      rw [hf_rep u ⟨((le_max_left 0 _).trans_lt hu_max).le, hu1⟩]
      exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu1) (1 + ν)) hLu
    linarith
  refine ⟨hq1, (isCriticalMBP_iff a).mpr ⟨ha, ?_⟩⟩
  have h_slope : Tendsto (fun u : ℝ ↦ -mbpInfinitesimalPGF a u / (1 - u)) (𝓝[<] 1)
      (𝓝 (branchingMean a)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_mbpInfinitesimalPGF_Icc ha (s := 1) (by norm_num))
    rw [mbpInfinitesimalPGFDeriv_one ha] at hd
    have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[<] 1) (𝓝[Icc (-1 : ℝ) 1 \ {1}] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))
          fun u hu ↦ ⟨⟨hu.1.le, hu.2.le⟩, hu.2.ne⟩)
    refine (hd.comp hid).congr' (eventually_mem_nhdsWithin.mono fun u (hu : u < 1) ↦ ?_)
    change slope (mbpInfinitesimalPGF a) 1 u = -mbpInfinitesimalPGF a u / (1 - u)
    rw [slope_def_field, mbpInfinitesimalPGF_one har, sub_zero]
    field_simp [sub_ne_zero.mpr hu.ne, (sub_pos.mpr hu).ne']; ring
  have h_zero : Tendsto (fun u : ℝ ↦ -mbpInfinitesimalPGF a u / (1 - u)) (𝓝[<] 1) (𝓝 0) := by
    have hz : Tendsto (fun u : ℝ ↦ -((1 / (1 - u)) ^ (-ν) * L (1 / (1 - u)))) (𝓝[<] 1) (𝓝 0) :=
      by simpa [Function.comp_def] using
        ((hL_sv.tendsto_rpow_neg_mul_nhds_zero hL_meas hν0).comp hinv_top).neg
    refine hz.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ ?_)
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    change -((1 / (1 - u)) ^ (-ν) * L (1 / (1 - u))) = -mbpInfinitesimalPGF a u / (1 - u)
    rw [hf_rep u ⟨hu.1.le, hu.2⟩, one_div, Real.inv_rpow h1u.le, Real.rpow_neg h1u.le, inv_inv,
      Real.rpow_add h1u, Real.rpow_one]; field_simp [h1u.ne']
  exact tendsto_nhds_unique h_slope h_zero

/-- Change-of-variables representation of $\mathcal{M}(s)$ in the critical regularly varying
regime: for $s \in [0, 1)$, $\mathcal{M}(s) = \int_1^{1/(1 - s)} \frac{dx}{x^{1 - \nu} L(x)}$. -/
theorem mbpIntegralTransform_eq_integral_rpow {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hrv : HasCriticalRegularVariation a ν L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpIntegralTransform a s =
      ∫ x in (1 : ℝ)..(1 / (1 - s)), (x ^ (1 - ν) * L x)⁻¹ := by
  rw [hasCriticalRegularVariation_iff] at hrv
  rcases hrv with ⟨_hν0, _hν1, _hL_sv, _hL_meas, hf_rep⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  rw [mbpIntegralTransform_def, intervalIntegral.integral_of_le hs0,
    intervalIntegral.integral_of_le ((one_le_div h1s).mpr (by linarith))]
  let φ : ℝ → ℝ := fun x ↦ (1 - x)⁻¹
  have himg : φ '' Ioc (0 : ℝ) s = Ioc (1 : ℝ) (1 / (1 - s)) := by
    ext y; simp only [φ, mem_image, mem_Ioc, one_div]; constructor
    · rintro ⟨x, ⟨_hx0, hxs⟩, rfl⟩
      exact ⟨(one_lt_inv₀ (sub_pos.mpr (hxs.trans_lt hs1))).mpr (by linarith),
        inv_anti₀ h1s (by linarith)⟩
    · rintro ⟨hy1, hys⟩; have hy0 : 0 < y := zero_lt_one.trans hy1
      exact ⟨1 - y⁻¹, ⟨sub_pos.mpr ((inv_lt_one₀ hy0).mpr hy1),
        by linarith [(le_inv_comm₀ hy0 h1s).mp hys]⟩, by simp⟩
  have hφ_deriv : ∀ x ∈ Ioc (0 : ℝ) s, HasDerivWithinAt φ (((1 - x) ^ 2)⁻¹) (Ioc 0 s) x :=
    fun x hx ↦ ((((hasDerivAt_id' x).const_sub (1 : ℝ)).inv
      (sub_pos.mpr (hx.2.trans_lt hs1)).ne').congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioc (0 : ℝ) s) := fun x _ y _ hxy ↦ by linarith [inv_inj.mp hxy]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    hφ_deriv hφ_inj]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hs1)
  rw [smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    hf_rep x ⟨hx.1.le, hx.2.trans_lt hs1⟩]
  dsimp only [φ]; rw [one_div (1 - x), Real.inv_rpow h1x.le, ← Real.rpow_neg h1x.le]
  have hpow : (1 - x) ^ (1 + ν) = (1 - x) ^ 2 * (1 - x) ^ (-(1 - ν)) := by
    rw [← Real.rpow_natCast (1 - x) 2, ← Real.rpow_add h1x]; congr 1; push_cast; ring
  rw [hpow, one_div, mul_inv, mul_inv, mul_inv]; field_simp [pow_ne_zero 2 h1x.ne']

/-- Integral equation for $R(t; s)$ in the critical regularly varying regime: for $t \ge 0$ and
$s \in [0, 1)$, $\int_1^{1/R(t; s)} \frac{dx}{x^{1 - \nu} L(x)} = t + \mathcal{M}(s)$. -/
theorem integral_rpow_mbpRemainder_eq {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ x in (1 : ℝ)..(1 / mbpRemainder a t s), (x ^ (1 - ν) * L x)⁻¹ =
      t + mbpIntegralTransform a s := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hF_nn := mbpPGF_nonneg har t ⟨hs0, hs1.le⟩
  have hF_lt1 := mbpPGF_lt_one_of_lt_one ha ht hs0 hs1
  have hR_eq : mbpRemainder a t s = 1 - mbpPGF a t s := by rw [mbpRemainder_def, hq1]
  rw [hR_eq, ← mbpIntegralTransform_eq_integral_rpow hrv hF_nn hF_lt1]
  have h1 := integral_inv_mbpInfinitesimalPGF_eq ha ht hs0 hs1 (by rw [hq1]; exact hs1.ne)
  have hint : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < 1 →
      IntervalIntegrable (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) volume u v :=
    fun {u v} hu huv hv1 ↦ (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF har).mono fun x hx ↦
        ⟨by linarith [hu, hx.1], (hx.2.trans_lt hv1).le⟩)
      fun x (hx : x ∈ Icc u v) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (hu.trans hx.1) (by rw [hq1]; exact hx.2.trans_lt hv1)).ne').intervalIntegrable_of_Icc huv
  have hs_le_F : s ≤ mbpPGF a t s := by
    simpa [mbpPGF_zero_time] using
      monotoneOn_mbpPGF_time_of_le_extinctionProb ha hs0 (by rw [hq1]; exact hs1.le)
        (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  rw [mbpIntegralTransform_def, mbpIntegralTransform_def]
  conv_rhs => rw [← h1, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl hs0 hs1) (hint hs0 hs_le_F hF_lt1)).symm

/-- Interval integrability of $(u^{1 - \nu} L(u))^{-1}$ on $[y_1, y_2]$ for $y_1, y_2 \ge 1$ under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`. -/
theorem intervalIntegrable_rpow_mul_slowlyVarying_inv {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    IntervalIntegrable (fun u : ℝ ↦ (u ^ (1 - ν) * L u)⁻¹) volume y₁ y₂ := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  rw [hasCriticalRegularVariation_iff] at hrv
  rcases hrv with ⟨_hν0, _hν1, _hL_sv, hL_meas, hf_rep⟩
  suffices haux : ∀ {A B : ℝ}, 1 ≤ A → A ≤ B →
      IntervalIntegrable (fun u : ℝ ↦ (u ^ (1 - ν) * L u)⁻¹) volume A B by
    rcases le_total y₁ y₂ with hle | hge <;> [exact haux hy₁ hle; exact (haux hy₂ hge).symm]
  intro A B hA1 hAB
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · exact IntervalIntegrable.refl
  · let s₀ : ℝ := 1 - B⁻¹
    have hs₀_lt1 : s₀ < 1 := sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans (hA1.trans_lt hlt)))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuousOn_mbpInfinitesimalPGF har).mono
        (Icc_subset_Icc (by norm_num) hs₀_lt1.le)).inv₀ fun x hx ↦
          (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hx.1
            (by rw [hq1]; exact hx.2.trans_lt hs₀_lt1)).ne')
    refine IntervalIntegrable.mono_fun'
      (Continuous.intervalIntegrable (continuous_const : Continuous fun _ : ℝ ↦ |M|) A B)
      ((((measurable_id.pow_const (1 - ν)).mul hL_meas).inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hAB] at hu
    have hu1 : 1 < u := hA1.trans_lt hu.1; have hu0 : 0 < u := zero_lt_one.trans hu1
    have h1u0 : 0 < 1 - u⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hu1)
    have h1u_le : 1 - u⁻¹ ≤ s₀ := by dsimp only [s₀]; linarith [inv_anti₀ hu0 hu.2]
    have h_id : (u ^ (1 - ν) * L u)⁻¹ = u⁻¹ ^ 2 * (mbpInfinitesimalPGF a (1 - u⁻¹))⁻¹ := by
      have heq_f := hf_rep (1 - u⁻¹) ⟨h1u0.le, h1u_le.trans_lt hs₀_lt1⟩
      rw [sub_sub_cancel 1 u⁻¹, one_div, inv_inv] at heq_f
      have hpow : u⁻¹ ^ (1 + ν) = u⁻¹ ^ 2 * u ^ (1 - ν) := by
        rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, inv_pow,
          ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
        congr 1; push_cast; ring
      rw [heq_f, hpow, mul_assoc, mul_inv]; field_simp [pow_ne_zero 2 (inv_ne_zero hu0.ne')]
    rw [h_id, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq : u⁻¹ ^ 2 ≤ 1 := by
      have := inv_le_one_of_one_le₀ hu1.le; nlinarith [inv_nonneg.mpr hu0.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsq).trans (by
      simpa only [Real.norm_eq_abs, Pi.inv_apply] using
        (hM (1 - u⁻¹) ⟨h1u0.le, h1u_le⟩).trans (le_abs_self M))

/-- Karamata asymptotic product limit
$R(t; s)^\nu L(1 / R(t; s)) \cdot \nu (t + \mathcal{M}(s)) \to 1$ as $t \to +\infty$ in the
critical regularly varying regime. -/
theorem tendsto_mbpRemainder_rpow_mul_slowlyVarying {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpRemainder a t s ^ ν * L (1 / mbpRemainder a t s) *
        (ν * (t + mbpIntegralTransform a s))) atTop (𝓝 1) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  have hR_pos : ∀ t ≥ 0, 0 < mbpRemainder a t s := fun t ht ↦ by
    rw [mbpRemainder_def, hq1]; exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hs0 hs1)
  have hinv_top : Tendsto (fun t : ℝ ↦ 1 / mbpRemainder a t s) atTop atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_mbpRemainder_atTop ha hs0 hs1)
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ hR_pos t ht))
  have h_rpow_inv : ∀ {u : ℝ}, 0 < u → (u ^ (1 - ν) * L u)⁻¹ = u ^ (ν - 1) * (L u)⁻¹ :=
    fun {u} hu ↦ by rw [mul_inv, ← Real.rpow_neg hu.le]; congr 2; ring
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * (L u)⁻¹) (Ici 1) volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K hK hKc
    obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
    have hK_sub : K ⊆ Icc 1 (max 1 B) := fun x hx ↦ ⟨hK hx,
      ((le_abs_self x).trans (by simpa [Real.dist_eq] using hB hx)).trans (le_max_right _ _)⟩
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 1 B)).mp
      (intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv le_rfl (le_max_left 1 B))
    exact (hint.mono_set hK_sub).congr_fun
      (fun u hu ↦ h_rpow_inv (zero_lt_one.trans_le (hK hu))) hKc.measurableSet
  have h_kar := hL_sv.inv.isEquivalent_integral_rpow_mul hL_meas.inv (by linarith : -1 < ν - 1)
    zero_lt_one hloc
  have h_asymp : (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) ~[atTop]
      (fun x : ℝ ↦ x ^ ν * (L x)⁻¹ / ν) := by
    have heq1 : (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) =ᶠ[atTop]
        fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, u ^ (ν - 1) * (L u)⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hx] at hu; exact h_rpow_inv (zero_lt_one.trans_le hu.1)
    exact heq1.isEquivalent.trans (h_kar.trans (EventuallyEq.isEquivalent
      (Filter.Eventually.of_forall fun _ ↦ by ring_nf)))
  have h_eq_lhs : (fun t : ℝ ↦ ∫ u in (1 : ℝ)..(1 / mbpRemainder a t s),
      (u ^ (1 - ν) * L u)⁻¹) =ᶠ[atTop] fun t : ℝ ↦ t + mbpIntegralTransform a s :=
    Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ))
      fun t ht ↦ integral_rpow_mbpRemainder_eq ha hrv ht hs0 hs1
  have h_t_asymp := h_eq_lhs.symm.isEquivalent.trans (h_asymp.comp_tendsto hinv_top)
  have hM_nn : 0 ≤ mbpIntegralTransform a s := by
    rw [mbpIntegralTransform_def]
    exact intervalIntegral.integral_nonneg hs0 fun x hx ↦
      one_div_nonneg.mpr (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hx.1
        (by rw [hq1]; exact hx.2.trans_lt hs1)).le
  have h_lim1 := (Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t (ht : 0 < t) ↦
      inv_ne_zero (by linarith))).mp h_t_asymp.symm.inv
  refine h_lim1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hinv_top.eventually hL_sv.eventually_ne_zero] with t ht hL_ne
  have hR_t := hR_pos t ht.le
  change ((1 / mbpRemainder a t s) ^ ν * (L (1 / mbpRemainder a t s))⁻¹ / ν)⁻¹ /
      (t + mbpIntegralTransform a s)⁻¹ =
    mbpRemainder a t s ^ ν * L (1 / mbpRemainder a t s) * (ν * (t + mbpIntegralTransform a s))
  rw [one_div (mbpRemainder a t s), Real.inv_rpow hR_t.le, ← one_div]
  field_simp [hR_t.ne', (Real.rpow_pos_of_pos hR_t ν).ne', hL_ne, hν0.ne',
    (by linarith : t + mbpIntegralTransform a s ≠ 0)]

/-- The canonical critical norming function $\mathcal{N}(t) = (\nu t)^{1/\nu} q(t)$ satisfies
`IsCriticalNormingSeq L ν`. -/
theorem isCriticalNormingSeq_mbpCriticalNorming {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    IsCriticalNormingSeq L ν (mbpCriticalNorming a ν) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, _hL_sv, _hL_meas, hf_rep⟩
  have hq_pos : ∀ t ≥ 0, 0 < mbpSurvivalProb a t := fun t ht ↦ by
    rw [mbpSurvivalProb_def, hq1]
    exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht le_rfl zero_lt_one)
  rw [isCriticalNormingSeq_iff]; refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [mbpCriticalNorming_def]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν)) (hq_pos t ht.le)
  · have hinv0 : Tendsto (fun t : ℝ ↦ 1 / mbpRemainder a t 0) atTop atTop := by
      simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_mbpRemainder_atTop ha le_rfl zero_lt_one)
          (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t (ht : 0 ≤ t) ↦ by
            change 0 < mbpRemainder a t 0; rw [mbpRemainder_def, ← mbpSurvivalProb_def]
            exact hq_pos t ht))
    refine hinv0.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mbpCriticalNorming_def, mbpRemainder_def, ← mbpSurvivalProb_def]
    field_simp [(hq_pos t ht.le).ne', (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν)).ne']
  · have hlim0 := tendsto_mbpRemainder_rpow_mul_slowlyVarying ha hrv le_rfl zero_lt_one
    simp only [mbpIntegralTransform_zero, add_zero] at hlim0
    have hpow :=
      (Real.continuousAt_rpow_const (1 : ℝ) (1 / ν) (Or.inl one_ne_zero)).tendsto.comp hlim0
    rw [Real.one_rpow] at hpow; refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hνt : 0 < ν * t := mul_pos hν0 ht; have hqt := hq_pos t ht.le
    have hsurv : mbpSurvivalProb a t = mbpRemainder a t 0 := by
      rw [mbpSurvivalProb_def, mbpRemainder_def]
    have hR0 : 0 < mbpRemainder a t 0 := hsurv ▸ hqt
    have hratio : (ν * t) ^ (1 / ν) / mbpCriticalNorming a ν t = 1 / mbpRemainder a t 0 := by
      rw [mbpCriticalNorming_def, hsurv]
      field_simp [hR0.ne', (Real.rpow_pos_of_pos hνt (1 / ν)).ne']
    have hL_nn : 0 ≤ L (1 / mbpRemainder a t 0) := by
      have hF_nn := mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩
      have hF_lt1 := mbpPGF_lt_one_of_lt_one ha ht.le le_rfl zero_lt_one
      have hf := hf_rep (mbpPGF a t 0) ⟨hF_nn, hF_lt1⟩
      rw [show mbpRemainder a t 0 = 1 - mbpPGF a t 0 by rw [mbpRemainder_def, hq1]]
      exact nonneg_of_mul_nonneg_right
        (hf ▸ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hF_nn (by rwa [hq1])).le)
        (Real.rpow_pos_of_pos (sub_pos.mpr hF_lt1) _)
    dsimp only [Function.comp_apply]
    rw [hratio, mbpCriticalNorming_def, hsurv,
      show mbpRemainder a t 0 ^ ν * L (1 / mbpRemainder a t 0) * (ν * t) =
        ((ν * t) * mbpRemainder a t 0 ^ ν) * L (1 / mbpRemainder a t 0) by ring,
      Real.mul_rpow (mul_nonneg hνt.le (Real.rpow_nonneg hR0.le _)) hL_nn,
      Real.mul_rpow hνt.le (Real.rpow_nonneg hR0.le _),
      ← Real.rpow_mul hR0.le, mul_one_div_cancel hν0.ne', Real.rpow_one]

/-- Critical remainder asymptotic equivalence: under `HasFiniteBranchingMean a`,
`HasCriticalRegularVariation a ν L`, and `IsCriticalNormingSeq L ν N`, for any $s \in [0, 1)$,
$R(t; s) \sim \frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}}
\left(1 + \frac{\mathcal{M}(s)}{t}\right)^{-1/\nu}$ as $t \to +\infty$. -/
theorem lemma1_critical {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    (hN : IsCriticalNormingSeq L ν N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (fun t : ℝ ↦ mbpRemainder a t s) ~[atTop]
      (fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν) *
        (1 + mbpIntegralTransform a s / t) ^ (-(1 / ν))) := by
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  rw [isCriticalNormingSeq_iff] at hN; rcases hN with ⟨hN_pos, hy_top, hN_lim⟩
  have hR_pos : ∀ t ≥ 0, 0 < mbpRemainder a t s := fun t ht ↦ by
    rw [mbpRemainder_def, hq1]; exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hs0 hs1)
  let y : ℝ → ℝ := fun t ↦ (ν * t) ^ (1 / ν) / N t
  let z : ℝ → ℝ := fun t ↦ 1 / mbpRemainder a t s
  have hz_top : Tendsto z atTop atTop := by
    simpa [z, Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_mbpRemainder_atTop ha hs0 hs1)
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ hR_pos t ht))
  have hgy : (fun t : ℝ ↦ y t ^ (-ν) * L (y t)) ~[atTop] (fun t : ℝ ↦ 1 / (ν * t)) := by
    have hN_pow :=
      (Real.continuousAt_rpow_const (1 : ℝ) ν (Or.inl one_ne_zero)).tendsto.comp hN_lim
    rw [Real.one_rpow] at hN_pow
    refine Asymptotics.isEquivalent_of_tendsto_one (hN_pow.congr' ?_)
    filter_upwards [hN_pos, hy_top.eventually hL_sv.eventually_pos, eventually_gt_atTop (0 : ℝ)]
      with t hNt hL_pos ht
    have hνt : 0 < ν * t := mul_pos hν0 ht
    change (N t * L (y t) ^ (1 / ν)) ^ ν = (y t ^ (-ν) * L (y t)) / (1 / (ν * t))
    rw [Real.mul_rpow hNt.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le,
      one_div_mul_cancel hν0.ne', Real.rpow_one]; dsimp only [y]
    rw [Real.rpow_neg (div_pos (Real.rpow_pos_of_pos hνt (1 / ν)) hNt).le,
      Real.div_rpow (Real.rpow_nonneg hνt.le _) hNt.le,
      ← Real.rpow_mul hνt.le, one_div_mul_cancel hν0.ne', Real.rpow_one, inv_div]
    field_simp [hνt.ne', hNt.ne']
  have hgz : (fun t : ℝ ↦ z t ^ (-ν) * L (z t)) ~[atTop] (fun t : ℝ ↦ 1 / (ν * t)) := by
    have h2 : Tendsto (fun t : ℝ ↦ (t + mbpIntegralTransform a s) / t) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := mbpIntegralTransform a s)).div_atTop tendsto_id)
      rw [add_zero] at h
      refine h.congr' (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t (ht : 0 < t) ↦
        by change 1 + mbpIntegralTransform a s / t = (t + mbpIntegralTransform a s) / t
           rw [add_div, div_self ht.ne'])
    have h3 := (tendsto_mbpRemainder_rpow_mul_slowlyVarying ha hrv hs0 hs1).div h2 one_ne_zero
    rw [div_one] at h3; refine Asymptotics.isEquivalent_of_tendsto_one (h3.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hR_t := hR_pos t ht.le
    have hM_nn : 0 ≤ mbpIntegralTransform a s := by
      rw [mbpIntegralTransform_def]
      exact intervalIntegral.integral_nonneg hs0 fun x hx ↦ one_div_nonneg.mpr
        (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha.isMarkovBranchingRates
          hx.1 (by rw [hq1]; exact hx.2.trans_lt hs1)).le
    change (mbpRemainder a t s ^ ν * L (1 / mbpRemainder a t s) *
        (ν * (t + mbpIntegralTransform a s))) / ((t + mbpIntegralTransform a s) / t) =
      (z t ^ (-ν) * L (z t)) / (1 / (ν * t))
    dsimp only [z]; rw [one_div (mbpRemainder a t s), Real.inv_rpow hR_t.le,
      ← Real.rpow_neg hR_t.le, neg_neg, ← one_div (mbpRemainder a t s)]
    field_simp [(mul_pos hν0 ht).ne', ht.ne', (by linarith : t + mbpIntegralTransform a s ≠ 0),
      (Real.rpow_pos_of_pos hR_t ν).ne']
  have hyz : y ~[atTop] z :=
    (hL_sv.rpow_mul (-ν)).isEquivalent_of_comp_isEquivalent
      ((measurable_id.pow_const (-ν)).mul hL_meas) (neg_ne_zero.mpr hν0.ne') hy_top hz_top
      (hgy.trans hgz.symm)
  have hz_inv : (fun t : ℝ ↦ mbpRemainder a t s) =ᶠ[atTop] z⁻¹ :=
    Filter.Eventually.of_forall fun t ↦ by dsimp only [z, Pi.inv_apply]; rw [one_div, inv_inv]
  have hy_inv : y⁻¹ =ᶠ[atTop] fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν) :=
    Filter.Eventually.of_forall fun t ↦ by dsimp only [y, Pi.inv_apply]; rw [inv_div]
  have hR_main : (fun t : ℝ ↦ mbpRemainder a t s) ~[atTop]
      (fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν)) :=
    hz_inv.isEquivalent.trans (hyz.symm.inv.trans hy_inv.isEquivalent)
  have hfac : (fun t : ℝ ↦ (1 + mbpIntegralTransform a s / t) ^ (-(1 / ν))) ~[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hbase : Tendsto (fun t : ℝ ↦ 1 + mbpIntegralTransform a s / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := mbpIntegralTransform a s)).div_atTop tendsto_id)
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hpow := (Real.continuousAt_rpow_const (1 : ℝ) (-(1 / ν))
      (Or.inl one_ne_zero)).tendsto.comp hbase
    rw [Real.one_rpow] at hpow; simpa [Function.comp_def, Pi.div_def] using hpow
  have hmul1 : (fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν)) =ᶠ[atTop]
      fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν) * 1 :=
    Filter.Eventually.of_forall fun _ ↦ (mul_one _).symm
  exact (hR_main.trans hmul1.isEquivalent).trans (Asymptotics.IsEquivalent.refl.mul hfac.symm)

end LemmaOne

/-! ### 2. Logarithmic moment equivalences & Sevastyanov–Yang integrability -/

section XLogXAndIntegrability

/-- Equivalence of `HasMQPLogCondition a` with the scaled offspring $x \log x$ series
$\sum_{j=0}^\infty a_j q^{j - 1} j \ln j < \infty$. -/
theorem hasMQPLogCondition_iff_summable_scaled (a : ℕ → ℝ) :
    HasMQPLogCondition a ↔
      Summable (fun j : ℕ ↦ a j * mbpExtinctionProb a ^ (j - 1) * (j : ℝ) * Real.log j) := by
  rw [hasMQPLogCondition_iff, ← summable_nat_add_iff 2]
  conv_rhs => rw [← summable_nat_add_iff 2]
  exact summable_congr fun j ↦ by rw [mqpIntensity_of_ge_two a (by omega)]; ring

/-- The offspring $x \log x$ condition `HasXLogXCondition a` implies `HasMQPLogCondition a`. -/
theorem hasMQPLogCondition_of_hasXLogXCondition {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (hx : HasXLogXCondition a) : HasMQPLogCondition a := by
  rw [hasMQPLogCondition_iff_summable_scaled, ← summable_nat_add_iff 2]
  rw [hasXLogXCondition_iff, ← summable_nat_add_iff 2] at hx
  have hq0 : 0 ≤ mbpExtinctionProb a := (mbpExtinctionProb_pos ha).le
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one ha
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hx
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha.nonneg_of_ne_one (j := j + 2) (by omega))
      (pow_nonneg hq0 _)) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_cast; omega))
  · have h1 := mul_le_of_le_one_right (ha.nonneg_of_ne_one (j := j + 2) (by omega))
      (pow_le_one₀ hq0 hq1 (n := j + 2 - 1))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      (Real.log_nonneg (by norm_cast; omega))

/-- Every supercritical Markov branching process satisfies `HasMQPLogCondition a`
since $q < 1$. -/
theorem hasMQPLogCondition_of_isSupercriticalMBP {a : ℕ → ℝ} (hs : IsSupercriticalMBP a) :
    HasMQPLogCondition a := by
  have ha := hs.hasFiniteBranchingMean; have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a < 1 := (mbpExtinctionProb_lt_one_iff ha).mpr hs.branchingMean_pos
  rw [hasMQPLogCondition_iff_summable_scaled, ← summable_nat_add_iff 2]
  let B : ℝ := ∑' k : ℕ, |a k|
  have hq_norm : ‖mbpExtinctionProb a‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hdom : Summable (fun j : ℕ ↦
      (B / mbpExtinctionProb a) * (((j + 2 : ℕ) : ℝ) ^ 2 * mbpExtinctionProb a ^ (j + 2))) :=
    ((summable_nat_add_iff 2).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hq_norm)).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hdom
  · exact mul_nonneg (mul_nonneg (mul_nonneg (har.nonneg_of_ne_one (j := j + 2) (by omega))
      (pow_nonneg hq0.le _)) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_cast; omega))
  · have ha_le : a (j + 2) ≤ B :=
      (le_abs_self _).trans (har.summable_abs.le_tsum (j + 2) fun _ _ ↦ abs_nonneg _)
    have hlog_le : Real.log ((j + 2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hpow : mbpExtinctionProb a ^ (j + 2 - 1) =
        mbpExtinctionProb a ^ (j + 2) / mbpExtinctionProb a := by
      rw [show j + 2 - 1 = j + 1 by omega,
        show mbpExtinctionProb a ^ (j + 2) = mbpExtinctionProb a ^ (j + 1) * mbpExtinctionProb a
          by ring, mul_div_cancel_right₀ _ hq0.ne']
    calc a (j + 2) * mbpExtinctionProb a ^ (j + 2 - 1) * ((j + 2 : ℕ) : ℝ) *
            Real.log ((j + 2 : ℕ) : ℝ)
        ≤ B * mbpExtinctionProb a ^ (j + 2 - 1) * ((j + 2 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
          gcongr
      _ = (B / mbpExtinctionProb a) *
            (((j + 2 : ℕ) : ℝ) ^ 2 * mbpExtinctionProb a ^ (j + 2)) := by rw [hpow]; ring

private lemma one_sub_pow_sub_one_add_mul_eq (j : ℕ) (x : ℝ) :
    (1 - x) ^ j - 1 + (j : ℝ) * x =
      x ^ 2 * ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r := by
  induction j with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ n =>
      rw [show n + 1 + 1 - 1 = n + 1 by omega]; rw [show n + 1 - 1 = n by omega] at ih
      have hgeom : x * ∑ r ∈ Finset.range (n + 1), (1 - x) ^ r = 1 - (1 - x) ^ (n + 1) := by
        have h := geom_sum_mul (1 - x) (n + 1); rw [show (1 - x) - 1 = -x by ring] at h; linarith
      have hx2 : x ^ 2 * ∑ r ∈ Finset.range (n + 1), (1 - x) ^ r =
          x * (1 - (1 - x) ^ (n + 1)) := by rw [sq, mul_assoc, hgeom]
      have hsum : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsum, Finset.sum_insert (by simp), mul_add, ← ih, hx2, pow_succ]; push_cast; ring

private lemma integral_taylorQuotient_bounds {j : ℕ} (hj : 2 ≤ j) :
    (1 / 4 : ℝ) * (j : ℝ) * Real.log j ≤
      ∫ x in (0 : ℝ)..1,
        ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r ∧
    ∫ x in (0 : ℝ)..1,
        ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r ≤
      (j : ℝ) * (1 + Real.log j) := by
  have heval : ∫ x in (0 : ℝ)..1,
        ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r =
      ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ := by
    rw [intervalIntegral.integral_finsetSum (f := fun m x ↦ ∑ r ∈ Finset.range m, (1 - x) ^ r)
      fun m _ ↦ (continuous_finsetSum _ fun r _ ↦
        (continuous_const.sub continuous_id).pow r).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun r x ↦ (1 - x) ^ r) fun r _ ↦
      ((continuous_const.sub continuous_id).pow r).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
      at hcomp
    simpa [one_div] using hcomp
  rw [heval]
  have hharm_le : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ ≤ 1 + Real.log m := fun m hm ↦ by
    cases m with
    | zero => omega
    | succ k =>
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hn1 hn2)
        rw [Real.log_div hn1.ne' hn2.ne',
          show ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -((n + 2 : ℕ) : ℝ)⁻¹ by
            push_cast; field_simp [hn2.ne']; ring] at h
        rw [show (((n + 1 : ℕ) : ℝ) + 1)⁻¹ = ((n + 2 : ℕ) : ℝ)⁻¹ by push_cast; ring]
        linarith [ih (by omega)]
  have hharm_ge : ∀ m : ℕ, Real.log ((m + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      rw [Real.log_div hk2.ne' hk1.ne',
        show ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ by
          push_cast; field_simp [hk1.ne']; ring] at h
      rw [show ((k : ℝ) + 1)⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ by push_cast; ring]; linarith
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum fun m _ ↦ hharm_ge m)
    rcases lt_or_ge j 4 with hj4 | hj4
    · interval_cases j
      · simp; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      · rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
        norm_num; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
          Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    · let a₀ : ℕ := j / 2
      have h1 : ∑ m ∈ Finset.Icc a₀ (j - 1), Real.log ((m + 1 : ℕ) : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 (j - 1), Real.log ((m + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega : 1 ≤ a₀) le_rfl)
          fun m _ _ ↦ Real.log_nonneg (by norm_cast; omega)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : ((Finset.Icc a₀ (j - 1)).card : ℝ) * Real.log ((j : ℝ) / 2) ≤
          ∑ m ∈ Finset.Icc a₀ (j - 1), Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun m hm ↦ Real.log_le_log (div_pos hj_pos two_pos) ?_
        have hm1 := (Finset.mem_Icc.mp hm).1
        linarith [show (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) by
          exact_mod_cast (by omega : j ≤ 2 * (m + 1))]
      have hcard : (j : ℝ) / 2 ≤ ((Finset.Icc a₀ (j - 1)).card : ℝ) := by
        rw [Nat.card_Icc]; linarith [show (j : ℝ) ≤ 2 * ((j - 1 + 1 - a₀ : ℕ) : ℝ) by
          exact_mod_cast (by omega : j ≤ 2 * (j - 1 + 1 - a₀))]
      have h4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
      have hlog_half : Real.log (j : ℝ) / 2 ≤ Real.log ((j : ℝ) / 2) := by
        rw [Real.log_div hj_pos.ne' two_ne_zero]
        have hsq := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 2 ≤ (j : ℝ) by linarith)
        rw [Real.log_pow] at hsq; push_cast at hsq; linarith
      calc (1 / 4 : ℝ) * (j : ℝ) * Real.log j = ((j : ℝ) / 2) * (Real.log j / 2) := by ring
        _ ≤ ((Finset.Icc a₀ (j - 1)).card : ℝ) * Real.log ((j : ℝ) / 2) :=
            mul_le_mul hcard hlog_half (by positivity) (Nat.cast_nonneg _)
        _ ≤ ∑ m ∈ Finset.Icc 1 (j - 1), Real.log ((m + 1 : ℕ) : ℝ) := h2.trans h1
  · have hsum : ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ ≤
        ∑ _m ∈ Finset.Icc 1 (j - 1), (1 + Real.log (j : ℝ)) :=
      Finset.sum_le_sum fun m hm ↦ (hharm_le m (Finset.mem_Icc.mp hm).1).trans (by
        have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hmj : (m : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le j 1)
        linarith [Real.log_le_log hm1 hmj])
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : j - 1 + 1 - 1 ≤ j))
      (by linarith [Real.log_nonneg (by norm_cast; omega : (1 : ℝ) ≤ j)]))

private lemma mbpScaledInfinitesimalPGF_add_deriv_mul_eq_tsum {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mbpScaledInfinitesimalPGF a (1 - x) +
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * x =
      ∑' j : ℕ, if j < 2 then 0 else
        a j * mbpExtinctionProb a ^ (j - 1) * ((1 - x) ^ j - 1 + (j : ℝ) * x) := by
  have har := ha.isMarkovBranchingRates; set q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har; have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hq1x : |q * (1 - x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hx.2))]
    exact (mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hx.2)).trans (by linarith [hx.1])
  have hq_abs : |q| ≤ 1 := by rw [abs_of_pos hq0]; exact hq1
  have h1 := (summable_mbpInfinitesimalPGF har hq1x).div_const q
  have h2 := (summable_mbpInfinitesimalPGF har hq_abs).div_const q
  have h3 := (summable_mbpInfinitesimalPGFDeriv ha hq_abs).mul_right x
  have h0 : mbpInfinitesimalPGF a q / q = 0 := by
    rw [mbpInfinitesimalPGF_mbpExtinctionProb har, zero_div]
  rw [show mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x =
      ∑' j : ℕ, (a j * (q * (1 - x)) ^ j / q - a j * q ^ j / q +
        (j : ℝ) * a j * q ^ (j - 1) * x) by
    rw [mbpScaledInfinitesimalPGF_apply, ← sub_zero (mbpInfinitesimalPGF a (q * (1 - x)) / q),
      ← h0, mbpInfinitesimalPGF_apply, mbpInfinitesimalPGF_apply, mbpInfinitesimalPGFDeriv_apply,
      ← tsum_div_const, ← tsum_div_const, ← tsum_mul_right,
      ← h1.tsum_sub h2, ← (h1.sub h2).tsum_add h3]]
  refine tsum_congr fun j ↦ ?_; rcases j with _ | _ | k
  · simp
  · simp; field_simp [hq0.ne']; ring
  · simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
      mul_pow, pow_succ q (k + 1)]
    field_simp [hq0.ne']

/-- Sevastyanov–Yang integrability criterion: in the non-critical regime (`¬ IsCriticalMBP a`),
$g(u) = \frac{1}{u - q} - \frac{f'(q)}{f(u)}$ is integrable on $(0, q)$ if and only if
`HasMQPLogCondition a` holds. -/
theorem integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) :
    IntegrableOn (fun u : ℝ ↦ 1 / (u - mbpExtinctionProb a) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)
      (Ioo (0 : ℝ) (mbpExtinctionProb a)) volume ↔ HasMQPLogCondition a := by
  have har := ha.isMarkovBranchingRates; let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har; have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hlogβ_pos : 0 < -Real.log (mbpDecayBase a) :=
    neg_pos.mpr (Real.log_neg (mbpDecayBase_pos a)
      ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc))
  have hfq_eq : mbpInfinitesimalPGFDeriv a q = Real.log (mbpDecayBase a) := by
    rw [mbpDecayBase_def, Real.log_exp]
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  let ψ : ℝ → ℝ := fun x ↦ q * (1 - x)
  have hψ_img : ψ '' Ioo (0 : ℝ) 1 = Ioo 0 q := by
    ext u; simp only [ψ, mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨_hx0, hx1⟩, hx⟩ ↦ hx ▸ ⟨mul_pos hq0 (sub_pos.mpr hx1),
        mul_lt_of_lt_one_right hq0 (by linarith)⟩,
      fun ⟨hu0, huq⟩ ↦ ⟨1 - u / q, ⟨sub_pos.mpr ((div_lt_one hq0).mpr huq),
        by linarith [div_pos hu0 hq0]⟩, by field_simp [hq0.ne']; ring⟩⟩
  have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-q) (Ioo 0 1) x := fun x _ ↦
    ((((hasDerivAt_id' x).const_sub (1 : ℝ)).const_mul q).congr_deriv (by ring)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo (0 : ℝ) 1) := fun _ _ _ _ hxy ↦ by
    linarith [mul_left_cancel₀ hq0.ne' hxy]
  have hchange : IntegrableOn g (Ioo 0 q) volume ↔
      IntegrableOn (fun x : ℝ ↦ -(g (q * (1 - x)) * q)) (Ioo 0 1) volume := by
    rw [← hψ_img, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hψ_deriv hψ_inj]
    simp only [abs_neg, abs_of_pos hq0, smul_eq_mul, ψ]
    rw [show (fun x : ℝ ↦ q * g (q * (1 - x))) = fun x ↦ g (q * (1 - x)) * q by ext x; ring,
      ← integrableOn_neg_iff]; rfl
  rw [hchange, hasMQPLogCondition_iff_summable_scaled]
  let h : ℝ → ℝ := fun x ↦ -(g (q * (1 - x)) * q)
  let T : ℕ → ℝ → ℝ := fun j x ↦ if j < 2 then 0 else
    a j * q ^ (j - 1) * ∑ m ∈ Finset.Icc 1 (j - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r
  have hT_nn : ∀ j x, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ T j x := fun j x hx ↦ by
    dsimp only [T]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (har.nonneg_of_ne_one (by omega)) (pow_nonneg hq0.le _))
        (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hx.2.le) _)
  have hT_meas : ∀ j, Measurable (T j) := fun j ↦ by
    dsimp only [T]; split_ifs
    · exact measurable_const
    · exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        Finset.measurable_sum _ fun r _ ↦ (measurable_const.sub measurable_id).pow_const r)
  have h_sum_T : ∀ x ∈ Ioo (0 : ℝ) 1,
      (mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x) / x ^ 2 =
        ∑' j : ℕ, T j x := fun x hx ↦ by
    rw [mbpScaledInfinitesimalPGF_add_deriv_mul_eq_tsum ha ⟨hx.1.le, hx.2.le⟩, ← tsum_div_const]
    refine tsum_congr fun j ↦ ?_; dsimp only [T]; split_ifs
    · simp
    · rw [one_sub_pow_sub_one_add_mul_eq j x]; dsimp only [q]; field_simp [hx.1.ne']
  have h_pinch : ∀ x ∈ Ioo (0 : ℝ) 1, (q / a 0) * (∑' j : ℕ, T j x) ≤ h x ∧
        h x ≤ (-Real.log (mbpDecayBase a))⁻¹ * (∑' j : ℕ, T j x) := fun x hx ↦ by
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hf_pos : 0 < mbpScaledInfinitesimalPGF a (1 - x) :=
      mbpScaledInfinitesimalPGF_pos har ⟨h1x.1, by linarith [hx.1]⟩
    have hf_lo : -Real.log (mbpDecayBase a) * x ≤ mbpScaledInfinitesimalPGF a (1 - x) := by
      simpa [sub_sub_cancel] using
        neg_log_mbpDecayBase_mul_one_sub_le_mbpScaledInfinitesimalPGF ha h1x
    have hf_hi : mbpScaledInfinitesimalPGF a (1 - x) ≤ a 0 / q * x := by
      simpa [sub_sub_cancel] using
        mbpScaledInfinitesimalPGF_le_div_mbpExtinctionProb_mul_one_sub har h1x
    have hnum_nn :
        0 ≤ mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x := by
      rw [hfq_eq]; linarith
    have hh_eq : h x = (mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x) /
        (x * mbpScaledInfinitesimalPGF a (1 - x)) := by
      dsimp only [h, g]
      rw [show mbpInfinitesimalPGF a (q * (1 - x)) = q * mbpScaledInfinitesimalPGF a (1 - x) by
        rw [mbpScaledInfinitesimalPGF_apply, mul_div_cancel₀ _ hq0.ne'],
        show q * (1 - x) - q = -(q * x) by ring]
      field_simp [hq0.ne', hx.1.ne', hf_pos.ne']; ring
    rw [← h_sum_T x hx, hh_eq]; constructor
    · rw [show q / a 0 * ((mbpScaledInfinitesimalPGF a (1 - x) +
            mbpInfinitesimalPGFDeriv a q * x) / x ^ 2) =
          (q * (mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x)) /
            (a 0 * x ^ 2) by ring,
        div_le_div_iff₀ (mul_pos har.a_zero_pos (sq_pos_of_pos hx.1)) (mul_pos hx.1 hf_pos)]
      have h1 : q * (x * mbpScaledInfinitesimalPGF a (1 - x)) ≤ a 0 * x ^ 2 := by
        have := mul_le_mul_of_nonneg_left hf_hi (mul_nonneg hq0.le hx.1.le)
        have hrew : q * x * (a 0 / q * x) = a 0 * x ^ 2 := by field_simp [hq0.ne']
        linarith
      nlinarith
    · rw [show (-Real.log (mbpDecayBase a))⁻¹ * ((mbpScaledInfinitesimalPGF a (1 - x) +
            mbpInfinitesimalPGFDeriv a q * x) / x ^ 2) =
          (mbpScaledInfinitesimalPGF a (1 - x) + mbpInfinitesimalPGFDeriv a q * x) /
            ((-Real.log (mbpDecayBase a)) * x ^ 2) by ring,
        div_le_div_iff₀ (mul_pos hx.1 hf_pos) (mul_pos hlogβ_pos (sq_pos_of_pos hx.1))]
      have h2 :
          (-Real.log (mbpDecayBase a)) * x ^ 2 ≤ x * mbpScaledInfinitesimalPGF a (1 - x) := by
        have := mul_le_mul_of_nonneg_left hf_lo hx.1.le
        linarith [show x * (-Real.log (mbpDecayBase a) * x) =
          (-Real.log (mbpDecayBase a)) * x ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h2 hnum_nn
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 1)) :=
    (ContinuousOn.neg (ContinuousOn.mul ((ContinuousOn.div continuousOn_const
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub continuousOn_const)
      fun x (hx : x ∈ Ioo 0 1) ↦ by
        change q * (1 - x) - q ≠ 0; rw [show q * (1 - x) - q = -(q * x) by ring]
        exact neg_ne_zero.mpr (mul_pos hq0 hx.1).ne').sub
      (ContinuousOn.div continuousOn_const ((continuousOn_mbpInfinitesimalPGF har).comp
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun x (hx : x ∈ Ioo 0 1) ↦ ⟨by change -1 ≤ q * (1 - x); nlinarith [hq0, hx.2],
          by change q * (1 - x) ≤ 1; nlinarith [hq1, hx.1]⟩)
        fun x (hx : x ∈ Ioo 0 1) ↦ by
          change mbpInfinitesimalPGF a (q * (1 - x)) ≠ 0
          exact (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
            (mul_nonneg hq0.le (by linarith [hx.2]))
            (mul_lt_of_lt_one_right hq0 (by linarith [hx.1]))).ne'))
      continuousOn_const)).aestronglyMeasurable measurableSet_Ioo
  have hS_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' j : ℕ, T j x) (volume.restrict (Ioo 0 1)) :=
    ((((continuousOn_mbpScaledInfinitesimalPGF har).comp (continuousOn_const.sub continuousOn_id)
      fun x (hx : x ∈ Ioo 0 1) ↦ ⟨by change -1 ≤ 1 - x; linarith [hx.2],
        by change 1 - x ≤ 1; linarith [hx.1]⟩).add
      (continuousOn_const.mul continuousOn_id)).div (continuousOn_id.pow 2)
      fun x (hx : x ∈ Ioo 0 1) ↦ pow_ne_zero 2 hx.1.ne').congr
      (fun x hx ↦ (h_sum_T x hx).symm) |>.aestronglyMeasurable measurableSet_Ioo
  have h_iff_S : IntegrableOn h (Ioo 0 1) volume ↔
      IntegrableOn (fun x : ℝ ↦ ∑' j : ℕ, T j x) (Ioo 0 1) volume :=
    ⟨fun hh ↦ (hh.const_mul (a 0 / q)).mono' hS_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ hT_nn j x hx)]
        have h1 := mul_le_mul_of_nonneg_left (h_pinch x hx).1 (div_pos har.a_zero_pos hq0).le
        have hrew : a 0 / q * (q / a 0 * ∑' j : ℕ, T j x) = ∑' j : ℕ, T j x := by
          field_simp [hq0.ne', har.a_zero_pos.ne']
        rwa [hrew] at h1),
      fun hS ↦ (hS.const_mul (-Real.log (mbpDecayBase a))⁻¹).mono' hh_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have h0 := (mul_nonneg (div_pos hq0 har.a_zero_pos).le
          (tsum_nonneg fun j ↦ hT_nn j x hx)).trans (h_pinch x hx).1
        rw [Real.norm_of_nonneg h0]; exact (h_pinch x hx).2)⟩
  rw [h_iff_S]
  have h_lint : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (∑' j : ℕ, T j x) =
      ∑' j : ℕ, ENNReal.ofReal (∫ x in (0 : ℝ)..1, T j x) := by
    have h_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ENNReal.ofReal (∑' j : ℕ, T j x) = ∑' j : ℕ, ENNReal.ofReal (T j x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hq1x : |q * (1 - x)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hx.2.le))]
        exact (mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hx.2.le)).trans (by linarith [hx.1])
      have hq_abs : |q| ≤ 1 := by rw [abs_of_pos hq0]; exact hq1
      have hsumm_T : Summable (fun j : ℕ ↦ T j x) :=
        (((((summable_mbpInfinitesimalPGF har hq1x).div_const q).sub
          ((summable_mbpInfinitesimalPGF har hq_abs).div_const q)).add
          ((summable_mbpInfinitesimalPGFDeriv ha hq_abs).mul_right x)).div_const (x ^ 2)).congr
        fun j ↦ by
          rcases j with _ | _ | k
          · simp [T]
          · simp only [T, show 1 < 2 by omega, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
            field_simp [hq0.ne', hx.1.ne']; ring
          · dsimp only [T]
            simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
              mul_pow, pow_succ q (k + 1)]
            have hpoly := one_sub_pow_sub_one_add_mul_eq (k + 2) x
            rw [show k + 2 - 1 = k + 1 by omega] at hpoly
            have hlin : a (k + 2) * (q ^ (k + 1) * q * (1 - x) ^ (k + 2)) / q -
                a (k + 2) * (q ^ (k + 1) * q) / q +
                ((k + 2 : ℕ) : ℝ) * a (k + 2) * q ^ (k + 1) * x =
              a (k + 2) * q ^ (k + 1) * ((1 - x) ^ (k + 2) - 1 + ((k + 2 : ℕ) : ℝ) * x) := by
              field_simp [hq0.ne']
            rw [hlin, hpoly]; field_simp [hx.1.ne']
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hT_nn j x hx) hsumm_T
    rw [lintegral_congr_ae h_ae, lintegral_tsum fun j ↦ (hT_meas j).ennreal_ofReal.aemeasurable]
    refine tsum_congr fun j ↦ ?_
    have hT_int : IntegrableOn (T j) (Ioo 0 1) volume := by
      have hcont : Continuous (T j) := by
        dsimp only [T]; split_ifs
        · exact continuous_const
        · exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
            continuous_finsetSum _ fun r _ ↦ (continuous_const.sub continuous_id).pow r)
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hT_nn_ae : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] T j :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hT_nn j x hx
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hT_int hT_nn_ae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hS_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] fun x : ℝ ↦ ∑' j : ℕ, T j x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ tsum_nonneg fun j ↦ hT_nn j x hx
  have h_nn_int : ∀ j : ℕ, 0 ≤ ∫ x in (0 : ℝ)..1, T j x := fun j ↦
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ by
      dsimp only [T]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (har.nonneg_of_ne_one (by omega)) (pow_nonneg hq0.le _))
          (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hx.2) _)
  have h_int_iff : IntegrableOn (fun x : ℝ ↦ ∑' j : ℕ, T j x) (Ioo 0 1) volume ↔
      Summable (fun j : ℕ ↦ ∫ x in (0 : ℝ)..1, T j x) := by
    refine ⟨fun hS_int ↦ summable_of_sum_le (c := ∫ x in Ioo (0 : ℝ) 1, ∑' j : ℕ, T j x)
      h_nn_int fun u ↦ ?_,
      fun hsumm ↦ ⟨hS_meas, (MeasureTheory.hasFiniteIntegral_iff_ofReal hS_nn).mpr
        (h_lint ▸ hsumm.tsum_ofReal_lt_top)⟩⟩
    have hfin := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hS_int hS_nn
    rw [h_lint] at hfin
    have hle : ENNReal.ofReal (∑ j ∈ u, ∫ x in (0 : ℝ)..1, T j x) ≤
        ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, ∑' j : ℕ, T j x) := by
      rw [hfin, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h_nn_int j]; exact sum_le_tsum u
    exact (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.integral_nonneg_of_ae hS_nn)).mp hle
  rw [h_int_iff, ← summable_nat_add_iff 2]; conv_rhs => rw [← summable_nat_add_iff 2]
  have hT_int_eq : ∀ j : ℕ, ∫ x in (0 : ℝ)..1, T (j + 2) x = a (j + 2) * q ^ (j + 2 - 1) *
      ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.Icc 1 (j + 2 - 1), ∑ r ∈ Finset.range m, (1 - x) ^ r :=
    fun j ↦ by simp only [T, show ¬ (j + 2 < 2) by omega, ↓reduceIte,
      intervalIntegral.integral_const_mul]
  refine ⟨fun hsumm ↦ Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hsumm.mul_left 4),
    fun hsumm ↦ ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (har.nonneg_of_ne_one (j := j + 2) (by omega))
      (pow_nonneg hq0.le _)) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_cast; omega))
  · rw [hT_int_eq]; have hmul := mul_le_mul_of_nonneg_left
      (integral_taylorQuotient_bounds (j := j + 2) (by omega)).1
      (mul_nonneg (har.nonneg_of_ne_one (j := j + 2) (by omega)) (pow_nonneg hq0.le (j + 2 - 1)))
    dsimp only [q] at hmul ⊢; linarith
  · have hdom_j : Summable (fun j : ℕ ↦ a (j + 2) * q ^ (j + 2 - 1) * ((j + 2 : ℕ) : ℝ)) :=
      ((summable_nat_add_iff 2).mpr
        (summable_mbpInfinitesimalPGFDeriv ha (by rw [abs_of_pos hq0]; exact hq1))).congr
        fun j ↦ by ring
    refine Summable.of_nonneg_of_le (fun j ↦ h_nn_int (j + 2)) (fun j ↦ ?_) (hdom_j.add hsumm)
    rw [hT_int_eq]; have hmul := mul_le_mul_of_nonneg_left
      (integral_taylorQuotient_bounds (j := j + 2) (by omega)).2
      (mul_nonneg (har.nonneg_of_ne_one (j := j + 2) (by omega)) (pow_nonneg hq0.le (j + 2 - 1)))
    dsimp only [q] at hmul ⊢; linarith

private lemma integrableOn_mbpAsymptoticIntegrand_Ioo_right {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {s : ℝ} (hqs : mbpExtinctionProb a < s) (hs1 : s < 1) :
    IntegrableOn (fun u : ℝ ↦ 1 / (u - mbpExtinctionProb a) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)
      (Ioo (mbpExtinctionProb a) s) volume := by
  have har := ha.isMarkovBranchingRates; let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har; have hq1 : q < 1 := hqs.trans hs1
  have hfq_neg : mbpInfinitesimalPGFDeriv a q < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      ((mbpExtinctionProb_lt_one_iff ha).mp hq1).ne'
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  have hg_cont : ContinuousOn g (Ioo q s) :=
    (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      fun u (hu : u ∈ Ioo q s) ↦ sub_ne_zero.mpr hu.1.ne').sub
      (ContinuousOn.div continuousOn_const ((continuousOn_mbpInfinitesimalPGF har).mono
        fun u hu ↦ ⟨by linarith [hq0, hu.1], (hu.2.trans hs1).le⟩) fun u (hu : u ∈ Ioo q s) ↦
          (mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har hu.1 (hu.2.trans hs1)).ne)
  have hcont_f' : ContinuousAt (mbpInfinitesimalPGFDeriv a) q :=
    (hasDerivAt_mbpInfinitesimalPGFDeriv har (abs_lt.mpr ⟨by linarith, hq1⟩)).continuousAt
  obtain ⟨δ, hδ_pos, hqδ_lt, hf'_neg⟩ : ∃ δ > 0, q + δ < s ∧
      mbpInfinitesimalPGFDeriv a (q + δ) < 0 := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hcont_f'.eventually (Iio_mem_nhds hfq_neg))
    refine ⟨min (ε / 2) ((s - q) / 2), lt_min (half_pos hε) (half_pos (sub_pos.mpr hqs)),
      by linarith [min_le_right (ε / 2) ((s - q) / 2)], hball ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (lt_min (half_pos hε) (half_pos (sub_pos.mpr hqs)))]
    linarith [min_le_left (ε / 2) ((s - q) / 2)]
  let r : ℝ := q + δ; have hr1 : r < 1 := hqδ_lt.trans hs1
  have hM_bd : ∀ d ∈ Icc q r, |mbpInfinitesimalPGFDeriv2 a d| ≤ mbpInfinitesimalPGFDeriv2 a r :=
    fun d hd ↦ by
      have hd_pos : 0 < d := hq0.trans_le hd.1
      have hterm_nn : ∀ j : ℕ, 0 ≤ (j : ℝ) * ((j : ℝ) - 1) * a j * d ^ (j - 2) := fun j ↦ by
        rcases j with _ | _ | k <;> [simp; simp; exact mul_nonneg (mul_nonneg (mul_nonneg
          (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k + 2))))
          (har.nonneg_of_ne_one (by omega))) (pow_nonneg hd_pos.le _)]
      rw [mbpInfinitesimalPGFDeriv2_apply, mbpInfinitesimalPGFDeriv2_apply,
        abs_of_nonneg (tsum_nonneg hterm_nn)]
      refine (summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one har
        (abs_lt.mpr ⟨by linarith, hd.2.trans_lt hr1⟩)).tsum_le_tsum (fun j ↦ ?_)
        (summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one har (abs_lt.mpr ⟨by linarith, hr1⟩))
      rcases j with _ | _ | k <;> [simp; simp; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd_pos.le hd.2 _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k + 2))))
          (har.nonneg_of_ne_one (by omega)))]
  have hint_left : IntegrableOn g (Ioo q r) volume := by
    let M : ℝ := mbpInfinitesimalPGFDeriv2 a r
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_bd q ⟨le_rfl, by linarith⟩)
    refine (integrableOn_const (C := M / (-mbpInfinitesimalPGFDeriv a r))
      (hs := measure_Ioo_lt_top.ne)).mono'
      ((hg_cont.mono (Ioo_subset_Ioo_right hqδ_lt.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have huq : 0 < u - q := sub_pos.mpr hu.1
    have hfu_neg := mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har hu.1 (hu.2.trans hr1)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (mbpInfinitesimalPGF a)
      (mbpInfinitesimalPGFDeriv a) hu.1 ((continuousOn_mbpInfinitesimalPGF har).mono fun x hx ↦
        ⟨by linarith [hq0, hx.1], (hx.2.trans hu.2.le).trans hr1.le⟩)
      fun x hx ↦ hasDerivAt_mbpInfinitesimalPGF har
        (abs_lt.mpr ⟨by linarith [hq0, hx.1], hx.2.trans (hu.2.trans hr1)⟩)
    rw [mbpInfinitesimalPGF_mbpExtinctionProb har, sub_zero] at hc_eq
    have hfu_eq : mbpInfinitesimalPGF a u = mbpInfinitesimalPGFDeriv a c * (u - q) :=
      ((eq_div_iff huq.ne').mp hc_eq).symm
    obtain ⟨d, hd, hd_eq⟩ := exists_hasDerivAt_eq_slope (mbpInfinitesimalPGFDeriv a)
      (mbpInfinitesimalPGFDeriv2 a) hc.1 ((continuousOn_mbpInfinitesimalPGFDeriv ha).mono
        fun x hx ↦ ⟨by linarith [hq0, hx.1], (hx.2.trans hc.2.le).trans (hu.2.trans hr1).le⟩)
      fun x hx ↦ hasDerivAt_mbpInfinitesimalPGFDeriv har
        (abs_lt.mpr ⟨by linarith [hq0, hx.1], (hx.2.trans hc.2).trans (hu.2.trans hr1)⟩)
    have hcq : 0 < c - q := sub_pos.mpr hc.1
    have hf'_diff : mbpInfinitesimalPGFDeriv a c - mbpInfinitesimalPGFDeriv a q =
        mbpInfinitesimalPGFDeriv2 a d * (c - q) := ((eq_div_iff hcq.ne').mp hd_eq).symm
    have hfc_le : mbpInfinitesimalPGFDeriv a c ≤ mbpInfinitesimalPGFDeriv a r :=
      (strictMonoOn_mbpInfinitesimalPGFDeriv har
        ⟨hq0.le.trans hc.1.le, hc.2.trans (hu.2.trans hr1)⟩ ⟨by linarith, hr1⟩
        (hc.2.trans hu.2)).le
    have hg_eq : g u = (mbpInfinitesimalPGFDeriv2 a d * (c - q)) / mbpInfinitesimalPGF a u := by
      dsimp only [g]; rw [← hf'_diff]; field_simp [huq.ne', hfu_neg.ne]; rw [hfu_eq]; ring
    rw [Real.norm_eq_abs, hg_eq, abs_div, abs_mul, abs_of_pos hcq, abs_of_neg hfu_neg]
    calc |mbpInfinitesimalPGFDeriv2 a d| * (c - q) / (-mbpInfinitesimalPGF a u)
        ≤ (M * (u - q)) / ((-mbpInfinitesimalPGFDeriv a r) * (u - q)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (hM_bd d ⟨hd.1.le, (hd.2.trans hc.2).trans hu.2 |>.le⟩)
              (sub_le_sub_right hc.2.le q) hcq.le hM_nn)
            (mul_pos (neg_pos.mpr hf'_neg) huq) (by rw [hfu_eq]; nlinarith)
      _ = M / (-mbpInfinitesimalPGFDeriv a r) := mul_div_mul_right _ _ huq.ne'
  have hint_right : IntegrableOn g (Icc r s) volume :=
    ((ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      fun u (hu : u ∈ Icc r s) ↦ by change u - q ≠ 0; linarith [hu.1, hδ_pos]).sub
      (ContinuousOn.div continuousOn_const ((continuousOn_mbpInfinitesimalPGF har).mono
        fun u hu ↦ ⟨by linarith [hq0, hδ_pos, hu.1], (hu.2.trans_lt hs1).le⟩)
        fun u (hu : u ∈ Icc r s) ↦ (mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har
          (by linarith [hu.1, hδ_pos]) (hu.2.trans_lt hs1)).ne)).integrableOn_Icc
  exact (hint_left.union hint_right).mono_set fun u hu ↦
    (lt_or_ge u r).imp (fun hlt ↦ ⟨hu.1, hlt⟩) fun hge ↦ ⟨hge, hu.2.le⟩

/-- Convergence $\mathcal{A}(t; s) \to \mathcal{A}(s)$ as $t \to +\infty$ for every $s \in [0, 1)$
in the non-critical regime under `HasMQPLogCondition a`. -/
theorem tendsto_mbpAsymptoticFactorTime {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpAsymptoticFactorTime a t s) atTop (𝓝 (mbpAsymptoticFactor a s)) := by
  let q : ℝ := mbpExtinctionProb a; rcases lt_trichotomy s q with hlt | rfl | hgt
  · have hcont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (((integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog).mono_set
        (Ioo_subset_Ioo_left hs0)) ⟨le_rfl, hlt.le⟩
    have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝[Icc s q] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_mbpPGF_atTop ha hs0 hs1)
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ⟨by
          simpa [mbpPGF_zero_time] using monotoneOn_mbpPGF_time_of_le_extinctionProb ha hs0
            hlt.le (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht, (mbpPGF_lt_extinctionProb ha ht hs0 hlt).le⟩)
    simpa only [mbpAsymptoticFactorTime_def, mbpAsymptoticFactor_def, Function.comp_def] using
      (tendsto_const_nhds (x := q - s)).mul
        ((Real.continuous_exp.tendsto _).comp ((hcont q ⟨hlt.le, le_rfl⟩).tendsto.comp hF_w))
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [mbpAsymptoticFactorTime_def, mbpAsymptoticFactor_def, q]
  · have hcont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_mbpAsymptoticIntegrand_Ioo_right ha hgt hs1) ⟨hgt.le, le_rfl⟩
    have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝[Icc q s] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_mbpPGF_atTop ha hs0 hs1)
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
          have h_le : mbpPGF a t s ≤ s := by
            simpa [mbpPGF_zero_time] using antitoneOn_mbpPGF_time_of_ge_extinctionProb ha hgt.le
              hs1 (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
          exact ⟨(extinctionProb_lt_mbpPGF ha ht hgt hs1).le, h_le⟩)
    simpa only [mbpAsymptoticFactorTime_def, mbpAsymptoticFactor_def, Function.comp_def] using
      (tendsto_const_nhds (x := q - s)).mul
        ((Real.continuous_exp.tendsto _).comp ((hcont q ⟨le_rfl, hgt.le⟩).tendsto.comp hF_w))

/-- Convergence $\mathcal{A}(t; s) \to \mathcal{A}(s)$ as $t \to +\infty$ in the non-critical
regime under `HasXLogXCondition a`. -/
theorem tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpAsymptoticFactorTime a t s) atTop (𝓝 (mbpAsymptoticFactor a s)) :=
  tendsto_mbpAsymptoticFactorTime ha hnc
    (hasMQPLogCondition_of_hasXLogXCondition ha.isMarkovBranchingRates hx) hs0 hs1

/-- Strict positivity $\mathcal{A}(s) > 0$ and integrability on $(s, q)$ in the non-critical
regime under `HasMQPLogCondition a` for $0 \le s < q$. -/
theorem mbpAsymptoticFactor_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) {s : ℝ} (hs0 : 0 ≤ s)
    (hsq : s < mbpExtinctionProb a) :
    IntegrableOn (fun u : ℝ ↦ 1 / (u - mbpExtinctionProb a) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)
      (Ioo s (mbpExtinctionProb a)) volume ∧ 0 < mbpAsymptoticFactor a s := by
  refine ⟨((integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog).mono_set
    (Ioo_subset_Ioo_left hs0), ?_⟩
  rw [mbpAsymptoticFactor_def]; exact mul_pos (sub_pos.mpr hsq) (Real.exp_pos _)

/-- Strict positivity $\mathcal{A}(0) > 0$ and integrability on $(0, q)$ in the non-critical
regime under `HasMQPLogCondition a`. -/
theorem mbpAsymptoticFactor_zero_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) :
    IntegrableOn (fun u : ℝ ↦ 1 / (u - mbpExtinctionProb a) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)
      (Ioo (0 : ℝ) (mbpExtinctionProb a)) volume ∧ 0 < mbpAsymptoticFactor a 0 :=
  mbpAsymptoticFactor_pos ha hnc hlog le_rfl (mbpExtinctionProb_pos ha.isMarkovBranchingRates)

/-- Vanishing $\mathcal{A}(q) = 0$ at the extinction probability $q$. -/
@[simp]
theorem mbpAsymptoticFactor_extinctionProb (a : ℕ → ℝ) :
    mbpAsymptoticFactor a (mbpExtinctionProb a) = 0 := by simp [mbpAsymptoticFactor_def]

/-- Strict negativity $\mathcal{A}(s) < 0$ and integrability on $(q, s)$ for $q < s < 1$. -/
theorem mbpAsymptoticFactor_neg {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hqs : mbpExtinctionProb a < s) (hs1 : s < 1) :
    IntegrableOn (fun u : ℝ ↦ 1 / (u - mbpExtinctionProb a) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)
      (Ioo (mbpExtinctionProb a) s) volume ∧ mbpAsymptoticFactor a s < 0 := by
  refine ⟨integrableOn_mbpAsymptoticIntegrand_Ioo_right ha hqs hs1, ?_⟩
  rw [mbpAsymptoticFactor_def]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hqs) (Real.exp_pos _)

/-- Integrability and representation of $\ln(q / \mathcal{A}(0))$ in the non-critical regime
under `HasMQPLogCondition a`:
$\int_0^q \frac{f(q - x) - |\ln \beta| x}{x f(q - x)}\,dx = \ln\frac{q}{\mathcal{A}(0)}$. -/
theorem integral_mbpAsymptoticFactor_zero_eq_log {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) :
    IntegrableOn (fun x : ℝ ↦
        (mbpInfinitesimalPGF a (mbpExtinctionProb a - x) -
          |Real.log (mbpDecayBase a)| * x) /
          (x * mbpInfinitesimalPGF a (mbpExtinctionProb a - x)))
      (Ioo (0 : ℝ) (mbpExtinctionProb a)) volume ∧
    (∫ x in (0 : ℝ)..(mbpExtinctionProb a),
        (mbpInfinitesimalPGF a (mbpExtinctionProb a - x) -
          |Real.log (mbpDecayBase a)| * x) /
          (x * mbpInfinitesimalPGF a (mbpExtinctionProb a - x))) =
      Real.log (mbpExtinctionProb a / mbpAsymptoticFactor a 0) := by
  have har := ha.isMarkovBranchingRates; set q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have habs_log : |Real.log (mbpDecayBase a)| = -mbpInfinitesimalPGFDeriv a q := by
    rw [abs_of_neg (Real.log_neg (mbpDecayBase_pos a)
      ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)), mbpDecayBase_def, Real.log_exp]
  have hint_g : IntegrableOn (fun u : ℝ ↦
      1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) (Ioo 0 q) volume :=
    (integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog
  have hint_refl : IntegrableOn (fun x : ℝ ↦
      -(1 / ((q - x) - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a (q - x)))
      (Ioo 0 q) volume := by
    let ψ : ℝ → ℝ := fun x ↦ q - x
    have hψ_img : ψ '' Ioo 0 q = Ioo 0 q := by
      ext u; simp only [ψ, mem_image, mem_Ioo]
      exact ⟨fun ⟨x, ⟨hx0, hxq⟩, hx⟩ ↦ hx ▸ ⟨sub_pos.mpr hxq, sub_lt_self q hx0⟩,
        fun ⟨hu0, huq⟩ ↦ ⟨q - u, ⟨sub_pos.mpr huq, sub_lt_self q hu0⟩, sub_sub_cancel q u⟩⟩
    have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) q, HasDerivWithinAt ψ (-1) (Ioo 0 q) x := fun x _ ↦
      ((hasDerivAt_id' x).const_sub q).hasDerivWithinAt
    have hψ_inj : InjOn ψ (Ioo 0 q) := fun _ _ _ _ hxy ↦ by linarith
    have hch : IntegrableOn (fun u : ℝ ↦ 1 / (u - q) -
          mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) (Ioo 0 q) volume ↔
        IntegrableOn (fun x : ℝ ↦ 1 / ((q - x) - q) -
          mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a (q - x)) (Ioo 0 q) volume := by
      rw [← hψ_img, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioo hψ_deriv hψ_inj]
      simp [ψ]
    exact (hch.mp hint_g).neg
  have hint_target : IntegrableOn (fun x : ℝ ↦
      (mbpInfinitesimalPGF a (q - x) - |Real.log (mbpDecayBase a)| * x) /
        (x * mbpInfinitesimalPGF a (q - x))) (Ioo 0 q) volume := by
    refine hint_refl.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hf_pos := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
      (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
    dsimp only; rw [habs_log, show q - x - q = -x by ring]
    field_simp [hx.1.ne', hf_pos.ne']; ring
  refine ⟨hint_target, ?_⟩
  have hlog_rhs : Real.log (q / mbpAsymptoticFactor a 0) =
      ∫ u in (0 : ℝ)..q,
        -(1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) := by
    rw [intervalIntegral.integral_neg, mbpAsymptoticFactor_def, sub_zero, div_mul_eq_div_div,
      div_self hq0.ne', one_div, Real.log_inv, Real.log_exp]
  rw [hlog_rhs]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ -(1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u))
    (a := 0) (b := q) q
  rw [sub_zero, sub_self] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le hq0.le, intervalIntegral.integral_of_le hq0.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hf_pos := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
    (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
  rw [habs_log, show q - x - q = -x by ring]; field_simp [hx.1.ne', hf_pos.ne']; ring

/-- Counterexample to the opposite-sign numerator $|\ln \beta| x - f(q - x)$ for the subcritical
binary branching process `binaryMBPRates 2 1`: the integral with numerator
$|\ln \beta| x - f(q - x)$ equals $-\ln(q / \mathcal{A}(0)) = -\ln 2 < 0$, whereas
$\ln(q / \mathcal{A}(0)) = \ln 2 > 0$. -/
theorem eq_2_11_sign_counterexample :
    let a : ℕ → ℝ := binaryMBPRates 2 1
    let q : ℝ := mbpExtinctionProb a
    HasFiniteBranchingMean a ∧ ¬ IsCriticalMBP a ∧ HasXLogXCondition a ∧
      (∫ x in (0 : ℝ)..q,
          (|Real.log (mbpDecayBase a)| * x - mbpInfinitesimalPGF a (q - x)) /
            (x * mbpInfinitesimalPGF a (q - x))) =
        -Real.log (q / mbpAsymptoticFactor a 0) ∧
      (∫ x in (0 : ℝ)..q,
          (|Real.log (mbpDecayBase a)| * x - mbpInfinitesimalPGF a (q - x)) /
            (x * mbpInfinitesimalPGF a (q - x))) < 0 ∧
      0 < Real.log (q / mbpAsymptoticFactor a 0) ∧
      (∫ x in (0 : ℝ)..q,
          (|Real.log (mbpDecayBase a)| * x - mbpInfinitesimalPGF a (q - x)) /
            (x * mbpInfinitesimalPGF a (q - x))) ≠
        Real.log (q / mbpAsymptoticFactor a 0) := by
  intro a q
  have hsub := isSubcriticalMBP_binaryMBPRates two_pos zero_lt_one one_lt_two
  have ha := hsub.hasFiniteBranchingMean
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hsub.branchingMean_lt_zero.ne hc.branchingMean_eq_zero
  have hxlogx : HasXLogXCondition a := by
    rw [hasXLogXCondition_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a, binaryMBPRates_of_ge_three 2 1 (by omega : 3 ≤ j)]
  have hlog : HasMQPLogCondition a :=
    hasMQPLogCondition_of_hasXLogXCondition ha.isMarkovBranchingRates hxlogx
  have hq1 : q = 1 := by
    dsimp only [q, a]; rw [mbpExtinctionProb_binaryMBPRates two_pos zero_lt_one]; norm_num
  have habs_log : |Real.log (mbpDecayBase a)| = 1 := by
    rw [mbpDecayBase_def, Real.log_exp]; change |mbpInfinitesimalPGFDeriv a q| = 1
    rw [hq1, mbpInfinitesimalPGFDeriv_one ha, branchingMean_binaryMBPRates]; norm_num
  have hlog_val : Real.log (q / mbpAsymptoticFactor a 0) = Real.log 2 := by
    rw [← (integral_mbpAsymptoticFactor_zero_eq_log ha hnc hlog).2]
    change ∫ x in (0 : ℝ)..q, (mbpInfinitesimalPGF a (q - x) - |Real.log (mbpDecayBase a)| * x) /
        (x * mbpInfinitesimalPGF a (q - x)) = Real.log 2
    rw [hq1, habs_log]
    have hcongr : ∫ x in (0 : ℝ)..1, (mbpInfinitesimalPGF a (1 - x) - 1 * x) /
          (x * mbpInfinitesimalPGF a (1 - x)) = ∫ x in (0 : ℝ)..1, (1 + x)⁻¹ := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hf : mbpInfinitesimalPGF a (1 - x) = x * (1 + x) := by
        dsimp only [a]; rw [mbpInfinitesimalPGF_binaryMBPRates]; ring
      rw [hf]; have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
      field_simp [hx.1.ne', hx1]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.log (1 + x)) (f' := fun x : ℝ ↦ (1 + x)⁻¹) (a := 0) (b := 1)
      (fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        exact (((hasDerivAt_id' x).const_add 1).log (by linarith [hx.1])).congr_deriv
          (one_div (1 + x)))
      ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; change 1 + x ≠ 0; linarith [hx.1]).intervalIntegrable)
    rw [hcongr, hftc]; norm_num
  have hint_neg : (∫ x in (0 : ℝ)..q,
      (|Real.log (mbpDecayBase a)| * x - mbpInfinitesimalPGF a (q - x)) /
        (x * mbpInfinitesimalPGF a (q - x))) = -Real.log (q / mbpAsymptoticFactor a 0) := by
    rw [← (integral_mbpAsymptoticFactor_zero_eq_log ha hnc hlog).2,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [q]; ring
  refine ⟨ha, hnc, hxlogx, hint_neg, ?_, ?_, ?_⟩
  · rw [hint_neg, hlog_val]; linarith [Real.log_pos one_lt_two]
  · rw [hlog_val]; exact Real.log_pos one_lt_two
  · rw [hint_neg, hlog_val]; exact ne_of_lt (by linarith [Real.log_pos one_lt_two])

/-- Local normalization $\mathcal{A}(s) / (q - s) \to 1$ as $s \uparrow q$ in the non-critical
regime under `HasMQPLogCondition a`. -/
theorem tendsto_mbpAsymptoticFactor_div_sub_nhdsLT {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) :
    Tendsto (fun s : ℝ ↦ mbpAsymptoticFactor a s / (mbpExtinctionProb a - s))
      (𝓝[<] (mbpExtinctionProb a)) (𝓝 1) := by
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  have hg_int : IntegrableOn g (Ioo 0 q) volume :=
    (integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog
  have hcont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hg_int ⟨le_rfl, hq0.le⟩
  have hwithin : Tendsto (fun s : ℝ ↦ s) (𝓝[<] q) (𝓝[Icc 0 q] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.tendsto q).mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hq0) Ioo_subset_Icc_self)
  have hlim_sub : Tendsto (fun s : ℝ ↦ (∫ u in (0 : ℝ)..q, g u) - ∫ u in (0 : ℝ)..s, g u)
      (𝓝[<] q) (𝓝 0) := by
    simpa [Function.comp_def, sub_self] using
      (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..q, g u)).sub
        ((hcont q ⟨hq0.le, le_rfl⟩).tendsto.comp hwithin)
  have hexp := (Real.continuous_exp.tendsto 0).comp hlim_sub
  rw [Real.exp_zero] at hexp
  refine hexp.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hq0) fun s hs ↦ ?_)
  change Real.exp ((∫ u in (0 : ℝ)..q, g u) - ∫ u in (0 : ℝ)..s, g u) =
    mbpAsymptoticFactor a s / (q - s)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_right hs.2.le)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_left hs.1.le)))
  rw [mbpAsymptoticFactor_def, mul_div_cancel_left₀ _ (sub_pos.mpr hs.2).ne']; congr 1; linarith

end XLogXAndIntegrability

end Papers.arxiv_2201_01941
