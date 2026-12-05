module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2201_07782.Consistency
public import Papers.arxiv_2201_07782.OptimalAllocation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Large Deviations Rate Function and Non-Adaptive Exponential Convergence Rate

This module formalizes the large-deviations rate analysis and the non-adaptive optimal exponential
convergence rate from Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection
with Gaussian Processes* (`arXiv:2201.07782v1`, Section 4, Section 6.2, and Appendix A) in Lean
with standard axioms.

## Main declarations

- **Logarithmic equivalence & Gaussian tail large deviations**: `LogEquiv`, `logEquiv_def`,
  `logEquiv_iff`, `logEquiv_of_eventually_le`, `logEquiv_exp_neg_mul_iff`, `tendsto_log_sup'_div`,
  `tendsto_log_div_of_eventually_sup'_sandwich`, `logEquiv_gaussianQ_exp_neg_sq_div_two`,
  `tendsto_log_gaussianQ_div`, `logEquiv_gaussianQ`, `tendsto_log_cdf_neg_div`, `logEquiv_cdf_neg`.
- **Posterior log-MGF asymptotics & pairwise rate**: `postMeanLogMgf`, `postMeanLogMgf_eq`,
  `jointPostMeanLogMgf`, `jointPostMeanLogMgf_eq_add`, `tendsto_scaled_jointPostMeanLogMgf`,
  `sSup_dual_limitingLogMgf_eq_pairRateObjective`, `prob_posteriorMean_lt_eq_gaussianQ`,
  `tendsto_log_prob_posteriorMean_lt`, `tendsto_log_prob_posteriorMean_le`.
- **Contextual PFS large-deviations rate**: `contextRate`, `inf'_contextRate_eq_contextualRate`,
  `tendsto_log_pfsContext_posteriorMean`, `tendsto_log_pfsWorstCase_posteriorMean`,
  `tendsto_log_pfsExpected_posteriorMean`, `prob_uninformativeMean_lt_eq_cdf_neg_sqrt_etaRatio`,
  `tendsto_log_pfsWorstCase_uninformative`, `tendsto_log_pfsExpected_uninformative`.
- **Integer schedules & non-adaptive optimal rate**: `floorSchedule`, `tendsto_floorSchedule_div`,
  `exactFloorSchedule`, `sum_exactFloorSchedule_eq`, `tendsto_exactFloorSchedule_div`,
  `logEquiv_pfsWorstCase_of_tendsto_optimalAllocation`,
  `logEquiv_pfsExpected_of_tendsto_optimalAllocation`,
  `logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation`,
  `logEquiv_pfsExpected_posteriorMean_of_tendsto_optimalAllocation`,
  `logEquiv_pfsWorstCase_floorSchedule_optimalAllocation`, `benchmark_correlated_gp_optimal_rate`.

## Source correspondence

- Section 4 & Appendix A (lines 855--880):
  `tendsto_log_pfsWorstCase_posteriorMean`, `tendsto_log_pfsExpected_posteriorMean`,
  `tendsto_log_pfsWorstCase_uninformative`, `tendsto_log_pfsExpected_uninformative`.
- Section 6.2 (, lines 573--601): `LogEquiv`,
  `prob_uninformativeMean_lt_eq_cdf_neg_sqrt_etaRatio`,
  `logEquiv_pfsWorstCase_of_tendsto_optimalAllocation`,
  `logEquiv_pfsExpected_of_tendsto_optimalAllocation`,
  `logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation`,
  `logEquiv_pfsExpected_posteriorMean_of_tendsto_optimalAllocation`.
- Appendix A (, eq. `\ref{eq-limiting-rate-part-1}`, lines 745--840):
  `floorSchedule`, `postMeanLogMgf_eq`, `tendsto_scaled_jointPostMeanLogMgf`,
  `tendsto_log_prob_posteriorMean_lt`, `tendsto_log_prob_posteriorMean_le`.

## Formalization Notes

- Section 6.2: the Gaussian CDF identity and optimal
  exponential decay rate proved here hold for deterministic/non-adaptive sample-count schedules
  `N` satisfying `N_n(k, c) / n → p*(k, c)` (see
  `Papers.arxiv_2201_07782.AdaptiveRateCounterexample` for the adaptive counterexample).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Logarithmic Equivalence, Finite-Max Rate Transfer, and Gaussian Tail Asymptotics -/

section LogEquivAndGaussianTail

/-- Logarithmic equivalence of sequences `a, b : ℕ → ℝ`:
`lim_{n → ∞} (1 / n) * log (a n / b n) = 0`. -/
def LogEquiv (a b : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ Real.log (a n / b n) / (n : ℝ)) Filter.atTop (nhds 0)
/-- Definitional unfolding of `LogEquiv`. -/
theorem logEquiv_def (a b : ℕ → ℝ) : LogEquiv a b =
    Filter.Tendsto (fun n : ℕ ↦ Real.log (a n / b n) / (n : ℝ)) Filter.atTop (nhds 0) := rfl
/-- Characterization of `LogEquiv` as convergence of `(1 / n) * log (a n / b n)` to `0`. -/
@[simp, grind =] theorem logEquiv_iff {a b : ℕ → ℝ} : LogEquiv a b ↔
    Filter.Tendsto (fun n : ℕ ↦ Real.log (a n / b n) / (n : ℝ)) Filter.atTop (nhds 0) := Iff.rfl
/-- `LogEquiv` is reflexive on all real sequences. -/
theorem LogEquiv.refl (a : ℕ → ℝ) : LogEquiv a a := by
  rw [logEquiv_iff]
  have hzero : (fun n : ℕ ↦ Real.log (a n / a n) / (n : ℝ)) = fun _ ↦ 0 := by
    ext n; by_cases h : a n = 0 <;> simp [h]
  rw [hzero]; exact tendsto_const_nhds
/-- `LogEquiv` is symmetric on all real sequences. -/
theorem LogEquiv.symm {a b : ℕ → ℝ} (h : LogEquiv a b) : LogEquiv b a := by
  rw [logEquiv_iff] at h ⊢
  have heq : (fun n : ℕ ↦ Real.log (b n / a n) / (n : ℝ)) =
      fun n : ℕ ↦ -(Real.log (a n / b n) / (n : ℝ)) := by
    ext n; rw [← inv_div (a n) (b n), Real.log_inv, neg_div]
  rw [heq]; simpa using h.neg
/-- Symmetry equivalence for `LogEquiv`. -/
theorem logEquiv_comm {a b : ℕ → ℝ} : LogEquiv a b ↔ LogEquiv b a := ⟨LogEquiv.symm, LogEquiv.symm⟩

/-- `LogEquiv` is transitive on eventually positive sequences. -/
theorem LogEquiv.trans {a b c : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hb : ∀ᶠ n in atTop, 0 < b n) (hc : ∀ᶠ n in atTop, 0 < c n)
    (hab : LogEquiv a b) (hbc : LogEquiv b c) : LogEquiv a c := by
  rw [logEquiv_iff] at hab hbc ⊢
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (a n / c n) / (n : ℝ) =
      Real.log (a n / b n) / (n : ℝ) + Real.log (b n / c n) / (n : ℝ) := by
    filter_upwards [ha, hb, hc] with n han hbn hcn
    have hmul : a n / c n = (a n / b n) * (b n / c n) := by field_simp [hbn.ne']
    rw [hmul, Real.log_mul (div_pos han hbn).ne' (div_pos hbn hcn).ne', add_div]
  simpa using (hab.add hbc).congr' (hev.mono fun _ h ↦ h.symm)

/-- Eventual congruence for `LogEquiv`. -/
theorem LogEquiv.congr {a₁ a₂ b₁ b₂ : ℕ → ℝ} (ha : a₁ =ᶠ[atTop] a₂) (hb : b₁ =ᶠ[atTop] b₂) :
    LogEquiv a₁ b₁ ↔ LogEquiv a₂ b₂ :=
  tendsto_congr' (by filter_upwards [ha, hb] with n han hbn; rw [han, hbn])

/-- Logarithmic equivalence preserves asymptotic logarithmic decay rates on eventually positive
sequences. -/
theorem LogEquiv.tendsto_log_div_iff {a b : ℕ → ℝ} {L : ℝ}
    (h : LogEquiv a b) (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n : ℕ ↦ Real.log (a n) / (n : ℝ)) atTop (nhds L) ↔
      Tendsto (fun n : ℕ ↦ Real.log (b n) / (n : ℝ)) atTop (nhds L) := by
  rw [logEquiv_iff] at h
  have hdiff : ∀ᶠ n : ℕ in atTop,
      Real.log (a n) / (n : ℝ) - Real.log (b n) / (n : ℝ) = Real.log (a n / b n) / (n : ℝ) := by
    filter_upwards [ha, hb] with n han hbn; rw [Real.log_div han.ne' hbn.ne', sub_div]
  have hd := h.congr' (hdiff.mono fun _ hx ↦ hx.symm)
  exact ⟨fun haL ↦ by simpa [sub_sub_cancel] using haL.sub hd,
    fun hbL ↦ by simpa [sub_add_cancel] using hd.add hbL⟩

/-- Constant-factor sandwich transfer: if `c₁ * b n ≤ a n ≤ c₂ * b n` eventually with `0 < c₁`
and `0 < b n` eventually, then `LogEquiv a b`. -/
theorem logEquiv_of_eventually_le {a b : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (h : ∀ᶠ n in atTop, c₁ * b n ≤ a n ∧ a n ≤ c₂ * b n) :
    LogEquiv a b := by
  rw [logEquiv_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := Real.log c₁)).div_atTop tendsto_natCast_atTop_atTop)
    ((tendsto_const_nhds (x := Real.log c₂)).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards [hb, h] with n hbn hnb
    exact div_le_div_of_nonneg_right (Real.log_le_log hc₁ ((le_div_iff₀ hbn).mpr hnb.1))
      (Nat.cast_nonneg n)
  · filter_upwards [hb, h] with n hbn hnb
    have han : 0 < a n := (mul_pos hc₁ hbn).trans_le hnb.1
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos han hbn) ((div_le_iff₀ hbn).mpr hnb.2)) (Nat.cast_nonneg n)

/-- Exponential decay rate characterization: for an eventually positive sequence `a`,
`LogEquiv a (fun n ↦ exp (-r * n))` holds if and only if `(1 / n) * log (a n) → -r`. -/
theorem logEquiv_exp_neg_mul_iff {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) (r : ℝ) :
    LogEquiv a (fun n ↦ Real.exp (-r * (n : ℝ))) ↔
      Tendsto (fun n : ℕ ↦ Real.log (a n) / (n : ℝ)) atTop (nhds (-r)) := by
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ Real.log (Real.exp (-r * (n : ℝ))) / (n : ℝ)) atTop (nhds (-r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Real.log_exp, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)])
  refine ⟨fun h ↦ (h.tendsto_log_div_iff ha (Eventually.of_forall fun _ ↦ Real.exp_pos _)).mpr
    hexp_lim, fun ha_lim ↦ ?_⟩
  rw [logEquiv_iff]
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.log (a n / Real.exp (-r * (n : ℝ))) / (n : ℝ) = Real.log (a n) / (n : ℝ) + r := by
    filter_upwards [eventually_ne_atTop 0, ha] with n hn han
    rw [Real.log_div han.ne' (Real.exp_ne_zero _), Real.log_exp, sub_div, neg_mul, neg_div,
      sub_neg_eq_add, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
  simpa using (ha_lim.add (tendsto_const_nhds (x := r))).congr' (hev.mono fun _ hx ↦ hx.symm)

private lemma tendsto_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun n : ℕ ↦ s.sup' hs (fun i ↦ f i n)) atTop (nhds (s.sup' hs L)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma finset_sup'_neg_eq_neg_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (r : ι → ℝ) : s.sup' hs (fun i ↦ -r i) = -s.inf' hs r :=
  le_antisymm (Finset.sup'_le hs _ fun _ hi ↦ neg_le_neg (Finset.inf'_le r hi)) <| by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs r
    exact heq ▸ Finset.le_sup' (fun i ↦ -r i) hi₀

/-- Pointwise finite-maximum logarithmic rate lemma: if each `a i` (`i ∈ s`) is eventually
positive with `(1 / n) * log (a i n) → -r i`, then `(1 / n) * log (max_{i ∈ s} a i n)` converges
to `-min_{i ∈ s} r i`. -/
theorem tendsto_log_sup'_div {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ → ℝ} {r : ι → ℝ} (ha_pos : ∀ i ∈ s, ∀ᶠ n in atTop, 0 < a i n)
    (ha_lim : ∀ i ∈ s, Tendsto (fun n : ℕ ↦ Real.log (a i n) / (n : ℝ)) atTop (nhds (-r i))) :
    Tendsto (fun n : ℕ ↦ Real.log (s.sup' hs (fun i ↦ a i n)) / (n : ℝ))
      atTop (nhds (-(s.inf' hs r))) := by
  have heq : ∀ᶠ n : ℕ in atTop, Real.log (s.sup' hs (fun i ↦ a i n)) / (n : ℝ) =
      s.sup' hs (fun i ↦ Real.log (a i n) / (n : ℝ)) := by
    filter_upwards [s.eventually_all.mpr ha_pos] with n hn
    apply le_antisymm
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ a i n)
      exact hmax ▸ Finset.le_sup' (fun i ↦ Real.log (a i n) / (n : ℝ)) hi₀
    · exact Finset.sup'_le hs _ fun i hi ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (hn i hi) (Finset.le_sup' (fun j ↦ a j n) hi)) (Nat.cast_nonneg n)
  rw [← finset_sup'_neg_eq_neg_inf' s hs r]
  exact (tendsto_finset_sup' hs ha_lim).congr' (heq.mono fun _ hx ↦ hx.symm)

/-- Finite-family maximum-sandwich logarithmic rate lemma: if `S n` is eventually sandwiched
between positive constant multiples `c₁` and `c₂` of `max_{i ∈ s} a i n`, and each `a i` has
exponential rate `r i`, then `(1 / n) * log (S n) → -min_{i ∈ s} r i`. -/
theorem tendsto_log_div_of_eventually_sup'_sandwich {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ → ℝ} {r : ι → ℝ} {S : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ha_pos : ∀ i ∈ s, ∀ᶠ n in atTop, 0 < a i n)
    (ha_lim : ∀ i ∈ s, Tendsto (fun n : ℕ ↦ Real.log (a i n) / (n : ℝ)) atTop (nhds (-r i)))
    (hS : ∀ᶠ n in atTop,
      c₁ * s.sup' hs (fun i ↦ a i n) ≤ S n ∧ S n ≤ c₂ * s.sup' hs (fun i ↦ a i n)) :
    (∀ᶠ n in atTop, 0 < S n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (S n) / (n : ℝ)) atTop (nhds (-(s.inf' hs r))) := by
  have ⟨i₀, hi₀⟩ := hs
  have hsup_pos : ∀ᶠ n : ℕ in atTop, 0 < s.sup' hs (fun i ↦ a i n) :=
    (ha_pos i₀ hi₀).mono fun n hn ↦ hn.trans_le (Finset.le_sup' (fun i ↦ a i n) hi₀)
  have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
    filter_upwards [hsup_pos, hS] with n hpos hnb; exact (mul_pos hc₁ hpos).trans_le hnb.1
  exact ⟨hS_pos, ((logEquiv_of_eventually_le hc₁ hsup_pos hS).tendsto_log_div_iff
    hS_pos hsup_pos).mpr (tendsto_log_sup'_div hs ha_pos ha_lim)⟩

/-- Asymptotic logarithmic equivalence `Q(z_n) ≐ exp(-z_n^2 / 2)` for any eventually nonnegative
sequence `z : ℕ → ℝ` with `z_n / n → 0`, proved from the Birnbaum--Komatsu and Chernoff Gaussian
tail bounds. -/
theorem logEquiv_gaussianQ_exp_neg_sq_div_two {z : ℕ → ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hzn : Tendsto (fun n : ℕ ↦ z n / (n : ℝ)) atTop (nhds 0)) :
    LogEquiv (fun n ↦ ProbabilityTheory.gaussianQ (z n))
      (fun n ↦ Real.exp (-(z n) ^ 2 / 2)) := by
  rw [logEquiv_iff]
  let c₀ : ℝ := Real.log (Real.sqrt (2 * Real.pi))⁻¹
  have hlo : Tendsto (fun n : ℕ ↦ c₀ / (n : ℝ) - z n / (n : ℝ)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := c₀)).div_atTop tendsto_natCast_atTop_atTop).sub hzn
  have hhi : Tendsto (fun n : ℕ ↦ Real.log (1 / 2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := Real.log (1 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hz] with n hzn0
    have hsp : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hrad : Real.sqrt ((z n) ^ 2 + 4) + z n ≤ 2 * (z n + 1) := by
      have hsq : Real.sqrt ((z n) ^ 2 + 4) ≤ z n + 2 :=
        (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
      linarith only [hsq]
    have hden_pos : 0 < Real.sqrt ((z n) ^ 2 + 4) + z n :=
      neg_lt_iff_pos_add.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (z n)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one (z n),
      show -((z n) ^ 2 / 2) = -(z n) ^ 2 / 2 by ring] at hbirn
    have hlb : (Real.sqrt (2 * Real.pi))⁻¹ / (z n + 1) <
        ProbabilityTheory.gaussianQ (z n) / Real.exp (-(z n) ^ 2 / 2) := by
      rw [lt_div_iff₀ (Real.exp_pos _)]
      refine lt_of_le_of_lt ?_ hbirn
      calc (Real.sqrt (2 * Real.pi))⁻¹ / (z n + 1) * Real.exp (-(z n) ^ 2 / 2)
          = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z n) ^ 2 / 2)) /
              (2 * (z n + 1)) := by field_simp [show z n + 1 ≠ 0 by linarith]
        _ ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z n) ^ 2 / 2)) /
              (Real.sqrt ((z n) ^ 2 + 4) + z n) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hrad
    have h1 := Real.log_le_log (div_pos hsp (by linarith)) hlb.le
    rw [Real.log_div hsp.ne' (by linarith)] at h1
    have hlog_lb : c₀ - z n ≤
        Real.log (ProbabilityTheory.gaussianQ (z n) / Real.exp (-(z n) ^ 2 / 2)) := by
      dsimp only [c₀]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < z n + 1)]
    rw [← sub_div]; exact div_le_div_of_nonneg_right hlog_lb (Nat.cast_nonneg n)
  · filter_upwards [hz] with n hzn0
    have hdiv : ProbabilityTheory.gaussianQ (z n) / Real.exp (-(z n) ^ 2 / 2) ≤ 1 / 2 :=
      (div_le_iff₀ (Real.exp_pos _)).mpr
        (ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hzn0)
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (div_pos (ProbabilityTheory.gaussianQ_pos _) (Real.exp_pos _)) hdiv) (Nat.cast_nonneg n)

/-- Gaussian tail large-deviations limit: if `0 ≤ z n` eventually and `(z n)^2 / n → 2 * r`,
then `(1 / n) * log Q(z n) → -r`. -/
theorem tendsto_log_gaussianQ_div {z : ℕ → ℝ} {r : ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hlim : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ)) atTop (nhds (2 * r))) :
    Tendsto (fun n : ℕ ↦ Real.log (ProbabilityTheory.gaussianQ (z n)) / (n : ℝ))
      atTop (nhds (-r)) := by
  have hzn : Tendsto (fun n : ℕ ↦ z n / (n : ℝ)) atTop (nhds 0) := by
    have hprod : Tendsto (fun n : ℕ ↦ Real.sqrt ((z n) ^ 2 / (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹)
        atTop (nhds (Real.sqrt (2 * r) * 0)) :=
      hlim.sqrt.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop))
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hz] with n hn hzn0
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hzn0]
    field_simp [hsn, hnR.ne']; rw [Real.sq_sqrt hnR.le]
  refine ((logEquiv_gaussianQ_exp_neg_sq_div_two hz hzn).tendsto_log_div_iff
    (Eventually.of_forall fun n ↦ ProbabilityTheory.gaussianQ_pos (z n))
    (Eventually.of_forall fun _ ↦ Real.exp_pos _)).mpr ?_
  have hexp : ∀ n : ℕ, Real.log (Real.exp (-(z n) ^ 2 / 2)) / (n : ℝ) =
      -((z n) ^ 2 / (n : ℝ)) / 2 := fun n ↦ by rw [Real.log_exp]; ring
  simp_rw [hexp]
  convert (hlim.neg).div_const 2 using 2; ring

/-- Logarithmic equivalence `Q(z n) ≐ exp(-r * n)` when `0 ≤ z n` eventually and
`(z n)^2 / n → 2 * r`. -/
theorem logEquiv_gaussianQ {z : ℕ → ℝ} {r : ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hlim : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ)) atTop (nhds (2 * r))) :
    LogEquiv (fun n ↦ ProbabilityTheory.gaussianQ (z n)) (fun n ↦ Real.exp (-r * (n : ℝ))) :=
  (logEquiv_exp_neg_mul_iff
    (Eventually.of_forall fun n ↦ ProbabilityTheory.gaussianQ_pos (z n)) r).mpr
    (tendsto_log_gaussianQ_div hz hlim)

/-- Gaussian tail large-deviations limit from root-`n` convergence `z n / √n → α` with `0 < α`:
`(1 / n) * log Q(z n) → -(α^2 / 2)`. -/
theorem tendsto_log_gaussianQ_of_tendsto_div_sqrt {z : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun n : ℕ ↦ z n / Real.sqrt (n : ℝ)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ Real.log (ProbabilityTheory.gaussianQ (z n)) / (n : ℝ))
      atTop (nhds (-(α ^ 2 / 2))) := by
  have hz : ∀ᶠ n : ℕ in atTop, 0 ≤ z n := by
    filter_upwards [eventually_ne_atTop 0, hlim.eventually (eventually_gt_nhds hα)] with n hn hgt
    exact ((div_pos_iff_of_pos_right
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).mp hgt).le
  have hsq : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ)) atTop (nhds (2 * (α ^ 2 / 2))) := by
    have hp := hlim.pow 2; rw [show α ^ 2 = 2 * (α ^ 2 / 2) by ring] at hp
    exact hp.congr fun n ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact tendsto_log_gaussianQ_div hz hsq

/-- Logarithmic equivalence `Q(z n) ≐ exp(-(α^2 / 2) * n)` when `z n / √n → α > 0`. -/
theorem logEquiv_gaussianQ_of_tendsto_div_sqrt {z : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun n : ℕ ↦ z n / Real.sqrt (n : ℝ)) atTop (nhds α)) :
    LogEquiv (fun n ↦ ProbabilityTheory.gaussianQ (z n))
      (fun n ↦ Real.exp (-(α ^ 2 / 2) * (n : ℝ))) :=
  (logEquiv_exp_neg_mul_iff
    (Eventually.of_forall fun n ↦ ProbabilityTheory.gaussianQ_pos (z n)) (α ^ 2 / 2)).mpr
    (tendsto_log_gaussianQ_of_tendsto_div_sqrt hα hlim)

/-- Standard Gaussian cumulative distribution large-deviations limit `(1 / n) * log Φ(-z n) → -r`
when `0 ≤ z n` eventually and `(z n)^2 / n → 2 * r`. -/
theorem tendsto_log_cdf_neg_div {z : ℕ → ℝ} {r : ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hlim : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ)) atTop (nhds (2 * r))) :
    Tendsto (fun n : ℕ ↦ Real.log (cdf (gaussianReal 0 1) (-z n)) / (n : ℝ)) atTop (nhds (-r)) := by
  simp_rw [← ProbabilityTheory.gaussianQ_eq_cdf_neg]; exact tendsto_log_gaussianQ_div hz hlim

/-- Standard Gaussian cumulative distribution logarithmic equivalence `Φ(-z n) ≐ exp(-r * n)`
when `0 ≤ z n` eventually and `(z n)^2 / n → 2 * r`. -/
theorem logEquiv_cdf_neg {z : ℕ → ℝ} {r : ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hlim : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ)) atTop (nhds (2 * r))) :
    LogEquiv (fun n ↦ cdf (gaussianReal 0 1) (-z n)) (fun n ↦ Real.exp (-r * (n : ℝ))) := by
  simp_rw [← ProbabilityTheory.gaussianQ_eq_cdf_neg]; exact logEquiv_gaussianQ hz hlim

/-- Standard Gaussian cumulative distribution logarithmic equivalence `Φ(-z n) ≐ exp(-z_n^2 / 2)`
for any eventually nonnegative sequence `z` with `z n / n → 0`. -/
theorem logEquiv_cdf_neg_exp_neg_sq_div_two {z : ℕ → ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n)
    (hzn : Tendsto (fun n : ℕ ↦ z n / (n : ℝ)) atTop (nhds 0)) :
    LogEquiv (fun n ↦ cdf (gaussianReal 0 1) (-z n))
      (fun n ↦ Real.exp (-(z n) ^ 2 / 2)) := by
  simp_rw [← ProbabilityTheory.gaussianQ_eq_cdf_neg]
  exact logEquiv_gaussianQ_exp_neg_sq_div_two hz hzn

end LogEquivAndGaussianTail

/-! ### 2. Log-MGF Asymptotics and Pairwise False-Selection Rate -/

section LogMgfAndPairwiseRate

private lemma tendsto_nat_atTop_of_tendsto_div_pos {M : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hM : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ)) atTop (nhds q)) :
    Tendsto M atTop atTop := by
  have hmul := Filter.Tendsto.pos_mul_atTop hq hM tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, (M n : ℝ) = ((M n : ℝ) / (n : ℝ)) * (n : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n hn; field_simp [Nat.cast_ne_zero.mpr hn]
  exact tendsto_natCast_atTop_iff.mp (hmul.congr' (hev.mono fun _ h ↦ h.symm))

private lemma eventually_pos_of_tendsto_div_pos {M : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hM : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ)) atTop (nhds q)) :
    ∀ᶠ n in atTop, 0 < M n :=
  (tendsto_nat_atTop_of_tendsto_div_pos hq hM).eventually (eventually_gt_atTop 0)

/-- Fenchel--Legendre convex conjugate of the limiting two-arm scaled cumulant generating function
equals `pairRateObjective`. -/
theorem sSup_dual_limitingLogMgf_eq_pairRateObjective {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (x₁ x₂ : ℝ) :
    sSup (Set.range fun t : ℝ × ℝ ↦
        t.1 * x₁ + t.2 * x₂ -
          ((F₁ * t.1 + σ₁ * t.1 ^ 2 / (2 * p₁)) + (F₂ * t.2 + σ₂ * t.2 ^ 2 / (2 * p₂)))) =
      pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ := by
  apply IsGreatest.csSup_eq
  let t₁Star : ℝ := p₁ * (x₁ - F₁) / σ₁
  let t₂Star : ℝ := p₂ * (x₂ - F₂) / σ₂
  have hsq : ∀ t : ℝ × ℝ,
      t.1 * x₁ + t.2 * x₂ -
          ((F₁ * t.1 + σ₁ * t.1 ^ 2 / (2 * p₁)) + (F₂ * t.2 + σ₂ * t.2 ^ 2 / (2 * p₂))) =
        pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ -
          σ₁ / (2 * p₁) * (t.1 - t₁Star) ^ 2 - σ₂ / (2 * p₂) * (t.2 - t₂Star) ^ 2 := fun t ↦ by
    rw [pairRateObjective_def]; dsimp only [t₁Star, t₂Star]
    field_simp [hσ₁.ne', hσ₂.ne', hp₁.ne', hp₂.ne']; ring
  refine ⟨⟨(t₁Star, t₂Star), by dsimp only; rw [hsq (t₁Star, t₂Star)]; simp⟩, ?_⟩
  rintro y ⟨t, rfl⟩; dsimp only; rw [hsq t]
  linarith [show 0 ≤ σ₁ / (2 * p₁) * (t.1 - t₁Star) ^ 2 by positivity,
    show 0 ≤ σ₂ / (2 * p₂) * (t.2 - t₂Star) ^ 2 by positivity]

private lemma measureReal_le_zero_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : HasLaw Z (gaussianReal m v) P) :
    P.real {ω | Z ω ≤ 0} = ProbabilityTheory.gaussianQ (m / Real.sqrt (v : ℝ)) := by
  rw [hZ.measureReal_eq (p := fun z : ℝ ↦ z ≤ 0) measurableSet_Iic, Set.Iic_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv 0,
    ProbabilityTheory.gaussianQ_eq_cdf_neg, zero_sub, neg_div]

private lemma measureReal_lt_zero_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : HasLaw Z (gaussianReal m v) P) :
    P.real {ω | Z ω < 0} = ProbabilityTheory.gaussianQ (m / Real.sqrt (v : ℝ)) := by
  let _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hset : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by ext z; simp [le_iff_lt_or_eq]
  have heq : (gaussianReal m v).real (Set.Iio 0) = (gaussianReal m v).real (Set.Iic 0) := by
    rw [hset, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl 0))
      (measurableSet_singleton 0), show (gaussianReal m v).real {(0 : ℝ)} = 0 by
      simp [measureReal_def], add_zero]
  rw [hZ.measureReal_eq (p := fun z : ℝ ↦ z < 0) measurableSet_Iio, Set.Iio_def, heq,
    ← Set.Iic_def, ← hZ.measureReal_eq (p := fun z : ℝ ↦ z ≤ 0) measurableSet_Iic]
  exact measureReal_le_zero_of_hasLaw_gaussianReal hv hZ

section GPPosteriorPairwise

variable {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]

/-- Log-moment generating function `log E[exp(t * μ_n(k, c))]` of the GP posterior mean
at `(k, c)` under the canonical observation measure `obsMeasure F prior.σSq hσ`. -/
noncomputable def postMeanLogMgf (F : K → C → ℝ) (prior : GPPrior K C)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N : K → C → ℕ) (k : K) (c : C) (t : ℝ) : ℝ :=
  Real.log (∫ ω, Real.exp (t * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k)
    (sampleSum ω N k) c) ∂obsMeasure F prior.σSq hσ)

/-- Definitional unfolding of `postMeanLogMgf`. -/
theorem postMeanLogMgf_def (F : K → C → ℝ) (prior : GPPrior K C)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N : K → C → ℕ) (k : K) (c : C) (t : ℝ) :
    postMeanLogMgf F prior hσ N k c t =
      Real.log (∫ ω, Real.exp (t * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k)
        (sampleSum ω N k) c) ∂obsMeasure F prior.σSq hσ) := rfl

/-- Exact quadratic closed form for the GP posterior mean log-moment generating function:
`postMeanLogMgf = E[μ_n(k, c)] * t + Var(μ_n(k, c)) * t^2 / 2`. -/
theorem postMeanLogMgf_eq (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    (N : K → C → ℕ) (k : K) (c : C) (t : ℝ) :
    postMeanLogMgf F prior hσ N k c t =
      postMeanExp prior.μ₀ prior.cov₀ prior.σSq F N k c * t +
        postMeanVar prior.cov₀ prior.σSq k (N k) c * t ^ 2 / 2 := by
  change cgf (fun ω : ObsSpace K C ↦
      posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c)
    (obsMeasure F prior.σSq hσ) t = _
  exact cgf_gaussianReal (hasLaw_posteriorMean_obsMeasure hcov hσ N k c) t

/-- Single-alternative scaled GP posterior mean log-MGF limit:
`(1 / n) * Λ_n(n * t; k, c) → F(k, c) * t + σ^2(k, c) * t^2 / (2 * p(k, c))`. -/
theorem tendsto_scaled_postMeanLogMgf (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} {k : K} (hp : ∀ b, 0 < p k b)
    (hNp : ∀ b, Tendsto (fun n : ℕ ↦ (N n k b : ℝ) / (n : ℝ)) atTop (nhds (p k b)))
    (c : C) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * postMeanLogMgf F prior hσ (N n) k c ((n : ℝ) * t))
      atTop (nhds (F k c * t + prior.σSq k c * t ^ 2 / (2 * p k c))) := by
  have hNc_top := tendsto_nat_atTop_of_tendsto_div_pos (hp c) (hNp c)
  have hexp_lim := tendsto_postMeanExp (μ₀ := prior.μ₀) (F := F) hcov hσ hNc_top
  have hvar_lim := tendsto_mul_postMeanVar_of_tendsto_div (hcov k) (hσ k) hp hNp c
  have hcomb := (hexp_lim.mul_const t).add ((hvar_lim.mul_const (t ^ 2)).div_const 2)
  rw [show (prior.σSq k c / p k c) * t ^ 2 / 2 = prior.σSq k c * t ^ 2 / (2 * p k c) by ring]
    at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [postMeanLogMgf_eq F prior hcov hσ (N n) k c ((n : ℝ) * t)]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- Joint two-alternative GP posterior mean log-moment generating function
`log E[exp(t₁ * μ_n(k₁, c) + t₂ * μ_n(k₂, c))]` at context `c`. -/
noncomputable def jointPostMeanLogMgf (F : K → C → ℝ) (prior : GPPrior K C)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N : K → C → ℕ) (k₁ k₂ : K) (c : C) (t₁ t₂ : ℝ) : ℝ :=
  Real.log (∫ ω, Real.exp (t₁ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₁ (N k₁)
      (sampleSum ω N k₁) c +
    t₂ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₂ (N k₂)
      (sampleSum ω N k₂) c) ∂obsMeasure F prior.σSq hσ)

/-- Definitional unfolding of `jointPostMeanLogMgf`. -/
theorem jointPostMeanLogMgf_def (F : K → C → ℝ) (prior : GPPrior K C)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N : K → C → ℕ) (k₁ k₂ : K) (c : C) (t₁ t₂ : ℝ) :
    jointPostMeanLogMgf F prior hσ N k₁ k₂ c t₁ t₂ =
      Real.log (∫ ω, Real.exp (t₁ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₁ (N k₁)
          (sampleSum ω N k₁) c +
        t₂ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₂ (N k₂)
          (sampleSum ω N k₂) c) ∂obsMeasure F prior.σSq hσ) := rfl

/-- Additivity of the joint GP posterior mean log-MGF across distinct alternatives `k₁ ≠ k₂`. -/
theorem jointPostMeanLogMgf_eq_add (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    (N : K → C → ℕ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) (c : C) (t₁ t₂ : ℝ) :
    jointPostMeanLogMgf F prior hσ N k₁ k₂ c t₁ t₂ =
      postMeanLogMgf F prior hσ N k₁ c t₁ + postMeanLogMgf F prior hσ N k₂ c t₂ := by
  let P := obsMeasure F prior.σSq hσ
  let Y₁ : ObsSpace K C → ℝ := fun ω ↦
    t₁ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₁ (N k₁) (sampleSum ω N k₁) c
  let Y₂ : ObsSpace K C → ℝ := fun ω ↦
    t₂ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k₂ (N k₂) (sampleSum ω N k₂) c
  have hind : Y₁ ⟂ᵢ[P] Y₂ :=
    (indepFun_posteriorMean_obsMeasure (μ₀ := prior.μ₀) (cov₀ := prior.cov₀) (F := F)
      hσ N hk c).comp (measurable_const_mul t₁) (measurable_const_mul t₂)
  have hlaw₁ := gaussianReal_const_mul
    (hasLaw_posteriorMean_obsMeasure (μ₀ := prior.μ₀) (F := F) hcov hσ N k₁ c) t₁
  have hlaw₂ := gaussianReal_const_mul
    (hasLaw_posteriorMean_obsMeasure (μ₀ := prior.μ₀) (F := F) hcov hσ N k₂ c) t₂
  have hint₁ : Integrable (fun ω ↦ Real.exp (1 * Y₁ ω)) P :=
    (mgf_pos_iff (μ := P) (X := Y₁) (t := 1)).mp (by rw [mgf_gaussianReal hlaw₁ 1]; positivity)
  have hint₂ : Integrable (fun ω ↦ Real.exp (1 * Y₂ ω)) P :=
    (mgf_pos_iff (μ := P) (X := Y₂) (t := 1)).mp (by rw [mgf_gaussianReal hlaw₂ 1]; positivity)
  have hL : cgf (Y₁ + Y₂) P 1 = jointPostMeanLogMgf F prior hσ N k₁ k₂ c t₁ t₂ :=
    congrArg Real.log (integral_congr_ae (ae_of_all _ fun ω ↦ by
      change Real.exp (1 * (Y₁ ω + Y₂ ω)) = _; rw [one_mul]))
  have hR₁ : cgf Y₁ P 1 = postMeanLogMgf F prior hσ N k₁ c t₁ :=
    congrArg Real.log (integral_congr_ae (ae_of_all _ fun ω ↦ by
      change Real.exp (1 * Y₁ ω) = _; rw [one_mul]))
  have hR₂ : cgf Y₂ P 1 = postMeanLogMgf F prior hσ N k₂ c t₂ :=
    congrArg Real.log (integral_congr_ae (ae_of_all _ fun ω ↦ by
      change Real.exp (1 * Y₂ ω) = _; rw [one_mul]))
  rw [← hL, ← hR₁, ← hR₂]; exact hind.cgf_add hint₁ hint₂

/-- Joint two-alternative scaled GP posterior mean log-MGF limit for `(πStar c, k)` with
`k ≠ πStar c`: `(1 / n) * log E[exp(n * t₁ * μ_n(π*(c), c) + n * t₂ * μ_n(k, c))]` converges to
`(F(π*(c), c) * t₁ + σ^2(π*(c), c) * t₁^2 / (2 * p(π*(c), c))) +
 (F(k, c) * t₂ + σ^2(k, c) * t₂^2 / (2 * p(k, c)))`. -/
theorem tendsto_scaled_jointPostMeanLogMgf (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)))
    {πStar : C → K} {c : C} {k : K} (hk : k ≠ πStar c) (t₁ t₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (∫ ω,
        Real.exp ((n : ℝ) * t₁ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c)
            (N n (πStar c)) (sampleSum ω (N n) (πStar c)) c +
          (n : ℝ) * t₂ * posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
            (N n k) (sampleSum ω (N n) k) c) ∂obsMeasure F prior.σSq hσ))
      atTop
      (nhds ((F (πStar c) c * t₁ + prior.σSq (πStar c) c * t₁ ^ 2 / (2 * p (πStar c) c)) +
        (F k c * t₂ + prior.σSq k c * t₂ ^ 2 / (2 * p k c)))) := by
  refine ((tendsto_scaled_postMeanLogMgf F prior hcov hσ (hp (πStar c)) (hNp (πStar c)) c t₁).add
    (tendsto_scaled_postMeanLogMgf F prior hcov hσ (hp k) (hNp k) c t₂)).congr fun n ↦ ?_
  rw [← mul_add, ← jointPostMeanLogMgf_eq_add F prior hcov hσ (N n) hk.symm c
    ((n : ℝ) * t₁) ((n : ℝ) * t₂), jointPostMeanLogMgf_def]

/-- Exact Gaussian tail formula for the strict pairwise false-selection probability
`P(μ_n(π*(c), c) < μ_n(k, c))` whenever `0 < N(π*(c), c)`. -/
theorem prob_posteriorMean_lt_eq_gaussianQ (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    (N : K → C → ℕ) {πStar : C → K} {c : C} {k : K}
    (hk : k ≠ πStar c) (hN : 0 < N (πStar c) c) :
    (obsMeasure F prior.σSq hσ).real
        {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
            (sampleSum ω N (πStar c)) c <
          posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c} =
      ProbabilityTheory.gaussianQ
        ((postMeanExp prior.μ₀ prior.cov₀ prior.σSq F N (πStar c) c -
            postMeanExp prior.μ₀ prior.cov₀ prior.σSq F N k c) /
          Real.sqrt (postMeanVar prior.cov₀ prior.σSq (πStar c) (N (πStar c)) c +
            postMeanVar prior.cov₀ prior.σSq k (N k) c)) := by
  have hlaw := hasLaw_posteriorMean_sub_obsMeasure (μ₀ := prior.μ₀) (F := F) hcov hσ N hk.symm c
  have hv_pos : 0 < postMeanVar prior.cov₀ prior.σSq (πStar c) (N (πStar c)) c +
      postMeanVar prior.cov₀ prior.σSq k (N k) c :=
    add_pos_of_pos_of_nonneg (postMeanVar_pos (hcov (πStar c)) (hσ (πStar c)) hN)
      (postMeanVar_nonneg (hσ k) (N k) c)
  have hset : {ω : ObsSpace K C |
      posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
          (sampleSum ω N (πStar c)) c <
        posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c} =
      {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
          (sampleSum ω N (πStar c)) c -
        posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c < 0} := by
    ext ω; simp [sub_neg]
  rw [hset]
  exact measureReal_lt_zero_of_hasLaw_gaussianReal (Subtype.coe_ne_coe.mp hv_pos.ne') hlaw

/-- Exact Gaussian tail formula for the weak pairwise false-selection probability
`P(μ_n(π*(c), c) ≤ μ_n(k, c))` whenever `0 < N(π*(c), c)`. -/
theorem prob_posteriorMean_le_eq_gaussianQ (F : K → C → ℝ) (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c)
    (N : K → C → ℕ) {πStar : C → K} {c : C} {k : K}
    (hk : k ≠ πStar c) (hN : 0 < N (πStar c) c) :
    (obsMeasure F prior.σSq hσ).real
        {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
            (sampleSum ω N (πStar c)) c ≤
          posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c} =
      ProbabilityTheory.gaussianQ
        ((postMeanExp prior.μ₀ prior.cov₀ prior.σSq F N (πStar c) c -
            postMeanExp prior.μ₀ prior.cov₀ prior.σSq F N k c) /
          Real.sqrt (postMeanVar prior.cov₀ prior.σSq (πStar c) (N (πStar c)) c +
            postMeanVar prior.cov₀ prior.σSq k (N k) c)) := by
  have hlaw := hasLaw_posteriorMean_sub_obsMeasure (μ₀ := prior.μ₀) (F := F) hcov hσ N hk.symm c
  have hv_pos : 0 < postMeanVar prior.cov₀ prior.σSq (πStar c) (N (πStar c)) c +
      postMeanVar prior.cov₀ prior.σSq k (N k) c :=
    add_pos_of_pos_of_nonneg (postMeanVar_pos (hcov (πStar c)) (hσ (πStar c)) hN)
      (postMeanVar_nonneg (hσ k) (N k) c)
  have hset : {ω : ObsSpace K C |
      posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
          (sampleSum ω N (πStar c)) c ≤
        posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c} =
      {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N (πStar c))
          (sampleSum ω N (πStar c)) c -
        posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c ≤ 0} := by
    ext ω; simp
  rw [hset]
  exact measureReal_le_zero_of_hasLaw_gaussianReal (Subtype.coe_ne_coe.mp hv_pos.ne') hlaw

omit [Fintype K] in
private lemma tendsto_postMean_standardized_div_sqrt
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (h : IsConsistentGPPrior F prior πStar) {N : ℕ → K → C → ℕ} {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)))
    {c : C} {k : K} (hk : k ≠ πStar c) :
    let z : ℕ → ℝ := fun n ↦
      (postMeanExp prior.μ₀ prior.cov₀ prior.σSq F (N n) (πStar c) c -
          postMeanExp prior.μ₀ prior.cov₀ prior.σSq F (N n) k c) /
        Real.sqrt (postMeanVar prior.cov₀ prior.σSq (πStar c) (N n (πStar c)) c +
          postMeanVar prior.cov₀ prior.σSq k (N n k) c)
    let α : ℝ := (F (πStar c) c - F k c) /
      Real.sqrt (prior.σSq (πStar c) c / p (πStar c) c + prior.σSq k c / p k c)
    0 < α ∧ α ^ 2 / 2 = rateTerm F prior.σSq πStar p k c ∧
      Tendsto (fun n : ℕ ↦ z n / Real.sqrt (n : ℝ)) atTop (nhds α) := by
  intro z α
  have hgap : 0 < F (πStar c) c - F k c := sub_pos.mpr (h.unique_best.lt hk)
  have hden : 0 < prior.σSq (πStar c) c / p (πStar c) c + prior.σSq k c / p k c :=
    add_pos (div_pos (h.noise_pos (πStar c) c) (hp (πStar c) c))
      (div_pos (h.noise_pos k c) (hp k c))
  have hα_pos : 0 < α := div_pos hgap (Real.sqrt_pos.mpr hden)
  have hα_sq : α ^ 2 / 2 = rateTerm F prior.σSq πStar p k c := by
    dsimp only [α]; rw [div_pow, Real.sq_sqrt hden.le, rateTerm_apply, div_div, mul_comm _ 2]
  have hm1 := tendsto_postMeanExp (μ₀ := prior.μ₀) (F := F) h.prior_posDef h.noise_pos
    (tendsto_nat_atTop_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c))
  have hm2 := tendsto_postMeanExp (μ₀ := prior.μ₀) (F := F) h.prior_posDef h.noise_pos
    (tendsto_nat_atTop_of_tendsto_div_pos (hp k c) (hNp k c))
  have hv1 := tendsto_mul_postMeanVar_of_tendsto_div (h.prior_posDef (πStar c))
    (h.noise_pos (πStar c)) (hp (πStar c)) (hNp (πStar c)) c
  have hv2 := tendsto_mul_postMeanVar_of_tendsto_div (h.prior_posDef k)
    (h.noise_pos k) (hp k) (hNp k) c
  have hlim : Tendsto (fun n : ℕ ↦
      (postMeanExp prior.μ₀ prior.cov₀ prior.σSq F (N n) (πStar c) c -
          postMeanExp prior.μ₀ prior.cov₀ prior.σSq F (N n) k c) /
        Real.sqrt ((n : ℝ) * postMeanVar prior.cov₀ prior.σSq (πStar c) (N n (πStar c)) c +
          (n : ℝ) * postMeanVar prior.cov₀ prior.σSq k (N n k) c))
      atTop (nhds α) :=
    (hm1.sub hm2).div (hv1.add hv2).sqrt (Real.sqrt_pos.mpr hden).ne'
  refine ⟨hα_pos, hα_sq, hlim.congr' ?_⟩
  filter_upwards with n
  dsimp only [z]
  rw [← mul_add, Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (Real.sqrt (n : ℝ)), div_div]

/-- Pairwise large-deviations rate for strict GP posterior mean comparisons: for `k ≠ πStar c`,
`(1 / n) * log P(μ_n(π*(c), c) < μ_n(k, c)) → -rateTerm F prior.σSq πStar p k c`. -/
theorem tendsto_log_prob_posteriorMean_lt {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (h : IsConsistentGPPrior F prior πStar) {N : ℕ → K → C → ℕ} {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)))
    {c : C} {k : K} (hk : k ≠ πStar c) :
    Tendsto (fun n : ℕ ↦ Real.log ((obsMeasure F prior.σSq h.noise_pos).real
        {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N n (πStar c))
            (sampleSum ω (N n) (πStar c)) c <
          posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N n k)
            (sampleSum ω (N n) k) c}) / (n : ℝ))
      atTop (nhds (-rateTerm F prior.σSq πStar p k c)) := by
  obtain ⟨hα_pos, hα_sq, hlim⟩ := tendsto_postMean_standardized_div_sqrt h hp hNp hk
  have hQ := hα_sq ▸ tendsto_log_gaussianQ_of_tendsto_div_sqrt hα_pos hlim
  refine hQ.congr' ?_
  filter_upwards [eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c)] with n hN
  rw [prob_posteriorMean_lt_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN]

/-- Pairwise large-deviations rate for weak GP posterior mean comparisons: for `k ≠ πStar c`,
`(1 / n) * log P(μ_n(π*(c), c) ≤ μ_n(k, c)) → -rateTerm F prior.σSq πStar p k c`. -/
theorem tendsto_log_prob_posteriorMean_le {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (h : IsConsistentGPPrior F prior πStar) {N : ℕ → K → C → ℕ} {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)))
    {c : C} {k : K} (hk : k ≠ πStar c) :
    Tendsto (fun n : ℕ ↦ Real.log ((obsMeasure F prior.σSq h.noise_pos).real
        {ω | posteriorMean prior.μ₀ prior.cov₀ prior.σSq (πStar c) (N n (πStar c))
            (sampleSum ω (N n) (πStar c)) c ≤
          posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N n k)
            (sampleSum ω (N n) k) c}) / (n : ℝ))
      atTop (nhds (-rateTerm F prior.σSq πStar p k c)) := by
  refine (tendsto_log_prob_posteriorMean_lt h hp hNp hk).congr' ?_
  filter_upwards [eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c)] with n hN
  rw [prob_posteriorMean_lt_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN,
    prob_posteriorMean_le_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN]

end GPPosteriorPairwise

end LogMgfAndPairwiseRate

/-! ### 3. Contextual Large-Deviations Rate Function (GP Posterior and Uninformative Prior) -/

section ContextualRateTheorem

/-- Per-context large-deviations rate `min_{k ≠ π*(c)} G_{(k, c)}(p)` at context `c`. -/
noncomputable def contextRate {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) (c : C) : ℝ :=
  (Finset.univ.erase (πStar c)).inf'
    ⟨(exists_ne (πStar c)).choose,
      Finset.mem_erase.mpr ⟨(exists_ne (πStar c)).choose_spec, Finset.mem_univ _⟩⟩
    (fun k ↦ rateTerm F σSq πStar p k c)

/-- Definitional unfolding of `contextRate`. -/
theorem contextRate_def {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) (c : C) :
    contextRate F σSq πStar p c =
      (Finset.univ.erase (πStar c)).inf'
        ⟨(exists_ne (πStar c)).choose,
          Finset.mem_erase.mpr ⟨(exists_ne (πStar c)).choose_spec, Finset.mem_univ _⟩⟩
        (fun k ↦ rateTerm F σSq πStar p k c) := rfl

/-- `contextRate` bounds every suboptimal `rateTerm` at context `c` from below. -/
theorem contextRate_le {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) {c : C} {k : K} (hk : k ≠ πStar c) :
    contextRate F σSq πStar p c ≤ rateTerm F σSq πStar p k c :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- The minimum of `contextRate` across all contexts `c : C` equals `contextualRate`. -/
theorem inf'_contextRate_eq_contextualRate {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (contextRate F σSq πStar p) =
      contextualRate F σSq πStar p := by
  refine le_antisymm (le_contextualRate_iff.mpr fun k c hk ↦
    (Finset.inf'_le (contextRate F σSq πStar p) (Finset.mem_univ c)).trans
      (contextRate_le F σSq πStar p hk)) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun c _ ↦ ?_
  rw [contextRate_def]
  exact Finset.le_inf' _ _ fun k hk ↦ contextualRate_le F σSq πStar p (Finset.mem_erase.mp hk).1

private lemma tendsto_log_pfsContext_of_pairwise {Ω K C : Type*} [MeasurableSpace Ω]
    [Fintype K] [LinearOrder K] [Nontrivial K] {P : Measure Ω} [IsProbabilityMeasure P]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} {μHat : ℕ → Ω → K → C → ℝ} (c : C)
    (hmeas : ∀ n k, Measurable (fun ω ↦ μHat n ω k c))
    (hev_eq : ∀ k, k ≠ πStar c → ∀ᶠ n in atTop,
      P.real {ω | μHat n ω (πStar c) c < μHat n ω k c} =
        P.real {ω | μHat n ω (πStar c) c ≤ μHat n ω k c} ∧
        0 < P.real {ω | μHat n ω (πStar c) c ≤ μHat n ω k c})
    (hlim : ∀ k, k ≠ πStar c → Tendsto (fun n : ℕ ↦
      Real.log (P.real {ω | μHat n ω (πStar c) c ≤ μHat n ω k c}) / (n : ℝ))
      atTop (nhds (-rateTerm F σSq πStar p k c))) :
    (∀ᶠ n in atTop, 0 < pfsContext P πStar (fun ω ↦ predictedBest (μHat n ω)) c) ∧
      Tendsto (fun n : ℕ ↦
        Real.log (pfsContext P πStar (fun ω ↦ predictedBest (μHat n ω)) c) / (n : ℝ))
        atTop (nhds (-contextRate F σSq πStar p c)) := by
  let s : Finset K := Finset.univ.erase (πStar c)
  have hs : s.Nonempty := ⟨(exists_ne (πStar c)).choose,
    Finset.mem_erase.mpr ⟨(exists_ne (πStar c)).choose_spec, Finset.mem_univ _⟩⟩
  let a : K → ℕ → ℝ := fun k n ↦ P.real {ω | μHat n ω (πStar c) c ≤ μHat n ω k c}
  have hall_eq : ∀ᶠ n : ℕ in atTop, ∀ k ∈ s,
      P.real {ω | μHat n ω (πStar c) c < μHat n ω k c} = a k n :=
    s.eventually_all.mpr fun k hk ↦ (hev_eq k (Finset.mem_erase.mp hk).1).mono fun _ h ↦ h.1
  refine tendsto_log_div_of_eventually_sup'_sandwich (c₂ := (Fintype.card K : ℝ) - 1) hs one_pos
    (fun k hk ↦ (hev_eq k (Finset.mem_erase.mp hk).1).mono fun _ h ↦ h.2)
    (fun k hk ↦ hlim k (Finset.mem_erase.mp hk).1) ?_
  filter_upwards [hall_eq] with n hn
  have hm := measurableSet_predictedBest_eq c (πStar c) (hmeas n)
  refine ⟨?_, pfsContext_le_card_sub_one_mul_sup' P hm⟩
  rw [one_mul]
  exact Finset.sup'_le hs _ fun k hk ↦
    (hn k hk).symm.trans_le (measureReal_lt_le_pfsContext P hm)

private lemma tendsto_log_pfsWorstCase_and_expected_of_context {Ω K C : Type*} [MeasurableSpace Ω]
    [Fintype K] [LinearOrder K] [Nontrivial K] [Fintype C] [Nonempty C]
    {P : Measure Ω} [IsProbabilityMeasure P] {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    {πHat : ℕ → Ω → C → K}
    (hctx : ∀ c : C, (∀ᶠ n in atTop, 0 < pfsContext P πStar (πHat n) c) ∧
      Tendsto (fun n : ℕ ↦ Real.log (pfsContext P πStar (πHat n) c) / (n : ℝ))
        atTop (nhds (-contextRate F σSq πStar p c))) :
    (∀ᶠ n in atTop, 0 < pfsWorstCase P πStar (πHat n)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase P πStar (πHat n)) / (n : ℝ))
        atTop (nhds (-contextualRate F σSq πStar p)) ∧
      (∀ w : C → ℝ, (∀ c, 0 < w c) → ∑ c : C, w c = 1 →
        (∀ᶠ n in atTop, 0 < pfsExpected P w πStar (πHat n)) ∧
          Tendsto (fun n : ℕ ↦ Real.log (pfsExpected P w πStar (πHat n)) / (n : ℝ))
            atTop (nhds (-contextualRate F σSq πStar p))) := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hM_pos : ∀ᶠ n : ℕ in atTop, 0 < pfsWorstCase P πStar (πHat n) :=
    (hctx c₀).1.mono fun n hn ↦ by
      rw [pfsWorstCase_eq_sup']
      exact hn.trans_le (Finset.le_sup' (pfsContext P πStar (πHat n)) (Finset.mem_univ c₀))
  have hM_lim : Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase P πStar (πHat n)) / (n : ℝ))
      atTop (nhds (-contextualRate F σSq πStar p)) := by
    simp_rw [pfsWorstCase_eq_sup', ← inf'_contextRate_eq_contextualRate F σSq πStar p]
    exact tendsto_log_sup'_div Finset.univ_nonempty (fun c _ ↦ (hctx c).1) (fun c _ ↦ (hctx c).2)
  refine ⟨hM_pos, hM_lim, fun w hw_pos hw_sum ↦ ?_⟩
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ hw_pos c
  have hw_nn : ∀ c, 0 ≤ w c := fun c ↦ (hw_pos c).le
  have hE_sand : ∀ n : ℕ, wMin * pfsWorstCase P πStar (πHat n) ≤ pfsExpected P w πStar (πHat n) ∧
      pfsExpected P w πStar (πHat n) ≤ 1 * pfsWorstCase P πStar (πHat n) := fun n ↦
    ⟨inf'_mul_pfsWorstCase_le_pfsExpected P hw_nn hw_sum πStar (πHat n),
      by rw [one_mul]; exact pfsExpected_le_pfsWorstCase P hw_nn hw_sum πStar (πHat n)⟩
  have hE_pos : ∀ᶠ n : ℕ in atTop, 0 < pfsExpected P w πStar (πHat n) :=
    hM_pos.mono fun n hn ↦ (mul_pos hwMin_pos hn).trans_le (hE_sand n).1
  exact ⟨hE_pos, ((logEquiv_of_eventually_le hwMin_pos hM_pos
    (Eventually.of_forall hE_sand)).tendsto_log_div_iff hE_pos hM_pos).mpr hM_lim⟩

private lemma measurable_posteriorMean_obsSpace {K C : Type*} [Fintype C] [DecidableEq C]
    (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ)
    (N : K → C → ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k (N k) (sampleSum ω N k) c) := by
  have heq : (fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k (N k) (sampleSum ω N k) c) =
      fun ω ↦ μ₀ k c + ∑ b : C, posteriorCov cov₀ σSq k (N k) c b *
        (((∑ m ∈ Finset.range (N k b), ω m (k, b)) - (N k b : ℝ) * μ₀ k b) / σSq k b) := by
    ext ω; rw [posteriorMean_def]; simp only [mulVec, dotProduct, sampleSum_def]
  rw [heq]; fun_prop

section GPPosteriorRate

variable {K C : Type*} [Fintype K] [LinearOrder K] [Nontrivial K] [Fintype C] [DecidableEq C]

/-- Per-context large-deviations rate for the GP posterior mean selector:
`(1 / n) * log PFS^n(c) → -contextRate F prior.σSq πStar p c`. -/
theorem tendsto_log_pfsContext_posteriorMean {F : K → C → ℝ} {prior : GPPrior K C}
    {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) (c : C) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsContext (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')) c) / (n : ℝ))
      atTop (nhds (-contextRate F prior.σSq πStar p c)) := by
  refine (tendsto_log_pfsContext_of_pairwise (F := F) (σSq := prior.σSq) (p := p) c
    (fun n k ↦ measurable_posteriorMean_obsSpace prior.μ₀ prior.cov₀ prior.σSq (N n) k c)
    (fun k hk ↦ ?_) (fun k hk ↦ tendsto_log_prob_posteriorMean_le h hp hNp hk)).2
  filter_upwards [eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c)] with n hN
  rw [prob_posteriorMean_lt_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN,
    prob_posteriorMean_le_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN]
  exact ⟨rfl, ProbabilityTheory.gaussianQ_pos _⟩

variable [Nonempty C]

private lemma pfs_posteriorMean_bundle {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (h : IsConsistentGPPrior F prior πStar) {N : ℕ → K → C → ℕ} {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    let P := obsMeasure F prior.σSq h.noise_pos
    let πHat : ℕ → ObsSpace K C → C → K := fun n ω ↦
      predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
        (N n k) (sampleSum ω (N n) k) c')
    (∀ᶠ n in atTop, 0 < pfsWorstCase P πStar (πHat n)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase P πStar (πHat n)) / (n : ℝ))
        atTop (nhds (-contextualRate F prior.σSq πStar p)) ∧
      (∀ w : C → ℝ, (∀ c, 0 < w c) → ∑ c : C, w c = 1 →
        (∀ᶠ n in atTop, 0 < pfsExpected P w πStar (πHat n)) ∧
          Tendsto (fun n : ℕ ↦ Real.log (pfsExpected P w πStar (πHat n)) / (n : ℝ))
            atTop (nhds (-contextualRate F prior.σSq πStar p))) := by
  refine tendsto_log_pfsWorstCase_and_expected_of_context fun c ↦ ?_
  refine tendsto_log_pfsContext_of_pairwise (F := F) (σSq := prior.σSq) (p := p) c
    (fun n k ↦ measurable_posteriorMean_obsSpace prior.μ₀ prior.cov₀ prior.σSq (N n) k c)
    (fun k hk ↦ ?_) (fun k hk ↦ tendsto_log_prob_posteriorMean_le h hp hNp hk)
  filter_upwards [eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c)] with n hN
  rw [prob_posteriorMean_lt_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN,
    prob_posteriorMean_le_eq_gaussianQ F prior h.prior_posDef h.noise_pos (N n) hk hN]
  exact ⟨rfl, ProbabilityTheory.gaussianQ_pos _⟩

/-- Worst-case contextual probability of false selection large-deviations rate under the GP
posterior mean selector: `(1 / n) * log PFS^n_M → -contextualRate F prior.σSq πStar p`. -/
theorem tendsto_log_pfsWorstCase_posteriorMean {F : K → C → ℝ} {prior : GPPrior K C}
    {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c'))) / (n : ℝ))
      atTop (nhds (-contextualRate F prior.σSq πStar p)) :=
  (pfs_posteriorMean_bundle h hp hNp).2.1

/-- Logarithmic equivalence `PFS^n_M ≐ exp(-contextualRate * n)` for the GP posterior mean
selector. -/
theorem logEquiv_pfsWorstCase_posteriorMean {F : K → C → ℝ} {prior : GPPrior K C}
    {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')))
      (fun n ↦ Real.exp (-contextualRate F prior.σSq πStar p * (n : ℝ))) :=
  let ⟨hpos, hlim, _⟩ := pfs_posteriorMean_bundle h hp hNp
  (logEquiv_exp_neg_mul_iff hpos _).mpr hlim

/-- Expected contextual probability of false selection large-deviations rate under the GP posterior
mean selector for any strictly positive probability weights `w : C → ℝ`:
`(1 / n) * log PFS^n_E → -contextualRate F prior.σSq πStar p`. -/
theorem tendsto_log_pfsExpected_posteriorMean {F : K → C → ℝ} {prior : GPPrior K C}
    {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {w : C → ℝ} (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsExpected (obsMeasure F prior.σSq h.noise_pos) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c'))) / (n : ℝ))
      atTop (nhds (-contextualRate F prior.σSq πStar p)) :=
  ((pfs_posteriorMean_bundle h hp hNp).2.2 w hw_pos hw_sum).2

/-- Logarithmic equivalence `PFS^n_E ≐ exp(-contextualRate * n)` for the GP posterior mean
selector under any strictly positive probability weights `w : C → ℝ`. -/
theorem logEquiv_pfsExpected_posteriorMean {F : K → C → ℝ} {prior : GPPrior K C}
    {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {w : C → ℝ} (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    LogEquiv (fun n ↦ pfsExpected (obsMeasure F prior.σSq h.noise_pos) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')))
      (fun n ↦ Real.exp (-contextualRate F prior.σSq πStar p * (n : ℝ))) :=
  let ⟨hpos, hlim⟩ := (pfs_posteriorMean_bundle h hp hNp).2.2 w hw_pos hw_sum
  (logEquiv_exp_neg_mul_iff hpos _).mpr hlim

end GPPosteriorRate

section UninformativeRate

variable {K C : Type*} [Fintype K] [Fintype C]

/-- Exact Gaussian law of the uninformative posterior mean (sample mean) when `0 < N k c`. -/
theorem hasLaw_uninformativeMean_obsMeasure (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) {k : K} {c : C} (hN : 0 < N k c) :
    HasLaw (fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω N k) (N k) c)
      (gaussianReal (F k c)
        ⟨uninformativeVar σSq k (N k) c,
          by rw [uninformativeVar_def]; exact div_nonneg (hσ k c).le (Nat.cast_nonneg _)⟩)
      (obsMeasure F σSq hσ) := by
  let f : Fin (N k c) → ℕ × K × C := fun m ↦ (m.1, k, c)
  have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (Prod.ext_iff.mp h).1
  have hind : iIndepFun (fun m : Fin (N k c) ↦ fun ω : ObsSpace K C ↦ ω m.1 (k, c))
      (obsMeasure F σSq hσ) := (iIndepFun_obsMeasure F σSq hσ).precomp hf_inj
  let v : Fin (N k c) → ℝ≥0 := fun _ ↦ ⟨σSq k c, (hσ k c).le⟩
  have hlaw : ∀ m : Fin (N k c), HasLaw (fun ω : ObsSpace K C ↦ ω m.1 (k, c))
      (gaussianReal (F k c) (v m)) (obsMeasure F σSq hσ) :=
    fun m ↦ hasLaw_coord_obsMeasure F σSq hσ m.1 k c
  let w : Fin (N k c) → ℝ := fun _ ↦ (N k c : ℝ)⁻¹
  have hlin := hasLaw_const_add_sum_of_iIndepFun hind hlaw 0 w
  have hNne : (N k c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrv : (fun ω : ObsSpace K C ↦ 0 + ∑ m : Fin (N k c), w m * ω m.1 (k, c)) =
      fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω N k) (N k) c := by
    ext ω; dsimp only [w]
    rw [zero_add, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ ω m (k, c)),
      uninformativeMean_def, sampleSum_def, div_eq_inv_mul]
  have hmean : 0 + ∑ i : Fin (N k c), w i * F k c = F k c := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    exact mul_inv_cancel_left₀ hNne (F k c)
  have hvar : ∑ i : Fin (N k c), w i ^ 2 * (v i : ℝ) = uninformativeVar σSq k (N k) c := by
    dsimp only [w, v]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      uninformativeVar_def]
    field_simp [hNne]; rfl
  have hvar_nn : (⟨∑ i : Fin (N k c), w i ^ 2 * (v i : ℝ),
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (v i).2⟩ : ℝ≥0) =
      ⟨uninformativeVar σSq k (N k) c,
        uninformativeVar_def σSq k (N k) c ▸ div_nonneg (hσ k c).le (Nat.cast_nonneg _)⟩ :=
    Subtype.ext hvar
  rw [hrv, hmean, hvar_nn] at hlin; exact hlin

/-- Independence of uninformative posterior means across distinct alternatives `k₁ ≠ k₂`. -/
theorem indepFun_uninformativeMean_obsMeasure (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) (c : C) :
    IndepFun
      (fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω N k₁) (N k₁) c)
      (fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω N k₂) (N k₂) c)
      (obsMeasure F σSq hσ) := by
  let S₁ : Set (ℕ × K × C) := {p | p.2.1 = k₁}
  let S₂ : Set (ℕ × K × C) := {p | p.2.1 = k₂}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ hk (h1.symm.trans h2)
  have hind := (iIndepFun_obsMeasure F σSq hσ).indepFun_set S₁ S₂ hdisj
    (fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))
  let φ₁ : (↥S₁ → ℝ) → ℝ := fun z ↦
    (∑ m ∈ Finset.range (N k₁ c), z ⟨(m, k₁, c), rfl⟩) / (N k₁ c : ℝ)
  let φ₂ : (↥S₂ → ℝ) → ℝ := fun z ↦
    (∑ m ∈ Finset.range (N k₂ c), z ⟨(m, k₂, c), rfl⟩) / (N k₂ c : ℝ)
  convert hind.comp (by dsimp [φ₁]; fun_prop : Measurable φ₁)
    (by dsimp [φ₂]; fun_prop : Measurable φ₂) using 1 <;>
    (ext ω; simp [φ₁, φ₂, uninformativeMean_def, sampleSum_def])

/-- Exact Gaussian law of the difference of uninformative posterior means across `k₁ ≠ k₂`. -/
theorem hasLaw_uninformativeMean_sub_obsMeasure (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) {c : C} (hN₁ : 0 < N k₁ c) (hN₂ : 0 < N k₂ c) :
    HasLaw (fun ω : ObsSpace K C ↦
        uninformativeMean (sampleSum ω N k₁) (N k₁) c -
          uninformativeMean (sampleSum ω N k₂) (N k₂) c)
      (gaussianReal (F k₁ c - F k₂ c)
        ⟨uninformativeVar σSq k₁ (N k₁) c + uninformativeVar σSq k₂ (N k₂) c,
          add_nonneg
            (uninformativeVar_def σSq k₁ (N k₁) c ▸ div_nonneg (hσ k₁ c).le (Nat.cast_nonneg _))
            (uninformativeVar_def σSq k₂ (N k₂) c ▸ div_nonneg (hσ k₂ c).le (Nat.cast_nonneg _))⟩)
      (obsMeasure F σSq hσ) := by
  have h1 := hasLaw_uninformativeMean_obsMeasure F σSq hσ N hN₁
  have h2 := gaussianReal_neg (hasLaw_uninformativeMean_obsMeasure F σSq hσ N hN₂)
  have hind := (indepFun_uninformativeMean_obsMeasure F σSq hσ N hk c).comp
    measurable_id measurable_neg
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have heq : (fun ω : ObsSpace K C ↦
      uninformativeMean (sampleSum ω N k₁) (N k₁) c -
        uninformativeMean (sampleSum ω N k₂) (N k₂) c) =
      (id ∘ fun ω ↦ uninformativeMean (sampleSum ω N k₁) (N k₁) c) +
        (Neg.neg ∘ fun ω ↦ uninformativeMean (sampleSum ω N k₂) (N k₂) c) := by
    ext ω; simp [sub_eq_add_neg]
  refine ⟨heq ▸ h1.aemeasurable.add h2.aemeasurable, ?_⟩
  rw [heq, hmap, sub_eq_add_neg]; rfl

/-- Exact standard Gaussian cumulative distribution identity for the uninformative posterior mean
pairwise false-selection probability: for `0 < B`, `0 < N (πStar c) c`, `0 < N k c`, and
`pHat = N / B`, `P(μ_n(π*(c), c) < μ_n(k, c)) = Φ(-√(η(k, c; pHat) * B))` (and equals the weak
inequality probability `≤`). -/
theorem prob_uninformativeMean_lt_eq_cdf_neg_sqrt_etaRatio {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c) (N : K → C → ℕ) {B : ℝ} (hB : 0 < B)
    {c : C} {k : K} (hk : k ≠ πStar c) (hN₁ : 0 < N (πStar c) c) (hN₂ : 0 < N k c) :
    (obsMeasure F σSq hσ).real
        {ω | uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c <
          uninformativeMean (sampleSum ω N k) (N k) c} =
      cdf (gaussianReal 0 1)
        (-Real.sqrt (etaRatio F σSq πStar (fun k' c' ↦ (N k' c' : ℝ) / B) k c * B)) ∧
      (obsMeasure F σSq hσ).real
        {ω | uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c ≤
          uninformativeMean (sampleSum ω N k) (N k) c} =
      cdf (gaussianReal 0 1)
        (-Real.sqrt (etaRatio F σSq πStar (fun k' c' ↦ (N k' c' : ℝ) / B) k c * B)) := by
  have hlaw := hasLaw_uninformativeMean_sub_obsMeasure F σSq hσ N hk.symm hN₁ hN₂
  have hN₁R : (0 : ℝ) < (N (πStar c) c : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₂R : (0 : ℝ) < (N k c : ℝ) := Nat.cast_pos.mpr hN₂
  have hv_pos : 0 < uninformativeVar σSq (πStar c) (N (πStar c)) c +
      uninformativeVar σSq k (N k) c := by
    rw [uninformativeVar_def, uninformativeVar_def]
    exact add_pos (div_pos (hσ _ _) hN₁R) (div_pos (hσ _ _) hN₂R)
  have hgap : 0 < F (πStar c) c - F k c := sub_pos.mpr (hF.lt hk)
  have harg : (F (πStar c) c - F k c) /
      Real.sqrt (uninformativeVar σSq (πStar c) (N (πStar c)) c +
        uninformativeVar σSq k (N k) c) =
      Real.sqrt (etaRatio F σSq πStar (fun k' c' ↦ (N k' c' : ℝ) / B) k c * B) := by
    have hinside : etaRatio F σSq πStar (fun k' c' ↦ (N k' c' : ℝ) / B) k c * B =
        (F (πStar c) c - F k c) ^ 2 /
          (uninformativeVar σSq (πStar c) (N (πStar c)) c +
            uninformativeVar σSq k (N k) c) := by
      have hden : σSq (πStar c) c / (N (πStar c) c : ℝ) + σSq k c / (N k c : ℝ) ≠ 0 :=
        (add_pos (div_pos (hσ _ _) hN₁R) (div_pos (hσ _ _) hN₂R)).ne'
      rw [etaRatio_apply, uninformativeVar_def, uninformativeVar_def]
      field_simp [hB.ne', hN₁R.ne', hN₂R.ne', hden]
    rw [hinside, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hgap.le]
  have hset_lt : {ω : ObsSpace K C |
      uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c <
        uninformativeMean (sampleSum ω N k) (N k) c} =
      {ω | uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c -
        uninformativeMean (sampleSum ω N k) (N k) c < 0} := by ext ω; simp [sub_neg]
  have hset_le : {ω : ObsSpace K C |
      uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c ≤
        uninformativeMean (sampleSum ω N k) (N k) c} =
      {ω | uninformativeMean (sampleSum ω N (πStar c)) (N (πStar c)) c -
        uninformativeMean (sampleSum ω N k) (N k) c ≤ 0} := by ext ω; simp
  let vNN : ℝ≥0 := ⟨uninformativeVar σSq (πStar c) (N (πStar c)) c +
      uninformativeVar σSq k (N k) c, add_nonneg (uninformativeVar_def σSq (πStar c)
        (N (πStar c)) c ▸ div_nonneg (hσ (πStar c) c).le (Nat.cast_nonneg _))
      (uninformativeVar_def σSq k (N k) c ▸ div_nonneg (hσ k c).le (Nat.cast_nonneg _))⟩
  have hv_ne : vNN ≠ 0 := fun h ↦ hv_pos.ne' (congrArg NNReal.toReal h)
  have hcoe : (vNN : ℝ) = uninformativeVar σSq (πStar c) (N (πStar c)) c +
      uninformativeVar σSq k (N k) c := rfl
  rw [hset_lt, hset_le, measureReal_lt_zero_of_hasLaw_gaussianReal hv_ne hlaw,
    measureReal_le_zero_of_hasLaw_gaussianReal hv_ne hlaw, hcoe, harg,
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  exact ⟨rfl, rfl⟩

/-- Pairwise large-deviations rate for the uninformative posterior mean (sample mean) selector. -/
theorem tendsto_log_prob_uninformativeMean_le {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)))
    {c : C} {k : K} (hk : k ≠ πStar c) :
    Tendsto (fun n : ℕ ↦ Real.log ((obsMeasure F σSq hσ).real
        {ω | uninformativeMean (sampleSum ω (N n) (πStar c)) (N n (πStar c)) c ≤
          uninformativeMean (sampleSum ω (N n) k) (N n k) c}) / (n : ℝ))
      atTop (nhds (-rateTerm F σSq πStar p k c)) := by
  let z : ℕ → ℝ := fun n ↦
    Real.sqrt (etaRatio F σSq πStar (fun k' c' ↦ (N n k' c' : ℝ) / (n : ℝ)) k c * (n : ℝ))
  have heta := tendsto_etaRatio_of_pos (F := F)
    (pHat := fun n k' c' ↦ (N n k' c' : ℝ) / (n : ℝ))
    (hσ (πStar c) c) (hσ k c) (hp (πStar c) c) (hp k c) (hNp (πStar c) c) (hNp k c)
  have hsq : Tendsto (fun n : ℕ ↦ (z n) ^ 2 / (n : ℝ))
      atTop (nhds (2 * rateTerm F σSq πStar p k c)) := by
    rw [← etaRatio_eq_two_mul_rateTerm]
    refine heta.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have heta_nn := etaRatio_nonneg (F := F) (πStar := πStar)
      (p := fun k' c' ↦ (N n k' c' : ℝ) / (n : ℝ)) (k := k) (c := c)
      (hσ _ _).le (hσ _ _).le (by positivity) (by positivity)
    dsimp only [z]
    rw [Real.sq_sqrt (mul_nonneg heta_nn (Nat.cast_nonneg n)),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
  refine (tendsto_log_cdf_neg_div (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hsq).congr' ?_
  filter_upwards [eventually_ne_atTop 0,
    eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c),
    eventually_pos_of_tendsto_div_pos (hp k c) (hNp k c)] with n hn hN₁ hN₂
  rw [(prob_uninformativeMean_lt_eq_cdf_neg_sqrt_etaRatio hF hσ (N n)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hk hN₁ hN₂).2]

variable [LinearOrder K] [Nontrivial K] [Nonempty C]

private lemma pfs_uninformative_bundle {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    let P := obsMeasure F σSq hσ
    let πHat : ℕ → ObsSpace K C → C → K := fun n ω ↦
      predictedBest (fun k c' ↦ uninformativeMean (sampleSum ω (N n) k) (N n k) c')
    (∀ c : C, Tendsto (fun n : ℕ ↦ Real.log (pfsContext P πStar (πHat n) c) / (n : ℝ))
        atTop (nhds (-contextRate F σSq πStar p c))) ∧
      (∀ᶠ n in atTop, 0 < pfsWorstCase P πStar (πHat n)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase P πStar (πHat n)) / (n : ℝ))
        atTop (nhds (-contextualRate F σSq πStar p)) ∧
      (∀ w : C → ℝ, (∀ c, 0 < w c) → ∑ c : C, w c = 1 →
        (∀ᶠ n in atTop, 0 < pfsExpected P w πStar (πHat n)) ∧
          Tendsto (fun n : ℕ ↦ Real.log (pfsExpected P w πStar (πHat n)) / (n : ℝ))
            atTop (nhds (-contextualRate F σSq πStar p))) := by
  have hctx : ∀ c : C,
      (∀ᶠ n in atTop, 0 < pfsContext (obsMeasure F σSq hσ) πStar
          (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
            (sampleSum ω (N n) k) (N n k) c')) c) ∧
        Tendsto (fun n : ℕ ↦ Real.log (pfsContext (obsMeasure F σSq hσ) πStar
            (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
              (sampleSum ω (N n) k) (N n k) c')) c) / (n : ℝ))
          atTop (nhds (-contextRate F σSq πStar p c)) := fun c ↦ by
    refine tendsto_log_pfsContext_of_pairwise (F := F) (σSq := σSq) (p := p) c
      (fun n k ↦ by
        have heq : (fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω (N n) k) (N n k) c) =
            fun ω ↦ (∑ m ∈ Finset.range (N n k c), ω m (k, c)) / (N n k c : ℝ) := by
          ext ω; rw [uninformativeMean_def, sampleSum_def]
        rw [heq]; fun_prop)
      (fun k hk ↦ ?_) (fun k hk ↦ tendsto_log_prob_uninformativeMean_le hF hσ hp hNp hk)
    filter_upwards [eventually_ne_atTop 0,
      eventually_pos_of_tendsto_div_pos (hp (πStar c) c) (hNp (πStar c) c),
      eventually_pos_of_tendsto_div_pos (hp k c) (hNp k c)] with n hn hN₁ hN₂
    obtain ⟨h1, h2⟩ := prob_uninformativeMean_lt_eq_cdf_neg_sqrt_etaRatio hF hσ (N n)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hk hN₁ hN₂
    rw [h1, h2]; exact ⟨rfl, TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _⟩
  exact ⟨fun c ↦ (hctx c).2, tendsto_log_pfsWorstCase_and_expected_of_context hctx⟩

/-- Per-context large-deviations rate for the uninformative posterior mean (sample mean)
selector. -/
theorem tendsto_log_pfsContext_uninformative {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) (c : C) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsContext (obsMeasure F σSq hσ) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
          (sampleSum ω (N n) k) (N n k) c')) c) / (n : ℝ))
      atTop (nhds (-contextRate F σSq πStar p c)) :=
  (pfs_uninformative_bundle hF hσ hp hNp).1 c

/-- Worst-case contextual probability of false selection large-deviations rate for the
uninformative posterior mean (sample mean) selector. -/
theorem tendsto_log_pfsWorstCase_uninformative {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsWorstCase (obsMeasure F σSq hσ) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
          (sampleSum ω (N n) k) (N n k) c'))) / (n : ℝ))
      atTop (nhds (-contextualRate F σSq πStar p)) :=
  (pfs_uninformative_bundle hF hσ hp hNp).2.2.1

/-- Logarithmic equivalence `PFS^n_M ≐ exp(-contextualRate * n)` for the uninformative posterior
mean (sample mean) selector. -/
theorem logEquiv_pfsWorstCase_uninformative {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F σSq hσ) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
          (sampleSum ω (N n) k) (N n k) c')))
      (fun n ↦ Real.exp (-contextualRate F σSq πStar p * (n : ℝ))) :=
  let ⟨_, hpos, hlim, _⟩ := pfs_uninformative_bundle hF hσ hp hNp
  (logEquiv_exp_neg_mul_iff hpos _).mpr hlim

/-- Expected contextual probability of false selection large-deviations rate for the uninformative
posterior mean (sample mean) selector under any strictly positive probability weights `w`. -/
theorem tendsto_log_pfsExpected_uninformative {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {w : C → ℝ} (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    Tendsto (fun n : ℕ ↦ Real.log (pfsExpected (obsMeasure F σSq hσ) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
          (sampleSum ω (N n) k) (N n k) c'))) / (n : ℝ))
      atTop (nhds (-contextualRate F σSq πStar p)) :=
  ((pfs_uninformative_bundle hF hσ hp hNp).2.2.2 w hw_pos hw_sum).2

/-- Logarithmic equivalence `PFS^n_E ≐ exp(-contextualRate * n)` for the uninformative posterior
mean (sample mean) selector under any strictly positive probability weights `w`. -/
theorem logEquiv_pfsExpected_uninformative {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {w : C → ℝ} (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1)
    {N : ℕ → K → C → ℕ} {p : K → C → ℝ} (hp : ∀ k c, 0 < p k c)
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c))) :
    LogEquiv (fun n ↦ pfsExpected (obsMeasure F σSq hσ) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean
          (sampleSum ω (N n) k) (N n k) c')))
      (fun n ↦ Real.exp (-contextualRate F σSq πStar p * (n : ℝ))) :=
  let ⟨hpos, hlim⟩ := (pfs_uninformative_bundle hF hσ hp hNp).2.2.2 w hw_pos hw_sum
  (logEquiv_exp_neg_mul_iff hpos _).mpr hlim

end UninformativeRate

end ContextualRateTheorem

/-! ### 4. Integer Floor-Allocation Realization and Non-Adaptive Optimal Rate -/

section FloorScheduleAndOptimalRate

/-- Deterministic integer floor-allocation schedule `⌊n * p(k, c)⌋₊` realizing target allocation
fractions `p : K → C → ℝ`. -/
noncomputable def floorSchedule {K C : Type*} (p : K → C → ℝ) (n : ℕ) (k : K) (c : C) : ℕ :=
  Nat.floor ((n : ℝ) * p k c)

/-- Definitional unfolding of `floorSchedule`. -/
theorem floorSchedule_def {K C : Type*} (p : K → C → ℝ) (n : ℕ) (k : K) (c : C) :
    floorSchedule p n k c = Nat.floor ((n : ℝ) * p k c) := rfl

/-- Pointwise evaluation of `floorSchedule`. -/
@[simp, grind =]
theorem floorSchedule_apply {K C : Type*} (p : K → C → ℝ) (n : ℕ) (k : K) (c : C) :
    floorSchedule p n k c = Nat.floor ((n : ℝ) * p k c) := rfl

/-- Monotonicity of `floorSchedule` in the budget `n` whenever `0 ≤ p k c`. -/
theorem monotone_floorSchedule {K C : Type*} {p : K → C → ℝ} {k : K} {c : C} (hp : 0 ≤ p k c) :
    Monotone (fun n : ℕ ↦ floorSchedule p n k c) := fun _ _ hmn ↦
  Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hp)

/-- For any simplex allocation `p`, the total count allocated by `floorSchedule p n` does not
exceed the total budget `n`. -/
theorem sum_floorSchedule_le {K C : Type*} [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsSimplexAllocation p) (n : ℕ) :
    ∑ k : K, ∑ c : C, floorSchedule p n k c ≤ n := by
  refine Nat.cast_le (α := ℝ).mp ?_
  push_cast
  calc ∑ k : K, ∑ c : C, (floorSchedule p n k c : ℝ)
      ≤ ∑ k : K, ∑ c : C, (n : ℝ) * p k c :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun c _ ↦
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp.nonneg k c))
    _ = (n : ℝ) * ∑ k : K, ∑ c : C, p k c := by simp_rw [← Finset.mul_sum]
    _ = (n : ℝ) := by rw [hp.sum_eq_one, mul_one]

/-- Empirical allocation fractions of `floorSchedule p` converge to `p k c` whenever `0 ≤ p k c`. -/
theorem tendsto_floorSchedule_div {K C : Type*} {p : K → C → ℝ} {k : K} {c : C}
    (hp : 0 ≤ p k c) :
    Tendsto (fun n : ℕ ↦ (floorSchedule p n k c : ℝ) / (n : ℝ)) atTop (nhds (p k c)) := by
  have hlo : Tendsto (fun n : ℕ ↦ p k c - 1 / (n : ℝ)) atTop (nhds (p k c)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlt := (Nat.lt_floor_add_one ((n : ℝ) * p k c)).le
    rw [floorSchedule_apply, le_div_iff₀ hnR, sub_mul, one_div_mul_cancel hnR.ne']
    linarith
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [floorSchedule_apply, div_le_iff₀ hnR, mul_comm]
    exact Nat.floor_le (mul_nonneg hp hnR.le)

/-- Budget-exact integer allocation schedule assigning `⌊n * p(k, c)⌋₊` to every `(k, c)` and
routing the residual `n - ∑ k', ∑ c', ⌊n * p(k', c')⌋₊` to `(k₀, c₀)`. -/
noncomputable def exactFloorSchedule {K C : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (p : K → C → ℝ) (k₀ : K) (c₀ : C) (n : ℕ) (k : K) (c : C) : ℕ :=
  floorSchedule p n k c +
    if k = k₀ ∧ c = c₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0

/-- Definitional unfolding of `exactFloorSchedule`. -/
theorem exactFloorSchedule_def {K C : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (p : K → C → ℝ) (k₀ : K) (c₀ : C) (n : ℕ) (k : K) (c : C) :
    exactFloorSchedule p k₀ c₀ n k c =
      floorSchedule p n k c +
        if k = k₀ ∧ c = c₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0 := rfl

/-- For any simplex allocation `p`, `exactFloorSchedule p k₀ c₀ n` uses exact total budget `n`
for every `n : ℕ`. -/
theorem sum_exactFloorSchedule_eq {K C : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] {p : K → C → ℝ} (hp : IsSimplexAllocation p)
    (k₀ : K) (c₀ : C) (n : ℕ) :
    ∑ k : K, ∑ c : C, exactFloorSchedule p k₀ c₀ n k c = n := by
  simp_rw [exactFloorSchedule_def, Finset.sum_add_distrib]
  have hite : (∑ k : K, ∑ c : C,
      if k = k₀ ∧ c = c₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0) =
      n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' := by
    have hinner : ∀ k : K,
        (∑ c : C, if k = k₀ ∧ c = c₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0) =
          if k = k₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0 := fun k ↦ by
      by_cases hk : k = k₀ <;> simp [hk]
    simp_rw [hinner]; simp
  rw [hite]; exact Nat.add_sub_of_le (sum_floorSchedule_le hp n)

/-- Empirical allocation fractions of `exactFloorSchedule p k₀ c₀` converge to `p k c` for every
simplex allocation `p`. -/
theorem tendsto_exactFloorSchedule_div {K C : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] {p : K → C → ℝ} (hp : IsSimplexAllocation p)
    (k₀ : K) (c₀ : C) (k : K) (c : C) :
    Tendsto (fun n : ℕ ↦ (exactFloorSchedule p k₀ c₀ n k c : ℝ) / (n : ℝ))
      atTop (nhds (p k c)) := by
  have hrem_le : ∀ n : ℕ, ((n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' : ℕ) : ℝ) ≤
      (Fintype.card K : ℝ) * (Fintype.card C : ℝ) := fun n ↦ by
    rw [Nat.cast_sub (sum_floorSchedule_le hp n)]
    have h1 : (n : ℝ) = ∑ k' : K, ∑ c' : C, (n : ℝ) * p k' c' := by
      simp_rw [← Finset.mul_sum]; rw [hp.sum_eq_one, mul_one]
    have h2 : ∑ k' : K, ∑ c' : C, (n : ℝ) * p k' c' ≤
        ∑ k' : K, ∑ c' : C, ((floorSchedule p n k' c' : ℝ) + 1) :=
      Finset.sum_le_sum fun k' _ ↦ Finset.sum_le_sum fun c' _ ↦
        (Nat.lt_floor_add_one ((n : ℝ) * p k' c')).le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h2
    push_cast; linarith
  have herr : Tendsto (fun n : ℕ ↦
      ((if k = k₀ ∧ c = c₀ then n - ∑ k' : K, ∑ c' : C, floorSchedule p n k' c' else 0 : ℕ) : ℝ) /
        (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right ?_
      (Nat.cast_nonneg n)) ((tendsto_const_nhds (x := (Fintype.card K : ℝ) *
        (Fintype.card C : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    split_ifs
    · exact hrem_le n
    · rw [Nat.cast_zero]; positivity
  simpa [exactFloorSchedule_def, Nat.cast_add, add_div] using
    (tendsto_floorSchedule_div (hp.nonneg k c)).add herr

section OptimalRateCorollaries

variable {K C : Type*} [Fintype K] [LinearOrder K] [Nontrivial K] [Fintype C] [Nonempty C]

private lemma neg_contextualRate_optimalAllocation_mul {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c) (n : ℕ) :
    -contextualRate F σSq πStar (optimalAllocation F σSq πStar hF hσ) * (n : ℝ) =
      -optimalEta F σSq πStar hF hσ * (n : ℝ) / 2 := by
  have hEq : contextualRate F σSq πStar (optimalAllocation F σSq πStar hF hσ) =
      optimalEta F σSq πStar hF hσ / 2 := optimalRate_eq_optimalEta_div_two F σSq πStar hF hσ
  rw [hEq]; ring

/-- Repaired non-adaptive optimal exponential convergence rate for worst-case contextual `PFS`
under the uninformative prior: for any deterministic count schedule `N` with
`N_n(k, c) / n → optimalAllocation(k, c)`, `PFS^n_M ≐ exp(-η* * n / 2)`. -/
theorem logEquiv_pfsWorstCase_of_tendsto_optimalAllocation {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c) {N : ℕ → K → C → ℕ}
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ))
      atTop (nhds (optimalAllocation F σSq πStar hF hσ k c))) :
    LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F σSq hσ) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean (sampleSum ω (N n) k) (N n k) c')))
      (fun n ↦ Real.exp (-optimalEta F σSq πStar hF hσ * (n : ℝ) / 2)) := by
  simpa [neg_contextualRate_optimalAllocation_mul hF hσ] using
    logEquiv_pfsWorstCase_uninformative hF hσ
      (isPositiveAllocation_optimalAllocation F σSq πStar hF hσ).pos hNp

/-- Repaired non-adaptive optimal exponential convergence rate for expected contextual `PFS`
under the uninformative prior: for any deterministic count schedule `N` with
`N_n(k, c) / n → optimalAllocation(k, c)` and any positive context weights `w`,
`PFS^n_E ≐ exp(-η* * n / 2)`. -/
theorem logEquiv_pfsExpected_of_tendsto_optimalAllocation {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c) {w : C → ℝ}
    (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1) {N : ℕ → K → C → ℕ}
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ))
      atTop (nhds (optimalAllocation F σSq πStar hF hσ k c))) :
    LogEquiv (fun n ↦ pfsExpected (obsMeasure F σSq hσ) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean (sampleSum ω (N n) k) (N n k) c')))
      (fun n ↦ Real.exp (-optimalEta F σSq πStar hF hσ * (n : ℝ) / 2)) := by
  simpa [neg_contextualRate_optimalAllocation_mul hF hσ] using
    logEquiv_pfsExpected_uninformative hF hσ hw_pos hw_sum
      (isPositiveAllocation_optimalAllocation F σSq πStar hF hσ).pos hNp

variable [DecidableEq C]

/-- Repaired non-adaptive optimal exponential convergence rate for worst-case contextual `PFS`
under a general informative GP prior: for any deterministic count schedule `N` with
`N_n(k, c) / n → optimalAllocation(k, c)`, `PFS^n_M ≐ exp(-η* * n / 2)`. -/
theorem logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation {F : K → C → ℝ}
    {prior : GPPrior K C} {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {N : ℕ → K → C → ℕ} (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ))
      atTop (nhds (optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos k c))) :
    LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')))
      (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
        (n : ℝ) / 2)) := by
  simpa [neg_contextualRate_optimalAllocation_mul h.unique_best h.noise_pos] using
    logEquiv_pfsWorstCase_posteriorMean h
      (isPositiveAllocation_optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos).pos hNp

/-- Repaired non-adaptive optimal exponential convergence rate for expected contextual `PFS`
under a general informative GP prior: for any deterministic count schedule `N` with
`N_n(k, c) / n → optimalAllocation(k, c)` and any positive context weights `w`,
`PFS^n_E ≐ exp(-η* * n / 2)`. -/
theorem logEquiv_pfsExpected_posteriorMean_of_tendsto_optimalAllocation {F : K → C → ℝ}
    {prior : GPPrior K C} {πStar : C → K} (h : IsConsistentGPPrior F prior πStar)
    {w : C → ℝ} (hw_pos : ∀ c, 0 < w c) (hw_sum : ∑ c : C, w c = 1) {N : ℕ → K → C → ℕ}
    (hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ))
      atTop (nhds (optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos k c))) :
    LogEquiv (fun n ↦ pfsExpected (obsMeasure F prior.σSq h.noise_pos) w πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')))
      (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
        (n : ℝ) / 2)) := by
  simpa [neg_contextualRate_optimalAllocation_mul h.unique_best h.noise_pos] using
    logEquiv_pfsExpected_posteriorMean h hw_pos hw_sum
      (isPositiveAllocation_optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos).pos hNp

/-- Concrete realization via `floorSchedule`: scheduling `⌊n * p*(k, c)⌋₊` samples attains the
unique global minimax exponential decay rate `optimalEta / 2` over `IsPositiveAllocation` for both
`posteriorMean` and `uninformativeMean`. -/
theorem logEquiv_pfsWorstCase_floorSchedule_optimalAllocation {F : K → C → ℝ}
    {prior : GPPrior K C} {πStar : C → K} (h : IsConsistentGPPrior F prior πStar) :
    let pStar := optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos
    let N := floorSchedule pStar
    LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
          (N n k) (sampleSum ω (N n) k) c')))
      (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
        (n : ℝ) / 2)) ∧
      LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
        (fun ω ↦ predictedBest (fun k c' ↦ uninformativeMean (sampleSum ω (N n) k) (N n k) c')))
      (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
        (n : ℝ) / 2)) ∧
      (∀ p : K → C → ℝ, IsPositiveAllocation p → p ≠ pStar →
        contextualRate F prior.σSq πStar p <
          optimalEta F prior.σSq πStar h.unique_best h.noise_pos / 2) := by
  intro pStar N
  have hpStar := isPositiveAllocation_optimalAllocation F prior.σSq πStar h.unique_best h.noise_pos
  have hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (pStar k c)) :=
    fun k c ↦ tendsto_floorSchedule_div (hpStar.nonneg k c)
  refine ⟨logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation h hNp,
    logEquiv_pfsWorstCase_of_tendsto_optimalAllocation h.unique_best h.noise_pos hNp,
    fun p hp hne ↦ ?_⟩
  have hEq := optimalRate_eq_optimalEta_div_two F prior.σSq πStar h.unique_best h.noise_pos
  have hlt := lt_of_le_of_ne (contextualRate_le_optimalRate h.unique_best h.noise_pos hp)
    (mt (contextualRate_eq_optimalRate_iff h.unique_best h.noise_pos hp).mp hne)
  linarith

end OptimalRateCorollaries

/-- Non-degenerate correlated squared-exponential GP benchmark on `Fin 3 × Fin 2` witnessing joint
satisfiability of `IsConsistentGPPrior`, budget-exact integer scheduling (`exactFloorSchedule`),
and attainment of the strictly positive optimal exponential decay rate for both `pfsWorstCase` and
`pfsExpected`. -/
theorem benchmark_correlated_gp_optimal_rate :
    ∃ (F : Fin 3 → Fin 2 → ℝ) (prior : GPPrior (Fin 3) (Fin 2)) (πStar : Fin 2 → Fin 3)
      (w : Fin 2 → ℝ) (N : ℕ → Fin 3 → Fin 2 → ℕ) (h : IsConsistentGPPrior F prior πStar),
      (∃ c c' : Fin 2, c ≠ c' ∧ prior.cov₀ 0 c c' ≠ 0) ∧
      (∀ n : ℕ, ∑ k : Fin 3, ∑ c : Fin 2, N n k c = n) ∧
      (∀ c : Fin 2, 0 < w c) ∧ ∑ c : Fin 2, w c = 1 ∧
      0 < optimalEta F prior.σSq πStar h.unique_best h.noise_pos ∧
      LogEquiv (fun n ↦ pfsWorstCase (obsMeasure F prior.σSq h.noise_pos) πStar
          (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
            (N n k) (sampleSum ω (N n) k) c')))
        (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
          (n : ℝ) / 2)) ∧
      LogEquiv (fun n ↦ pfsExpected (obsMeasure F prior.σSq h.noise_pos) w πStar
          (fun ω ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
            (N n k) (sampleSum ω (N n) k) c')))
        (fun n ↦ Real.exp (-optimalEta F prior.σSq πStar h.unique_best h.noise_pos *
          (n : ℝ) / 2)) := by
  let ctxVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
  have hne : ctxVec 0 ≠ ctxVec 1 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [ctxVec] at this
  let prior : GPPrior (Fin 3) (Fin 2) :=
    { μ₀ := fun _ _ ↦ 0, cov₀ := fun _ ↦ sqExpKernel 1 ![1, 1] ctxVec, σSq := fun _ _ ↦ 1 }
  let F : Fin 3 → Fin 2 → ℝ := ![![3, 1], ![2, 4], ![0, 2]]
  let πStar : Fin 2 → Fin 3 := ![0, 1]
  have hcons : IsConsistentGPPrior F prior πStar := by
    refine ⟨fun c k hk ↦ ?_, fun _ _ ↦ one_pos, fun _ ↦ ?_⟩
    · fin_cases c <;> fin_cases k <;> simp [F, πStar] at hk ⊢ <;> norm_num
    · exact posDef_sqExpKernel_fin_two one_pos (fun i ↦ by fin_cases i <;> norm_num) hne
  let pStar := optimalAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos
  have hpStar := isPositiveAllocation_optimalAllocation F prior.σSq πStar
    hcons.unique_best hcons.noise_pos
  let N := exactFloorSchedule pStar 0 0
  let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hw_pos : ∀ c : Fin 2, 0 < w c := fun c ↦ by fin_cases c <;> norm_num [w]
  have hw_sum : ∑ c : Fin 2, w c = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  have hNp : ∀ k c, Tendsto (fun n : ℕ ↦ (N n k c : ℝ) / (n : ℝ)) atTop (nhds (pStar k c)) :=
    fun k c ↦ tendsto_exactFloorSchedule_div hpStar.isSimplexAllocation 0 0 k c
  refine ⟨F, prior, πStar, w, N, hcons, ⟨0, 1, by decide, ?_⟩,
    sum_exactFloorSchedule_eq hpStar.isSimplexAllocation 0 0, hw_pos, hw_sum,
    optimalEta_pos F prior.σSq πStar hcons.unique_best hcons.noise_pos,
    logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation hcons hNp,
    logEquiv_pfsExpected_posteriorMean_of_tendsto_optimalAllocation hcons hw_pos hw_sum hNp⟩
  change sqExpKernel 1 ![1, 1] ctxVec 0 1 ≠ 0
  rw [sqExpKernel_apply, one_mul]; exact Real.exp_ne_zero _
end FloorScheduleAndOptimalRate
end Papers.arxiv_2201_07782
end
