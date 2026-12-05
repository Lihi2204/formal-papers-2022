module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_03977.StationaryDistribution

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Large-$N$ Asymptotics of Stationary Moments (`arXiv:2201.03977v1`, Sections 4 & 5.2)

Large-$N$ asymptotic analysis of the stationary normalization $g(\varrho, N)$, stationary
probabilities, mean, variance, and coefficient of variation across the supercritical
($\varrho > 1$), critical ($\varrho = 1$), and subcritical ($0 < \varrho < 1$) regimes, together
with the parabolic-cylinder approximation $\tilde{g}(\varrho, N)$, Stirling asymptotic equivalences,
and formal counterexamples to the subcritical variance and coefficient of variation formulas printed
in Section 4.

## Main declarations

* `Papers.arxiv_2201_03977.tendsto_statMean_gt_one`,
  `Papers.arxiv_2201_03977.tendsto_statVar_gt_one`,
  `Papers.arxiv_2201_03977.tendsto_statCV_gt_one`: supercritical regime $\varrho > 1$.
* `Papers.arxiv_2201_03977.choose_div_isEquivalent`,
  `Papers.arxiv_2201_03977.stationaryProb_one_isEquivalent`,
  `Papers.arxiv_2201_03977.statMean_eq_one_isEquivalent`,
  `Papers.arxiv_2201_03977.statVar_eq_one_isEquivalent`,
  `Papers.arxiv_2201_03977.tendsto_statMean_eq_one`,
  `Papers.arxiv_2201_03977.tendsto_statVar_eq_one`,
  `Papers.arxiv_2201_03977.tendsto_statCV_eq_one`: critical regime $\varrho = 1$ limits and
  Stirling asymptotic equivalences.
* `Papers.arxiv_2201_03977.approxGVal`,
  `Papers.arxiv_2201_03977.gVal_isEquivalent_approxGVal`,
  `Papers.arxiv_2201_03977.tendsto_gVal_lt_one`,
  `Papers.arxiv_2201_03977.tendsto_statMean_lt_one`,
  `Papers.arxiv_2201_03977.tendsto_statVar_lt_one`,
  `Papers.arxiv_2201_03977.tendsto_statCV_lt_one`: subcritical regime $0 < \varrho < 1$
  equivalence $g(\varrho, N) \sim \tilde{g}(\varrho, N)$ and exact geometric limits
  $\varrho / (1 - \varrho)$, $\varrho / (1 - \varrho)^2$, and $1 / \sqrt{\varrho}$.
* `Papers.arxiv_2201_03977.paperFalseVarLimit`,
  `Papers.arxiv_2201_03977.paperFalseCVRadicand`,
  `Papers.arxiv_2201_03977.paperFalseCVLimit`,
  `Papers.arxiv_2201_03977.paperFalseVarLimit_neg_at_milli`,
  `Papers.arxiv_2201_03977.exists_tendsto_statVar_ne_paperFalseVarLimit`,
  `Papers.arxiv_2201_03977.exists_tendsto_statCV_ne_paperFalseCVLimit`.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 4
(lines 1140–1221), Section 5.2 (lines 1917–1995), and Appendix A (lines 2920–2959):
* , : `approxGVal`, `gVal_isEquivalent_approxGVal`.
* Proposition on large-$N$ moment limits (lines 1161–1197) and :
  `tendsto_statMean_gt_one`, `tendsto_statVar_gt_one`, `tendsto_statCV_gt_one`,
  `tendsto_statMean_eq_one`, `tendsto_statVar_eq_one`, `tendsto_statCV_eq_one`,
  `tendsto_statMean_lt_one`, `tendsto_statVar_lt_one`, `tendsto_statCV_lt_one`.
* , line 1927, and : `choose_div_isEquivalent`,
  `stationaryProb_one_isEquivalent`, `statMean_eq_one_isEquivalent`, `statVar_eq_one_isEquivalent`.

## Formalization Notes

* In Eqs.  and  (lines 1180–1193),
  substituting the leading asymptotic approximation  directly into
  `statVarFormula` without $O(N^{-2})$ remainder terms produces expressions containing
  $(\log[(1 + \varrho)^2 / (4 \varrho)])^{-5/2}$ that become negative for small $\varrho \in (0, 1)$
  (for instance at $\varrho = 10^{-3}$, proved in `paperFalseVarLimit_neg_at_milli`,
  `exists_tendsto_statVar_ne_paperFalseVarLimit`, and
  `exists_tendsto_statCV_ne_paperFalseCVLimit`). The true subcritical limits are
  $\varrho / (1 - \varrho)^2$ (`tendsto_statVar_lt_one`) and $1 / \sqrt{\varrho}$
  (`tendsto_statCV_lt_one`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Asymptotics Filter Function Real
open scoped BigOperators Nat Topology

/-! ### 1. Shared binomial-ratio convergence -/

section BinomialRatio

private def binomRatio (N k : ℕ) : ℝ :=
  if k ≤ N then (Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ) else 0

private lemma binomRatio_le_one (N k : ℕ) : binomRatio N k ≤ 1 := by
  dsimp only [binomRatio]; split_ifs with hk
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have hmid := Nat.choose_le_middle (N + k) (2 * N)
    rw [show 2 * N / 2 = N by omega] at hmid; exact_mod_cast hmid
  · norm_num

private lemma binomRatio_nonneg (N k : ℕ) : 0 ≤ binomRatio N k := by
  dsimp only [binomRatio]; split_ifs <;> positivity

private lemma tendsto_binomRatio_atTop (k : ℕ) :
    Tendsto (fun N : ℕ ↦ binomRatio N k) atTop (𝓝 1) := by
  have hprod_eq (N : ℕ) (hNk : k ≤ N) :
      binomRatio N k = ∏ j ∈ Finset.range k, ((N : ℝ) - j) / ((N : ℝ) + j + 1) := by
    dsimp only [binomRatio]; simp only [hNk, ↓reduceIte]
    induction k with
    | zero =>
      simp [(Nat.cast_pos.mpr (Nat.choose_pos (show N ≤ 2 * N by omega))).ne']
    | succ m ih =>
      have hmN : m ≤ N := by omega
      rw [Finset.prod_range_succ, ← ih hmN]
      have h1 := Nat.choose_succ_right_eq (2 * N) (N + m)
      rw [show 2 * N - (N + m) = N - m by omega] at h1
      have h1r : (Nat.choose (2 * N) (N + (m + 1)) : ℝ) * ((N : ℝ) + m + 1) =
          (Nat.choose (2 * N) (N + m) : ℝ) * ((N : ℝ) - m) := by
        have hr : ((Nat.choose (2 * N) (N + m + 1) * (N + m + 1) : ℕ) : ℝ) =
            ((Nat.choose (2 * N) (N + m) * (N - m) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hr ⊢
        rw [Nat.cast_sub hmN] at hr
        rw [show N + (m + 1) = N + m + 1 by omega]; linarith
      have hd1 : (Nat.choose (2 * N) N : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      have hd2 : (N : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1, hd2]; nlinarith [h1r]
  have hlim_prod : Tendsto (fun N : ℕ ↦
      ∏ j ∈ Finset.range k, ((N : ℝ) - j) / ((N : ℝ) + j + 1)) atTop (𝓝 1) := by
    have hfac (j : ℕ) : Tendsto (fun N : ℕ ↦ ((N : ℝ) - j) / ((N : ℝ) + j + 1)) atTop (𝓝 1) := by
      have h := tendsto_add_mul_div_add_mul_atTop_nhds (-(j : ℝ)) ((j : ℝ) + 1) (1 : ℝ) one_ne_zero
      simp only [one_mul, div_one] at h; exact h.congr fun _ ↦ by ring
    simpa using tendsto_finsetProd (Finset.range k) fun j _ ↦ hfac j
  exact hlim_prod.congr' (by
    filter_upwards [eventually_ge_atTop k] with N hN; exact (hprod_eq N hN).symm)

end BinomialRatio

/-! ### 2. Supercritical ($\varrho > 1$) asymptotics -/

section Supercritical

private lemma sum_choose_mul_pow_add_tail {rho : ℝ} (hrho : 0 < rho) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k +
      ∑ j ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N - j) : ℝ) * rho⁻¹ ^ j =
      (1 + rho) ^ (2 * N) / rho ^ N := by
  have hbin := add_pow rho (1 : ℝ) (2 * N)
  simp only [one_pow, mul_one] at hbin
  rw [show 2 * N + 1 = N + (N + 1) by omega,
    Finset.sum_range_add (fun m ↦ rho ^ m * (Nat.choose (2 * N) m : ℝ)) N (N + 1)] at hbin
  have hfirst : ∑ x ∈ Finset.range N, rho ^ x * (Nat.choose (2 * N) x : ℝ) =
      rho ^ N * ∑ j ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N - j) : ℝ) * rho⁻¹ ^ j := by
    rw [← Finset.sum_range_reflect (fun x ↦ rho ^ x * (Nat.choose (2 * N) x : ℝ)) N, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    rw [show N - (k + 1) = N - 1 - k by omega, inv_pow]; field_simp [hrho.ne']
    have hpow : rho ^ (N - 1 - k) * rho ^ (k + 1) = rho ^ N := by
      rw [← pow_add, show N - 1 - k + (k + 1) = N by omega]
    linear_combination (Nat.choose (2 * N) (N - 1 - k) : ℝ) * hpow
  have hsecond : ∑ x ∈ Finset.range (N + 1), rho ^ (N + x) * (Nat.choose (2 * N) (N + x) : ℝ) =
      rho ^ N * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  rw [hfirst, hsecond] at hbin; rw [eq_div_iff (by positivity : rho ^ N ≠ 0)]
  linarith [show (1 + rho) ^ (2 * N) = (rho + 1) ^ (2 * N) by ring, hbin]

/-- Exponential decay $N g(\varrho, N) \to 0$ as $N \to \infty$ for $\varrho > 1$. -/
theorem tendsto_nat_mul_gVal_gt_one {rho : ℝ} (hrho : 1 < rho) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * gVal rho N) atTop (𝓝 0) := by
  let b : ℝ := (1 + rho) ^ 2 / (4 * rho)
  have hb : 1 < b := by dsimp only [b]; rw [one_lt_div (by positivity)]; nlinarith
  let C : ℝ := rho⁻¹ / (1 - rho⁻¹)
  have htail (N : ℕ) :
      ∑ j ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N - j) : ℝ) * rho⁻¹ ^ j ≤
        (Nat.choose (2 * N) N : ℝ) * C := by
    have hle1 : ∑ j ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N - j) : ℝ) * rho⁻¹ ^ j ≤
        (Nat.choose (2 * N) N : ℝ) * ∑ j ∈ Finset.Icc 1 N, rho⁻¹ ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      gcongr
      have hmid := Nat.choose_le_middle (N - j) (2 * N)
      rw [show 2 * N / 2 = N by omega] at hmid; exact_mod_cast hmid
    have hr1 : rho⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho
    have hshift : ∑ j ∈ Finset.Icc 1 N, rho⁻¹ ^ j = rho⁻¹ * ∑ m ∈ Finset.range N, rho⁻¹ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun m hm ↦ by
          simp only [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩)
        fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ']
    have hfg : ∑ m ∈ Finset.range N, rho⁻¹ ^ m ≤ 1 / (1 - rho⁻¹) := by
      rw [Finset.range_eq_Ico]
      simpa using geom_sum_Ico_le_of_lt_one (by positivity : 0 ≤ rho⁻¹) hr1 (m := 0) (n := N)
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hshift]; dsimp only [C]
    calc rho⁻¹ * ∑ m ∈ Finset.range N, rho⁻¹ ^ m ≤ rho⁻¹ * (1 / (1 - rho⁻¹)) := by gcongr
      _ = rho⁻¹ / (1 - rho⁻¹) := by ring
  have hlower (N : ℕ) : b ^ N - C ≤ (gVal rho N)⁻¹ := by
    have hsum := sum_choose_mul_pow_add_tail (zero_lt_one.trans hrho) N
    have hcpos : (0 : ℝ) < (Nat.choose (2 * N) N : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcle : (Nat.choose (2 * N) N : ℝ) ≤ (4 : ℝ) ^ N := by
      have h2 := Nat.centralBinom_le_four_pow N
      rw [Nat.centralBinom_eq_two_mul_choose] at h2; exact_mod_cast h2
    have hbN : b ^ N ≤ (1 + rho) ^ (2 * N) / (rho ^ N * (Nat.choose (2 * N) N : ℝ)) := by
      rw [show b ^ N = (1 + rho) ^ (2 * N) / (rho ^ N * (4 : ℝ) ^ N) by
        dsimp only [b]
        rw [div_pow, ← pow_mul, mul_pow, show (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) by
          rw [pow_mul]; norm_num]
        ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    rw [gVal_eq_inv_sum, inv_inv]
    have hS : ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k =
        (∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) /
          (Nat.choose (2 * N) N : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hS]
    have htail_div : (∑ j ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N - j) : ℝ) * rho⁻¹ ^ j) /
        (Nat.choose (2 * N) N : ℝ) ≤ C :=
      (div_le_iff₀ hcpos).mpr ((htail N).trans_eq (by ring))
    have hdiv := congrArg (· / (Nat.choose (2 * N) N : ℝ)) hsum
    rw [add_div] at hdiv
    have hdiv2 : (1 + rho) ^ (2 * N) / rho ^ N / (Nat.choose (2 * N) N : ℝ) =
        (1 + rho) ^ (2 * N) / (rho ^ N * (Nat.choose (2 * N) N : ℝ)) := div_div ..
    linarith
  have hev : ∀ᶠ N : ℕ in atTop, 2 * C ≤ b ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (2 * C)
  have hbd : ∀ᶠ N : ℕ in atTop, (N : ℝ) * gVal rho N ≤ 2 * ((N : ℝ) / b ^ N) := by
    filter_upwards [hev] with N hN
    have hbpos : 0 < b ^ N := by positivity
    have hinv : gVal rho N ≤ 2 / b ^ N := by
      simpa [inv_div] using inv_anti₀ (by positivity)
        (by linarith [hlower N] : b ^ N / 2 ≤ (gVal rho N)⁻¹)
    calc (N : ℝ) * gVal rho N ≤ (N : ℝ) * (2 / b ^ N) := by gcongr
      _ = 2 * ((N : ℝ) / b ^ N) := by ring
  have hlim : Tendsto (fun N : ℕ ↦ 2 * ((N : ℝ) / b ^ N)) atTop (𝓝 0) := by
    simpa [pow_one] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg N) (gVal_pos (by positivity) N).le)
    hbd

/-- Exponential decay $g(\varrho, N) \to 0$ as $N \to \infty$ for $\varrho > 1$. -/
theorem tendsto_gVal_gt_one {rho : ℝ} (hrho : 1 < rho) :
    Tendsto (fun N : ℕ ↦ gVal rho N) atTop (𝓝 0) := by
  have hle : ∀ᶠ N : ℕ in atTop, gVal rho N ≤ (N : ℝ) * gVal rho N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [gVal_pos (zero_le_one.trans hrho.le) N]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_mul_gVal_gt_one hrho)
    (Eventually.of_forall fun N ↦ (gVal_pos (by positivity) N).le) hle

/-- Supercritical stationary mean diverges to $+\infty$ as $N \to \infty$ for $\varrho > 1$. -/
theorem tendsto_statMean_gt_one {rho : ℝ} (hrho : 1 < rho) :
    Tendsto (statMeanFormula rho) atTop atTop := by
  have hfac : Tendsto (fun N : ℕ ↦ rho - 1 + gVal rho N) atTop (𝓝 (rho - 1)) := by
    simpa using tendsto_const_nhds.add (tendsto_gVal_gt_one hrho)
  exact (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by positivity)).atTop_mul_pos
    (sub_pos.mpr hrho) hfac).congr fun N ↦ (statMeanFormula_def rho N).symm

/-- Supercritical stationary variance diverges to $+\infty$ as $N \to \infty$ for $\varrho > 1$. -/
theorem tendsto_statVar_gt_one {rho : ℝ} (hrho : 1 < rho) :
    Tendsto (statVarFormula rho) atTop atTop := by
  have hNg := tendsto_nat_mul_gVal_gt_one hrho
  have hg := tendsto_gVal_gt_one hrho
  have hinner : Tendsto (fun N : ℕ ↦
      2 * rho - rho * gVal rho N + (N : ℝ) * gVal rho N * (1 - rho - gVal rho N))
      atTop (𝓝 (2 * rho)) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 * rho - rho * gVal rho N) atTop (𝓝 (2 * rho)) := by
      simpa using tendsto_const_nhds.sub (hg.const_mul rho)
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * gVal rho N * (1 - rho - gVal rho N)) atTop (𝓝 0) := by
      simpa using hNg.mul ((tendsto_const_nhds (x := 1 - rho)).sub hg)
    simpa using h1.add h2
  exact (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by positivity)).atTop_mul_pos
    (by positivity) hinner).congr fun N ↦ (statVarFormula_eq rho N).symm

/-- Supercritical stationary coefficient of variation tends to $0$ as $N \to \infty$ for
$\varrho > 1$. -/
theorem tendsto_statCV_gt_one {rho : ℝ} (hrho : 1 < rho) :
    Tendsto (statCVFormula rho) atTop (𝓝 0) := by
  have hg := tendsto_gVal_gt_one hrho
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hterm1 : Tendsto (fun N : ℕ ↦ rho * (2 - gVal rho N) /
      ((N : ℝ) * (rho - 1 + gVal rho N) ^ 2)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun N : ℕ ↦ rho * (2 - gVal rho N)) atTop (𝓝 (rho * 2)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub hg).const_mul rho
    have hden : Tendsto (fun N : ℕ ↦ (N : ℝ) * (rho - 1 + gVal rho N) ^ 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos (sq_pos_of_pos hr1)
        (by simpa using ((tendsto_const_nhds (x := rho - 1)).add hg).pow 2)
    exact hnum.div_atTop hden
  have hterm2 : Tendsto (fun N : ℕ ↦ gVal rho N / (rho - 1 + gVal rho N)) atTop (𝓝 0) := by
    have hd : Tendsto (fun N : ℕ ↦ rho - 1 + gVal rho N) atTop (𝓝 (rho - 1)) := by
      simpa using (tendsto_const_nhds (x := rho - 1)).add hg
    have hdiv := hg.div hd hr1.ne'; rw [zero_div] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hrad : Tendsto (fun N : ℕ ↦
      rho * (2 - gVal rho N) / ((N : ℝ) * (rho - 1 + gVal rho N) ^ 2) -
        gVal rho N / (rho - 1 + gVal rho N)) atTop (𝓝 0) := by
    simpa using hterm1.sub hterm2
  have h0 := Real.continuous_sqrt.tendsto 0; rw [Real.sqrt_zero] at h0
  exact (h0.comp hrad).congr fun N ↦ (statCVFormula_def rho N).symm

end Supercritical

/-! ### 3. Critical ($\varrho = 1$) asymptotics and Stirling equivalences -/

section Critical

/-- Gamma representation $\binom{2N}{N} = 4^N \Gamma(N + 1/2) / (\sqrt{\pi} \Gamma(N + 1))$. -/
theorem choose_two_mul_eq_four_pow_mul_Gamma (N : ℕ) :
    (Nat.choose (2 * N) N : ℝ) =
      (4 : ℝ) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) / (Real.sqrt π * Real.Gamma ((N : ℝ) + 1)) := by
  have hG := Real.Gamma_nat_add_half_eq_factorial N
  have hcent : (2 * N)! = Nat.choose (2 * N) N * (N ! * N !) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    rw [show 2 * N - N = N by omega] at h; nlinarith [h]
  have hcr : ((2 * N)! : ℝ) = (Nat.choose (2 * N) N : ℝ) * ((N ! : ℝ) * (N ! : ℝ)) := by
    exact_mod_cast hcent
  rw [hcr] at hG; rw [hG, Real.Gamma_nat_eq_factorial N]
  have hNfac : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hNfac, hpi, (by positivity : (4 : ℝ) ^ N ≠ 0)]

/-- Asymptotic equivalence $\binom{2N}{N} / 4^N \sim 1 / \sqrt{\pi N}$ as $N \to \infty$. -/
theorem centralBinom_div_four_pow_isEquivalent :
    (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N) ~[atTop]
      fun N : ℕ ↦ 1 / Real.sqrt (π * (N : ℝ)) := by
  have hhalf := Real.isEquivalent_Gamma_natCast_add_one_add (-1 / 2 : ℝ)
  have hGamma : (fun N : ℕ ↦ Real.Gamma ((N : ℝ) + 1 / 2) / (N ! : ℝ)) ~[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-1 / 2 : ℝ) := by
    refine ((hhalf.div (IsEquivalent.refl (u := fun N : ℕ ↦ (N ! : ℝ)))).congr_left
      (Eventually.of_forall fun N ↦ by dsimp only [Pi.div_apply]; congr 2; ring)).congr_right ?_
    filter_upwards [eventually_ne_atTop 0] with N _
    have hfac : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    dsimp only [Pi.div_apply]; field_simp [hfac]
  have hGamma' : (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N) ~[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-1 / 2 : ℝ) / Real.sqrt π := by
    refine (((IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / Real.sqrt π : ℝ))).mul hGamma).congr_left
      ?_).congr_right (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    refine Eventually.of_forall fun N ↦ ?_
    dsimp only [Pi.mul_apply]
    have hcf := choose_two_mul_eq_four_pow_mul_Gamma N
    rw [Real.Gamma_nat_eq_factorial N] at hcf
    rw [hcf]; field_simp [(by positivity : (4 : ℝ) ^ N ≠ 0), (Real.sqrt_pos.mpr Real.pi_pos).ne']
  refine hGamma'.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.sqrt_mul Real.pi_pos.le, show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by ring,
    Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hNpos).ne']

/-- Convergence $\binom{2N}{N} / 4^N \to 0$ as $N \to \infty$. -/
theorem tendsto_centralBinom_div_four_pow :
    Tendsto (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (π * (N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop Real.pi_pos)
  exact centralBinom_div_four_pow_isEquivalent.symm.tendsto_nhds
    (by simpa using tendsto_const_nhds (x := (1 : ℝ)).div_atTop hsqrt)

/-- Asymptotic equivalence $N \binom{2N}{N} / 4^N \sim \sqrt{N} / \sqrt{\pi}$ as $N \to \infty$. -/
theorem nat_mul_centralBinom_div_four_pow_isEquivalent :
    (fun N : ℕ ↦ (N : ℝ) * (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N) ~[atTop]
      fun N : ℕ ↦ Real.sqrt (N : ℝ) / Real.sqrt π := by
  refine (((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ))).mul
    centralBinom_div_four_pow_isEquivalent).congr_left
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Pi.mul_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  rw [Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linarith [hsq]

/-- For each fixed $k \in \mathbb{N}$,
$\binom{2N}{N + k} / (\binom{2N}{N} + 4^N) \sim 1 / \sqrt{\pi N}$ as $N \to \infty$. -/
theorem choose_div_isEquivalent (k : ℕ) :
    (fun N : ℕ ↦ (Nat.choose (2 * N) (N + k) : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N))
      ~[atTop] fun N : ℕ ↦ 1 / Real.sqrt (π * (N : ℝ)) := by
  have hden : (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N + 1) ~[atTop]
      const ℕ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).mpr
      (by simpa using tendsto_centralBinom_div_four_pow.add (tendsto_const_nhds (x := (1 : ℝ))))
  have hratio : Tendsto (fun N : ℕ ↦
      (Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) atTop (𝓝 1) :=
    (tendsto_binomRatio_atTop k).congr' (by
      filter_upwards [eventually_ge_atTop k] with N hN; simp [binomRatio, hN])
  have hnum : (fun N : ℕ ↦ (Nat.choose (2 * N) (N + k) : ℝ) / (4 : ℝ) ^ N) ~[atTop]
      fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N := by
    refine (isEquivalent_of_tendsto_one ?_).symm
    have hinv := hratio.inv₀ one_ne_zero; rw [inv_one] at hinv
    refine hinv.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Pi.div_apply]
    have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [h4]
  refine (((hnum.trans centralBinom_div_four_pow_isEquivalent).div hden).congr_left
    (Eventually.of_forall fun N ↦ by
      dsimp only [Pi.div_apply]
      have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h4])).congr_right
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.div_apply, const]; ring)

/-- For each fixed $k \in \mathbb{N}$, the symmetric stationary probability satisfies
$\rho(k) \sim 2 / \sqrt{\pi N}$ as $N \to \infty$. -/
theorem stationaryProb_one_isEquivalent (k : ℕ) :
    (fun N : ℕ ↦ if hk : k ≤ N then stationaryProb 1 N ⟨k, by omega⟩ else 0) ~[atTop]
      fun N : ℕ ↦ 2 / Real.sqrt (π * (N : ℝ)) := by
  refine (((IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul
    (choose_div_isEquivalent k)).congr_left ?_).congr_right
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  filter_upwards [eventually_ge_atTop k] with N hN
  dsimp only [Pi.mul_apply]; simp only [hN, ↓reduceDIte, stationaryProb_one_eq]; ring

/-- Critical mean equivalence $\mathbb{E}[\mathcal{N}] \sim \sqrt{N} / \sqrt{\pi}$ at
$\varrho = 1$. -/
theorem statMean_eq_one_isEquivalent :
    statMeanFormula 1 ~[atTop] fun N : ℕ ↦ Real.sqrt (N : ℝ) / Real.sqrt π := by
  have hden : (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N + 1) ~[atTop]
      const ℕ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).mpr
      (by simpa using tendsto_centralBinom_div_four_pow.add (tendsto_const_nhds (x := (1 : ℝ))))
  refine ((nat_mul_centralBinom_div_four_pow_isEquivalent.div hden).congr_left
    (Eventually.of_forall fun N ↦ by
      dsimp only [Pi.div_apply]; rw [statMeanFormula_one]
      have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h4])).congr_right
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.div_apply, const]; ring)

/-- Critical stationary mean diverges to $+\infty$ as $N \to \infty$ at $\varrho = 1$. -/
theorem tendsto_statMean_eq_one : Tendsto (statMeanFormula 1) atTop atTop :=
  statMean_eq_one_isEquivalent.symm.tendsto_atTop
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.sqrt_pos.mpr Real.pi_pos))

/-- Normalized critical variance limit $\mathrm{Var}[\mathcal{N}] / N \to 1 / 2 - 1 / \pi$ at
$\varrho = 1$. -/
theorem tendsto_statVar_one_div_nat :
    Tendsto (fun N : ℕ ↦ statVarFormula 1 N / (N : ℝ)) atTop (𝓝 (1 / 2 - 1 / π)) := by
  have hr : Tendsto (fun N : ℕ ↦ (Nat.choose (2 * N) N : ℝ) /
      ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N)) atTop (𝓝 0) := by
    have h1 := tendsto_centralBinom_div_four_pow
    have h2 := h1.div (h1.add tendsto_const_nhds) (by norm_num : (0 : ℝ) + 1 ≠ 0)
    rw [zero_div] at h2
    exact h2.congr fun N ↦ by
      dsimp only [Pi.div_apply]
      have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h4]
  have hsqrt : Tendsto (fun N : ℕ ↦
      (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) *
        Real.sqrt (N : ℝ)) atTop (𝓝 (1 / Real.sqrt π)) := by
    have h1 := (isEquivalent_iff_tendsto_one (eventually_ne_atTop 0 |>.mono fun N hN ↦ by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hNpos)).ne')).mp
      (choose_div_isEquivalent 0)
    have hmul := h1.const_mul (1 / Real.sqrt π); rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Pi.div_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.sqrt_mul Real.pi_pos.le, add_zero]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hNpos).ne']
  have hprod : Tendsto (fun N : ℕ ↦
      (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) *
        (2 * (N : ℝ) * (Nat.choose (2 * N) N : ℝ) /
          ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N))) atTop (𝓝 (2 / π)) := by
    have hLim := (hsqrt.mul hsqrt).mul_const (2 : ℝ)
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt Real.pi_pos.le,
      show 1 / π * 2 = 2 / π by ring] at hLim
    refine hLim.congr' (eventually_ge_atTop 1 |>.mono fun N _ ↦ ?_)
    have hsqN := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    simp only [div_eq_mul_inv]
    linear_combination 2 * (Nat.choose (2 * N) N : ℝ) ^ 2 *
      ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N)⁻¹ ^ 2 * hsqN
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.add hprod)).const_mul ((1 : ℝ) / 2)
  rw [show (1 : ℝ) / 2 * (1 - (0 + 2 / π)) = 1 / 2 - 1 / π by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [statVarFormula_one]; field_simp [hN0]

/-- Critical variance asymptotic equivalence
$\mathrm{Var}[\mathcal{N}] \sim N (1/2 - 1/\pi) - \frac{1}{2} \sqrt{N} / \sqrt{\pi}$ at
$\varrho = 1$. -/
theorem statVar_eq_one_isEquivalent :
    statVarFormula 1 ~[atTop]
      fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / π) - 1 / 2 * Real.sqrt (N : ℝ) / Real.sqrt π := by
  have hcpos : 0 < 1 / 2 - 1 / π := by
    rw [sub_pos, div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_d2]
  have h1 : (fun N : ℕ ↦ statVarFormula 1 N / (N : ℝ)) ~[atTop] const ℕ (1 / 2 - 1 / π) :=
    (isEquivalent_const_iff_tendsto hcpos.ne').mpr tendsto_statVar_one_div_nat
  have hvarN : statVarFormula 1 ~[atTop] fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / π) := by
    refine ((h1.mul (IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)))).congr_left ?_).congr_right
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, const]; ring)
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Pi.mul_apply]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hrhs : (fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / π) -
      1 / 2 * Real.sqrt (N : ℝ) / Real.sqrt π) ~[atTop]
      fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / π) := by
    refine IsEquivalent.refl.sub_isLittleO ?_
    have hsqrt : (fun N : ℕ ↦ 1 / 2 * Real.sqrt (N : ℝ) / Real.sqrt π) =o[atTop]
        fun N : ℕ ↦ (N : ℝ) := by
      refine isLittleO_of_tendsto
        (fun N h ↦ by have h0 : N = 0 := Nat.cast_eq_zero.mp h; subst h0; simp) ?_
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (2 * Real.sqrt π * Real.sqrt (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hNpos.ne']
      linarith [hsq]
    exact hsqrt.trans_isBigO (((isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop).const_mul_right
      hcpos.ne').congr_right fun _ ↦ mul_comm _ _)
  exact hvarN.trans hrhs.symm

/-- Critical stationary variance diverges to $+\infty$ as $N \to \infty$ at $\varrho = 1$. -/
theorem tendsto_statVar_eq_one : Tendsto (statVarFormula 1) atTop atTop := by
  have hcpos : 0 < 1 / 2 - 1 / π := by
    rw [sub_pos, div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_d2]
  refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hcpos
    tendsto_statVar_one_div_nat).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Critical coefficient of variation limit $\mathrm{CV}[\mathcal{N}] \to \sqrt{\pi / 2 - 1}$ as
$N \to \infty$ at $\varrho = 1$. -/
theorem tendsto_statCV_eq_one :
    Tendsto (statCVFormula 1) atTop (𝓝 (Real.sqrt (π / 2 - 1))) := by
  have hm := (isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_ne_zero (Real.sqrt_pos.mpr hNpos).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne')).mp
    statMean_eq_one_isEquivalent
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) / (statMeanFormula 1 N) ^ 2) atTop (𝓝 π) := by
    have hsq : Tendsto (fun N : ℕ ↦ (statMeanFormula 1 N) ^ 2 / ((N : ℝ) / π)) atTop (𝓝 1) := by
      have hm2 := hm.mul hm; rw [mul_one] at hm2
      refine hm2.congr' (eventually_ge_atTop 1 |>.mono fun N _ ↦ ?_)
      dsimp only [Pi.div_apply]
      rw [← sq, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt Real.pi_pos.le]
    have hinv := (hsq.inv₀ one_ne_zero).const_mul π; rw [inv_one, mul_one] at hinv
    refine hinv.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmpos := statMeanFormula_pos one_pos hN
    rw [inv_div]; field_simp [hNpos.ne', Real.pi_pos.ne', hmpos.ne']
  have hratio : Tendsto (fun N : ℕ ↦ statVarFormula 1 N / (statMeanFormula 1 N) ^ 2)
      atTop (𝓝 (π / 2 - 1)) := by
    have hmul := tendsto_statVar_one_div_nat.mul h2
    rw [show (1 / 2 - 1 / π) * π = π / 2 - 1 by field_simp [Real.pi_pos.ne']] at hmul
    refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  refine ((Real.continuous_sqrt.tendsto (π / 2 - 1)).comp hratio).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [comp_apply]
  rw [statCVFormula_eq_sqrt_var_div_mean one_pos hN,
    Real.sqrt_div (statVarFormula_nonneg zero_le_one N),
    Real.sqrt_sq (statMeanFormula_pos one_pos hN).le]

end Critical

/-! ### 4. Parabolic-cylinder approximation and subcritical ($0 < \varrho < 1$) asymptotics -/

section Subcritical

/-- Parabolic-cylinder large-$N$ approximation $\tilde{g}(\varrho, N)$ of $g(\varrho, N)$. -/
def approxGVal (rho : ℝ) (N : ℕ) : ℝ :=
  let L := Real.log ((rho + 1) ^ 2 / (4 * rho))
  (2 : ℝ) ^ ((3 : ℝ) - 2 * (N : ℝ)) * ((2 * N)! : ℝ) * Real.sqrt π * (N : ℝ) ^ (5 / 2 : ℝ) *
      (rho - 1) ^ 3 * L ^ (5 / 2 : ℝ) /
    (((N ! : ℝ) ^ 2) * (3 * (rho - 1) ^ 3 +
      (N : ℝ) * L ^ (5 / 2 : ℝ) * ((3 * rho + 1) ^ 2 - 8 * (N : ℝ) * (rho - 1) ^ 2)))

/-- Definitional expansion of `approxGVal`. -/
theorem approxGVal_def (rho : ℝ) (N : ℕ) :
    approxGVal rho N =
      let L := Real.log ((rho + 1) ^ 2 / (4 * rho))
      (2 : ℝ) ^ ((3 : ℝ) - 2 * (N : ℝ)) * ((2 * N)! : ℝ) * Real.sqrt π *
          (N : ℝ) ^ (5 / 2 : ℝ) * (rho - 1) ^ 3 * L ^ (5 / 2 : ℝ) /
        (((N ! : ℝ) ^ 2) * (3 * (rho - 1) ^ 3 +
          (N : ℝ) * L ^ (5 / 2 : ℝ) *
            ((3 * rho + 1) ^ 2 - 8 * (N : ℝ) * (rho - 1) ^ 2))) := by rfl

/-- Subcritical convergence $g(\varrho, N) \to 1 - \varrho$ as $N \to \infty$ for
$0 < \varrho < 1$. -/
theorem tendsto_gVal_lt_one {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun N : ℕ ↦ gVal rho N) atTop (𝓝 (1 - rho)) := by
  have htsum_eq (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k =
        ∑' k : ℕ, binomRatio N k * rho ^ k := by
    have hfin : ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k =
        ∑ k ∈ Finset.range (N + 1), binomRatio N k * rho ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [binomRatio, hkN]
    rw [hfin]; symm; refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk; simp [binomRatio, Nat.not_le_of_lt (by omega : N < k)]
  have hdom : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, binomRatio N k * rho ^ k) atTop
      (𝓝 ((1 - rho)⁻¹)) := by
    have h := tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hrho0.le hrho1)
      (fun k ↦ by simpa using (tendsto_binomRatio_atTop k).mul_const (rho ^ k))
      (Eventually.of_forall fun N k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (binomRatio_nonneg N k) (pow_nonneg hrho0.le k))]
        exact mul_le_of_le_one_left (pow_nonneg hrho0.le k) (binomRatio_le_one N k))
    rwa [tsum_geometric_of_lt_one hrho0.le hrho1] at h
  have hinv := (hdom.congr fun N ↦ (htsum_eq N).symm).inv₀ (inv_ne_zero (sub_pos.mpr hrho1).ne')
  rw [inv_inv] at hinv; exact hinv.congr fun N ↦ (gVal_eq_inv_sum rho N).symm

/-- Subcritical convergence $\tilde{g}(\varrho, N) \to 1 - \varrho$ as $N \to \infty$ for
$0 < \varrho < 1$. -/
theorem tendsto_approxGVal_lt_one {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (approxGVal rho) atTop (𝓝 (1 - rho)) := by
  let L : ℝ := Real.log ((rho + 1) ^ 2 / (4 * rho))
  have hLpos : 0 < L := Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith)
  have hcent : Tendsto (fun N : ℕ ↦
      ((2 * N)! : ℝ) / ((N ! : ℝ) ^ 2 * (4 : ℝ) ^ N) * Real.sqrt (N : ℝ) * Real.sqrt π)
      atTop (𝓝 1) := by
    have h1 := (isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hNpos)).ne')).mp
      centralBinom_div_four_pow_isEquivalent
    refine h1.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    dsimp only [Pi.div_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hcent_nat : ((2 * N)! : ℝ) = (Nat.choose (2 * N) N : ℝ) * (N ! : ℝ) ^ 2 := by
      have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
      rw [show 2 * N - N = N by omega] at h
      have hr : ((Nat.choose (2 * N) N * N ! * N ! : ℕ) : ℝ) = ((2 * N)! : ℝ) := by
        exact_mod_cast h
      push_cast at hr; nlinarith [hr]
    have hfac0 : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [hcent_nat, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hfac0, (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hNpos).ne']
  have hpoly : Tendsto (fun N : ℕ ↦
      ((N : ℝ) ^ 2 * ((rho - 1) ^ 3 * L ^ (5 / 2 : ℝ))) /
        (3 * (rho - 1) ^ 3 + (N : ℝ) * L ^ (5 / 2 : ℝ) *
          ((3 * rho + 1) ^ 2 - 8 * (N : ℝ) * (rho - 1) ^ 2)))
      atTop (𝓝 ((1 - rho) / 8)) := by
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho1.ne
    have hLpos5 : 0 < L ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hsq0 : Tendsto (fun N : ℕ ↦ 3 * (rho - 1) ^ 3 / (N : ℝ) ^ 2) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (3 * (rho - 1) ^ 3)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun N ↦ by rw [div_div, sq]
    have hfac_lim : Tendsto (fun N : ℕ ↦
        ((rho - 1) ^ 3 * L ^ (5 / 2 : ℝ)) /
          (3 * (rho - 1) ^ 3 / (N : ℝ) ^ 2 +
            L ^ (5 / 2 : ℝ) * ((3 * rho + 1) ^ 2 / (N : ℝ) - 8 * (rho - 1) ^ 2)))
        atTop (𝓝 (((rho - 1) ^ 3 * L ^ (5 / 2 : ℝ)) /
          (0 + L ^ (5 / 2 : ℝ) * (0 - 8 * (rho - 1) ^ 2)))) :=
      tendsto_const_nhds.div
        (hsq0.add (((tendsto_const_div_atTop_nhds_zero_nat ((3 * rho + 1) ^ 2)).sub
          tendsto_const_nhds).const_mul _))
        (by nlinarith [sq_pos_of_ne_zero hr1, hLpos5])
    rw [show ((rho - 1) ^ 3 * L ^ (5 / 2 : ℝ)) /
      (0 + L ^ (5 / 2 : ℝ) * (0 - 8 * (rho - 1) ^ 2)) = (1 - rho) / 8 by
        field_simp [hr1, hLpos5.ne']; ring] at hfac_lim
    refine hfac_lim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    dsimp only [Pi.div_apply]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hprod := (hcent.mul hpoly).const_mul 8
  rw [show 8 * (1 * ((1 - rho) / 8)) = 1 - rho by ring] at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrpow2 : (2 : ℝ) ^ ((3 : ℝ) - 2 * (N : ℝ)) = 8 / (4 : ℝ) ^ N := by
    rw [Real.rpow_sub two_pos, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
      show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  have hrpowN : (N : ℝ) ^ (5 / 2 : ℝ) = Real.sqrt (N : ℝ) * (N : ℝ) ^ 2 := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hNpos,
      ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [approxGVal_def]; change _ =
    (2 : ℝ) ^ ((3 : ℝ) - 2 * (N : ℝ)) * ((2 * N)! : ℝ) * Real.sqrt π * (N : ℝ) ^ (5 / 2 : ℝ) *
      (rho - 1) ^ 3 * L ^ (5 / 2 : ℝ) /
    (((N ! : ℝ) ^ 2) * (3 * (rho - 1) ^ 3 +
      (N : ℝ) * L ^ (5 / 2 : ℝ) * ((3 * rho + 1) ^ 2 - 8 * (N : ℝ) * (rho - 1) ^ 2)))
  rw [hrpow2, hrpowN]
  set D := 3 * (rho - 1) ^ 3 +
    (N : ℝ) * L ^ (5 / 2 : ℝ) * ((3 * rho + 1) ^ 2 - 8 * (N : ℝ) * (rho - 1) ^ 2)
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Asymptotic equivalence $g(\varrho, N) \sim \tilde{g}(\varrho, N)$ as $N \to \infty$ for
$0 < \varrho < 1$. -/
theorem gVal_isEquivalent_approxGVal {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    gVal rho ~[atTop] approxGVal rho :=
  ((isEquivalent_const_iff_tendsto (sub_pos.mpr hrho1).ne').mpr
    (tendsto_gVal_lt_one hrho0 hrho1)).trans
    ((isEquivalent_const_iff_tendsto (sub_pos.mpr hrho1).ne').mpr
      (tendsto_approxGVal_lt_one hrho0 hrho1)).symm

/-- Subcritical stationary mean limit $\mathbb{E}[\mathcal{N}] \to \varrho / (1 - \varrho)$ as
$N \to \infty$ for $0 < \varrho < 1$. -/
theorem tendsto_statMean_lt_one {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (statMeanFormula rho) atTop (𝓝 (rho / (1 - rho))) := by
  have hnorm : ‖rho‖ < 1 := by rw [Real.norm_of_nonneg hrho0.le]; exact hrho1
  have hbound_sum : Summable (fun k : ℕ ↦ (k : ℝ) * rho ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have htsum_eq (N : ℕ) : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomRatio N k * rho ^ k =
      ∑' k : ℕ, (k : ℝ) * binomRatio N k * rho ^ k := by
    symm; refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk; simp [binomRatio, Nat.not_le_of_lt (by omega : N < k)]
  have hdom : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (k : ℝ) * binomRatio N k * rho ^ k) atTop
      (𝓝 (rho / (1 - rho) ^ 2)) := by
    have h := tendsto_tsum_of_dominated_convergence hbound_sum
      (fun k ↦ by simpa using ((tendsto_binomRatio_atTop k).const_mul (k : ℝ)).mul_const (rho ^ k))
      (Eventually.of_forall fun N k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (binomRatio_nonneg N k))
          (pow_nonneg hrho0.le k))]
        calc (k : ℝ) * binomRatio N k * rho ^ k ≤ (k : ℝ) * 1 * rho ^ k := by
              gcongr; exact binomRatio_le_one N k
          _ = (k : ℝ) * rho ^ k := by ring)
    rwa [tsum_coe_mul_geometric_of_norm_lt_one hnorm] at h
  have hmul := (tendsto_gVal_lt_one hrho0 hrho1).mul (hdom.congr fun N ↦ (htsum_eq N).symm)
  rw [show (1 - rho) * (rho / (1 - rho) ^ 2) = rho / (1 - rho) by
    have h1r : 1 - rho ≠ 0 := (sub_pos.mpr hrho1).ne'; field_simp [h1r]] at hmul
  refine hmul.congr fun N ↦ ?_
  rw [statMeanFormula_eq_sum hrho0.le N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [binomRatio]; simp only [hkN, ↓reduceIte]; ring

/-- Subcritical stationary variance limit $\mathrm{Var}[\mathcal{N}] \to \varrho / (1 - \varrho)^2$
as $N \to \infty$ for $0 < \varrho < 1$. -/
theorem tendsto_statVar_lt_one {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (statVarFormula rho) atTop (𝓝 (rho / (1 - rho) ^ 2)) := by
  have hnorm : ‖rho‖ < 1 := by rw [Real.norm_of_nonneg hrho0.le]; exact hrho1
  have hbound_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * rho ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have htsum_eq (N : ℕ) : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * binomRatio N k * rho ^ k =
      ∑' k : ℕ, (k : ℝ) ^ 2 * binomRatio N k * rho ^ k := by
    symm; refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk; simp [binomRatio, Nat.not_le_of_lt (by omega : N < k)]
  have hdom : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (k : ℝ) ^ 2 * binomRatio N k * rho ^ k) atTop
      (𝓝 (rho * (1 + rho) / (1 - rho) ^ 3)) := by
    have h := tendsto_tsum_of_dominated_convergence hbound_sum
      (fun k ↦ by
        simpa using ((tendsto_binomRatio_atTop k).const_mul ((k : ℝ) ^ 2)).mul_const (rho ^ k))
      (Eventually.of_forall fun N k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (binomRatio_nonneg N k))
          (pow_nonneg hrho0.le k))]
        calc (k : ℝ) ^ 2 * binomRatio N k * rho ^ k ≤ (k : ℝ) ^ 2 * 1 * rho ^ k := by
              gcongr; exact binomRatio_le_one N k
          _ = (k : ℝ) ^ 2 * rho ^ k := by ring)
    rwa [tsum_sq_mul_geometric_of_norm_lt_one hnorm] at h
  have hdiff := ((tendsto_gVal_lt_one hrho0 hrho1).mul (hdom.congr fun N ↦ (htsum_eq N).symm)).sub
    ((tendsto_statMean_lt_one hrho0 hrho1).pow 2)
  rw [show (1 - rho) * (rho * (1 + rho) / (1 - rho) ^ 3) - (rho / (1 - rho)) ^ 2 =
    rho / (1 - rho) ^ 2 by
      have h1r : 1 - rho ≠ 0 := (sub_pos.mpr hrho1).ne'; field_simp [h1r]; ring] at hdiff
  refine hdiff.congr fun N ↦ ?_
  rw [statVarFormula_eq_sum hrho0.le N, sub_left_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [binomRatio]; simp only [hkN, ↓reduceIte]; ring

/-- Subcritical stationary coefficient of variation limit
$\mathrm{CV}[\mathcal{N}] \to 1 / \sqrt{\varrho}$ as $N \to \infty$ for $0 < \varrho < 1$. -/
theorem tendsto_statCV_lt_one {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (statCVFormula rho) atTop (𝓝 (1 / Real.sqrt rho)) := by
  have hvar := tendsto_statVar_lt_one hrho0 hrho1
  have hmean := tendsto_statMean_lt_one hrho0 hrho1
  have hmpos : 0 < rho / (1 - rho) := div_pos hrho0 (sub_pos.mpr hrho1)
  have hcv := ((Real.continuous_sqrt.tendsto _).comp hvar).div hmean hmpos.ne'
  rw [show Real.sqrt (rho / (1 - rho) ^ 2) / (rho / (1 - rho)) = 1 / Real.sqrt rho by
    have hsq : Real.sqrt rho * Real.sqrt rho = rho := Real.mul_self_sqrt hrho0.le
    rw [Real.sqrt_div hrho0.le, Real.sqrt_sq (sub_pos.mpr hrho1).le]
    field_simp [(Real.sqrt_pos.mpr hrho0).ne', (sub_pos.mpr hrho1).ne', hrho0.ne']
    linarith [hsq]] at hcv
  refine hcv.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only [Pi.div_apply, comp_apply]
  exact (statCVFormula_eq_sqrt_var_div_mean hrho0 hN).symm

/-! ### 5. Counterexamples to the logarithmic subcritical variance and CV expressions -/

/-- Logarithmic rational expression
$\frac{3 (1 - \varrho)^3}{8 (1 + \varrho)^2 (\log[(1 + \varrho)^2 / (4 \varrho)])^{5/2}}
  - \frac{145 \varrho^4 + 492 \varrho^3 + 374 \varrho^2 + 12 \varrho + 1}
    {128 (1 - \varrho^2)^2}$. -/
def paperFalseVarLimit (rho : ℝ) : ℝ :=
  3 * (1 - rho) ^ 3 /
      (8 * (1 + rho) ^ 2 * (Real.log ((1 + rho) ^ 2 / (4 * rho))) ^ (5 / 2 : ℝ)) -
    (145 * rho ^ 4 + 492 * rho ^ 3 + 374 * rho ^ 2 + 12 * rho + 1) /
      (128 * (1 - rho ^ 2) ^ 2)

/-- Definitional expansion of `paperFalseVarLimit`. -/
theorem paperFalseVarLimit_def (rho : ℝ) :
    paperFalseVarLimit rho =
      3 * (1 - rho) ^ 3 /
          (8 * (1 + rho) ^ 2 * (Real.log ((1 + rho) ^ 2 / (4 * rho))) ^ (5 / 2 : ℝ)) -
        (145 * rho ^ 4 + 492 * rho ^ 3 + 374 * rho ^ 2 + 12 * rho + 1) /
          (128 * (1 - rho ^ 2) ^ 2) := by rfl

/-- Radicand expression
$\frac{24 (1 - \varrho)^5}{(\log[(1 + \varrho)^2 / (4 \varrho)])^{5/2}}
  - \frac{145 \varrho^4 + 492 \varrho^3 + 374 \varrho^2 + 12 \varrho + 1}{2}$. -/
def paperFalseCVRadicand (rho : ℝ) : ℝ :=
  24 * (1 - rho) ^ 5 / (Real.log ((1 + rho) ^ 2 / (4 * rho))) ^ (5 / 2 : ℝ) -
    (145 * rho ^ 4 + 492 * rho ^ 3 + 374 * rho ^ 2 + 12 * rho + 1) / 2

/-- Definitional expansion of `paperFalseCVRadicand`. -/
theorem paperFalseCVRadicand_def (rho : ℝ) :
    paperFalseCVRadicand rho =
      24 * (1 - rho) ^ 5 / (Real.log ((1 + rho) ^ 2 / (4 * rho))) ^ (5 / 2 : ℝ) -
        (145 * rho ^ 4 + 492 * rho ^ 3 + 374 * rho ^ 2 + 12 * rho + 1) / 2 := by rfl

/-- Square-root expression
`1 / (8 * rho * (1 + rho)) * Real.sqrt (paperFalseCVRadicand rho)`. -/
def paperFalseCVLimit (rho : ℝ) : ℝ :=
  1 / (8 * rho * (1 + rho)) * Real.sqrt (paperFalseCVRadicand rho)

/-- Definitional expansion of `paperFalseCVLimit`. -/
theorem paperFalseCVLimit_def (rho : ℝ) :
    paperFalseCVLimit rho =
      1 / (8 * rho * (1 + rho)) * Real.sqrt (paperFalseCVRadicand rho) := by rfl

/-- At $\varrho = 1/1000 \in (0, 1)$, both `paperFalseVarLimit (1/1000)` and
`paperFalseCVRadicand (1/1000)` are strictly negative. -/
theorem paperFalseVarLimit_neg_at_milli :
    paperFalseVarLimit (1 / 1000) < 0 ∧ paperFalseCVRadicand (1 / 1000) < 0 := by
  have hlog : (5 : ℝ) < Real.log ((1 + (1 / 1000 : ℝ)) ^ 2 / (4 * (1 / 1000 : ℝ))) := by
    have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp5 : Real.exp 5 < 250 := by
      rw [he5]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
        (by norm_num)
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp5.trans (by norm_num)
  have hrpow :
      (50 : ℝ) < (Real.log ((1 + (1 / 1000 : ℝ)) ^ 2 / (4 * (1 / 1000 : ℝ)))) ^ (5 / 2 : ℝ) := by
    have h5sq : (50 : ℝ) < (5 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        ← Real.sqrt_eq_rpow, show (5 : ℝ) ^ (2 : ℝ) = 25 by norm_num]
      have hsq : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    exact h5sq.trans (Real.rpow_lt_rpow (by norm_num) hlog (by norm_num))
  have hden2 : 8 * (1 + (1 / 1000 : ℝ)) ^ 2 * (50 : ℝ) <
      8 * (1 + (1 / 1000 : ℝ)) ^ 2 *
        (Real.log ((1 + (1 / 1000 : ℝ)) ^ 2 / (4 * (1 / 1000 : ℝ)))) ^ (5 / 2 : ℝ) := by nlinarith
  rw [paperFalseVarLimit_def, paperFalseCVRadicand_def]
  have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3 * (1 - (1 / 1000 : ℝ)) ^ 3)
    (by norm_num) hden2
  have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 24 * (1 - (1 / 1000 : ℝ)) ^ 5)
    (by norm_num) hrpow
  constructor <;> linarith

/-- Existence of $\varrho \in (0, 1)$ for which `statVarFormula rho` does not converge to
`paperFalseVarLimit rho`. -/
theorem exists_tendsto_statVar_ne_paperFalseVarLimit :
    ∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧
      ¬Tendsto (statVarFormula rho) atTop (𝓝 (paperFalseVarLimit rho)) := by
  refine ⟨1 / 1000, by norm_num, by norm_num, fun h ↦ ?_⟩
  have heq := tendsto_nhds_unique h (tendsto_statVar_lt_one (by norm_num) (by norm_num))
  linarith [paperFalseVarLimit_neg_at_milli.1,
    show (0 : ℝ) < (1 / 1000 : ℝ) / (1 - (1 / 1000 : ℝ)) ^ 2 by norm_num]

/-- Existence of $\varrho \in (0, 1)$ for which `statCVFormula rho` does not converge to
`paperFalseCVLimit rho`. -/
theorem exists_tendsto_statCV_ne_paperFalseCVLimit :
    ∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧
      ¬Tendsto (statCVFormula rho) atTop (𝓝 (paperFalseCVLimit rho)) := by
  refine ⟨1 / 1000, by norm_num, by norm_num, fun h ↦ ?_⟩
  have heq := tendsto_nhds_unique h (tendsto_statCV_lt_one (by norm_num) (by norm_num))
  have hzero : paperFalseCVLimit (1 / 1000) = 0 := by
    rw [paperFalseCVLimit_def,
      Real.sqrt_eq_zero_of_nonpos paperFalseVarLimit_neg_at_milli.2.le, mul_zero]
  rw [hzero] at heq
  linarith [show (0 : ℝ) < 1 / Real.sqrt (1 / 1000 : ℝ) by positivity]

end Subcritical

end Papers.arxiv_2201_03977
