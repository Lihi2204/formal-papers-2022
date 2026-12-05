module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2211_04981.CauchyFactory
public import Papers.arxiv_2211_04981.ComplexCauchy
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.Compact

/-!
# Real-Analytic Bernoulli Factory (Theorem 1) and Reciprocal Simulator (Corollary 2)

This module proves the main Bernoulli-factory results of Section 2 of Eden–Narayanan–Tětek
(`arXiv:2211.04981`):

* **Theorem 1** (`coin_simulator`): for any closed interval
  `[u, v] ⊂ (0, 1)` and any real-analytic function `f : [u, v] → (0, 1)`, there exists a
  coin-simulating algorithm independent of `p ∈ [u, v]` generating `Bern(f(p))` with a uniform
  exponential trial-count tail `P(T > k) ≤ C * ρ ^ k` (`C ≥ 1`, `0 < ρ < 1` depending on `f` and
  `[u, v]`) and constant expected trial count `≤ C / (1 - ρ)`.
* **Source-statement clarification** (`coin_simulator_constants_depend_on_f`): disproves the
  literal remark in `main.tex:682` that the tail constants `(C, ρ)` depend only on `[u, v]`
  (independent of `f`), using `f_M(p) = 1/2 + (2/5) sin(M(p - 1/2))` on `[1/4, 3/4]`.
* **Corollary 2** (`invTwoMulFactory`, `simulate_inv_two_mul`): exact
  simulator mapping `Bern(p)` to `Bern(1 / (2 * p))` on `[2/3, 1]` with uniform exponential tail
  and `O(1)` expected coin flips.

## Main definitions

* `Papers.arxiv_2211_04981.AnalyticFactory.invTwoMulFactory`: exact coin simulator for
  `p ↦ 1 / (2 * p)` on `[2/3, 1]`.

## Main results

* `Papers.arxiv_2211_04981.AnalyticFactory.coin_simulator`: Theorem 1 (Nacu–Peres 2005).
* `Papers.arxiv_2211_04981.AnalyticFactory.coin_simulator_constants_depend_on_f`: counterexample
  showing `(C, ρ)` must depend on `f`, not only on `[u, v]`.
* `Papers.arxiv_2211_04981.AnalyticFactory.simulate_inv_two_mul`: Corollary 2.
* `Papers.arxiv_2211_04981.AnalyticFactory.invTwoMulFactory_generates`,
  `invTwoMulFactory_hasExpTail`, `invTwoMulFactory_expectedTrials_le`.
-/

public section

open scoped ENNReal unitInterval BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

namespace AnalyticFactory

open LinearFactory CauchyFactory ComplexCauchy

/-! ### Theorem 1: Real-analytic Bernoulli factory (Nacu–Peres 2005) -/

private theorem unit4Val_norm (z : Fin 4) : ‖unit4Val z‖ = 1 := by
  fin_cases z <;> simp [unit4Val]

/-- **Theorem 1** (`\label{thm:coin_simulator}`, `main.tex:680-682`; Nacu–Peres 2005).
For any closed interval `[u, v] ⊂ (0, 1)` and real-analytic `f : [u, v] → (0, 1)`, there exists a
randomized coin-simulating algorithm `A` (independent of `p ∈ [u, v]`) and constants `C ≥ 1`,
`0 < ρ < 1` (depending on `f` and `[u, v]`, independent of `p`) such that for every `p ∈ [u, v]`:
1. `A` has exponential trial-count tail `P(T > k) ≤ C * ρ ^ k`,
2. `A` has expected trial count at most `C / (1 - ρ)`,
3. `A` generates `Bern(f(p))` exactly. -/
theorem coin_simulator {u v : ℝ} (_hu0 : 0 < u) (huv : u ≤ v) (_hv1 : v < 1)
    {f : ℝ → ℝ} (hf_an : AnalyticOnNhd ℝ f (Set.Icc u v))
    (hf_pos : ∀ p ∈ Set.Icc u v, 0 < f p) (hf_lt : ∀ p ∈ Set.Icc u v, f p < 1) :
    ∃ (A : CoinAlgorithm Bool) (C ρ : ℝ), 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hpu : u ≤ (p : ℝ)) (hpv : (p : ℝ) ≤ v),
        A.HasExpTail (Cslib.Probability.PMF.coin p) C ρ ∧
        A.expectedTrials (Cslib.Probability.PMF.coin p) ≤ ENNReal.ofReal (C / (1 - ρ)) ∧
        A.Generates (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin
            ⟨f p, (hf_pos p ⟨hpu, hpv⟩).le, (hf_lt p ⟨hpu, hpv⟩).le⟩) := by
  have hcont_f : ContinuousOn f (Set.Icc u v) := hf_an.continuousOn
  have hne_Icc : (Set.Icc u v).Nonempty := ⟨u, le_rfl, huv⟩
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont_f
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont_f
  set η : ℝ := min (1 / 4) (min (f xmin) (1 - f xmax))
  have hη0 : 0 < η :=
    lt_min (by norm_num) (lt_min (hf_pos xmin hxmin_mem) (sub_pos.mpr (hf_lt xmax hxmax_mem)))
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hf_margin : ∀ p ∈ Set.Icc u v, η ≤ f p ∧ f p ≤ 1 - η := by
    intro p hp
    have h1 : η ≤ f xmin := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : η ≤ 1 - f xmax := le_trans (min_le_right _ _) (min_le_right _ _)
    have hmin : f xmin ≤ f p := hxmin hp
    have hmax : f p ≤ f xmax := hxmax hp
    exact ⟨le_trans h1 hmin, by linarith⟩
  obtain ⟨δ, R, hδ, hR, hcauchy⟩ := real_analytic_cauchy_series huv hf_an
  set c₀ : ℝ := cauchyScale δ R
  have hc₀ : 0 < c₀ := cauchyScale_pos hδ hR
  obtain ⟨L, hL_pos, ζ, A_coeff, M, hM_pos, hζ_box, hζ_dist, hA_bound, hseries⟩ := hcauchy c₀ hc₀
  have : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  set W : ℝ := M / c₀
  have hW_pos : 0 < W := div_pos hM_pos hc₀
  set B : Fin L → ℕ → ℂ := fun j k ↦ A_coeff j k / (c₀ : ℂ) ^ (k + 1)
  have hB_bound : ∀ j k, ‖B j k‖ ≤ W * (1 / 2 : ℝ) ^ k := by
    intro j k
    dsimp [B, W]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
    calc
      ‖A_coeff j k‖ / c₀ ^ (k + 1) ≤ M * (c₀ / 2) ^ k / c₀ ^ (k + 1) :=
        div_le_div_of_nonneg_right (hA_bound j k) (by positivity)
      _ = M / c₀ * (1 / 2 : ℝ) ^ k := by
        rw [div_pow, one_div_pow, pow_succ]; field_simp [hc₀.ne']
  let qVal : Fin L → ℕ → Fin 4 → ℝ := fun j k z ↦
    1 / 2 + (B j k * unit4Val z).re / (4 * W * (1 / 2 : ℝ) ^ k)
  have hqVal_mem : ∀ j k z, 1 / 4 ≤ qVal j k z ∧ qVal j k z ≤ 3 / 4 := by
    intro j k z
    have hden_pos : 0 < 4 * W * (1 / 2 : ℝ) ^ k := by positivity
    have hre_le : |(B j k * unit4Val z).re| ≤ W * (1 / 2 : ℝ) ^ k := by
      calc
        |(B j k * unit4Val z).re| ≤ ‖B j k * unit4Val z‖ := Complex.abs_re_le_norm _
        _ = ‖B j k‖ * ‖unit4Val z‖ := norm_mul _ _
        _ = ‖B j k‖ := by rw [unit4Val_norm, mul_one]
        _ ≤ W * (1 / 2 : ℝ) ^ k := hB_bound j k
    have hdiv_le : |(B j k * unit4Val z).re / (4 * W * (1 / 2 : ℝ) ^ k)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      linarith
    have h1 := abs_le.mp hdiv_le
    dsimp [qVal]; constructor <;> linarith
  let qCoin : Fin L → ℕ → Fin 4 → I := fun j k z ↦
    ⟨qVal j k z, by linarith [(hqVal_mem j k z).1], by linarith [(hqVal_mem j k z).2]⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let baseAlg : Fin L → CoinAlgorithm (Fin 4) := fun j ↦
    cauchyUnitFactory hδ hR (ζ j) (hζ_box j).1 (hζ_box j).2
  let stepAlg : Fin L → ℕ → CoinAlgorithm Bool := fun j k ↦
    (repeatUnit4 (baseAlg j) (k + 1)).bind fun z ↦
      CoinAlgorithm.ofPMF (Cslib.Probability.PMF.coin (qCoin j k z))
  let branchAlg : Fin L → CoinAlgorithm Bool := fun j ↦
    CoinAlgorithm.mix (geomPMF half (by norm_num)) (stepAlg j)
  let rawMix : CoinAlgorithm Bool :=
    CoinAlgorithm.mix (Cslib.Probability.PMF.uniformOfFintype (Fin L)) branchAlg
  have hbase_tail : ∀ j : Fin L, ∃ Kj ≥ (1 : ℝ), ∃ rj : ℝ, 0 < rj ∧ rj < 1 ∧
      ∀ (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
        (baseAlg j).HasExpTail (Cslib.Probability.PMF.coin p) Kj rj := by
    intro j
    obtain ⟨Kj, hKj, rj, hrj0, hrj1, hbase⟩ :=
      cauchyUnitFactory_hasExpTail hδ hR (ζ j) (hζ_box j).1 (hζ_box j).2
    exact ⟨Kj, hKj, rj, hrj0, hrj1, fun p hpu hpv ↦ hbase p (hζ_dist j p ⟨hpu, hpv⟩)⟩
  choose Kj hKj rj hrj0 hrj1 hbase_t using hbase_tail
  have hbranch_tail : ∀ j : Fin L, ∃ Cj ≥ (1 : ℝ), ∃ ρj : ℝ, 0 < ρj ∧ ρj < 1 ∧
      ∀ (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
        (branchAlg j).HasExpTail (Cslib.Probability.PMF.coin p) Cj ρj := by
    intro j
    obtain ⟨Cj, hCj, ρj, hρj0, hρj1, hmix⟩ :=
      mix_geom_hasExpTail (q := half) (by norm_num) (by norm_num) (hKj j) (hrj0 j) (hrj1 j)
    refine ⟨Cj, hCj, ρj, hρj0, hρj1, fun p hpu hpv ↦ ?_⟩
    exact hmix (baseAlg j) (fun k z ↦ Cslib.Probability.PMF.coin (qCoin j k z))
      (Cslib.Probability.PMF.coin p) (hbase_t j p hpu hpv)
  choose Cj hCj ρj hρj0 hρj1 hbtail using hbranch_tail
  have huniv_ne : (Finset.univ : Finset (Fin L)).Nonempty := Finset.univ_nonempty
  set C_raw : ℝ := Finset.univ.sup' huniv_ne Cj
  set ρ_raw : ℝ := Finset.univ.sup' huniv_ne ρj
  have hC_raw : 1 ≤ C_raw := by
    obtain ⟨j0, hj0⟩ := huniv_ne
    exact le_trans (hCj j0) (Finset.le_sup' Cj hj0)
  have hρ_raw0 : 0 < ρ_raw := by
    obtain ⟨j0, hj0⟩ := huniv_ne
    exact lt_of_lt_of_le (hρj0 j0) (Finset.le_sup' ρj hj0)
  have hρ_raw1 : ρ_raw < 1 := (Finset.sup'_lt_iff huniv_ne).mpr fun j _ ↦ hρj1 j
  have hraw_tail : ∀ (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      rawMix.HasExpTail (Cslib.Probability.PMF.coin p) C_raw ρ_raw := by
    intro p hpu hpv
    refine mix_hasExpTail fun j ↦ CoinAlgorithm.hasExpTail_mono
      (Finset.le_sup' Cj (Finset.mem_univ j)) (hρj0 j).le
      (Finset.le_sup' ρj (Finset.mem_univ j)) (by linarith) (hbtail j p hpu hpv)
  have hratio_le_one : ∀ (j : Fin L) (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      ‖(c₀ : ℂ) / (ζ j - (p : ℂ))‖ ≤ 1 := by
    intro j p hpu hpv
    have hnone_j := CoinAlgorithm.tendsto_run_none_of_hasExpTail (hrj0 j).le (hrj1 j)
      (hbase_t j p hpu hpv)
    have hsum_one : ∑ z : Fin 4, ((baseAlg j).outputProb (Cslib.Probability.PMF.coin p) z).toReal =
        1 := by
      have hts := CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none hnone_j
      rw [tsum_fintype] at hts
      have hne_top : ∀ z : Fin 4, (baseAlg j).outputProb (Cslib.Probability.PMF.coin p) z ≠ ⊤ :=
        fun z ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
          (le_trans (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ z)) hts.le)
      rw [← ENNReal.toReal_sum (fun z _ ↦ hne_top z), hts, ENNReal.toReal_one]
    have hexp := cauchyUnitFactory_expectation hδ hR (ζ j) (hζ_box j).1 (hζ_box j).2 p
      (hζ_dist j p ⟨hpu, hpv⟩)
    rw [← hexp]
    calc
      ‖∑ z : Fin 4, (((baseAlg j).outputProb (Cslib.Probability.PMF.coin p) z).toReal : ℂ) *
          unit4Val z‖
          ≤ ∑ z : Fin 4, ‖(((baseAlg j).outputProb (Cslib.Probability.PMF.coin p) z).toReal : ℂ) *
              unit4Val z‖ := norm_sum_le _ _
      _ = ∑ z : Fin 4, ((baseAlg j).outputProb (Cslib.Probability.PMF.coin p) z).toReal := by
            refine sum_congr rfl fun z _ ↦ ?_
            rw [norm_mul, unit4Val_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
      _ = 1 := hsum_one
  have hterm_norm : ∀ (j : Fin L) (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v → ∀ k : ℕ,
      ‖A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)‖ ≤ W * (1 / 2 : ℝ) ^ k := by
    intro j p hpu hpv k
    have hc0_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    have heq : A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1) =
        B j k * ((c₀ : ℂ) / (ζ j - (p : ℂ))) ^ (k + 1) := by
      dsimp [B]; rw [div_pow]; field_simp [hc0_ne]
    rw [heq, norm_mul, norm_pow]
    calc
      ‖B j k‖ * ‖(c₀ : ℂ) / (ζ j - (p : ℂ))‖ ^ (k + 1)
          ≤ (W * (1 / 2 : ℝ) ^ k) * 1 ^ (k + 1) :=
            mul_le_mul (hB_bound j k)
              (pow_le_pow_left₀ (norm_nonneg _) (hratio_le_one j p hpu hpv) (k + 1))
              (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = W * (1 / 2 : ℝ) ^ k := by simp
  have hterm_summ : ∀ (j : Fin L) (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      Summable fun k : ℕ ↦ A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1) := by
    intro j p hpu hpv
    exact Summable.of_norm_bounded ((summable_geometric_two).mul_left W)
      (hterm_norm j p hpu hpv)
  have hstep_true : ∀ (j : Fin L) (k : ℕ) (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      (stepAlg j k).outputProb (Cslib.Probability.PMF.coin p) true =
        ENNReal.ofReal (1 / 2 +
          (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (4 * W * (1 / 2 : ℝ) ^ k)) := by
    intro j k p hpu hpv
    have hnone_j := CoinAlgorithm.tendsto_run_none_of_hasExpTail (hrj0 j).le (hrj1 j)
      (hbase_t j p hpu hpv)
    have hnone_rep := repeatUnit4_tendsto_none hnone_j (k + 1)
    have hrep_sum := CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none hnone_rep
    let qRep : PMF (Fin 4) := ⟨fun z ↦ (repeatUnit4 (baseAlg j) (k + 1)).outputProb
      (Cslib.Probability.PMF.coin p) z, by
      rw [← hrep_sum]; exact CompleteLattice.summable.hasSum⟩
    have hnone_step : Tendsto (fun n ↦ (stepAlg j k).run (Cslib.Probability.PMF.coin p) n none)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnone_rep
        (fun _ ↦ bot_le) (fun n ↦ ?_)
      have h1 := CoinAlgorithm.run_bind_none_le (repeatUnit4 (baseAlg j) (k + 1))
        (fun z ↦ CoinAlgorithm.ofPMF (Cslib.Probability.PMF.coin (qCoin j k z)))
        (Cslib.Probability.PMF.coin p) n 0
      have h0 : ∀ z : Fin 4,
          (CoinAlgorithm.ofPMF (Cslib.Probability.PMF.coin (qCoin j k z))).run
            (Cslib.Probability.PMF.coin p) 0 none = 0 := fun z ↦ by
        simp [CoinAlgorithm.run_ofPMF]
      simpa [stepAlg, h0] using h1
    have hgen_step := CoinAlgorithm.bind_generates hnone_step
      (show (repeatUnit4 (baseAlg j) (k + 1)).Generates (Cslib.Probability.PMF.coin p) qRep from
        fun _ ↦ rfl)
      (fun z ↦ CoinAlgorithm.ofPMF_generates (Cslib.Probability.PMF.coin (qCoin j k z)) _)
    rw [hgen_step true, PMF.bind_apply, tsum_fintype]
    have htoReal : ∑ z : Fin 4, qRep z * Cslib.Probability.PMF.coin (qCoin j k z) true =
        ENNReal.ofReal (∑ z : Fin 4, (qRep z).toReal * qVal j k z) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (qCoin j k z).2.1)]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [Cslib.Probability.PMF.coin_apply, ite_eq_left rfl,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rw [htoReal]
    congr 1
    have hqRep_sum : ∑ z : Fin 4, (qRep z).toReal = 1 := by
      have hts : ∑ z : Fin 4, qRep z = 1 := by simpa [tsum_fintype] using qRep.tsum_coe
      rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    have hexp_pow := repeatUnit4_expectation hnone_j (k + 1)
    have hexp_base := cauchyUnitFactory_expectation hδ hR (ζ j) (hζ_box j).1 (hζ_box j).2 p
      (hζ_dist j p ⟨hpu, hpv⟩)
    rw [hexp_base] at hexp_pow
    have hsum_re : ∑ z : Fin 4, (qRep z).toReal * (B j k * unit4Val z).re =
        (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re := by
      have hlin : ∑ z : Fin 4, (qRep z).toReal * (B j k * unit4Val z).re =
          (B j k * ∑ z : Fin 4, ((qRep z).toReal : ℂ) * unit4Val z).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        have h1 : B j k * (((qRep z).toReal : ℂ) * unit4Val z) =
            ((qRep z).toReal : ℂ) * (B j k * unit4Val z) := by ring
        have h2 : (((qRep z).toReal : ℂ) * (B j k * unit4Val z)).re =
            (qRep z).toReal * (B j k * unit4Val z).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [h1, h2]
      rw [hlin]
      have hrep_eq : ∑ z : Fin 4, ((qRep z).toReal : ℂ) * unit4Val z =
          ((c₀ : ℂ) / (ζ j - (p : ℂ))) ^ (k + 1) := hexp_pow
      rw [hrep_eq]
      have hc0_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
      have hmul : B j k * ((c₀ : ℂ) / (ζ j - (p : ℂ))) ^ (k + 1) =
          A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1) := by
        dsimp [B]; rw [div_pow]; field_simp [hc0_ne]
      rw [hmul]
    calc
      ∑ z : Fin 4, (qRep z).toReal * qVal j k z
          = ∑ z : Fin 4, ((qRep z).toReal * (1 / 2) +
              ((qRep z).toReal * (B j k * unit4Val z).re) / (4 * W * (1 / 2 : ℝ) ^ k)) := by
            refine sum_congr rfl fun z _ ↦ ?_; dsimp [qVal]; ring
      _ = (∑ z : Fin 4, (qRep z).toReal) * (1 / 2) +
            (∑ z : Fin 4, (qRep z).toReal * (B j k * unit4Val z).re) /
              (4 * W * (1 / 2 : ℝ) ^ k) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ = 1 / 2 + (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (4 * W * (1 / 2 : ℝ) ^ k) := by
            rw [hqRep_sum, one_mul, hsum_re]
  have hbranch_true : ∀ (j : Fin L) (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      (branchAlg j).outputProb (Cslib.Probability.PMF.coin p) true =
        ENNReal.ofReal (1 / 2 +
          (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W)) := by
    intro j p hpu hpv
    rw [CoinAlgorithm.outputProb_mix]
    simp_rw [geomPMF_apply, hstep_true j _ p hpu hpv]
    have hterm_eq : ∀ k : ℕ,
        ENNReal.ofReal ((half : ℝ) * (1 - (half : ℝ)) ^ k) *
          ENNReal.ofReal (1 / 2 +
            (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (4 * W * (1 / 2 : ℝ) ^ k)) =
        ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k +
          (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W)) := by
      intro k
      have h12 : (half : ℝ) = 1 / 2 := rfl
      have hpow_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
      rw [h12, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hW_pos.ne', hpow_ne]; ring
    simp_rw [hterm_eq]
    have hnn : ∀ k : ℕ, 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k +
        (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W) := by
      intro k
      have habs : |(A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re| ≤ W * (1 / 2 : ℝ) ^ k :=
        le_trans (Complex.abs_re_le_norm _) (hterm_norm j p hpu hpv k)
      have hneg := (abs_le.mp habs).1
      have hdiv : -(1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k ≤
          (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith
    have hs1 : Summable fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_two).mul_left (1 / 4)
    have hs2_re : Summable fun k : ℕ ↦ (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re :=
      Complex.reCLM.summable (hterm_summ j p hpu hpv)
    have hs2 : Summable fun k : ℕ ↦ (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W) :=
      hs2_re.div_const (8 * W)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hs1.add hs2)]
    congr 1
    have hre_tsum : (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re =
        ∑' k : ℕ, (A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re :=
      Complex.reCLM.map_tsum (hterm_summ j p hpu hpv)
    rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_geometric_two, tsum_div_const, hre_tsum]
    norm_num
  have hraw_true : ∀ (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      rawMix.outputProb (Cslib.Probability.PMF.coin p) true =
        ENNReal.ofReal (1 / 2 + f p / (8 * (L : ℝ) * W)) := by
    intro p hpu hpv
    rw [CoinAlgorithm.outputProb_mix, tsum_fintype]
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      hbranch_true _ p hpu hpv]
    have hinv_eq : ((L : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((L : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hL_real_pos, ENNReal.ofReal_natCast]
    simp_rw [hinv_eq]
    have hnn_j : ∀ j : Fin L, 0 ≤ 1 / 2 +
        (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W) := by
      intro j
      have hre_le : |(∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re| ≤ 2 * W := by
        calc
          |(∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re|
              ≤ ‖∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)‖ := Complex.abs_re_le_norm _
          _ ≤ ∑' k : ℕ, ‖A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)‖ :=
                norm_tsum_le_tsum_norm (hterm_summ j p hpu hpv).norm
          _ ≤ ∑' k : ℕ, W * (1 / 2 : ℝ) ^ k :=
                Summable.tsum_le_tsum (hterm_norm j p hpu hpv) (hterm_summ j p hpu hpv).norm
                  ((summable_geometric_two).mul_left W)
          _ = 2 * W := by rw [tsum_mul_left, tsum_geometric_two]; ring
      have hneg := (abs_le.mp hre_le).1
      have hdiv : -(1 / 4 : ℝ) ≤
          (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hsum_enn : ∑ j : Fin L, ENNReal.ofReal (L : ℝ)⁻¹ *
        ENNReal.ofReal (1 / 2 +
          (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W)) =
        ENNReal.ofReal (∑ j : Fin L, (L : ℝ)⁻¹ *
          (1 / 2 + (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (by positivity) (hnn_j j))]
      exact sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (by positivity)).symm
    rw [hsum_enn]
    congr 1
    have hre_f : ∑ j : Fin L, (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re = f p := by
      rw [← Complex.re_sum, ← hseries p ⟨hpu, hpv⟩, Complex.ofReal_re]
    calc
      ∑ j : Fin L, (L : ℝ)⁻¹ *
          (1 / 2 + (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W))
          = (L : ℝ)⁻¹ * ∑ j : Fin L,
              (1 / 2 + (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re / (8 * W)) := by
            rw [Finset.mul_sum]
      _ = (L : ℝ)⁻¹ * ((L : ℝ) * (1 / 2) +
            (∑ j : Fin L, (∑' k : ℕ, A_coeff j k / (ζ j - (p : ℂ)) ^ (k + 1)).re) / (8 * W)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_div]
      _ = 1 / 2 + f p / (8 * (L : ℝ) * W) := by
            rw [hre_f]; field_simp [hL_real_pos.ne', hW_pos.ne']
  have hraw_val_mem : ∀ (p : I), u ≤ (p : ℝ) → (p : ℝ) ≤ v →
      0 ≤ 1 / 2 + f p / (8 * (L : ℝ) * W) ∧ 1 / 2 + f p / (8 * (L : ℝ) * W) ≤ 1 := by
    intro p hpu hpv
    have h1 := hraw_true p hpu hpv
    have hle1 : rawMix.outputProb (Cslib.Probability.PMF.coin p) true ≤ 1 := by
      have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ_raw0.le hρ_raw1
        (hraw_tail p hpu hpv)
      have hsum := CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none hnone
      rw [tsum_bool] at hsum
      exact le_trans le_add_self hsum.le
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle1
    have hpos : 0 ≤ f p / (8 * (L : ℝ) * W) := div_nonneg (hf_pos p ⟨hpu, hpv⟩).le (by positivity)
    exact ⟨by linarith, hle1⟩
  let A_final : CoinAlgorithm Bool :=
    CoinAlgorithm.compose (affineFactory (8 * (L : ℝ) * W) (-(4 * (L : ℝ) * W)) hη0 hη1) rawMix
  obtain ⟨Ka, hKa, ρa, hρa0, hρa1, ha_tail⟩ :=
    affineFactory_hasExpTail (8 * (L : ℝ) * W) (-(4 * (L : ℝ) * W)) hη0 hη1
  obtain ⟨C, hC, ρ, hρ0, hρ1, hcomp⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hKa hρa0 hρa1 hC_raw hρ_raw0 hρ_raw1
  refine ⟨A_final, C, ρ, hC, hρ0, hρ1, fun p hpu hpv ↦ ?_⟩
  set qraw : I := ⟨1 / 2 + f p / (8 * (L : ℝ) * W),
    (hraw_val_mem p hpu hpv).1, (hraw_val_mem p hpu hpv).2⟩
  have hraw_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ_raw0.le hρ_raw1
    (hraw_tail p hpu hpv)
  have hraw_gen : rawMix.Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin qraw) :=
    CoinAlgorithm.generates_coin_of_tendsto_true hraw_none (hraw_true p hpu hpv)
  have haff_val : 8 * (L : ℝ) * W * (qraw : ℝ) + -(4 * (L : ℝ) * W) = f p := by
    dsimp [qraw]; field_simp [hL_real_pos.ne', hW_pos.ne']; ring
  have haff0 : η ≤ 8 * (L : ℝ) * W * (qraw : ℝ) + -(4 * (L : ℝ) * W) := by
    rw [haff_val]; exact (hf_margin p ⟨hpu, hpv⟩).1
  have haff1 : 8 * (L : ℝ) * W * (qraw : ℝ) + -(4 * (L : ℝ) * W) ≤ 1 - η := by
    rw [haff_val]; exact (hf_margin p ⟨hpu, hpv⟩).2
  have htail : A_final.HasExpTail (Cslib.Probability.PMF.coin p) C ρ :=
    hcomp _ _ _ _ hraw_gen (ha_tail qraw haff0 haff1) (hraw_tail p hpu hpv)
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 htail
  have hgen_raw := CoinAlgorithm.compose_generates hnone hraw_gen
    (affineFactory_generates _ _ hη0 hη1 qraw haff0 haff1)
  have hIeq : (⟨8 * (L : ℝ) * W * (qraw : ℝ) + -(4 * (L : ℝ) * W),
      by linarith, by linarith⟩ : I) =
      ⟨f p, (hf_pos p ⟨hpu, hpv⟩).le, (hf_lt p ⟨hpu, hpv⟩).le⟩ := by
    ext; exact haff_val
  refine ⟨htail, CoinAlgorithm.expectedTrials_le_of_hasExpTail (by linarith) hρ0.le hρ1 htail, ?_⟩
  rwa [hIeq] at hgen_raw

/-! ### Source-statement clarification: `(C, ρ)` in Theorem 1 must depend on `f` -/

/-- Counterexample showing that the exponential-tail constants `(C, ρ)` in Theorem 1
(`main.tex:680-682`) cannot depend solely on the interval `I = [u, v]`: they necessarily depend
on `f` as well. Witnessed on `[1/4, 3/4]` by `f_M(p) = 1/2 + (2/5) * sin(M * (p - 1/2))`. -/
theorem coin_simulator_constants_depend_on_f :
    ¬ ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Icc (1 / 4 : ℝ) (3 / 4)) →
        ∀ hf_rng : (∀ p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), 0 < f p ∧ f p < 1),
        ∃ A : CoinAlgorithm Bool, ∀ (p : I) (hpu : (1 / 4 : ℝ) ≤ (p : ℝ))
          (hpv : (p : ℝ) ≤ 3 / 4),
          A.HasExpTail (Cslib.Probability.PMF.coin p) C ρ ∧
          A.Generates (Cslib.Probability.PMF.coin p)
            (Cslib.Probability.PMF.coin
              ⟨f p, (hf_rng p ⟨hpu, hpv⟩).1.le, (hf_rng p ⟨hpu, hpv⟩).2.le⟩) := by
  rintro ⟨C, ρ, hC, hρ0, hρ1, hall⟩
  have htend : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  obtain ⟨k, hk⟩ := (tendsto_order.mp htend).2 (1 / 8 : ℝ) (by norm_num) |>.exists
  let M : ℝ := 4 * ((k : ℝ) + 1) * Real.pi
  let f : ℝ → ℝ := fun p ↦ 1 / 2 + (2 / 5) * Real.sin (M * (p - 1 / 2))
  have hf_an : AnalyticOnNhd ℝ f (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro x _
    have hlin : AnalyticAt ℝ (fun p : ℝ ↦ M * (p - 1 / 2)) x :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hsin : AnalyticAt ℝ (fun p : ℝ ↦ Real.sin (M * (p - 1 / 2))) x :=
      AnalyticAt.comp (g := Real.sin) (f := fun p : ℝ ↦ M * (p - 1 / 2)) Real.analyticAt_sin hlin
    exact analyticAt_const.add (analyticAt_const.mul hsin)
  have hf_range : ∀ p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), 0 < f p ∧ f p < 1 := by
    intro p _
    have h1 := Real.neg_one_le_sin (M * (p - 1 / 2))
    have h2 := Real.sin_le_one (M * (p - 1 / 2))
    dsimp [f]; constructor <;> linarith
  obtain ⟨A, hA⟩ := hall f hf_an hf_range
  let p₁ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : I := ⟨1 / 2 + 1 / (8 * ((k : ℝ) + 1)), by positivity, by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith⟩
  have hp₂_le : (p₂ : ℝ) ≤ 3 / 4 := by
    dsimp [p₂]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp₂_ge : (1 / 4 : ℝ) ≤ (p₂ : ℝ) := by
    dsimp [p₂]
    have : (0 : ℝ) < 1 / (8 * ((k : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨ht1, hg1⟩ := hA p₁ (by dsimp [p₁]; norm_num) (by dsimp [p₁]; norm_num)
  obtain ⟨ht2, hg2⟩ := hA p₂ hp₂_ge hp₂_le
  have happrox : ∀ (p : I) (hpu : (1 / 4 : ℝ) ≤ p) (hpv : (p : ℝ) ≤ 3 / 4),
      A.HasExpTail (Cslib.Probability.PMF.coin p) C ρ →
      A.Generates (Cslib.Probability.PMF.coin p)
        (Cslib.Probability.PMF.coin ⟨f p, (hf_range p ⟨hpu, hpv⟩).1.le,
          (hf_range p ⟨hpu, hpv⟩).2.le⟩) →
      |f p - (A.run (Cslib.Probability.PMF.coin p) k (some true)).toReal| ≤ 1 / 8 := by
    intro p hpu hpv ht hg
    have hle1 : A.run (Cslib.Probability.PMF.coin p) k (some true) ≤
        ENNReal.ofReal (f p) := by
      have h1 := A.run_le_outputProb (Cslib.Probability.PMF.coin p) k true
      rw [hg true, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl] at h1
      exact h1
    have hle2 : ENNReal.ofReal (f p) ≤ A.run (Cslib.Probability.PMF.coin p) k (some true) +
        A.run (Cslib.Probability.PMF.coin p) k none := by
      have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 ht
      have hsum_out := CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none hnone
      rw [tsum_bool] at hsum_out
      have hsum_k := A.run_none_add_tsum_some (Cslib.Probability.PMF.coin p) k
      rw [tsum_bool] at hsum_k
      have hfalse_le : A.run (Cslib.Probability.PMF.coin p) k (some false) ≤
          A.outputProb (Cslib.Probability.PMF.coin p) false :=
        A.run_le_outputProb _ k false
      have htrue_eq : A.outputProb (Cslib.Probability.PMF.coin p) true = ENNReal.ofReal (f p) := by
        rw [hg true, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl]
      have hfalse_eq : A.outputProb (Cslib.Probability.PMF.coin p) false =
          ENNReal.ofReal (1 - f p) := by
        rw [hg false, Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true]
      have h1 : ENNReal.ofReal (f p) + ENNReal.ofReal (1 - f p) = 1 := by
        rw [← htrue_eq, ← hfalse_eq, add_comm]; exact hsum_out
      have h2 : A.run (Cslib.Probability.PMF.coin p) k (some false) ≤ ENNReal.ofReal (1 - f p) := by
        rwa [← hfalse_eq]
      have h3 : (A.run (Cslib.Probability.PMF.coin p) k (some true) +
          A.run (Cslib.Probability.PMF.coin p) k none) + ENNReal.ofReal (1 - f p) ≥
          ENNReal.ofReal (f p) + ENNReal.ofReal (1 - f p) := by
        calc
          ENNReal.ofReal (f p) + ENNReal.ofReal (1 - f p)
              = 1 := h1
          _ = A.run (Cslib.Probability.PMF.coin p) k none +
                (A.run (Cslib.Probability.PMF.coin p) k (some false) +
                  A.run (Cslib.Probability.PMF.coin p) k (some true)) := hsum_k.symm
          _ = (A.run (Cslib.Probability.PMF.coin p) k (some true) +
                A.run (Cslib.Probability.PMF.coin p) k none) +
                A.run (Cslib.Probability.PMF.coin p) k (some false) := by ac_rfl
          _ ≤ (A.run (Cslib.Probability.PMF.coin p) k (some true) +
                A.run (Cslib.Probability.PMF.coin p) k none) + ENNReal.ofReal (1 - f p) := by
                gcongr
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3
    have hnone_le : (A.run (Cslib.Probability.PMF.coin p) k none).toReal ≤ 1 / 8 := by
      have h1 : A.run (Cslib.Probability.PMF.coin p) k none ≤ ENNReal.ofReal (1 / 8) :=
        le_trans (ht k) (ENNReal.ofReal_le_ofReal hk.le)
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h1
    have htoReal1 : (A.run (Cslib.Probability.PMF.coin p) k (some true)).toReal ≤ f p :=
      ENNReal.toReal_le_of_le_ofReal (hf_range p ⟨hpu, hpv⟩).1.le hle1
    have htoReal2 : f p ≤ (A.run (Cslib.Probability.PMF.coin p) k (some true)).toReal +
        (A.run (Cslib.Probability.PMF.coin p) k none).toReal := by
      have hne_sum : A.run (Cslib.Probability.PMF.coin p) k (some true) +
          A.run (Cslib.Probability.PMF.coin p) k none ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
      have h := ENNReal.toReal_mono hne_sum hle2
      rw [ENNReal.toReal_ofReal (hf_range p ⟨hpu, hpv⟩).1.le,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h
      exact h
    rw [abs_le]; constructor <;> linarith
  have ha1 := happrox p₁ (by dsimp [p₁]; norm_num) (by dsimp [p₁]; norm_num) ht1 hg1
  have ha2 := happrox p₂ hp₂_ge hp₂_le ht2 hg2
  have htv := CoinAlgorithm.run_coin_abs_sub_le A p₁ p₂ k (some true)
  have hfp1 : f p₁ = 1 / 2 := by dsimp [f, p₁]; simp
  have hfp2 : f p₂ = 9 / 10 := by
    dsimp [f, p₂, M]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have harg : 4 * ((k : ℝ) + 1) * Real.pi * (1 / 2 + 1 / (8 * ((k : ℝ) + 1)) - 1 / 2) =
        Real.pi / 2 := by field_simp [hne]; ring
    rw [harg, Real.sin_pi_div_two]; norm_num
  have htv_lt : (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| < 1 / 8 := by
    have hdiff : |(p₁ : ℝ) - (p₂ : ℝ)| = 1 / (8 * ((k : ℝ) + 1)) := by
      dsimp [p₁, p₂]
      have hsub : (1 / 2 : ℝ) - (1 / 2 + 1 / (8 * ((k : ℝ) + 1))) =
          -(1 / (8 * ((k : ℝ) + 1))) := by ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    rw [hdiff]
    have hk1_pos : (0 : ℝ) < 8 * ((k : ℝ) + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hk1_pos]
    linarith
  have htri : |f p₂ - f p₁| ≤
      |f p₂ - (A.run (Cslib.Probability.PMF.coin p₂) k (some true)).toReal| +
      |(A.run (Cslib.Probability.PMF.coin p₁) k (some true)).toReal -
        (A.run (Cslib.Probability.PMF.coin p₂) k (some true)).toReal| +
      |f p₁ - (A.run (Cslib.Probability.PMF.coin p₁) k (some true)).toReal| := by
    have h1 := abs_le.mp ha1; have h2 := abs_le.mp ha2; have h3 := abs_le.mp htv
    rw [abs_le]; constructor <;> linarith
  rw [hfp1, hfp2] at htri
  rw [hfp1] at ha1
  rw [hfp2] at ha2
  norm_num at htri
  linarith

/-! ### Corollary 2: Exact simulator for `p ↦ 1 / (2 * p)` on `[2/3, 1]` -/

private theorem cor2_exists :
    ∃ (A : CoinAlgorithm Bool) (C ρ : ℝ), 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hp : (2 / 3 : ℝ) ≤ (p : ℝ)),
        A.HasExpTail (Cslib.Probability.PMF.coin p) C ρ ∧
        A.expectedTrials (Cslib.Probability.PMF.coin p) ≤ ENNReal.ofReal (C / (1 - ρ)) ∧
        A.Generates (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin ⟨1 / (2 * (p : ℝ)), by positivity,
            (div_le_one (by linarith)).mpr (by linarith)⟩) := by
  have hf_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ (4 * x)⁻¹) (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    intro x hx
    have hmul : AnalyticAt ℝ (fun y : ℝ ↦ 4 * y) x := analyticAt_const.mul analyticAt_id
    have hne : 4 * x ≠ 0 := by linarith [hx.1]
    exact AnalyticAt.comp (g := Inv.inv) (f := fun y : ℝ ↦ 4 * y) (analyticAt_inv hne) hmul
  have hf_pos : ∀ x ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), 0 < (4 * x)⁻¹ := fun x hx ↦
    inv_pos.mpr (by linarith [hx.1])
  have hf_lt : ∀ x ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), (4 * x)⁻¹ < 1 := fun x hx ↦
    inv_lt_one_of_one_lt₀ (by linarith [hx.1])
  obtain ⟨A₀, C₀, ρ₀, hC₀, hρ₀0, hρ₀1, hA₀⟩ :=
    coin_simulator (u := 1 / 3) (v := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      hf_an hf_pos hf_lt
  let thinHalf : CoinAlgorithm Bool :=
    oneFlipAffine ⟨1 / 2, by norm_num, by norm_num⟩ ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨C, hC, ρ, hρ0, hρ1, hcomp⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hC₀ hρ₀0 hρ₀1 (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨CoinAlgorithm.compose A₀ thinHalf, C, ρ, hC, hρ0, hρ1, fun p hp ↦ ?_⟩
  set qhalf : I := ⟨(p : ℝ) / 2, by linarith [p.2.1], by linarith [p.2.2]⟩
  have hthin_gen : thinHalf.Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin qhalf) := by
    have h1 := oneFlipAffine_generates ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨0, le_rfl, zero_le_one⟩ p
    have hIeq : (⟨(p : ℝ) * (1 / 2 : ℝ) + (1 - (p : ℝ)) * (0 : ℝ),
        add_nonneg (mul_nonneg p.2.1 (by norm_num)) (mul_nonneg (sub_nonneg.mpr p.2.2) le_rfl),
        by nlinarith [p.2.1, p.2.2]⟩ : I) = qhalf := by
      ext; dsimp [qhalf]; ring
    rwa [hIeq] at h1
  have hq0 : (1 / 3 : ℝ) ≤ (qhalf : ℝ) := by dsimp [qhalf]; linarith
  have hq1 : (qhalf : ℝ) ≤ 1 / 2 := by dsimp [qhalf]; linarith [p.2.2]
  obtain ⟨hA₀_tail, _, hA₀_gen⟩ := hA₀ qhalf hq0 hq1
  have htail := hcomp _ _ _ _ hthin_gen hA₀_tail (oneFlipAffine_hasExpTail _ _ _)
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 htail
  have hgen := CoinAlgorithm.compose_generates hnone hthin_gen hA₀_gen
  have hIeq : (⟨(4 * (qhalf : ℝ))⁻¹, (hf_pos qhalf ⟨hq0, hq1⟩).le,
      (hf_lt qhalf ⟨hq0, hq1⟩).le⟩ : I) =
      ⟨1 / (2 * (p : ℝ)), by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩ := by
    ext; dsimp [qhalf]; field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
  refine ⟨htail, CoinAlgorithm.expectedTrials_le_of_hasExpTail (by linarith) hρ0.le hρ1 htail, ?_⟩
  rwa [hIeq] at hgen

/-- **Corollary 2** (`\label{cor:simulate}`, `main.tex:685-692`): canonical coin simulator mapping
`Bern(p)` to `Bern(1 / (2 * p))` for every `p ∈ [2/3, 1]` using `O(1)` expected coin flips. -/
noncomputable def invTwoMulFactory : CoinAlgorithm Bool :=
  Classical.choose cor2_exists

/-- Uniform exponential trial-count tail of `invTwoMulFactory` on `[2/3, 1]`. -/
theorem invTwoMulFactory_hasExpTail :
    ∃ C ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p : I, (2 / 3 : ℝ) ≤ (p : ℝ) →
        invTwoMulFactory.HasExpTail (Cslib.Probability.PMF.coin p) C ρ := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, h⟩ := Classical.choose_spec cor2_exists
  exact ⟨C, hC, ρ, hρ0, hρ1, fun p hp ↦ (h p hp).1⟩

/-- Uniform `O(1)` upper bound on the expected number of trials of `invTwoMulFactory` on
`[2/3, 1]`. -/
theorem invTwoMulFactory_expectedTrials_le :
    ∃ K : ℝ, 0 < K ∧ ∀ p : I, (2 / 3 : ℝ) ≤ (p : ℝ) →
      invTwoMulFactory.expectedTrials (Cslib.Probability.PMF.coin p) ≤ ENNReal.ofReal K := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, h⟩ := Classical.choose_spec cor2_exists
  exact ⟨C / (1 - ρ), div_pos (by linarith) (sub_pos.mpr hρ1), fun p hp ↦ (h p hp).2.1⟩

/-- Exactness of `invTwoMulFactory`: generates `Bern(1 / (2 * p))` for all `p ∈ [2/3, 1]`. -/
theorem invTwoMulFactory_generates (p : I) (hp : (2 / 3 : ℝ) ≤ (p : ℝ)) :
    invTwoMulFactory.Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin ⟨1 / (2 * (p : ℝ)), div_nonneg zero_le_one (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩) := by
  obtain ⟨_, _, _, _, _, h⟩ := Classical.choose_spec cor2_exists
  exact (h p hp).2.2

/-- **Corollary 2** (`\label{cor:simulate}`, `main.tex:685-692`): existential statement matching
the paper's Corollary 2. -/
theorem simulate_inv_two_mul :
    ∃ (A : CoinAlgorithm Bool) (C ρ : ℝ), 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hp : (2 / 3 : ℝ) ≤ (p : ℝ)),
        A.HasExpTail (Cslib.Probability.PMF.coin p) C ρ ∧
        A.expectedTrials (Cslib.Probability.PMF.coin p) ≤ ENNReal.ofReal (C / (1 - ρ)) ∧
        A.Generates (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin ⟨1 / (2 * (p : ℝ)), div_nonneg zero_le_one (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩) :=
  cor2_exists

end AnalyticFactory

end Papers.arxiv_2211_04981
