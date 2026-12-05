module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07621.CochranWishart
public import Papers.arxiv_2201_07621.Defs
public import Papers.arxiv_2201_07621.Distributions
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2201_07621.DeterministicSilverstein
import Papers.arxiv_2201_07621.ErrataCounterexamples
import Papers.arxiv_2201_07621.GaussianConcentration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Main Limiting Spectral Distribution Theorems and Proof of the §1.2 Conjecture

This module completes the almost-sure limiting spectral distribution proofs for Mordant's paper
`arXiv:2201.07621v1` (*About limiting spectral distributions of block-rescaled empirical
covariance matrices*), proving both the general Kesten–McKay conjecture (`c ∈ (0, 1]`) and the
arcsine specialization (`c = 1`):

1. **Schedule shifting and summability**: extracting a threshold `N₀ ≥ 8` along any schedule
   `(2 * p n : ℝ) / n → c ∈ (0, 1]` so shifted dimensions satisfy Marchenko–Pastur aspect-ratio
   schedules for both `c / (2 - c)` and `c / 2`, quadratic Borel–Cantelli summability, and linear
   exponential-tail lower bounds.
2. **`Y`-block regularizer trace convergence**: applying the anisotropic Marchenko–Pastur law to
   `(p' k)⁻¹ • (Y_k * Y_kᵀ)` (`c / 2 ≤ 1`) to identify the limiting regularizer trace for all
   `δ > 0` simultaneously and show its `δ → 0⁺` limit vanishes.
3. **Cochran transfer and Borel–Cantelli resolvent convergence**: transferring finite-sample
   McDiarmid concentration for `jacobiRegGramStieltjes` via Cochran's orthogonal projection
   factorization, passing `δ → 0⁺`, reflecting `u.re < 1` via `u' = 2 - conj u`, and concluding
   almost-sure weak convergence on a countable dense determining set in `ℂ⁺`.
4. **Main theorems**: `tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay`,
   `tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedArcsine` (under `(2 * p n : ℝ) / n → 1`),
   `eigenvalueMeasure` counterparts for `\tilde{Σ}_n \tilde{Σ}_{n,0}⁻¹`,
   `generalRatioKestenMcKayConjecture_holds`, and `mainTheorem_canonical_witness`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), Theorem 1 (`thm: Main`, lines 147–159) and §1.2
  Conjecture (lines 161–167).

## Source Notes

None in these asymptotic statements; see `ErrataCounterexamples.lean` and `README.md`
(`## Formalization Notes`) for the two finite-sample source discrepancies.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Asymptotic schedule shift, Marchenko–Pastur schedules, and tail bounds -/

section ScheduleShift

private structure ShiftedScheduleData (c : ℝ) (p : ℕ → ℕ) where
  N₀ : ℕ
  hN₀ : 8 ≤ N₀
  hp_pos : ∀ k, 0 < p (k + N₀)
  hm_pos : ∀ k, 0 < (k + N₀) - 1 - p (k + N₀)
  hν_pos : ∀ k, 0 < (k + N₀) - 1
  hpν_le : ∀ k, p (k + N₀) ≤ (k + N₀) - 1
  hp_lin : ∀ k, (c / 4) * ((k + 1 : ℕ) : ℝ) ≤ (p (k + N₀) : ℝ)
  hpm_lin : ∀ k, (c ^ 2 / 16) * ((k + 1 : ℕ) : ℝ) ≤
    ((p (k + N₀) : ℝ) ^ 2) / (((k + N₀) - 1 - p (k + N₀) : ℕ) : ℝ)
  hS_pm : IsMarchenkoPasturSchedule (fun k ↦ p (k + N₀))
    (fun k ↦ (k + N₀) - 1 - p (k + N₀)) (c / (2 - c))
  hsum_m : Summable (fun k : ℕ ↦ ((((k + N₀) - 1 - p (k + N₀) : ℕ) : ℝ) ^ 2)⁻¹)
  hS_pν : IsMarchenkoPasturSchedule (fun k ↦ p (k + N₀)) (fun k ↦ (k + N₀) - 1) (c / 2)
  hsum_ν : Summable (fun k : ℕ ↦ ((((k + N₀) - 1 : ℕ) : ℝ) ^ 2)⁻¹)

private lemma exists_shiftedScheduleData {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 c)) :
    Nonempty (ShiftedScheduleData c p) := by
  have hp_div : Tendsto (fun n : ℕ ↦ (p n : ℝ) / n) atTop (𝓝 (c / 2)) := by
    have heq : (fun n : ℕ ↦ (p n : ℝ) / n) = fun n : ℕ ↦ ((2 * p n : ℝ) / n) / 2 := by
      ext n; ring
    rw [heq]
    exact hp.div_const 2
  have hev_ge : ∀ᶠ n in atTop, c / 4 ≤ (p n : ℝ) / n :=
    hp_div.eventually (Ici_mem_nhds (by linarith))
  have hev_le : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ 5 / 8 :=
    hp_div.eventually (Iic_mem_nhds (by linarith))
  have hev : ∀ᶠ n in atTop, 8 ≤ n ∧ c / 4 ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ 5 / 8 :=
    (eventually_ge_atTop 8).and (hev_ge.and hev_le)
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀_spec⟩ := hev
  have h8 : 8 ≤ N₀ := (hN₀_spec N₀ le_rfl).1
  let p' : ℕ → ℕ := fun k ↦ p (k + N₀)
  let m' : ℕ → ℕ := fun k ↦ (k + N₀) - 1 - p' k
  let ν' : ℕ → ℕ := fun k ↦ (k + N₀) - 1
  have hn_ge (k : ℕ) : 8 ≤ k + N₀ := by omega
  have hc4 (k : ℕ) : c / 4 ≤ (p' k : ℝ) / ((k + N₀ : ℕ) : ℝ) :=
    (hN₀_spec (k + N₀) (Nat.le_add_left N₀ k)).2.1
  have h58 (k : ℕ) : (p' k : ℝ) / ((k + N₀ : ℕ) : ℝ) ≤ 5 / 8 :=
    (hN₀_spec (k + N₀) (Nat.le_add_left N₀ k)).2.2
  have hn_pos (k : ℕ) : (0 : ℝ) < ((k + N₀ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k + N₀)
  have hp_ge_c4 (k : ℕ) : (c / 4) * ((k + N₀ : ℕ) : ℝ) ≤ (p' k : ℝ) := by
    simpa [mul_comm] using (le_div_iff₀ (hn_pos k)).mp (hc4 k)
  have hp_le_58 (k : ℕ) : (p' k : ℝ) ≤ (5 / 8) * ((k + N₀ : ℕ) : ℝ) :=
    (div_le_iff₀ (hn_pos k)).mp (h58 k)
  have hp_pos (k : ℕ) : 0 < p' k := by
    have h1 : (0 : ℝ) < (p' k : ℝ) := lt_of_lt_of_le (by positivity) (hp_ge_c4 k)
    exact Nat.cast_pos.mp h1
  have hp_mul8 (k : ℕ) : 8 * p' k ≤ 5 * (k + N₀) := by
    have h1 : ((8 * p' k : ℕ) : ℝ) ≤ ((5 * (k + N₀) : ℕ) : ℝ) := by
      have hk_cast : ((k + N₀ : ℕ) : ℝ) = (k : ℝ) + N₀ := by push_cast; ring
      push_cast
      linarith [hp_le_58 k, hk_cast]
    exact Nat.cast_le.mp h1
  have hpν_le (k : ℕ) : p' k ≤ ν' k := by
    have := hn_ge k; have := hp_mul8 k; dsimp [ν']; omega
  have hm_pos (k : ℕ) : 0 < m' k := by
    have := hn_ge k; have := hp_mul8 k; dsimp [m']; omega
  have hν_pos (k : ℕ) : 0 < ν' k := by
    have := hn_ge k; dsimp [ν']; omega
  have hm_cast (k : ℕ) : (m' k : ℝ) = ((k + N₀ : ℕ) : ℝ) - 1 - (p' k : ℝ) := by
    have hp1 : p' k + 1 ≤ k + N₀ := by have := hpν_le k; dsimp [ν'] at this; omega
    dsimp [m']
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hν_cast (k : ℕ) : (ν' k : ℝ) = ((k + N₀ : ℕ) : ℝ) - 1 := by
    have h1 : 1 ≤ k + N₀ := by omega
    dsimp [ν']
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hm_ge (k : ℕ) : (1 / 4 : ℝ) * ((k + N₀ : ℕ) : ℝ) ≤ (m' k : ℝ) := by
    have h8r : (8 : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast hn_ge k
    rw [hm_cast k]; linarith [hp_le_58 k]
  have hm_le (k : ℕ) : (m' k : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by
    rw [hm_cast k]; linarith [show (0 : ℝ) ≤ (p' k : ℝ) from Nat.cast_nonneg _]
  have hν_ge (k : ℕ) : (1 / 2 : ℝ) * ((k + N₀ : ℕ) : ℝ) ≤ (ν' k : ℝ) := by
    have h8r : (8 : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast hn_ge k
    rw [hν_cast k]; linarith
  have hk1_le (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ k + N₀)
  have hp_lin (k : ℕ) : (c / 4) * ((k + 1 : ℕ) : ℝ) ≤ (p' k : ℝ) :=
    (mul_le_mul_of_nonneg_left (hk1_le k) (by positivity)).trans (hp_ge_c4 k)
  have hpm_lin (k : ℕ) :
      (c ^ 2 / 16) * ((k + 1 : ℕ) : ℝ) ≤ ((p' k : ℝ) ^ 2) / (m' k : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (m' k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
    have hsq : (c / 4 * ((k + N₀ : ℕ) : ℝ)) ^ 2 ≤ (p' k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hp_ge_c4 k) 2
    have hdiv1 : (c ^ 2 / 16) * ((k + N₀ : ℕ) : ℝ) =
        (c / 4 * ((k + N₀ : ℕ) : ℝ)) ^ 2 / ((k + N₀ : ℕ) : ℝ) := by
      field_simp [(hn_pos k).ne']
      norm_num
    have hdiv2 : (c / 4 * ((k + N₀ : ℕ) : ℝ)) ^ 2 / ((k + N₀ : ℕ) : ℝ) ≤
        (p' k : ℝ) ^ 2 / (m' k : ℝ) :=
      div_le_div₀ (by positivity) hsq hm_pos_r (hm_le k)
    exact ((mul_le_mul_of_nonneg_left (hk1_le k) (by positivity)).trans (hdiv1 ▸ hdiv2))
  have hp_shift : Tendsto (fun k : ℕ ↦ (p' k : ℝ) / ((k + N₀ : ℕ) : ℝ)) atTop (𝓝 (c / 2)) :=
    hp_div.comp (tendsto_add_atTop_nat N₀)
  have hinv_shift : Tendsto (fun k : ℕ ↦ (((k + N₀ : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat N₀)
  have hS_pm : IsMarchenkoPasturSchedule p' m' (c / (2 - c)) := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨hp_pos, hm_pos, ?_, div_pos hc0 (by linarith), ?_⟩
    · refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
      exact tendsto_atTop_mono hm_ge
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 4))
    · have hev_eq :
          (fun k : ℕ ↦ (p' k : ℝ) / (m' k : ℝ)) =ᶠ[atTop]
            fun k : ℕ ↦ ((p' k : ℝ) / ((k + N₀ : ℕ) : ℝ)) /
              (1 - (((k + N₀ : ℕ) : ℝ))⁻¹ - (p' k : ℝ) / ((k + N₀ : ℕ) : ℝ)) := by
        refine .of_forall fun k ↦ ?_
        dsimp only
        rw [hm_cast k]
        have hn0 : ((k + N₀ : ℕ) : ℝ) ≠ 0 := (hn_pos k).ne'
        have hm0 : ((k + N₀ : ℕ) : ℝ) - 1 - (p' k : ℝ) ≠ 0 :=
          (hm_cast k ▸ (Nat.cast_pos.mpr (hm_pos k)).ne')
        field_simp [hn0, hm0]
      refine Tendsto.congr' hev_eq.symm ?_
      have hden_ne : (1 : ℝ) - 0 - c / 2 ≠ 0 := by linarith
      have hq := hp_shift.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_shift).sub hp_shift)
        hden_ne
      convert hq using 2
      field_simp [show (2 - c : ℝ) ≠ 0 by linarith]
      ring
  have hS_pν : IsMarchenkoPasturSchedule p' ν' (c / 2) := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨hp_pos, hν_pos, ?_, by linarith, ?_⟩
    · refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
      exact tendsto_atTop_mono hν_ge
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 2))
    · have hev_eq :
          (fun k : ℕ ↦ (p' k : ℝ) / (ν' k : ℝ)) =ᶠ[atTop]
            fun k : ℕ ↦ ((p' k : ℝ) / ((k + N₀ : ℕ) : ℝ)) /
              (1 - (((k + N₀ : ℕ) : ℝ))⁻¹) := by
        refine .of_forall fun k ↦ ?_
        dsimp only
        rw [hν_cast k]
        have hn0 : ((k + N₀ : ℕ) : ℝ) ≠ 0 := (hn_pos k).ne'
        have hν0 : ((k + N₀ : ℕ) : ℝ) - 1 ≠ 0 :=
          (hν_cast k ▸ (Nat.cast_pos.mpr (hν_pos k)).ne')
        field_simp [hn0, hν0]
      refine Tendsto.congr' hev_eq.symm ?_
      have hq := hp_shift.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_shift) (by norm_num)
      simpa [Pi.div_def] using hq
  have hsum_base : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h2 := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h2.comp_injective (add_left_injective 1)
  have hsum_m : Summable (fun k : ℕ ↦ ((m' k : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hsum_base.mul_left 16)
    have h1 : (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (m' k : ℝ) :=
      (mul_le_mul_of_nonneg_left (hk1_le k) (by norm_num)).trans (hm_ge k)
    have h2 : (1 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (m' k : ℝ) ^ 2 := by
      have hp2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have hpos1 : (0 : ℝ) < (1 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact (inv_le_inv₀ (sq_pos_of_pos (Nat.cast_pos.mpr (hm_pos k))) hpos1).mpr h2 |>.trans_eq
      (by field_simp)
  have hsum_ν : Summable (fun k : ℕ ↦ ((ν' k : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hsum_base.mul_left 4)
    have h1 : (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (ν' k : ℝ) :=
      (mul_le_mul_of_nonneg_left (hk1_le k) (by norm_num)).trans (hν_ge k)
    have h2 : (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (ν' k : ℝ) ^ 2 := by
      have hp2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have hpos1 : (0 : ℝ) < (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact (inv_le_inv₀ (sq_pos_of_pos (Nat.cast_pos.mpr (hν_pos k))) hpos1).mpr h2 |>.trans_eq
      (by field_simp)
  exact ⟨⟨N₀, h8, hp_pos, hm_pos, hν_pos, hpν_le, hp_lin, hpm_lin, hS_pm, hsum_m,
    hS_pν, hsum_ν⟩⟩

private lemma summable_exp_neg_mul_succ {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ ↦ Real.exp (-a * ((k + 1 : ℕ) : ℝ))) := by
  have heq : (fun k : ℕ ↦ Real.exp (-a * ((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.exp (-a) * (Real.exp (-a)) ^ k := by
    ext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

end ScheduleShift

/-! ### Part 2: `Y`-block regularizer trace convergence and `δ → 0⁺` vanishing -/

section YRegularizerConvergence

private lemma spectralMeasure_smul_one_eq_dirac {q : ℕ} [Nonempty (Fin q)] (d : ℝ)
    (h : (d • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian) :
    ((d • (1 : Matrix (Fin q) (Fin q) ℝ)).spectralMeasure h : Measure ℝ) = Measure.dirac d := by
  have heig : ∀ i : Fin q, h.eigenvalues i = d := fun i ↦ by
    have hmul := h.mulVec_eigenvectorBasis i
    have hne : ⇑(h.eigenvectorBasis i) ≠ (0 : Fin q → ℝ) :=
      fun h0 ↦ h.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne hmul).symm
  ext s hs
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq_ne : ((q : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hq_ne (ENNReal.natCast_ne_top q), one_mul]

private lemma cfc_sqrt_smul_one {q : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    CFC.sqrt (d • (1 : Matrix (Fin q) (Fin q) ℝ)) = Real.sqrt d • 1 := by
  rw [CFC.sqrt_eq_iff (d • (1 : Matrix (Fin q) (Fin q) ℝ)) (Real.sqrt d • 1)
    (Matrix.PosSemidef.one.smul hd).nonneg
    (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg d)).nonneg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Real.mul_self_sqrt hd]

private lemma anisotropicSampleCovariance_div_smul_one {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (V : Matrix (Fin p) (Fin m) ℝ) :
    Matrix.anisotropicSampleCovariance
        (((m : ℝ) / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) V =
      (p : ℝ)⁻¹ • (V * Vᵀ) := by
  rw [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def,
    cfc_sqrt_smul_one (by positivity), Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul,
    Real.mul_self_sqrt (by positivity)]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin]
  congr 1; field_simp [(Nat.cast_pos.mpr hm).ne', (Nat.cast_pos.mpr hp).ne']

private lemma trace_smul_add_smul_one_inv_eq_integral {q : ℕ} [Nonempty (Fin q)] {δ : ℝ}
    (hδ : 0 < δ) {W : Matrix (Fin q) (Fin q) ℝ} (hW : W.PosSemidef) :
    (q : ℝ)⁻¹ * (δ • (W + δ • 1)⁻¹).trace =
      ∫ x : ℝ, δ / (max x 0 + δ) ∂(W.spectralMeasure hW.isHermitian : Measure ℝ) := by
  let U := (hW.isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)
  let lam := hW.isHermitian.eigenvalues
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := hst ▸ Unitary.coe_star_mul_self hW.isHermitian.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := hst ▸ Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
  have hW_spec : W = U * Matrix.diagonal lam * Uᵀ := by
    have h3 := hW.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h3
    change W = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U at h3
    rwa [hst, show RCLike.ofReal ∘ lam = lam from rfl] at h3
  have hd : δ • (1 : Matrix (Fin q) (Fin q) ℝ) = U * Matrix.diagonal (fun _ ↦ δ) * Uᵀ := by
    rw [show Matrix.diagonal (fun _ : Fin q ↦ δ) = δ • (1 : Matrix (Fin q) (Fin q) ℝ) by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUUt]
  have hlam : ∀ i, lam i + δ ≠ 0 :=
    fun i ↦ (add_pos_of_nonneg_of_pos (hW.eigenvalues_nonneg i) hδ).ne'
  have hinv : (W + δ • 1)⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹) * Uᵀ := by
    rw [hW_spec, hd, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    refine Matrix.inv_eq_right_inv ?_
    rw [show U * Matrix.diagonal (fun i ↦ lam i + δ) * Uᵀ *
        (U * Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal (fun i ↦ lam i + δ) * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹)) * Uᵀ by simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (lam i + δ) * (lam i + δ)⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ mul_inv_cancel₀ (hlam i),
      Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have htr : (δ • (W + δ • 1)⁻¹).trace = ∑ i : Fin q, δ / (max (lam i) 0 + δ) := by
    rw [Matrix.trace_smul, hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [max_eq_left (hW.eigenvalues_nonneg i), div_eq_mul_inv]
  rw [htr, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]

private def regTraceTestBCF {δ : ℝ} (hδ : 0 < δ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ δ / (max x 0 + δ), by
      fun_prop (disch := intro x; exact (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ).ne')⟩
    1
    (fun x y ↦ by
      have h0 (t : ℝ) : 0 ≤ δ / (max t 0 + δ) :=
        div_nonneg hδ.le (add_nonneg (le_max_right t 0) hδ.le)
      have h1 (t : ℝ) : δ / (max t 0 + δ) ≤ 1 :=
        (div_le_one (add_pos_of_nonneg_of_pos (le_max_right t 0) hδ)).mpr
          (by linarith [le_max_right t 0])
      dsimp
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [h0 x, h1 y], by linarith [h1 x, h0 y]⟩)

private lemma ae_y_regularizer_trace_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {p : ℕ → ℕ} (sd : ShiftedScheduleData c p) :
    let ν_lim : Measure ℝ := generalizedMarchenkoPasturMeasure (c / 2) (Measure.dirac (2 / c))
    (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k : ℕ ↦
        (p (k + sd.N₀) : ℝ)⁻¹ *
          (δ • ((p (k + sd.N₀) : ℝ)⁻¹ •
            (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1) *
              (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))ᵀ) +
              δ • 1)⁻¹).trace)
        atTop (𝓝 (∫ x, δ / (max x 0 + δ) ∂ν_lim))) ∧
    Tendsto (fun δ : ℝ ↦ ∫ x, δ / (max x 0 + δ) ∂ν_lim) (𝓝[>] 0) (𝓝 0) := by
  intro ν_lim
  let p' : ℕ → ℕ := fun k ↦ p (k + sd.N₀)
  let ν' : ℕ → ℕ := fun k ↦ (k + sd.N₀) - 1
  have _ : ∀ k, Nonempty (Fin (p' k)) := fun k ↦ ⟨⟨0, sd.hp_pos k⟩⟩
  let A : ∀ k, Matrix (Fin (p' k)) (Fin (p' k)) ℝ :=
    fun k ↦ ((ν' k : ℝ) / (p' k : ℝ)) • 1
  have hA_psd (k : ℕ) : (A k).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hH : IsCompactNonnegProbMeasure (Measure.dirac (2 / c)) :=
    isCompactNonnegProbMeasure_dirac (by positivity)
  have h_prob : IsProbabilityMeasure ν_lim :=
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
      (by linarith : 0 < c / 2) hH).isProbabilityMeasure
  have hratio_inv : Tendsto (fun k ↦ (ν' k : ℝ) / (p' k : ℝ)) atTop (𝓝 (2 / c)) := by
    have heq : (fun k ↦ (ν' k : ℝ) / (p' k : ℝ)) = fun k ↦ ((p' k : ℝ) / (ν' k : ℝ))⁻¹ := by
      ext k; rw [inv_div]
    have hc2 : (2 / c : ℝ) = (c / 2)⁻¹ := by field_simp
    rw [heq, hc2]
    exact sd.hS_pν.tendsto_aspectRatio.inv₀ (by linarith)
  have hA_norm : open scoped Matrix.Norms.L2Operator in
      ∀ᶠ k in atTop, ‖A k‖ ≤ 4 / c := by
    open scoped Matrix.Norms.L2Operator in
    have h24 : (2 / c : ℝ) < 4 / c := div_lt_div_of_pos_right (by norm_num) hc0
    filter_upwards [hratio_inv.eventually (Iic_mem_nhds h24)] with k hk
    calc
      ‖A k‖ = |(ν' k : ℝ) / (p' k : ℝ)| * ‖(1 : Matrix (Fin (p' k)) (Fin (p' k)) ℝ)‖ :=
          norm_smul _ (1 : Matrix (Fin (p' k)) (Fin (p' k)) ℝ)
      _ ≤ ((ν' k : ℝ) / (p' k : ℝ)) * 1 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)
      _ ≤ 4 / c := by linarith
  have hA_spec :
      Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
        atTop (𝓝 (Measure.dirac (2 / c)).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hdir (k : ℕ) :
        ∫ x, f x ∂((A k).spectralMeasure (hA_psd k).isHermitian : Measure ℝ) =
          f ((ν' k : ℝ) / (p' k : ℝ)) := by
      rw [spectralMeasure_smul_one_eq_dirac, integral_dirac]
    simp_rw [hdir, Measure.coe_toProbabilityMeasure, integral_dirac]
    exact f.continuous.continuousAt.tendsto.comp hratio_inv
  let Z : ∀ k, Ω → Matrix (Fin (p' k)) (Fin (ν' k)) ℝ :=
    fun k ω ↦ upperLeftSubmatrix (Y ω) (p' k) (ν' k)
  have hZ_4m (k : ℕ) : IsStandardizedFourthMomentMatrix (Z k) P 3 :=
    isStandardizedFourthMomentMatrix_of_hasLaw_matrixNormal
      (hasLaw_upperLeftSubmatrix_right hXY (p' k) (ν' k))
  have hGMP_ae :=
    anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
      sd.hS_pν sd.hsum_ν (by norm_num : (0 : ℝ) < 3) hH (by positivity : 0 ≤ 4 / c) hA_norm
      hA_psd hA_spec hZ_4m
  refine ⟨?_, ?_⟩
  · filter_upwards [hGMP_ae] with ω hω δ hδ
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω)
      (regTraceTestBCF hδ)
    refine hlim.congr fun k ↦ ?_
    let W : Matrix (Fin (p' k)) (Fin (p' k)) ℝ := (p' k : ℝ)⁻¹ • (Z k ω * (Z k ω)ᵀ)
    have hW_psd : W.PosSemidef := by
      simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose (Z k ω)).smul (inv_nonneg.mpr (p' k).cast_nonneg)
    have haniso : Matrix.anisotropicSampleCovariance (A k) (Z k ω) = W :=
      anisotropicSampleCovariance_div_smul_one (sd.hp_pos k) (sd.hν_pos k) (Z k ω)
    have heq_spec :
        ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) =
          (W.spectralMeasure hW_psd.isHermitian : Measure ℝ) :=
      congrArg ProbabilityMeasure.toMeasure
        (Matrix.spectralMeasure_eq_of_charpoly_eq
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) hW_psd.isHermitian
          (by rw [haniso]))
    change (∫ x : ℝ, δ / (max x 0 + δ)
        ∂((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ)) = _
    rw [heq_spec, ← trace_smul_add_smul_one_inv_eq_integral hδ hW_psd]
  · have hν_eq : ν_lim = (marchenkoPasturMeasure (c / 2)).map (fun x : ℝ ↦ (2 / c) * x) :=
      generalizedMarchenkoPasturMeasure_dirac (by linarith) (by positivity)
    have hmp_zero : marchenkoPasturMeasure (c / 2) {0} = 0 :=
      marchenkoPasturMeasure_singleton_zero_eq_zero (by linarith)
    have hIic_null : marchenkoPasturMeasure (c / 2) (Set.Iic 0) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null hmp_zero (marchenkoPasturMeasure_compl_Icc_eq_zero (c / 2)))
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr fun hmem ↦ hx0 (le_antisymm hx hmem.1)
    have hpos_ae : ∀ᵐ x ∂ν_lim, 0 < x := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
      rw [hset, hν_eq, Measure.map_apply (measurable_const_mul (2 / c)) measurableSet_Iic]
      refine measure_mono_null (fun x hx ↦ ?_) hIic_null
      simp only [Set.mem_preimage, Set.mem_Iic] at hx ⊢
      nlinarith [show (0 : ℝ) < 2 / c by positivity]
    have hlim : Tendsto (fun δ : ℝ ↦ ∫ x, δ / (max x 0 + δ) ∂ν_lim) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν_lim)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun δ x ↦ δ / (max x 0 + δ)) (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
        (eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) fun δ hδ ↦
          (regTraceTestBCF hδ).continuous.aestronglyMeasurable)
        (eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) fun δ hδ ↦
          .of_forall fun x ↦ by
            have h0 : 0 ≤ δ / (max x 0 + δ) :=
              div_nonneg (le_of_lt hδ) (add_nonneg (le_max_right x 0) (le_of_lt hδ))
            have h1 : δ / (max x 0 + δ) ≤ 1 :=
              (div_le_one (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ)).mpr
                (by linarith [le_max_right x 0])
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            exact h1)
        (integrable_const 1)
        (hpos_ae.mono fun x hx ↦ ?_)
      have hden : max x 0 + 0 ≠ 0 := by rw [max_eq_left hx.le, add_zero]; exact hx.ne'
      have hcont : ContinuousAt (fun δ : ℝ ↦ δ / (max x 0 + δ)) 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) hden
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [zero_div] using ht
    simpa using hlim

end YRegularizerConvergence

/-! ### Part 3: Cochran Borel–Cantelli, `δ → 0⁺`, reflection symmetry, and weak convergence -/

section ResolventConvergence

private lemma ae_posDef_shifted_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y) {c : ℝ} {p : ℕ → ℕ}
    (sd : ShiftedScheduleData c p) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      (upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1) *
        (upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))ᵀ).PosDef ∧
      (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1) *
        (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))ᵀ).PosDef := by
  rw [ae_all_iff]
  intro k
  let q := p (k + sd.N₀)
  let ν := (k + sd.N₀) - 1
  have hgram_meas : Measurable (fun M : Matrix (Fin q) (Fin ν) ℝ ↦ M * Mᵀ) := by
    refine TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk ?_)
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  have hS_meas : MeasurableSet {M : Matrix (Fin q) (Fin ν) ℝ | (M * Mᵀ).PosDef} :=
    TauCeti.measurableSet_setOfPred_posDef.preimage hgram_meas
  have hX_law := hasLaw_upperLeftSubmatrix_left hXY q ν
  have hY_law := hasLaw_upperLeftSubmatrix_right hXY q ν
  have hX_ae : ∀ᵐ ω ∂P, (upperLeftSubmatrix (X ω) q ν *
      (upperLeftSubmatrix (X ω) q ν)ᵀ).PosDef := by
    have hpd := ae_posDef_mul_transpose_of_matrixNormal (sd.hpν_le k)
    rw [← hX_law.map_eq] at hpd
    exact (ae_map_iff hX_law.aemeasurable hS_meas).mp hpd
  have hY_ae : ∀ᵐ ω ∂P, (upperLeftSubmatrix (Y ω) q ν *
      (upperLeftSubmatrix (Y ω) q ν)ᵀ).PosDef := by
    have hpd := ae_posDef_mul_transpose_of_matrixNormal (sd.hpν_le k)
    rw [← hY_law.map_eq] at hpd
    exact (ae_map_iff hY_law.aemeasurable hS_meas).mp hpd
  exact hX_ae.and hY_ae

private lemma ae_tendsto_jacobiRegGramStieltjes_fixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {p : ℕ → ℕ} (sd : ShiftedScheduleData c p) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      let Xk := upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1)
      let Yk := upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1)
      jacobiRegGramStieltjes (p (k + sd.N₀)) δ z
        (Yk * orthProjMat Xk * Ykᵀ) (Yk * (1 - orthProjMat Xk) * Ykᵀ))
      atTop (𝓝 (regJacobiStieltjes c δ z)) := by
  let p' : ℕ → ℕ := fun k ↦ p (k + sd.N₀)
  let m' : ℕ → ℕ := fun k ↦ (k + sd.N₀) - 1 - p' k
  let ν' : ℕ → ℕ := fun k ↦ (k + sd.N₀) - 1
  have _ : ∀ k, Nonempty (Fin (p' k)) := fun k ↦ ⟨⟨0, sd.hp_pos k⟩⟩
  let μUV : ∀ k,
      Measure (Matrix (Fin (p' k)) (Fin (p' k)) ℝ × Matrix (Fin (p' k)) (Fin (m' k)) ℝ) :=
    fun k ↦
      (TauCeti.Probability.matrixNormalMeasure
          (0 : Matrix (Fin (p' k)) (Fin (p' k)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p' k)) (Fin (m' k)) ℝ) 1 1)
  let mean_k : ℕ → ℂ := fun k ↦
    ∫ UV, jacobiRegGramStieltjes (p' k) δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ) ∂(μUV k)
  have hmean : Tendsto mean_k atTop (𝓝 (regJacobiStieltjes c δ z)) :=
    tendsto_integral_jacobiRegGramStieltjes hc0 hc1 hδ hz sd.hS_pm sd.hsum_m
  let Φ : ∀ k, Ω → Matrix (Fin (p' k)) (Fin (p' k)) ℝ × Matrix (Fin (p' k)) (Fin (p' k)) ℝ :=
    fun k ω ↦
      let Xk := upperLeftSubmatrix (X ω) (p' k) (ν' k)
      let Yk := upperLeftSubmatrix (Y ω) (p' k) (ν' k)
      (Yk * orthProjMat Xk * Ykᵀ, Yk * (1 - orthProjMat Xk) * Ykᵀ)
  have hae_r (r : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ‖jacobiRegGramStieltjes (p' k) δ z (Φ k ω).1 (Φ k ω).2 - mean_k k‖ <
        ((r + 1 : ℕ) : ℝ)⁻¹ := by
    let ε : ℝ := ((r + 1 : ℕ) : ℝ)⁻¹
    have hε_pos : 0 < ε := by positivity
    let S : ∀ k, Set Ω := fun k ↦
      {ω | ε ≤ ‖jacobiRegGramStieltjes (p' k) δ z (Φ k ω).1 (Φ k ω).2 - mean_k k‖}
    have hbound (k : ℕ) : P.real (S k) ≤
        4 * Real.exp (-(p' k : ℝ) * z.im ^ 2 * ε ^ 2 / 16) +
          4 * Real.exp (-(p' k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (16 * (m' k : ℝ))) := by
      have hLaw := hasLaw_orthProjMat_gram_upperLeftSubmatrix hXY (p := p' k) (q := p' k)
        (m := ν' k) (sd.hpν_le k)
      let T : Set (Matrix (Fin (p' k)) (Fin (p' k)) ℝ × Matrix (Fin (p' k)) (Fin (p' k)) ℝ) :=
        {G | ε ≤ ‖jacobiRegGramStieltjes (p' k) δ z G.1 G.2 - mean_k k‖}
      have hT_meas : MeasurableSet T :=
        measurableSet_le measurable_const
          ((measurable_jacobiRegGramStieltjes (p' k) δ z).sub_const (mean_k k)).norm
      let g : Matrix (Fin (p' k)) (Fin (p' k)) ℝ × Matrix (Fin (p' k)) (Fin (m' k)) ℝ →
          Matrix (Fin (p' k)) (Fin (p' k)) ℝ × Matrix (Fin (p' k)) (Fin (p' k)) ℝ :=
        fun UV ↦ (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ)
      have hg_meas : Measurable g := by
        have ht1 : Measurable (fun M : Matrix (Fin (p' k)) (Fin (p' k)) ℝ ↦ M * Mᵀ) :=
          TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk (by
            rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply))
        have ht2 : Measurable (fun M : Matrix (Fin (p' k)) (Fin (m' k)) ℝ ↦ M * Mᵀ) :=
          TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk (by
            rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply))
        exact (ht1.comp measurable_fst).prodMk (ht2.comp measurable_snd)
      have hpre : P.real (S k) = (μUV k).real (g ⁻¹' T) := by
        have hS_eq : S k = Φ k ⁻¹' T := rfl
        rw [hS_eq, Measure.real_def, Measure.real_def,
          ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable hT_meas, hLaw.map_eq,
          Measure.map_apply hg_meas hT_meas]
      rw [hpre]
      exact measureReal_jacobiRegGramStieltjes_prod_sub_mean_ge_le (sd.hm_pos k) hδ hz hε_pos.le
    let a : ℝ := (c * z.im ^ 2 * ε ^ 2) / 64
    let b : ℝ := (c ^ 2 * z.im ^ 2 * ε ^ 2) / 256
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hmaj (k : ℕ) : P.real (S k) ≤
        4 * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) + 4 * Real.exp (-b * ((k + 1 : ℕ) : ℝ)) := by
      refine (hbound k).trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_right (sd.hp_lin k)
          (show 0 ≤ z.im ^ 2 * ε ^ 2 / 16 by positivity)
        have h2 : c / 4 * ((k + 1 : ℕ) : ℝ) * (z.im ^ 2 * ε ^ 2 / 16) =
            a * ((k + 1 : ℕ) : ℝ) := by dsimp [a]; ring
        linarith
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_right (sd.hpm_lin k)
          (show 0 ≤ z.im ^ 2 * ε ^ 2 / 16 by positivity)
        dsimp only [p', m']
        have h2 : ((p (k + sd.N₀) : ℝ) ^ 2 / (((k + sd.N₀) - 1 - p (k + sd.N₀) : ℕ) : ℝ)) *
            (z.im ^ 2 * ε ^ 2 / 16) =
            (p (k + sd.N₀) : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 /
              (16 * (((k + sd.N₀) - 1 - p (k + sd.N₀) : ℕ) : ℝ)) := by ring
        have h3 : c ^ 2 / 16 * ((k + 1 : ℕ) : ℝ) * (z.im ^ 2 * ε ^ 2 / 16) =
            b * ((k + 1 : ℕ) : ℝ) := by dsimp [b]; ring
        have hneg1 :
            -(p (k + sd.N₀) : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 /
                (16 * (((k + sd.N₀) - 1 - p (k + sd.N₀) : ℕ) : ℝ)) =
              -((p (k + sd.N₀) : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 /
                (16 * (((k + sd.N₀) - 1 - p (k + sd.N₀) : ℕ) : ℝ))) := by ring
        have hneg2 : -b * ((k + 1 : ℕ) : ℝ) = -(b * ((k + 1 : ℕ) : ℝ)) := by ring
        rw [hneg1, hneg2, neg_le_neg_iff]
        linarith
    have hsum_maj : Summable fun k : ℕ ↦
        4 * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) + 4 * Real.exp (-b * ((k + 1 : ℕ) : ℝ)) :=
      ((summable_exp_neg_mul_succ ha).mul_left 4).add ((summable_exp_neg_mul_succ hb).mul_left 4)
    have hsum_real : Summable fun k : ℕ ↦ P.real (S k) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hmaj hsum_maj
    have htsum_ne : (∑' k : ℕ, P (S k)) ≠ ∞ := by
      have hle : (∑' k : ℕ, P (S k)) ≤ ∑' k : ℕ, ENNReal.ofReal (P.real (S k)) :=
        tsum_le_tsum fun k ↦ by rw [ofReal_measureReal]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
    refine hω.mono fun k hk ↦ ?_
    simpa [S, ε] using hk
  filter_upwards [ae_all_iff.mpr hae_r] with ω hω
  have hdiff_zero : Tendsto
      (fun k : ℕ ↦ jacobiRegGramStieltjes (p' k) δ z (Φ k ω).1 (Φ k ω).2 - mean_k k)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hη
    have hlt : ((r + 1 : ℕ) : ℝ)⁻¹ < η := by simpa [one_div] using hr
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω r)
    exact ⟨K, fun k hk ↦ by simpa [dist_zero_right] using (hK k hk).trans hlt⟩
  have hsum_lim := hdiff_zero.add hmean
  simpa only [sub_add_cancel, zero_add] using hsum_lim

private lemma posSemidef_orthProjMat {p m : ℕ} {X : Matrix (Fin p) (Fin m) ℝ}
    (hX : (X * Xᵀ).PosDef) :
    (orthProjMat X).PosSemidef ∧ (1 - orthProjMat X).PosSemidef := by
  let P := orthProjMat X
  have hP_sym : Pᵀ = P := transpose_orthProjMat X
  have hP_idem : P * P = P := by
    by_cases hp : p = 0
    · subst hp; ext i j; simp [P, orthProjMat_def, Matrix.mul_apply]
    · have _ : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
      rw [show P * P = Xᵀ * (X * Xᵀ)⁻¹ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) * X by
          simp [P, orthProjMat_def, Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX.det_pos.ne'), Matrix.mul_one]
      exact (orthProjMat_def X).symm
  have h0 := Matrix.posSemidef_conjTranspose_mul_self P
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_sym, hP_idem] at h0
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
    hP_sym, mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, hP_idem,
    sub_self, sub_zero] at h1
  exact ⟨h0, h1⟩

private lemma ae_tendsto_resolventTransform_of_one_lt_re {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {p : ℕ → ℕ} (sd : ShiftedScheduleData c p) {u : ℂ} (hu : 0 < u.im) (hre : 1 < u.re) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦
        resolventTransform
          ((sampleBlockCorrSpectralMeasure
            (upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))
            (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1)) :
            ProbabilityMeasure ℝ) : Measure ℝ) u)
      atTop (𝓝 (resolventTransform (shiftedKestenMcKayMeasure c) u)) := by
  let p' : ℕ → ℕ := fun k ↦ p (k + sd.N₀)
  let ν' : ℕ → ℕ := fun k ↦ (k + sd.N₀) - 1
  have _ : ∀ k, Nonempty (Fin (p' k)) := fun k ↦ ⟨⟨0, sd.hp_pos k⟩⟩
  let z : ℂ := (u - 1) ^ 2
  have hz : 0 < z.im := by
    have him : z.im = 2 * (u.re - 1) * u.im := by simp [z, sq, Complex.mul_im]; ring
    rw [him]; exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr hre)) hu
  have hpos := ae_posDef_shifted_blocks hXY sd
  obtain ⟨hy_reg, hy_zero⟩ := ae_y_regularizer_trace_tendsto hXY hc0 hc1 sd
  have hq_ae : ∀ᵐ ω ∂P, ∀ q : ℕ,
      Tendsto (fun k : ℕ ↦
        let Xk := upperLeftSubmatrix (X ω) (p' k) (ν' k)
        let Yk := upperLeftSubmatrix (Y ω) (p' k) (ν' k)
        jacobiRegGramStieltjes (p' k) (((q + 1 : ℕ) : ℝ)⁻¹) z
          (Yk * orthProjMat Xk * Ykᵀ) (Yk * (1 - orthProjMat Xk) * Ykᵀ))
        atTop (𝓝 (regJacobiStieltjes c (((q + 1 : ℕ) : ℝ)⁻¹) z)) :=
    ae_all_iff.mpr fun q ↦
      ae_tendsto_jacobiRegGramStieltjes_fixed hXY hc0 hc1 sd (by positivity) hz
  have hsilver := tendsto_regJacobiStieltjes_mul_nhdsGT_zero hc0 hc1 hu hre.ne'
  filter_upwards [hpos, hy_reg, hq_ae] with ω hω_pd hω_y hω_q
  rw [Metric.tendsto_atTop]
  intro η hη
  let R : ℝ := ‖u - 1‖ * |z.im|⁻¹ ^ 2
  have hR : 0 ≤ R := by positivity
  have h_small : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      dist ((u - 1) * regJacobiStieltjes c δ z)
        (resolventTransform (shiftedKestenMcKayMeasure c) u) < η / 3 ∧
      (R + 1) * (∫ x, δ / (max x 0 + δ) ∂generalizedMarchenkoPasturMeasure (c / 2)
        (Measure.dirac (2 / c))) < η / 3 := by
    have h1 := hsilver.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η / 3))
    have h0_lt : (R + 1) * 0 < η / 3 := by rw [mul_zero]; positivity
    have h2 := (hy_zero.const_mul (R + 1)).eventually (Iio_mem_nhds h0_lt)
    filter_upwards [h1, h2] with δ h1d h2d
    exact ⟨by simpa [Metric.mem_ball, z] using h1d, h2d⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_small
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := h_small
  obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt hr₀_pos
  let δ : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_ball : dist δ 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    simpa [δ, one_div] using hq_lt
  obtain ⟨h_est1, h_est2⟩ := hr₀ hδ_ball hδ_pos
  have h_k1 : ∀ᶠ k in atTop,
      dist ((u - 1) * (
        let Xk := upperLeftSubmatrix (X ω) (p' k) (ν' k)
        let Yk := upperLeftSubmatrix (Y ω) (p' k) (ν' k)
        jacobiRegGramStieltjes (p' k) δ z
          (Yk * orthProjMat Xk * Ykᵀ) (Yk * (1 - orthProjMat Xk) * Ykᵀ)))
        ((u - 1) * regJacobiStieltjes c δ z) < η / 3 :=
    ((hω_q q).const_mul (u - 1)).eventually (Metric.ball_mem_nhds _ (by positivity))
  have h_k2 : ∀ᶠ k in atTop,
      (R + 1) * ((p' k : ℝ)⁻¹ *
        (δ • ((p' k : ℝ)⁻¹ •
          (upperLeftSubmatrix (Y ω) (p' k) (ν' k) *
            (upperLeftSubmatrix (Y ω) (p' k) (ν' k))ᵀ) + δ • 1)⁻¹).trace) < η / 3 :=
    ((hω_y δ hδ_pos).const_mul (R + 1)).eventually (Iio_mem_nhds h_est2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h_k1.and h_k2)
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hk2⟩ := hK k hk
  let Xk := upperLeftSubmatrix (X ω) (p' k) (ν' k)
  let Yk := upperLeftSubmatrix (Y ω) (p' k) (ν' k)
  have hXk_pd : (Xk * Xkᵀ).PosDef := (hω_pd k).1
  have hYk_pd : (Yk * Ykᵀ).PosDef := (hω_pd k).2
  have _ : Nonempty (Fin (p' k) ⊕ Fin (p' k)) := ⟨Sum.inl ⟨0, sd.hp_pos k⟩⟩
  have hpq : 0 < p' k + p' k := Nat.add_pos_left (sd.hp_pos k) _
  let P_X := orthProjMat Xk
  let A : Matrix (Fin (p' k)) (Fin (p' k)) ℝ := (p' k : ℝ)⁻¹ • (Yk * P_X * Ykᵀ)
  let B : Matrix (Fin (p' k)) (Fin (p' k)) ℝ := (p' k : ℝ)⁻¹ • (Yk * (1 - P_X) * Ykᵀ)
  have hG₁ : (Yk * P_X * Ykᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_orthProjMat hXk_pd).1.mul_mul_conjTranspose_same Yk
  have hG₂ : (Yk * (1 - P_X) * Ykᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_orthProjMat hXk_pd).2.mul_mul_conjTranspose_same Yk
  have hp_inv_nn : (0 : ℝ) ≤ (p' k : ℝ)⁻¹ := inv_nonneg.mpr (p' k).cast_nonneg
  have hA : A.PosSemidef := hG₁.smul hp_inv_nn
  have hB : B.PosSemidef := hG₂.smul hp_inv_nn
  have hAB_eq : A + B = (p' k : ℝ)⁻¹ • (Yk * Ykᵀ) := by
    dsimp [A, B, P_X]
    rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hAB_pd : (A + B).PosDef :=
    hAB_eq ▸ hYk_pd.smul (inv_pos.mpr (Nat.cast_pos.mpr (sd.hp_pos k)))
  have h_spec_eq := resolventTransform_tildeCorr_eq_jacobiGramMatrix hXk_pd hYk_pd hu hre.ne'
  dsimp only at h_spec_eq
  simp only [← orthProjMat_def Xk] at h_spec_eq
  have h_reg_eq := jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix
    (p := p' k) hδ_pos hz.ne' hG₁ hG₂
  have h_diff := norm_resolventTransform_jacobiGramMatrix_sub_jacobiRegMatrix_le
    hA hB hAB_pd hδ_pos hz.ne'
  have h_tr_nn : 0 ≤ (p' k : ℝ)⁻¹ * (δ • ((p' k : ℝ)⁻¹ • (Yk * Ykᵀ) + δ • 1)⁻¹).trace := by
    have hM_pd : ((p' k : ℝ)⁻¹ • (Yk * Ykᵀ) + δ • 1).PosDef :=
      (hYk_pd.smul (inv_pos.mpr (Nat.cast_pos.mpr (sd.hp_pos k)))).add_posSemidef
        (Matrix.PosDef.one.smul hδ_pos).posSemidef
    exact mul_nonneg hp_inv_nn (hM_pd.inv.posSemidef.smul hδ_pos.le).trace_nonneg
  have hk_diff :
      dist (resolventTransform ((sampleBlockCorrSpectralMeasure Xk Yk : ProbabilityMeasure ℝ) :
          Measure ℝ) u)
        ((u - 1) * jacobiRegGramStieltjes (p' k) δ z (Yk * P_X * Ykᵀ)
          (Yk * (1 - P_X) * Ykᵀ)) < η / 3 := by
    rw [sampleBlockCorrSpectralMeasure_eq_of_pos hpq, dist_eq_norm]
    rw [h_spec_eq, h_reg_eq, ← mul_sub, norm_mul]
    have h_le1 : ‖u - 1‖ * ‖resolventTransform ((jacobiGramMatrix A B).spectralMeasure
          (isHermitian_jacobiGramMatrix hA hB) : Measure ℝ) z -
        resolventTransform ((jacobiRegMatrix δ A B).spectralMeasure
          (isHermitian_jacobiRegMatrix hA hB hδ_pos) : Measure ℝ) z‖ ≤
        R * ((p' k : ℝ)⁻¹ * (δ • ((p' k : ℝ)⁻¹ • (Yk * Ykᵀ) + δ • 1)⁻¹).trace) := by
      refine (mul_le_mul_of_nonneg_left h_diff (norm_nonneg _)).trans_eq ?_
      rw [hAB_eq]; dsimp [R]; ring
    have h_le2 :
        R * ((p' k : ℝ)⁻¹ * (δ • ((p' k : ℝ)⁻¹ • (Yk * Ykᵀ) + δ • 1)⁻¹).trace) ≤
          (R + 1) * ((p' k : ℝ)⁻¹ * (δ • ((p' k : ℝ)⁻¹ • (Yk * Ykᵀ) + δ • 1)⁻¹).trace) :=
      mul_le_mul_of_nonneg_right (by linarith) h_tr_nn
    exact (h_le1.trans h_le2).trans_lt hk2
  calc
    dist (resolventTransform ((sampleBlockCorrSpectralMeasure Xk Yk : ProbabilityMeasure ℝ) :
          Measure ℝ) u)
        (resolventTransform (shiftedKestenMcKayMeasure c) u)
        ≤ dist (resolventTransform ((sampleBlockCorrSpectralMeasure Xk Yk : ProbabilityMeasure ℝ) :
              Measure ℝ) u)
            ((u - 1) * jacobiRegGramStieltjes (p' k) δ z (Yk * P_X * Ykᵀ)
              (Yk * (1 - P_X) * Ykᵀ)) +
          dist ((u - 1) * jacobiRegGramStieltjes (p' k) δ z (Yk * P_X * Ykᵀ)
              (Yk * (1 - P_X) * Ykᵀ))
            ((u - 1) * regJacobiStieltjes c δ z) +
          dist ((u - 1) * regJacobiStieltjes c δ z)
            (resolventTransform (shiftedKestenMcKayMeasure c) u) :=
      (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
    _ < η / 3 + η / 3 + η / 3 := add_lt_add (add_lt_add hk_diff hk1) h_est1
    _ = η := by ring

private lemma ae_tendsto_resolventTransform_of_re_ne_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {p : ℕ → ℕ} (sd : ShiftedScheduleData c p) {u : ℂ} (hu : 0 < u.im) (hre : u.re ≠ 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦
        resolventTransform
          ((sampleBlockCorrSpectralMeasure
            (upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))
            (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1)) :
            ProbabilityMeasure ℝ) : Measure ℝ) u)
      atTop (𝓝 (resolventTransform (shiftedKestenMcKayMeasure c) u)) := by
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · let u' : ℂ := 2 - starRingEnd ℂ u
    have hu' : 0 < u'.im := by simpa [u'] using hu
    have hre' : 1 < u'.re := by simp [u']; linarith
    have hu_sub : u - 1 = -starRingEnd ℂ (u' - 1) := by
      apply Complex.ext <;> simp [u']; ring
    have hz_conj : (u - 1) ^ 2 = starRingEnd ℂ ((u' - 1) ^ 2) := by
      rw [hu_sub, neg_sq, map_pow]
    have hkm_conj : -starRingEnd ℂ (resolventTransform (shiftedKestenMcKayMeasure c) u') =
        resolventTransform (shiftedKestenMcKayMeasure c) u := by
      have ht1 := ((continuous_neg.comp Complex.continuous_conj).continuousAt.tendsto).comp
        (tendsto_regJacobiStieltjes_mul_nhdsGT_zero hc0 hc1 hu' hre'.ne')
      have ht2 := tendsto_regJacobiStieltjes_mul_nhdsGT_zero hc0 hc1 hu hre
      have heq_fn :
          (fun δ : ℝ ↦ -starRingEnd ℂ ((u' - 1) * regJacobiStieltjes c δ ((u' - 1) ^ 2))) =
            fun δ : ℝ ↦ (u - 1) * regJacobiStieltjes c δ ((u - 1) ^ 2) := by
        ext δ
        rw [map_mul, ← neg_mul, ← hu_sub, hz_conj, regJacobiStieltjes_conj]
      exact tendsto_nhds_unique (by simpa only [Function.comp_def, heq_fn] using ht1) ht2
    have hpos := ae_posDef_shifted_blocks hXY sd
    have h_u' := ae_tendsto_resolventTransform_of_one_lt_re hXY hc0 hc1 sd hu' hre'
    filter_upwards [hpos, h_u'] with ω hω_pd hω_u'
    have hconj_lim := ((continuous_neg.comp Complex.continuous_conj).continuousAt.tendsto).comp
      hω_u'
    dsimp only [Function.comp_def] at hconj_lim
    rw [hkm_conj] at hconj_lim
    refine hconj_lim.congr fun k ↦ ?_
    let p'k := p (k + sd.N₀)
    let ν'k := (k + sd.N₀) - 1
    have _ : Nonempty (Fin p'k) := ⟨⟨0, sd.hp_pos k⟩⟩
    have _ : Nonempty (Fin p'k ⊕ Fin p'k) := ⟨Sum.inl ⟨0, sd.hp_pos k⟩⟩
    have hpq : 0 < p'k + p'k := Nat.add_pos_left (sd.hp_pos k) _
    let Xk := upperLeftSubmatrix (X ω) p'k ν'k
    let Yk := upperLeftSubmatrix (Y ω) p'k ν'k
    have hXk_pd : (Xk * Xkᵀ).PosDef := (hω_pd k).1
    have hYk_pd : (Yk * Ykᵀ).PosDef := (hω_pd k).2
    have h1 := resolventTransform_tildeCorr_eq_jacobiGramMatrix hXk_pd hYk_pd hu hre
    have h2 := resolventTransform_tildeCorr_eq_jacobiGramMatrix hXk_pd hYk_pd hu' hre'.ne'
    rw [sampleBlockCorrSpectralMeasure_eq_of_pos hpq]
    change -starRingEnd ℂ (resolventTransform ((tildeCorr Xk Yk).spectralMeasure
        (isHermitian_tildeCorr Xk Yk) : Measure ℝ) u') =
      resolventTransform ((tildeCorr Xk Yk).spectralMeasure
        (isHermitian_tildeCorr Xk Yk) : Measure ℝ) u
    rw [h1, h2, map_mul, ← neg_mul, ← hu_sub, hz_conj, Measure.resolventTransform_conj]
  · exact ae_tendsto_resolventTransform_of_one_lt_re hXY hc0 hc1 sd hu hgt

private lemma dense_halfplane_ne_one_re :
    let D : Set ℂ := Set.range fun q : {q : ℚ × ℚ // q.1 ≠ 1 ∧ 0 < q.2} ↦
      (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I
    {z : ℂ | 0 < z.im} ⊆ closure D := by
  intro D z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε z.im
  have hδ : 0 < δ := lt_min hε hz
  obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn (show z.re < z.re + δ / 4 by linarith)
  obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn (show z.re + δ / 4 < z.re + δ / 2 by linarith)
  have hr_ne : r₁ ≠ 1 ∨ r₂ ≠ 1 := by
    by_contra h
    push Not at h
    have h1 : (r₁ : ℝ) = (r₂ : ℝ) := by rw [h.1, h.2]
    linarith
  obtain ⟨r, hr_ne1, hr_re⟩ : ∃ r : ℚ, r ≠ 1 ∧ |((r : ℝ) - z.re)| < δ / 2 := by
    rcases hr_ne with h1 | h2
    · exact ⟨r₁, h1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨r₂, h2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨s, hsa, hsb⟩ := exists_rat_btwn (show z.im < z.im + δ / 2 by linarith)
  have hs_pos : (0 : ℚ) < s := by exact_mod_cast (hz.trans hsa)
  refine ⟨(r : ℂ) + (s : ℂ) * Complex.I, ⟨⟨(r, s), hr_ne1, hs_pos⟩, rfl⟩, ?_⟩
  rw [dist_comm, Complex.dist_eq]
  have hbd : ‖((r : ℂ) + (s : ℂ) * Complex.I) - z‖ ≤
      |(((r : ℂ) + (s : ℂ) * Complex.I) - z).re| +
        |(((r : ℂ) + (s : ℂ) * Complex.I) - z).im| := by
    let w : ℂ := ((r : ℂ) + (s : ℂ) * Complex.I) - z
    change ‖w‖ ≤ |w.re| + |w.im|
    nth_rewrite 1 [← Complex.re_add_im w]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have him : |(((r : ℂ) + (s : ℂ) * Complex.I) - z).im| < δ / 2 := by
    simpa [abs_lt] using ⟨by linarith, by linarith⟩
  have hre_abs : |(((r : ℂ) + (s : ℂ) * Complex.I) - z).re| < δ / 2 := by
    simpa using hr_re
  exact hbd.trans_lt (by linarith [min_le_left ε z.im])

end ResolventConvergence

/-! ### Part 4: Main limiting spectral distribution theorems and conjecture proof -/

section MainResults

/-- At `c = 1`, `shiftedKestenMcKayProbMeasure 1` equals `shiftedArcsineProbMeasure`. -/
@[simp]
theorem shiftedKestenMcKayProbMeasure_one :
    shiftedKestenMcKayProbMeasure 1 zero_lt_one le_rfl = shiftedArcsineProbMeasure :=
  ProbabilityMeasure.toMeasure_injective (by simp)

/-- **General Kesten–McKay limiting spectral distribution theorem** (`LSD_blockCov.tex` §1.2,
extended to `c ∈ (0, 1]`): for independent infinite standard normal arrays `X, Y` and dimension
schedule `(2 * p n : ℝ) / n → c ∈ (0, 1]`, the empirical spectral measure of `tildeCorr`
converges almost surely weakly to `shiftedKestenMcKayProbMeasure c`. -/
theorem tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          sampleBlockCorrSpectralMeasure
            (upperLeftSubmatrix (X ω) (p n) (n - 1))
            (upperLeftSubmatrix (Y ω) (p n) (n - 1)))
        atTop (𝓝 (shiftedKestenMcKayProbMeasure c hc0 hc1)) := by
  let sd := Classical.choice (exists_shiftedScheduleData hc0 hc1 hp)
  let D : Set ℂ := Set.range fun q : {q : ℚ × ℚ // q.1 ≠ 1 ∧ 0 < q.2} ↦
    (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I
  have hDc : D.Countable := Set.countable_range _
  have hD : {z : ℂ | 0 < z.im} ⊆ closure D := dense_halfplane_ne_one_re
  have hae_D : ∀ u ∈ D, ∀ᵐ ω ∂P,
      Tendsto
        (fun k : ℕ ↦
          resolventTransform
            ((sampleBlockCorrSpectralMeasure
              (upperLeftSubmatrix (X ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1))
              (upperLeftSubmatrix (Y ω) (p (k + sd.N₀)) ((k + sd.N₀) - 1)) :
              ProbabilityMeasure ℝ) : Measure ℝ) u)
        atTop (𝓝 (resolventTransform
          ((shiftedKestenMcKayProbMeasure c hc0 hc1 : ProbabilityMeasure ℝ) : Measure ℝ) u)) := by
    rintro u ⟨⟨⟨r, s⟩, hr1, hs0⟩, rfl⟩
    have hu_im : 0 < ((r : ℂ) + (s : ℂ) * Complex.I).im := by simpa using hs0
    have hu_re : ((r : ℂ) + (s : ℂ) * Complex.I).re ≠ 1 := by
      simpa using (show (r : ℝ) ≠ 1 from by exact_mod_cast hr1)
    simpa [coe_shiftedKestenMcKayProbMeasure] using
      ae_tendsto_resolventTransform_of_re_ne_one hXY hc0 hc1 sd hu_im hu_re
  have h_shift := ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform_of_subset_closure
    hDc hD hae_D
  exact h_shift.mono fun ω hω ↦ (tendsto_add_atTop_iff_nat sd.N₀).mp hω

/-- **Theorem 1 (Shifted Arcsine Law)** (`LSD_blockCov.tex` Theorem 1, lines 147–159):
for independent infinite standard normal arrays `X, Y` and `(2 * p n : ℝ) / n → 1`, the
empirical spectral measure of `\tilde{Σ}_n \tilde{Σ}_{n,0}⁻¹` converges almost surely weakly to
the shifted arcsine law on `[0, 2]`. -/
theorem tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedArcsine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          sampleBlockCorrSpectralMeasure
            (upperLeftSubmatrix (X ω) (p n) (n - 1))
            (upperLeftSubmatrix (Y ω) (p n) (n - 1)))
        atTop (𝓝 shiftedArcsineProbMeasure) := by
  simpa only [shiftedKestenMcKayProbMeasure_one] using
    tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay hXY zero_lt_one le_rfl hp

/-- Almost-sure weak convergence of the complex `eigenvalueMeasure` of
`\tilde{Σ}_n \tilde{Σ}_{n,0}⁻¹` to `shiftedKestenMcKayProbMeasure c` pushed forward to `ℂ`. -/
theorem tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedKestenMcKay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
    (hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          let Xn := upperLeftSubmatrix (X ω) (p n) (n - 1)
          let Yn := upperLeftSubmatrix (Y ω) (p n) (n - 1)
          ((tildeSigma Xn Yn * (tildeSigmaZero Xn Yn)⁻¹).map Complex.ofReal).eigenvalueMeasure)
        atTop (𝓝 ((shiftedKestenMcKayProbMeasure c hc0 hc1).map Complex.ofReal)) := by
  let sd := Classical.choice (exists_shiftedScheduleData hc0 hc1 hp)
  have hpos := ae_posDef_shifted_blocks hXY sd
  have hspec := tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay hXY hc0 hc1 hp
  filter_upwards [hpos, hspec] with ω hω_pd hω_spec
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω_spec
    Complex.continuous_ofReal
  refine hmap.congr' ?_
  filter_upwards [eventually_ge_atTop sd.N₀] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpd := hω_pd k
  have hp_pos : 0 < p (k + sd.N₀) := sd.hp_pos k
  have hpq : 0 < p (k + sd.N₀) + p (k + sd.N₀) := Nat.add_pos_left hp_pos _
  exact map_ofReal_sampleBlockCorrSpectralMeasure_eq_eigenvalueMeasure hpq _ _ hpd.1 hpd.2

/-- Almost-sure weak convergence of the complex `eigenvalueMeasure` of
`\tilde{Σ}_n \tilde{Σ}_{n,0}⁻¹` to `shiftedArcsineProbMeasure` pushed forward to `ℂ` (`c = 1`). -/
theorem tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedArcsine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y)
    {p : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
    (hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          let Xn := upperLeftSubmatrix (X ω) (p n) (n - 1)
          let Yn := upperLeftSubmatrix (Y ω) (p n) (n - 1)
          ((tildeSigma Xn Yn * (tildeSigmaZero Xn Yn)⁻¹).map Complex.ofReal).eigenvalueMeasure)
        atTop (𝓝 (shiftedArcsineProbMeasure.map Complex.ofReal)) := by
  simpa only [shiftedKestenMcKayProbMeasure_one] using
    tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedKestenMcKay hXY zero_lt_one le_rfl hp

/-- **Proof of the Section 1.2 Conjecture** (`LSD_blockCov.tex` lines 162–164). -/
theorem generalRatioKestenMcKayConjecture_holds.{u} :
    generalRatioKestenMcKayConjecture.{u} := by
  rw [generalRatioKestenMcKayConjecture_def]
  intro Ω _ P _ X Y hXY c hc0 hc1 p hp
  exact tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay hXY hc0 hc1.le hp

/-- **Canonical non-vacuous realization** of Theorem 1 on `(CanonicalGaussianPairSpace,
canonicalGaussianPairMeasure)` along the explicit dimension schedule `p n = n / 2 - 1`. -/
theorem mainTheorem_canonical_witness :
    let p : ℕ → ℕ := fun n ↦ n / 2 - 1
    (∀ n ≥ 4, 2 * p n + 1 < n) ∧
      (∀ n ≥ 4, (2 * p n : ℝ) / n < 1) ∧
      (∀ᵐ ω ∂canonicalGaussianPairMeasure,
        Tendsto
          (fun n : ℕ ↦
            sampleBlockCorrSpectralMeasure
              (upperLeftSubmatrix (canonicalLeftArray ω) (p n) (n - 1))
              (upperLeftSubmatrix (canonicalRightArray ω) (p n) (n - 1)))
          atTop (𝓝 shiftedArcsineProbMeasure)) := by
  have hw := t_fisher_witness
  exact ⟨hw.1, hw.2.1, tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedArcsine
    isTwoIndepStandardGaussianArrays_canonical hw.2.2.1⟩

/-- **Canonical non-vacuous realization** of the complex `eigenvalueMeasure` arcsine limit on
`(CanonicalGaussianPairSpace, canonicalGaussianPairMeasure)` along `p n = max 1 (n / 2 - 1)`. -/
theorem mainTheorem_eigenvalueMeasure_canonical_witness :
    let p : ℕ → ℕ := fun n ↦ max 1 (n / 2 - 1)
    let _ : ∀ n, Nonempty (Fin (p n)) := fun n ↦
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (n / 2 - 1))⟩⟩
    (∀ n, Nonempty (Fin (p n))) ∧
      (∀ n ≥ 4, 2 * p n + 1 < n) ∧
      (∀ n ≥ 4, (2 * p n : ℝ) / n < 1) ∧
      (∀ᵐ ω ∂canonicalGaussianPairMeasure,
        Tendsto
          (fun n : ℕ ↦
            let Xn := upperLeftSubmatrix (canonicalLeftArray ω) (p n) (n - 1)
            let Yn := upperLeftSubmatrix (canonicalRightArray ω) (p n) (n - 1)
            ((tildeSigma Xn Yn * (tildeSigmaZero Xn Yn)⁻¹).map Complex.ofReal).eigenvalueMeasure)
          atTop (𝓝 (shiftedArcsineProbMeasure.map Complex.ofReal))) := by
  intro p inst_ne
  have hw := t_fisher_witness
  have hp_eq (n : ℕ) (hn : 4 ≤ n) : p n = n / 2 - 1 := by dsimp [p]; omega
  have hp_tend : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 1) := by
    refine hw.2.2.1.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    rw [hp_eq n hn]
  exact ⟨inst_ne,
    fun n hn ↦ by rw [hp_eq n hn]; exact hw.1 n hn,
    fun n hn ↦ by rw [hp_eq n hn]; exact hw.2.1 n hn,
    tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedArcsine
      isTwoIndepStandardGaussianArrays_canonical hp_tend⟩

/-- **Canonical non-vacuous realization** of the general Kesten–McKay limit (`c = 1 / 2`) on
`(CanonicalGaussianPairSpace, canonicalGaussianPairMeasure)` along `p n = n / 4`. -/
theorem kestenMcKay_canonical_witness :
    let p : ℕ → ℕ := fun n ↦ n / 4
    (∀ n ≥ 1, 2 * p n < n) ∧
      Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ᵐ ω ∂canonicalGaussianPairMeasure,
        Tendsto
          (fun n : ℕ ↦
            sampleBlockCorrSpectralMeasure
              (upperLeftSubmatrix (canonicalLeftArray ω) (p n) (n - 1))
              (upperLeftSubmatrix (canonicalRightArray ω) (p n) (n - 1)))
          atTop (𝓝 (shiftedKestenMcKayProbMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  intro p
  have hdim : ∀ n ≥ 1, 2 * p n < n := fun n hn ↦ by dsimp [p]; omega
  have hp_tend : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlow : ∀ᶠ n : ℕ in atTop, 1 / 2 - (3 / 2 : ℝ) * (n : ℝ)⁻¹ ≤ (2 * p n : ℝ) / n := by
      filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnat : n - 3 ≤ 4 * p n := by dsimp [p]; omega
      have hreal : (n : ℝ) - 3 ≤ 4 * (p n : ℝ) := by
        have h1 : ((n - 3 : ℕ) : ℝ) ≤ ((4 * p n : ℕ) : ℝ) := by exact_mod_cast hnat
        have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        push_cast at h1 ⊢
        linarith
      rw [le_div_iff₀ hn_pos]
      calc (1 / 2 - (3 / 2 : ℝ) * (n : ℝ)⁻¹) * n
          = ((n : ℝ) - 3) / 2 := by field_simp [hn_pos.ne']
        _ ≤ 2 * (p n : ℝ) := by linarith
    have hhigh : ∀ᶠ n : ℕ in atTop, (2 * p n : ℝ) / n ≤ 1 / 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnat : 4 * p n ≤ n := by dsimp [p]; omega
      have hreal : 4 * (p n : ℝ) ≤ n := by exact_mod_cast hnat
      rw [div_le_iff₀ hn_pos]
      linarith
    have hlow_lim :
        Tendsto (fun n : ℕ ↦ 1 / 2 - (3 / 2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hinv : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow hhigh
  exact ⟨hdim, hp_tend, tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay
    isTwoIndepStandardGaussianArrays_canonical (by norm_num) (by norm_num) hp_tend⟩

end MainResults

end Papers.arxiv_2201_07621

end
