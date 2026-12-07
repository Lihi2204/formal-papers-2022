module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.Scheffe
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Univariate Hypergeometric Central Limit Theorem

This module proves, under standard Lean axioms, the univariate hypergeometric central limit
theorem with explicit asymptotic variance `α * (1 - α) * q * (1 - q)`:

1. **Exact binomial-ratio factorization** (`hypergeometric_int_eq_binomial_ratio`): for
   `1 ≤ N`, `0 < K < N`, `0 < n < N`, and `q₀ = K / N ∈ (0, 1)`, the integer-embedded
   hypergeometric point mass at `k : ℤ` factors as
   `P(Hyp(N, K, n) = k) = P(Bin(n, q₀) = k) * P(Bin(N - n, q₀) = K - k) / P(Bin(N, q₀) = K)`.
2. **Univariate hypergeometric CLT** (`tendstoInDistribution_hypergeometric_real`): when
   `N_r → ∞`, `n_r / N_r → α ∈ (0, 1)`, and `K_r / N_r → q ∈ (0, 1)`, the standardized
   hypergeometric laws `(k - n_r * (K_r / N_r)) / √N_r` converge in distribution to
   `gaussianReal 0 ⟨α * (1 - α) * q * (1 - q), _⟩`, established via Petrov's quantitative
   binomial local limit theorem, Scheffé's theorem on histogram densities, and a cumulative
   distribution function sandwich.

## Main declarations

* `Papers.arxiv_2210_01516.hypergeometric_int_eq_binomial_ratio`: exact factorization of
  hypergeometric point masses into a ratio of three binomial point masses on `ℤ`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_hypergeometric_real`: univariate
  hypergeometric central limit theorem in `TendstoInDistribution` form.
* `Papers.arxiv_2210_01516.tendsto_probabilityMeasure_map_hypergeometric_real`: convergence in
  `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_of_hasLaw_hypergeometric`: univariate
  hypergeometric central limit theorem for random variables with `HasLaw`.

## Source correspondence

In `arXiv.tex` (`arXiv:2210.01516v2`):
* Appendix Section A (`\label{lem1}`, line 670): univariate hypergeometric central limit theorem
  (`d = 2` base case of Lemma 8, cited from `[Th. 2.1, Lahiri2007]`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2210_01516

/-! ### 1. Exact Binomial-Ratio Factorization of Hypergeometric Point Masses -/

private lemma choose_mul_choose_symm {N K n k : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    (hk_n : k ≤ n) (hk_K : k ≤ K) (hnk : n - k ≤ N - K) :
    N.choose n * (n.choose k * (N - n).choose (K - k)) =
      N.choose K * (K.choose k * (N - K).choose (n - k)) := by
  have hKk : K - k ≤ N - n := by omega
  set D : ℕ :=
    k.factorial * (n - k).factorial * (K - k).factorial * ((N - n) - (K - k)).factorial
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < D) ?_
  have h5 := Nat.choose_mul_factorial_mul_factorial hnk
  rw [show (N - K) - (n - k) = (N - n) - (K - k) by omega] at h5
  calc
    N.choose n * (n.choose k * (N - n).choose (K - k)) * D
      = N.choose n * (n.choose k * k.factorial * (n - k).factorial) *
          ((N - n).choose (K - k) * (K - k).factorial * ((N - n) - (K - k)).factorial) := by
        dsimp only [D]; ring
    _ = N.choose n * n.factorial * (N - n).factorial := by
        rw [Nat.choose_mul_factorial_mul_factorial hk_n,
          Nat.choose_mul_factorial_mul_factorial hKk]
    _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hn
    _ = N.choose K * K.factorial * (N - K).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hK).symm
    _ = N.choose K * (K.choose k * k.factorial * (K - k).factorial) *
          ((N - K).choose (n - k) * (n - k).factorial * ((N - n) - (K - k)).factorial) := by
        rw [Nat.choose_mul_factorial_mul_factorial hk_K, h5]
    _ = N.choose K * (K.choose k * (N - K).choose (n - k)) * D := by dsimp only [D]; ring

private lemma map_intOfNat_real_singleton (μ : Measure ℕ) (k : ℤ) :
    (μ.map Int.ofNat).real {k} = if 0 ≤ k then μ.real {k.toNat} else 0 := by
  rw [Measure.real_def, Measure.map_apply measurable_from_top (measurableSet_singleton k)]
  split_ifs with hk
  · rw [show Int.ofNat ⁻¹' ({k} : Set ℤ) = {k.toNat} by
        ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.ofNat_eq_natCast]; omega,
      Measure.real_def]
  · rw [show Int.ofNat ⁻¹' ({k} : Set ℤ) = ∅ by
        ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, Int.ofNat_eq_natCast]; omega,
      measure_empty, ENNReal.toReal_zero]

/-- Exact binomial-ratio factorization of the integer-embedded hypergeometric point mass
function: for `1 ≤ N`, `0 < K < N`, `n < N`, and `q₀ = K / N ∈ (0, 1)`,
`P(Hyp(N, K, n) = k) = P(Bin(n, q₀) = k) * P(Bin(N - n, q₀) = K - k) / P(Bin(N, q₀) = K)`
for every `k : ℤ`. -/
theorem hypergeometric_int_eq_binomial_ratio {N K n : ℕ} (hN : 1 ≤ N)
    (hK_pos : 0 < K) (hK_lt : K < N) (hn_lt : n < N) (k : ℤ) :
    let q₀ : unitInterval :=
      ⟨(K : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg N),
        div_le_one_of_le₀ (by exact_mod_cast hK_lt.le) (Nat.cast_nonneg N)⟩
    ((hypergeometricMeasure N K n).map Int.ofNat).real {k} =
      ((Bin(n, q₀)).map Int.ofNat).real {k} *
        ((Bin(N - n, q₀)).map Int.ofNat).real {(K : ℤ) - k} / (Bin(N, q₀)).real {K} := by
  intro q₀
  rw [map_intOfNat_real_singleton, map_intOfNat_real_singleton]
  by_cases hk0 : 0 ≤ k
  · split_ifs
    set m : ℕ := k.toNat
    rw [← Int.toNat_of_nonneg hk0]
    by_cases hmK : m ≤ K
    · rw [map_intOfNat_real_singleton,
        ite_eq_left_iff.mpr fun nh ↦ absurd (by omega : (0 : ℤ) ≤ K - m) nh,
        show ((K : ℤ) - (m : ℤ)).toNat = K - m by omega]
      by_cases hmn : m ≤ n
      · by_cases hnk : n - m ≤ N - K
        · rw [hypergeometricMeasure_real_singleton hK_lt.le m,
            ite_eq_left_iff.mpr fun nh ↦ absurd hmn nh,
            binomial_real_singleton, binomial_real_singleton, binomial_real_singleton]
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hq_pos : 0 < (q₀ : ℝ) := div_pos (Nat.cast_pos.mpr hK_pos) hN_pos
          have h1q_pos : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr <| by
            change (K : ℝ) / (N : ℝ) < 1; rw [div_lt_one hN_pos]; exact_mod_cast hK_lt
          have hNK_pos : (0 : ℝ) < (N.choose K : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos hK_lt.le)
          have hNn_pos : (0 : ℝ) < (N.choose n : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos hn_lt.le)
          have hchoose : (N.choose K : ℝ) * ((K.choose m : ℝ) * ((N - K).choose (n - m) : ℝ)) =
              (N.choose n : ℝ) * ((n.choose m : ℝ) * ((N - n).choose (K - m) : ℝ)) := by
            exact_mod_cast (choose_mul_choose_symm hK_lt.le hn_lt.le hmn hmK hnk).symm
          rw [div_eq_div_iff hNn_pos.ne' (by positivity),
            show (q₀ : ℝ) ^ K = (q₀ : ℝ) ^ m * (q₀ : ℝ) ^ (K - m) by
              rw [← pow_add, Nat.add_sub_of_le hmK],
            show (1 - (q₀ : ℝ)) ^ (N - K) =
              (1 - (q₀ : ℝ)) ^ (n - m) * (1 - (q₀ : ℝ)) ^ ((N - n) - (K - m)) by
              rw [← pow_add, show (n - m) + ((N - n) - (K - m)) = N - K by omega]]
          linear_combination ((q₀ : ℝ) ^ m * (q₀ : ℝ) ^ (K - m) *
            ((1 - (q₀ : ℝ)) ^ (n - m) * (1 - (q₀ : ℝ)) ^ ((N - n) - (K - m)))) * hchoose
        · rw [hypergeometricMeasure_real_singleton hK_lt.le m,
            ite_eq_left_iff.mpr fun nh ↦ absurd hmn nh,
            binomial_real_singleton (N - n) (K - m),
            Nat.choose_eq_zero_of_lt (by omega : N - K < n - m),
            Nat.choose_eq_zero_of_lt (by omega : N - n < K - m)]
          simp
      · rw [hypergeometricMeasure_real_singleton hK_lt.le m,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
          binomial_real_singleton n m, Nat.choose_eq_zero_of_lt (by omega : n < m)]
        simp
    · rw [map_intOfNat_real_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (0 : ℤ) ≤ K - m),
        hypergeometricMeasure_real_singleton hK_lt.le m,
        Nat.choose_eq_zero_of_lt (by omega : K < m)]
      simp
  · split_ifs; simp

/-! ### 2. Histogram Density and CDF Sandwich -/

private def hypTile (N K n k : ℕ) : Set ℝ :=
  Set.Ico (((k : ℝ) - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ))
    (((k : ℝ) + 1 - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ))

private def hypHistDensity (N K n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (N : ℝ) *
    ((hypergeometricMeasure N K n).map Int.ofNat).real
      {⌊x * Real.sqrt (N : ℝ) + (n : ℝ) * ((K : ℝ) / (N : ℝ))⌋}

private lemma mem_hypTile_iff_floor_eq {N K n k : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    x ∈ hypTile N K n k ↔
      ⌊x * Real.sqrt (N : ℝ) + (n : ℝ) * ((K : ℝ) / (N : ℝ))⌋ = (k : ℤ) := by
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [hypTile, Set.mem_Ico, div_le_iff₀ hs_pos, lt_div_iff₀ hs_pos, Int.floor_eq_iff]
  push_cast; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma notMem_hypTile_of_floor_ne {N K n k : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hne : ⌊x * Real.sqrt (N : ℝ) + (n : ℝ) * ((K : ℝ) / (N : ℝ))⌋ ≠ (k : ℤ)) :
    x ∉ hypTile N K n k :=
  fun hx ↦ hne ((mem_hypTile_iff_floor_eq hN x).mp hx)

private lemma volume_hypTile {N K n k : ℕ} (hN : 1 ≤ N) :
    volume (hypTile N K n k) = ENNReal.ofReal (Real.sqrt (N : ℝ))⁻¹ := by
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [hypTile, Real.volume_Ico]; congr 1; field_simp [hs_pos.ne']; ring

private lemma hypHistDensity_eq_sum_indicator {N K n : ℕ} (hN : 1 ≤ N) (hK : K ≤ N) (x : ℝ) :
    hypHistDensity N K n x =
      ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt (N : ℝ) * (hypergeometricMeasure N K n).real {k}) *
          (hypTile N K n k).indicator (1 : ℝ → ℝ) x := by
  rw [hypHistDensity, map_intOfNat_real_singleton]
  set z : ℤ := ⌊x * Real.sqrt (N : ℝ) + (n : ℝ) * ((K : ℝ) / (N : ℝ))⌋
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hz nh]
    set k₀ : ℕ := z.toNat
    have hk₀ : (k₀ : ℤ) = z := Int.toNat_of_nonneg hz
    by_cases hk₀_le : k₀ ≤ n
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega) : k₀ ∈ _),
        Set.indicator_of_mem ((mem_hypTile_iff_floor_eq hN x).mpr hk₀.symm) _,
        Pi.one_apply, mul_one,
        Finset.sum_eq_zero fun k hk ↦ by
          have hne : z ≠ (k : ℤ) := by
            rw [← hk₀]; exact_mod_cast (Finset.mem_erase.mp hk).1.symm
          rw [Set.indicator_of_notMem (notMem_hypTile_of_floor_ne hN hne) _, mul_zero],
        add_zero]
    · rw [hypergeometricMeasure_real_singleton hK k₀,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk₀_le, mul_zero]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hne : z ≠ (k : ℤ) := by rw [← hk₀]; exact_mod_cast (by omega : k₀ ≠ k)
      rw [Set.indicator_of_notMem (notMem_hypTile_of_floor_ne hN hne) _, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, mul_zero]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    rw [Set.indicator_of_notMem (notMem_hypTile_of_floor_ne hN (by omega : z ≠ (k : ℤ))) _,
      mul_zero]

private lemma hypHistDensity_nonneg (N K n : ℕ) (x : ℝ) : 0 ≤ hypHistDensity N K n x :=
  mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg

private lemma integrable_hypTile_indicator (N K n k : ℕ) :
    Integrable ((hypTile N K n k).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const
    (hs := by rw [hypTile, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ico

private lemma integral_hypTile_indicator {N K n k : ℕ} (hN : 1 ≤ N) :
    ∫ x, (hypTile N K n k).indicator (1 : ℝ → ℝ) x ∂volume = (Real.sqrt (N : ℝ))⁻¹ := by
  rw [integral_indicator (by rw [hypTile]; exact measurableSet_Ico)]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Measure.real_def, volume_hypTile hN,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)), smul_eq_mul, mul_one]

private lemma integrable_hypHistDensity {N K n : ℕ} (hN : 1 ≤ N) (hK : K ≤ N) :
    Integrable (hypHistDensity N K n) volume := by
  rw [funext (hypHistDensity_eq_sum_indicator hN hK)]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_hypTile_indicator N K n k).const_mul _

private lemma sum_hypergeometricMeasure_real_singleton {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1), (hypergeometricMeasure N K n).real {k} = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [Measure.real_def, hypergeometricMeasure_singleton hK k],
    ← ENNReal.toReal_sum (fun k _ ↦ hypergeometricWeight_ne_top N K n k hn),
    sum_hypergeometricWeight hK hn, ENNReal.toReal_one]

private lemma integral_hypHistDensity {N K n : ℕ} (hN : 1 ≤ N) (hK : K ≤ N) (hn : n ≤ N) :
    ∫ x, hypHistDensity N K n x ∂volume = 1 := by
  have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rw [funext (hypHistDensity_eq_sum_indicator hN hK),
    integral_finsetSum _ fun k _ ↦ (integrable_hypTile_indicator N K n k).const_mul _]
  simp_rw [integral_const_mul, integral_hypTile_indicator hN, mul_comm (Real.sqrt (N : ℝ)),
    mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
  exact sum_hypergeometricMeasure_real_singleton hK hn

private def hypHistMeasure (N K n : ℕ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (hypHistDensity N K n x)

private lemma isProbabilityMeasure_hypHistMeasure {N K n : ℕ}
    (hN : 1 ≤ N) (hK : K ≤ N) (hn : n ≤ N) :
    IsProbabilityMeasure (hypHistMeasure N K n) :=
  isProbabilityMeasure_withDensity_ofReal (integrable_hypHistDensity hN hK)
    (ae_of_all _ (hypHistDensity_nonneg N K n)) (integral_hypHistDensity hN hK hn)

private lemma hypergeometricMeasure_real_set_eq_sum {N K n : ℕ} (hK : K ≤ N) (S : Set ℕ) :
    (hypergeometricMeasure N K n).real S =
      ∑ k ∈ Finset.range (n + 1),
        (hypergeometricMeasure N K n).real {k} * S.indicator (1 : ℕ → ℝ) k := by
  have hind : (hypergeometricMeasure N K n).real S =
      ∫ k, S.indicator (1 : ℕ → ℝ) k ∂hypergeometricMeasure N K n := by
    rw [integral_indicator MeasurableSpace.measurableSet_top]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, integral_hypergeometricMeasure (S.indicator (1 : ℕ → ℝ)) hK]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, hypergeometricMeasure_singleton hK k]

private lemma cdf_hypHistMeasure_eq_sum {N K n : ℕ} (hN : 1 ≤ N) (hK : K ≤ N) (hn : n ≤ N)
    (y : ℝ) :
    cdf (hypHistMeasure N K n) y =
      ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt (N : ℝ) * (hypergeometricMeasure N K n).real {k}) *
          ∫ z in Set.Iic y, (hypTile N K n k).indicator (1 : ℝ → ℝ) z ∂volume := by
  let _ : IsProbabilityMeasure _ := isProbabilityMeasure_hypHistMeasure hN hK hn
  have hint := integrable_hypHistDensity (n := n) hN hK
  have hnn : 0 ≤ᵐ[volume] hypHistDensity N K n := ae_of_all _ (hypHistDensity_nonneg N K n)
  rw [cdf_eq_real, Measure.real_def, hypHistMeasure, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (hnn.filter_mono ae_restrict_le),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun z _ ↦ hypHistDensity_nonneg N K n z),
    setIntegral_congr_fun measurableSet_Iic fun z _ ↦ hypHistDensity_eq_sum_indicator hN hK z,
    integral_finsetSum _
      fun k _ ↦ ((integrable_hypTile_indicator N K n k).const_mul _).integrableOn]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma cdf_hypHistMeasure_le_cdf_map {N K n : ℕ} (hN : 1 ≤ N) (hK : K ≤ N) (hn : n ≤ N)
    (x : ℝ) :
    cdf (hypHistMeasure N K n) x ≤
      cdf ((hypergeometricMeasure N K n).map
        (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ))) x := by
  let _ : IsProbabilityMeasure _ := isProbabilityMeasure_hypHistMeasure hN hK hn
  let _ : IsProbabilityMeasure _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set Z : ℕ → ℝ := fun k ↦ ((k : ℝ) - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ)
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [cdf_hypHistMeasure_eq_sum hN hK hn x,
    Measure.cdf_map _ Z (by fun_prop : Measurable Z).aemeasurable x,
    hypergeometricMeasure_real_set_eq_sum hK]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hw_nn : 0 ≤ (hypergeometricMeasure N K n).real {k} := measureReal_nonneg
  by_cases hk : Z k ≤ x
  · rw [Set.indicator_of_mem (hk : k ∈ Z ⁻¹' Set.Iic x), Pi.one_apply, mul_one]
    have hle := setIntegral_le_integral (integrable_hypTile_indicator N K n k)
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) (s := Set.Iic x)
    rw [integral_hypTile_indicator hN] at hle
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hs_pos.le hw_nn)).trans_eq
      (by field_simp [hs_pos.ne'])
  · rw [Set.indicator_of_notMem (hk : k ∉ Z ⁻¹' Set.Iic x), mul_zero]
    have hzero : ∀ z ∈ Set.Iic x, (hypTile N K n k).indicator (1 : ℝ → ℝ) z = 0 := fun z hz ↦
      Set.indicator_of_notMem (fun hm ↦ hk ((Set.mem_Ico.mp hm).1.trans hz)) 1
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

private lemma cdf_map_le_cdf_hypHistMeasure_add {N K n : ℕ}
    (hN : 1 ≤ N) (hK : K ≤ N) (hn : n ≤ N) (x : ℝ) :
    cdf ((hypergeometricMeasure N K n).map
      (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ))) x ≤
      cdf (hypHistMeasure N K n) (x + (Real.sqrt (N : ℝ))⁻¹) := by
  let _ : IsProbabilityMeasure _ := isProbabilityMeasure_hypHistMeasure hN hK hn
  let _ : IsProbabilityMeasure _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set Z : ℕ → ℝ := fun k ↦ ((k : ℝ) - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ)
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [Measure.cdf_map _ Z (by fun_prop : Measurable Z).aemeasurable x,
    hypergeometricMeasure_real_set_eq_sum hK,
    cdf_hypHistMeasure_eq_sum hN hK hn (x + (Real.sqrt (N : ℝ))⁻¹)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hw_nn : 0 ≤ (hypergeometricMeasure N K n).real {k} := measureReal_nonneg
  by_cases hk : Z k ≤ x
  · rw [Set.indicator_of_mem (hk : k ∈ Z ⁻¹' Set.Iic x), Pi.one_apply, mul_one]
    have hsub : hypTile N K n k ⊆ Set.Iic (x + (Real.sqrt (N : ℝ))⁻¹) := fun z hz ↦ by
      have htile_ub : ((k : ℝ) + 1 - (n : ℝ) * ((K : ℝ) / (N : ℝ))) / Real.sqrt (N : ℝ) =
          Z k + (Real.sqrt (N : ℝ))⁻¹ := by
        dsimp only [Z]; field_simp [hs_pos.ne']; ring
      rw [Set.mem_Iic]; linarith [(Set.mem_Ico.mp hz).2]
    have hint_eq : ∫ z in Set.Iic (x + (Real.sqrt (N : ℝ))⁻¹),
        (hypTile N K n k).indicator (1 : ℝ → ℝ) z ∂volume = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [← integral_indicator measurableSet_Iic, Set.indicator_indicator,
        Set.inter_eq_right.mpr hsub, integral_hypTile_indicator hN]
    rw [hint_eq]; exact le_of_eq (by field_simp [hs_pos.ne'])
  · rw [Set.indicator_of_notMem (hk : k ∉ Z ⁻¹' Set.Iic x), mul_zero]
    exact mul_nonneg (mul_nonneg hs_pos.le hw_nn)
      (setIntegral_nonneg measurableSet_Iic
        fun z _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)

/-! ### 3. Pointwise Density Convergence via Petrov's Binomial Local Limit Theorem -/

private lemma binomial_scaled_limit {N m : ℕ → ℕ} {q_seq : ℕ → unitInterval}
    {k : ℕ → ℤ} {β q y : ℝ}
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hm_pos : ∀ r, 1 ≤ m r)
    (hq0 : ∀ r, 0 < (q_seq r : ℝ)) (hq1 : ∀ r, (q_seq r : ℝ) < 1)
    (hβ_pos : 0 < β) (hq_mem : q ∈ Set.Ioo 0 1)
    (hm_lim : Tendsto (fun r ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 β))
    (hq_lim : Tendsto (fun r ↦ (q_seq r : ℝ)) atTop (𝓝 q))
    (hk_lim : Tendsto (fun r ↦ ((k r : ℝ) - (m r : ℝ) * (q_seq r : ℝ)) / Real.sqrt (N r : ℝ))
      atTop (𝓝 y)) :
    Tendsto (fun r ↦ Real.sqrt (N r : ℝ) * ((Bin(m r, q_seq r)).map Int.ofNat).real {k r})
      atTop
      (𝓝 ((1 / Real.sqrt (2 * Real.pi * (β * q * (1 - q)))) *
        Real.exp (-y ^ 2 / (2 * (β * q * (1 - q)))))) := by
  have ⟨hq_pos, h1q_pos⟩ : 0 < q ∧ 0 < 1 - q := ⟨hq_mem.1, sub_pos.mpr hq_mem.2⟩
  have hσ2_pos : 0 < β * q * (1 - q) := by positivity
  set s : ℕ → ℝ := fun r ↦ Real.sqrt (N r : ℝ)
  set v : ℕ → ℝ := fun r ↦ (m r : ℝ) * (q_seq r : ℝ) * (1 - (q_seq r : ℝ))
  set w : ℕ → ℝ := fun r ↦ ((m r : ℝ) / (N r : ℝ)) * (q_seq r : ℝ) * (1 - (q_seq r : ℝ))
  set G : ℕ → ℝ := fun r ↦
    (1 / Real.sqrt (2 * Real.pi * v r)) *
      Real.exp (-((k r : ℝ) - (m r : ℝ) * (q_seq r : ℝ)) ^ 2 / (2 * v r))
  have hs_tend : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hw_tend : Tendsto w atTop (𝓝 (β * q * (1 - q))) :=
    (hm_lim.mul hq_lim).mul (tendsto_const_nhds.sub hq_lim)
  have hN_ev : ∀ᶠ r in atTop, 1 ≤ N r :=
    (hN.eventually (Filter.eventually_ge_atTop (1 : ℝ))).mono fun _ hr ↦ Nat.one_le_cast.mp hr
  have hw_ev : ∀ᶠ r in atTop, (β * q * (1 - q)) / 2 ≤ w r :=
    hw_tend.eventually (Ici_mem_nhds (half_lt_self hσ2_pos))
  have hv_eq : ∀ r, 1 ≤ N r → v r = (s r) ^ 2 * w r := fun r hNr ↦ by
    have hN_pos : (0 : ℝ) < N r := Nat.cast_pos.mpr hNr
    dsimp only [v, s, w]; rw [Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
  have herr_tend :
      Tendsto (fun r ↦ s r * ((Bin(m r, q_seq r)).map Int.ofNat).real {k r} - s r * G r)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r ↦ 10000 / (s r * ((β * q * (1 - q)) / 2))) ?_ ?_
    · filter_upwards [hN_ev, hw_ev] with r hNr hwr
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs_pos : 0 < s r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNr)
      calc
        s r * |((Bin(m r, q_seq r)).map Int.ofNat).real {k r} - G r|
          ≤ s r * (10000 / v r) := mul_le_mul_of_nonneg_left
              (abs_map_intCast_binomial_real_singleton_sub_gaussian_le
                (hm_pos r) (hq0 r) (hq1 r) (k r)) hs_pos.le
        _ = 10000 / (s r * w r) := by
            rw [hv_eq r hNr]; field_simp [hs_pos.ne', (half_pos hσ2_pos).trans_le hwr |>.ne']
        _ ≤ 10000 / (s r * ((β * q * (1 - q)) / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hs_pos (half_pos hσ2_pos))
              (mul_le_mul_of_nonneg_left hwr hs_pos.le)
    · simpa only [div_zero] using
        tendsto_const_nhds.div_atTop (hs_tend.atTop_mul_const (half_pos hσ2_pos))
  have hsG_tend : Tendsto (fun r ↦ s r * G r) atTop
      (𝓝 ((1 / Real.sqrt (2 * Real.pi * (β * q * (1 - q)))) *
        Real.exp (-y ^ 2 / (2 * (β * q * (1 - q)))))) := by
    have hcongr : (fun r ↦ s r * G r) =ᶠ[atTop]
        (fun r ↦ (1 / Real.sqrt (2 * Real.pi * w r)) *
          Real.exp (-(((k r : ℝ) - (m r : ℝ) * (q_seq r : ℝ)) / s r) ^ 2 / (2 * w r))) := by
      filter_upwards [hN_ev] with r hNr
      have hN_pos : (0 : ℝ) < N r := Nat.cast_pos.mpr hNr
      have hs_pos : 0 < s r := Real.sqrt_pos.mpr hN_pos
      have hw_pos : 0 < w r := mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr (hm_pos r)) hN_pos)
        (hq0 r)) (sub_pos.mpr (hq1 r))
      rw [← mul_assoc,
        show s r * (1 / Real.sqrt (2 * Real.pi * v r)) = 1 / Real.sqrt (2 * Real.pi * w r) by
          rw [hv_eq r hNr,
            show 2 * Real.pi * ((s r) ^ 2 * w r) = (s r) ^ 2 * (2 * Real.pi * w r) by ring,
            Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq hs_pos.le]
          field_simp [hs_pos.ne', (Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos hw_pos)).ne'],
        show -((k r : ℝ) - (m r : ℝ) * (q_seq r : ℝ)) ^ 2 / (2 * v r) =
            -(((k r : ℝ) - (m r : ℝ) * (q_seq r : ℝ)) / s r) ^ 2 / (2 * w r) by
          rw [hv_eq r hNr, div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne', hw_pos.ne']]
    refine Tendsto.congr' hcongr.symm <|
      (tendsto_const_nhds.div
        ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hw_tend))
        (Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos hσ2_pos)).ne').mul
      ((Real.continuous_exp.tendsto _).comp
        (((hk_lim.pow 2).neg).div (tendsto_const_nhds.mul hw_tend) (by positivity)))
  simpa only [zero_add, sub_add_cancel] using herr_tend.add hsG_tend

private lemma gaussianPDFReal_ratio_eq {α q x : ℝ} (hα : α ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    let v₀ : ℝ≥0 := NNReal.mk (α * (1 - α) * q * (1 - q))
      (mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) hq.1.le)
        (sub_nonneg.mpr hq.2.le))
    let L₁ := (1 / Real.sqrt (2 * Real.pi * (α * q * (1 - q)))) *
      Real.exp (-x ^ 2 / (2 * (α * q * (1 - q))))
    let L₂ := (1 / Real.sqrt (2 * Real.pi * ((1 - α) * q * (1 - q)))) *
      Real.exp (-(-x) ^ 2 / (2 * ((1 - α) * q * (1 - q))))
    let L₃ := (1 / Real.sqrt (2 * Real.pi * (1 * q * (1 - q)))) *
      Real.exp (-0 ^ 2 / (2 * (1 * q * (1 - q))))
    L₁ * L₂ / L₃ = gaussianPDFReal 0 v₀ x := by
  intro v₀ L₁ L₂ L₃
  have ⟨hα_pos, h1α, hq_pos, h1q⟩ : 0 < α ∧ 0 < 1 - α ∧ 0 < q ∧ 0 < 1 - q :=
    ⟨hα.1, sub_pos.mpr hα.2, hq.1, sub_pos.mpr hq.2⟩
  have hA : 0 < α * q * (1 - q) := by positivity
  have hC : 0 < q * (1 - q) := by positivity
  have hV : 0 < (v₀ : ℝ) := by change 0 < α * (1 - α) * q * (1 - q); positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (α * q * (1 - q))) *
      Real.sqrt (2 * Real.pi * ((1 - α) * q * (1 - q))) =
      Real.sqrt (2 * Real.pi * (q * (1 - q))) * Real.sqrt (2 * Real.pi * (v₀ : ℝ)) := by
    rw [← Real.sqrt_mul (mul_nonneg Real.two_pi_pos.le hA.le),
      ← Real.sqrt_mul (mul_nonneg Real.two_pi_pos.le hC.le)]
    congr 1
    change (2 * Real.pi * (α * q * (1 - q))) * (2 * Real.pi * ((1 - α) * q * (1 - q))) =
      (2 * Real.pi * (q * (1 - q))) * (2 * Real.pi * (α * (1 - α) * q * (1 - q)))
    ring
  have hexp_sum : -x ^ 2 / (2 * (α * q * (1 - q))) + -(-x) ^ 2 / (2 * ((1 - α) * q * (1 - q))) =
      -(x - 0) ^ 2 / (2 * (v₀ : ℝ)) := by
    change -x ^ 2 / (2 * (α * q * (1 - q))) + -(-x) ^ 2 / (2 * ((1 - α) * q * (1 - q))) =
      -(x - 0) ^ 2 / (2 * (α * (1 - α) * q * (1 - q)))
    field_simp [hα_pos.ne', h1α.ne', hq_pos.ne', h1q.ne']; ring
  rw [gaussianPDFReal_def]
  dsimp only [L₁, L₂, L₃]
  rw [show (1 / Real.sqrt (2 * Real.pi * (1 * q * (1 - q)))) *
        Real.exp (-0 ^ 2 / (2 * (1 * q * (1 - q)))) =
      (Real.sqrt (2 * Real.pi * (q * (1 - q))))⁻¹ by simp,
    div_inv_eq_mul,
    show (1 / Real.sqrt (2 * Real.pi * (α * q * (1 - q)))) *
        Real.exp (-x ^ 2 / (2 * (α * q * (1 - q)))) *
        ((1 / Real.sqrt (2 * Real.pi * ((1 - α) * q * (1 - q)))) *
          Real.exp (-(-x) ^ 2 / (2 * ((1 - α) * q * (1 - q))))) *
        Real.sqrt (2 * Real.pi * (q * (1 - q))) =
      (Real.sqrt (2 * Real.pi * (q * (1 - q))) /
        (Real.sqrt (2 * Real.pi * (α * q * (1 - q))) *
          Real.sqrt (2 * Real.pi * ((1 - α) * q * (1 - q))))) *
        (Real.exp (-x ^ 2 / (2 * (α * q * (1 - q)))) *
          Real.exp (-(-x) ^ 2 / (2 * ((1 - α) * q * (1 - q))))) by ring,
    hsqrt, ← Real.exp_add, hexp_sum]
  field_simp [(Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos hC)).ne',
    (Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos hV)).ne']

private lemma tendsto_hypHistDensity {N K n : ℕ → ℕ} {α q : ℝ}
    (hN_pos : ∀ r, 1 ≤ N r) (hK_pos : ∀ r, 0 < K r) (hK_lt : ∀ r, K r < N r)
    (hn_pos : ∀ r, 0 < n r) (hn_lt : ∀ r, n r < N r)
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / (N r : ℝ)) atTop (𝓝 α))
    (hq : Tendsto (fun r ↦ (K r : ℝ) / (N r : ℝ)) atTop (𝓝 q)) (x : ℝ) :
    let v₀ : ℝ≥0 := NNReal.mk (α * (1 - α) * q * (1 - q))
      (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
        (sub_nonneg.mpr hq_mem.2.le))
    Tendsto (fun r ↦ hypHistDensity (N r) (K r) (n r) x) atTop (𝓝 (gaussianPDFReal 0 v₀ x)) := by
  intro v₀
  set q₀ : ℕ → unitInterval := fun r ↦
    ⟨(K r : ℝ) / (N r : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast (hK_lt r).le) (Nat.cast_nonneg _)⟩
  have hq0 : ∀ r, 0 < (q₀ r : ℝ) := fun r ↦
    div_pos (Nat.cast_pos.mpr (hK_pos r)) (Nat.cast_pos.mpr (hN_pos r))
  have hq1 : ∀ r, (q₀ r : ℝ) < 1 := fun r ↦ by
    change (K r : ℝ) / (N r : ℝ) < 1
    rw [div_lt_one (Nat.cast_pos.mpr (hN_pos r))]; exact_mod_cast hK_lt r
  set s : ℕ → ℝ := fun r ↦ Real.sqrt (N r : ℝ)
  set μ : ℕ → ℝ := fun r ↦ (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))
  set k : ℕ → ℤ := fun r ↦ ⌊x * s r + μ r⌋
  have hs_pos : ∀ r, 0 < s r := fun r ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN_pos r))
  have hsinv_tend : Tendsto (fun r ↦ (s r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hk_lim : Tendsto (fun r ↦ ((k r : ℝ) - (n r : ℝ) * (q₀ r : ℝ)) / s r) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun r ↦ x - (s r)⁻¹) (h := fun r ↦ x)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hsinv_tend)
      tendsto_const_nhds (fun r ↦ ?_) (fun r ↦ ?_)
    · rw [le_div_iff₀ (hs_pos r)]
      have : (x - (s r)⁻¹) * s r = x * s r - 1 := by field_simp [(hs_pos r).ne']
      linarith [Int.lt_floor_add_one (x * s r + μ r)]
    · rw [div_le_iff₀ (hs_pos r)]
      linarith [Int.floor_le (x * s r + μ r)]
  have hlim₁ := binomial_scaled_limit hN hn_pos hq0 hq1 hα_mem.1 hq_mem hα hq hk_lim
  have hm₂_lim : Tendsto (fun r ↦ ((N r - n r : ℕ) : ℝ) / (N r : ℝ)) atTop (𝓝 (1 - α)) := by
    refine (tendsto_const_nhds.sub hα).congr fun r ↦ ?_
    rw [Nat.cast_sub (hn_lt r).le]; field_simp [(Nat.cast_pos.mpr (hN_pos r)).ne']
  have hk₂_lim : Tendsto
      (fun r ↦ ((((K r : ℤ) - k r : ℤ) : ℝ) - ((N r - n r : ℕ) : ℝ) * (q₀ r : ℝ)) / s r)
      atTop (𝓝 (-x)) := by
    refine hk_lim.neg.congr fun r ↦ ?_
    have hN_ne : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
    dsimp only [q₀]; push_cast; rw [Nat.cast_sub (hn_lt r).le, ← neg_div]
    congr 1; field_simp [hN_ne]; ring
  have hlim₂ := binomial_scaled_limit hN (fun r ↦ Nat.sub_pos_of_lt (hn_lt r))
    hq0 hq1 (sub_pos.mpr hα_mem.2) hq_mem hm₂_lim hq hk₂_lim
  have hm₃_lim : Tendsto (fun r ↦ (N r : ℝ) / (N r : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun r ↦ (div_self (Nat.cast_pos.mpr (hN_pos r)).ne').symm
  have hk₃_lim : Tendsto
      (fun r ↦ ((((K r : ℤ) : ℝ) - (N r : ℝ) * (q₀ r : ℝ)) / s r)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun r ↦ by
      have hN_ne : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      dsimp only [q₀]; push_cast
      rw [show (K r : ℝ) - (N r : ℝ) * ((K r : ℝ) / (N r : ℝ)) = 0 by field_simp [hN_ne]; ring,
        zero_div]
  have hlim₃ := (binomial_scaled_limit (k := fun r ↦ (K r : ℤ)) hN hN_pos
    hq0 hq1 zero_lt_one hq_mem hm₃_lim hq hk₃_lim).congr fun r ↦ by
    rw [map_intOfNat_real_singleton,
      ite_eq_left_iff.mpr fun nh ↦ absurd (Nat.cast_nonneg _) nh, Int.toNat_natCast]
  have hL₃_ne : (1 / Real.sqrt (2 * Real.pi * (1 * q * (1 - q)))) *
      Real.exp (-0 ^ 2 / (2 * (1 * q * (1 - q)))) ≠ 0 := by
    have ⟨hq_pos, h1q⟩ : 0 < q ∧ 0 < 1 - q := ⟨hq_mem.1, sub_pos.mpr hq_mem.2⟩
    exact mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
      (Real.exp_ne_zero _)
  have hdiv := (hlim₁.mul hlim₂).div hlim₃ hL₃_ne
  rw [gaussianPDFReal_ratio_eq hα_mem hq_mem] at hdiv
  refine hdiv.congr fun r ↦ ?_
  dsimp only [hypHistDensity]
  rw [hypergeometric_int_eq_binomial_ratio (hN_pos r) (hK_pos r) (hK_lt r) (hn_lt r) (k r)]
  change (s r * ((Bin(n r, q₀ r)).map Int.ofNat).real {k r}) *
      (s r * ((Bin(N r - n r, q₀ r)).map Int.ofNat).real {(K r : ℤ) - k r}) /
      (s r * (Bin(N r, q₀ r)).real {K r}) =
    s r * (((Bin(n r, q₀ r)).map Int.ofNat).real {k r} *
      ((Bin(N r - n r, q₀ r)).map Int.ofNat).real {(K r : ℤ) - k r} /
      (Bin(N r, q₀ r)).real {K r})
  field_simp [(hs_pos r).ne']

/-! ### 4. Univariate Hypergeometric Central Limit Theorem -/

private lemma gaussianReal_eq_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal m v x) :=
  Measure.ext fun s hs ↦ by
    rw [gaussianReal_apply m hv s, withDensity_apply _ hs, gaussianPDF_def]

private lemma tendstoInDistribution_hypergeometric_real_of_pos
    {N K n : ℕ → ℕ} {α q : ℝ}
    (hN_pos : ∀ r, 1 ≤ N r) (hK_pos : ∀ r, 0 < K r) (hK_lt : ∀ r, K r < N r)
    (hn_pos : ∀ r, 0 < n r) (hn_lt : ∀ r, n r < N r)
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / (N r : ℝ)) atTop (𝓝 α))
    (hq : Tendsto (fun r ↦ (K r : ℝ) / (N r : ℝ)) atTop (𝓝 q)) :
    let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
      fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_lt r).le (hn_lt r).le
    TendstoInDistribution
      (fun r (k : ℕ) ↦ ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ))
      atTop
      (fun x : ℝ ↦ x)
      (fun r ↦ hypergeometricMeasure (N r) (K r) (n r))
      (gaussianReal 0 (NNReal.mk (α * (1 - α) * q * (1 - q))
        (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
          (sub_nonneg.mpr hq_mem.2.le)))) := by
  let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
    fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_lt r).le (hn_lt r).le
  have hv₀_pos : 0 < α * (1 - α) * q * (1 - q) :=
    mul_pos (mul_pos (mul_pos hα_mem.1 (sub_pos.mpr hα_mem.2)) hq_mem.1) (sub_pos.mpr hq_mem.2)
  set v₀ : ℝ≥0 := NNReal.mk (α * (1 - α) * q * (1 - q)) hv₀_pos.le
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀_pos.ne' (congrArg NNReal.toReal h)
  let _ : NullSingletonClass ((gaussianReal 0 v₀).toProbabilityMeasure : Measure ℝ) := by
    rw [Measure.coe_toProbabilityMeasure]; exact nullSingletonClass_gaussianReal hv₀_ne
  have hg_int : Integrable (gaussianPDFReal 0 v₀) volume := integrable_gaussianPDFReal 0 v₀
  have hg_nn : 0 ≤ᵐ[volume] gaussianPDFReal 0 v₀ :=
    Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 v₀)
  have hg_one : ∫ x, gaussianPDFReal 0 v₀ x ∂volume = 1 := by
    have h1 := congrArg ENNReal.toReal (gaussianReal_apply_eq_integral 0 hv₀_ne Set.univ)
    rw [measure_univ, ENNReal.toReal_one, Measure.restrict_univ,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 v₀))] at h1
    exact h1.symm
  have hscheffe := tendsto_probabilityMeasure_withDensity_of_tendsto_ae (μ := volume)
    (fun r ↦ integrable_hypHistDensity (hN_pos r) (hK_lt r).le) hg_int
    (fun r ↦ ae_of_all _ (hypHistDensity_nonneg (N r) (K r) (n r))) hg_nn
    (fun r ↦ integral_hypHistDensity (hN_pos r) (hK_lt r).le (hn_lt r).le) hg_one
    (ae_of_all _ fun x ↦ tendsto_hypHistDensity hN_pos hK_pos hK_lt hn_pos hn_lt
      hN hα_mem hq_mem hα hq x)
  rw [show (@Measure.toProbabilityMeasure ℝ _
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ x))
      (isProbabilityMeasure_withDensity_ofReal hg_int hg_nn hg_one)) =
      (gaussianReal 0 v₀).toProbabilityMeasure from
    Subtype.ext (gaussianReal_eq_withDensity 0 hv₀_ne).symm] at hscheffe
  have hsup_tend := (ProbabilityMeasure.tendsto_iff_tendsto_sSup_abs_cdf_sub
    (μ := (gaussianReal 0 v₀).toProbabilityMeasure)).mp hscheffe
  have hhm : ∀ r,
      (volume.withDensity fun x ↦ ENNReal.ofReal (hypHistDensity (N r) (K r) (n r) x)) =
        hypHistMeasure (N r) (K r) (n r) := fun _ ↦ rfl
  simp_rw [Measure.coe_toProbabilityMeasure, hhm] at hsup_tend
  set D : ℕ → ℝ := fun r ↦
    sSup (Set.range fun y : ℝ ↦ |cdf (hypHistMeasure (N r) (K r) (n r)) y -
      cdf (gaussianReal 0 v₀) y|)
  set Z : ℕ → ℕ → ℝ := fun r k ↦
    ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ)
  have hsinv_tend : Tendsto (fun r ↦ (Real.sqrt (N r : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  refine TendstoInDistribution.of_tendsto_cdf
    (fun r ↦ (by fun_prop : Measurable (Z r)).aemeasurable) aemeasurable_id fun x ↦ ?_
  rw [Measure.map_id']
  have hcdf_sq : Tendsto (fun r ↦ cdf ((hypergeometricMeasure (N r) (K r) (n r)).map (Z r)) x -
      cdf (gaussianReal 0 v₀) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun r ↦ -D r)
      (h := fun r ↦ D r + (√(2 * Real.pi * (v₀ : ℝ)))⁻¹ * (Real.sqrt (N r : ℝ))⁻¹)
      (by simpa only [neg_zero] using hsup_tend.neg)
      (by simpa only [mul_zero, add_zero] using
        hsup_tend.add (tendsto_const_nhds.mul hsinv_tend))
      (fun r ↦ ?_) (fun r ↦ ?_)
    · linarith [(abs_le.mp <| le_csSup (bddAbove_range_abs_cdf_sub
          (hypHistMeasure (N r) (K r) (n r)) (gaussianReal 0 v₀)) (Set.mem_range_self x)).1,
        cdf_hypHistMeasure_le_cdf_map (hN_pos r) (hK_lt r).le (hn_lt r).le x]
    · set δ : ℝ := (Real.sqrt (N r : ℝ))⁻¹
      have hlip := abs_cdf_gaussianReal_sub_le 0 hv₀_ne (x + δ) x
      rw [add_sub_cancel_left, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hlip
      linarith [(abs_le.mp <| le_csSup (bddAbove_range_abs_cdf_sub
          (hypHistMeasure (N r) (K r) (n r)) (gaussianReal 0 v₀))
          (Set.mem_range_self (x + δ))).2,
        cdf_map_le_cdf_hypHistMeasure_add (hN_pos r) (hK_lt r).le (hn_lt r).le x,
        (abs_le.mp hlip).2]
  have hcdf_lim := hcdf_sq.add_const (cdf (gaussianReal 0 v₀) x)
  rw [zero_add] at hcdf_lim
  exact hcdf_lim.congr fun r ↦ sub_add_cancel _ _

/-- **Univariate hypergeometric central limit theorem** (`arXiv.tex`, Appendix Section A,
line 670, cited from `[Th. 2.1, Lahiri2007]`): if `N_r → ∞`, `n_r / N_r → α ∈ (0, 1)`, and
`K_r / N_r → q ∈ (0, 1)` with `K_r ≤ N_r` and `n_r ≤ N_r`, then the standardized hypergeometric
laws `(k - n_r * (K_r / N_r)) / √N_r` converge in distribution to
`gaussianReal 0 ⟨α * (1 - α) * q * (1 - q), _⟩`. -/
theorem tendstoInDistribution_hypergeometric_real
    {N K n : ℕ → ℕ} {α q : ℝ}
    (hK_le : ∀ r, K r ≤ N r) (hn_le : ∀ r, n r ≤ N r)
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / (N r : ℝ)) atTop (𝓝 α))
    (hq : Tendsto (fun r ↦ (K r : ℝ) / (N r : ℝ)) atTop (𝓝 q)) :
    let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
      fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r)
    TendstoInDistribution
      (fun r (k : ℕ) ↦ ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ))
      atTop
      (fun x : ℝ ↦ x)
      (fun r ↦ hypergeometricMeasure (N r) (K r) (n r))
      (gaussianReal 0 (NNReal.mk (α * (1 - α) * q * (1 - q))
        (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
          (sub_nonneg.mpr hq_mem.2.le)))) := by
  let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
    fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r)
  have hev : ∀ᶠ r in atTop,
      1 ≤ N r ∧ 0 < K r ∧ K r < N r ∧ 0 < n r ∧ n r < N r := by
    filter_upwards [hN.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hα.eventually (isOpen_Ioo.mem_nhds hα_mem),
      hq.eventually (isOpen_Ioo.mem_nhds hq_mem)] with r hrN hrα hrq
    have hNr : 1 ≤ N r := Nat.one_le_cast.mp hrN
    have hNr_pos : (0 : ℝ) < N r := Nat.cast_pos.mpr hNr
    exact ⟨hNr, Nat.cast_pos.mp ((div_pos_iff_of_pos_right hNr_pos).mp hrq.1),
      by exact_mod_cast (div_lt_one hNr_pos).mp hrq.2,
      Nat.cast_pos.mp ((div_pos_iff_of_pos_right hNr_pos).mp hrα.1),
      by exact_mod_cast (div_lt_one hNr_pos).mp hrα.2⟩
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  have hR₀' := fun k ↦ hR₀ (k + R₀) (Nat.le_add_left R₀ k)
  have hshift := tendstoInDistribution_hypergeometric_real_of_pos
    (N := fun k ↦ N (k + R₀)) (K := fun k ↦ K (k + R₀)) (n := fun k ↦ n (k + R₀))
    (fun k ↦ (hR₀' k).1) (fun k ↦ (hR₀' k).2.1) (fun k ↦ (hR₀' k).2.2.1)
    (fun k ↦ (hR₀' k).2.2.2.1) (fun k ↦ (hR₀' k).2.2.2.2)
    ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hN) hα_mem hq_mem
    ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hα)
    ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hq)
  set Z : ℕ → ℕ → ℝ := fun r k ↦
    ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ)
  exact
    { forall_aemeasurable := fun r ↦ (by fun_prop : Measurable (Z r)).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := (Filter.tendsto_add_atTop_iff_nat R₀).mp hshift.tendsto }

/-- `ProbabilityMeasure ℝ` weak-convergence formulation of the univariate hypergeometric
central limit theorem. -/
theorem tendsto_probabilityMeasure_map_hypergeometric_real
    {N K n : ℕ → ℕ} {α q : ℝ}
    (hK_le : ∀ r, K r ≤ N r) (hn_le : ∀ r, n r ≤ N r)
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / (N r : ℝ)) atTop (𝓝 α))
    (hq : Tendsto (fun r ↦ (K r : ℝ) / (N r : ℝ)) atTop (𝓝 q)) :
    let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
      fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r)
    let _ : ∀ r, IsProbabilityMeasure
        ((hypergeometricMeasure (N r) (K r) (n r)).map
          (fun k : ℕ ↦ ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ))) :=
      fun r ↦ (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
        (isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r))
    Tendsto
      (fun r ↦ ((hypergeometricMeasure (N r) (K r) (n r)).map
        (fun k : ℕ ↦ ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) /
          Real.sqrt (N r : ℝ))).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal 0 (NNReal.mk (α * (1 - α) * q * (1 - q))
        (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
          (sub_nonneg.mpr hq_mem.2.le)))).toProbabilityMeasure) := by
  let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
    fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r)
  set v₀ : ℝ≥0 := NNReal.mk (α * (1 - α) * q * (1 - q))
    (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
      (sub_nonneg.mpr hq_mem.2.le))
  have h := (tendstoInDistribution_hypergeometric_real hK_le hn_le hN hα_mem hq_mem hα hq).tendsto
  have hlim : ((gaussianReal 0 v₀).map (fun x : ℝ ↦ x)).toProbabilityMeasure =
      (gaussianReal 0 v₀).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id'
  exact hlim ▸ h

/-- `HasLaw` formulation of the univariate hypergeometric central limit theorem for random
variables `X_r` distributed as `hypergeometricMeasure (N r) (K r) (n r)`. -/
theorem tendstoInDistribution_of_hasLaw_hypergeometric
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → ℕ} {N K n : ℕ → ℕ} {α q : ℝ}
    (hX : ∀ r, HasLaw (X r) (hypergeometricMeasure (N r) (K r) (n r)) (P r))
    (hK_le : ∀ r, K r ≤ N r) (hn_le : ∀ r, n r ≤ N r)
    (hN : Tendsto (fun r ↦ (N r : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / (N r : ℝ)) atTop (𝓝 α))
    (hq : Tendsto (fun r ↦ (K r : ℝ) / (N r : ℝ)) atTop (𝓝 q)) :
    TendstoInDistribution
      (fun r ω ↦ ((X r ω : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ))
      atTop
      (fun x : ℝ ↦ x)
      P
      (gaussianReal 0 (NNReal.mk (α * (1 - α) * q * (1 - q))
        (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le)) hq_mem.1.le)
          (sub_nonneg.mpr hq_mem.2.le)))) := by
  let _ : ∀ r, IsProbabilityMeasure (hypergeometricMeasure (N r) (K r) (n r)) :=
    fun r ↦ isProbabilityMeasure_hypergeometricMeasure (hK_le r) (hn_le r)
  set Z : ℕ → ℕ → ℝ := fun r k ↦
    ((k : ℝ) - (n r : ℝ) * ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ)
  have hbase := tendstoInDistribution_hypergeometric_real hK_le hn_le hN hα_mem hq_mem hα hq
  have hcongr : (fun r ↦ ((P r).map (fun ω ↦ Z r (X r ω))).toProbabilityMeasure) =
      (fun r ↦ ((hypergeometricMeasure (N r) (K r) (n r)).map (Z r)).toProbabilityMeasure) :=
    funext fun r ↦ ProbabilityMeasure.toMeasure_injective <| by
      rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, ← (hX r).map_eq,
        AEMeasurable.map_map_of_aemeasurable
          (by fun_prop : Measurable (Z r)).aemeasurable (hX r).aemeasurable]
      rfl
  exact
    { forall_aemeasurable := fun r ↦
        (by fun_prop : Measurable (Z r)).comp_aemeasurable (hX r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := hcongr ▸ hbase.tendsto }

end Papers.arxiv_2210_01516
