module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00708.VectorOscillation

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Linear-Rate Optimality for Exchangeable and Isotropic Random Vectors

Robbins–Stirling local ratio bounds, Kolmogorov distance lower bounds for the uniform zero-sum
Rademacher vector, and its isotropic perturbation proving the necessity of the linear `O(k / n)`
error term and the optimality of `k = O(n^{2/3})` for the `O(1 / √k)` Berry–Esseen rate
(`arXiv:2205.00708v3`, `\label{subsubsec12.1.1}`, `\label{ex12.5}`,
`\label{e12.12}`–`\label{e12.19}`). Source discrepancies: none.
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

private lemma isProbMap {Ω β : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → β) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-! ## Robbins–Stirling Local Ratio Bound -/

section LocalStirlingRatio

private def splitBoolVecEquiv {n k : ℕ} (hkn : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨k + i.1, by omega⟩)
  invFun p i := if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩
  left_inv x := funext fun i ↦ by
    dsimp only; split_ifs with hi; · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun i ↦ by
    dsimp only; split_ifs with hi; · omega
    · exact congrArg p.2 (Fin.ext (by dsimp; omega)))

private lemma measureReal_zeroSumPartialSum_hypergeom {n k j : ℕ} (hn : Even n) (hkn : k ≤ n)
    (hjm : j ≤ n / 2) :
    (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k hkn x = 2 * (j : ℝ) - (k : ℝ)} =
      ((k.choose j : ℝ) * ((n - k).choose (n / 2 - j) : ℝ)) / (n.choose (n / 2) : ℝ) := by
  classical
  obtain ⟨m, hm⟩ := hn; obtain rfl : n = 2 * m := by omega
  have hm_div : (2 * m) / 2 = m := (by omega); rw [hm_div] at hjm ⊢
  have hcard_split : ∀ x : Fin (2 * m) → Bool, (Finset.univ.filter fun i ↦ x i).card =
      (Finset.univ.filter fun i : Fin k ↦ (splitBoolVecEquiv hkn x).1 i).card +
      (Finset.univ.filter fun i : Fin (2 * m - k) ↦ (splitBoolVecEquiv hkn x).2 i).card := fun x ↦
    by simp only [Finset.card_filter]; rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hkn))
        (fun i : Fin (2 * m) ↦ if x i = true then 1 else 0), Fin.sum_univ_add]; rfl
  let A := Finset.univ.filter fun u : Fin k → Bool ↦ (Finset.univ.filter fun i ↦ u i).card = j
  let B := Finset.univ.filter fun w : Fin (2 * m - k) → Bool ↦
    (Finset.univ.filter fun i ↦ w i).card = m - j
  let E := Finset.univ.filter fun x : Fin (2 * m) → Bool ↦
    zeroSumPartialSum (2 * m) k hkn x = 2 * (j : ℝ) - (k : ℝ)
  have hinter : (zeroSumBoolFinset (2 * m) ∩ E).card = k.choose j * (2 * m - k).choose (m - j) := by
    rw [show (zeroSumBoolFinset (2 * m) ∩ E).card = (A ×ˢ B).card from
      Finset.card_bij (fun x _ ↦ splitBoolVecEquiv hkn x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ (splitBoolVecEquiv hkn).injective h) (fun p hp ↦
          ⟨(splitBoolVecEquiv hkn).symm p, ?_, (splitBoolVecEquiv hkn).apply_symm_apply p⟩),
      Finset.card_product, card_filter_card_true_eq, card_filter_card_true_eq]
    · simp only [Finset.mem_inter, zeroSumBoolFinset_def, Finset.mem_filter, Finset.mem_univ,
        true_and, E, zeroSumPartialSum_def] at hx
      have hp : ∑ i : Fin k, radSign ((splitBoolVecEquiv hkn x).1 i) = 2 * (j : ℝ) - (k : ℝ) := hx.2
      rw [sum_radSign_eq_two_mul_card_sub] at hp
      have hj_eq : (Finset.univ.filter fun i ↦ (splitBoolVecEquiv hkn x).1 i).card = j := by
        exact_mod_cast (by linarith :
          ((Finset.univ.filter fun i ↦ (splitBoolVecEquiv hkn x).1 i).card : ℝ) = j)
      have htot := hcard_split x
      simp [A, B, hj_eq, show (Finset.univ.filter fun i ↦ (splitBoolVecEquiv hkn x).2 i).card =
        m - j by omega]
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hp
      let x := (splitBoolVecEquiv hkn).symm p; have hsp := (splitBoolVecEquiv hkn).apply_symm_apply
      have ht := hcard_split x; rw [hsp p, hp.1, hp.2] at ht
      simp only [Finset.mem_inter, zeroSumBoolFinset_def, Finset.mem_filter, Finset.mem_univ,
        true_and, E, zeroSumPartialSum_def]
      exact ⟨by change (Finset.univ.filter fun i ↦ x i).card * 2 = 2 * m; omega, by
        change ∑ i : Fin k, radSign ((splitBoolVecEquiv hkn x).1 i) = 2 * (j : ℝ) - (k : ℝ)
        rw [hsp p, sum_radSign_eq_two_mul_card_sub, hp.1]⟩
  rw [show {x : Fin (2 * m) → Bool | zeroSumPartialSum (2 * m) k hkn x = 2 * (j : ℝ) - (k : ℝ)} = E
      by ext x; simp [E], measureReal_def, zeroSumRademacherMeasure_def, uniformOn_apply_finset,
    hinter, card_zeroSumBoolFinset_of_even ⟨m, by omega⟩, hm_div, ENNReal.toReal_div]
  simp [ENNReal.toReal_mul]

private lemma choose_ratio_log_decomp {m k j : ℕ} {M δ : ℝ} (hjk : j ≤ k) (hkm : k ≤ m)
    (hM : M = (m : ℝ) - (k : ℝ) / 2) (hδ : δ = (j : ℝ) - (k : ℝ) / 2)
    (hm_pos : (0 : ℝ) < m) (hM_pos : 0 < M) (ha_p : 0 < M - δ) (hb_p : 0 < M + δ) :
    Real.log ((2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ)) =
      (2 * M * Real.log M - (M - δ) * Real.log (M - δ) - (M + δ) * Real.log (M + δ)) +
      (1 / 2 : ℝ) * (Real.log M + Real.log (m : ℝ) - Real.log (M - δ) - Real.log (M + δ)) +
      (Real.robbinsRem (2 * m - k) + 2 * Real.robbinsRem m -
        Real.robbinsRem (2 * m) - Real.robbinsRem (m - j) - Real.robbinsRem (m - (k - j))) := by
  have hcm_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hQ_pos : 0 < (2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ) :=
    div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hcm_pos
  have ha_c : ((m - j : ℕ) : ℝ) = M - δ := by
    rw [Nat.cast_sub (by omega : j ≤ m)]; linarith
  have hb_c : ((m - (k - j) : ℕ) : ℝ) = M + δ := by
    rw [Nat.cast_sub (by omega : k - j ≤ m), Nat.cast_sub hjk]; linarith
  have hfac : ∀ {N r : ℕ}, r ≤ N → (N.choose r : ℝ) * (r.factorial : ℝ) *
      ((N - r).factorial : ℝ) = (N.factorial : ℝ) :=
    fun h ↦ by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hQ_fac : ((2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ)) *
      ((2 * m).factorial : ℝ) * ((m - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ) =
      (2 : ℝ) ^ k * ((2 * m - k).factorial : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) := by
    have h1 := hfac (by omega : m - j ≤ 2 * m - k)
    rw [show 2 * m - k - (m - j) = m - (k - j) by omega] at h1
    have h2 := hfac (by omega : m ≤ 2 * m); rw [show 2 * m - m = m by omega] at h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hcm_pos.ne']
    linear_combination (2 : ℝ) ^ k * ((2 * m).factorial : ℝ) * h1 -
      (2 : ℝ) ^ k * ((2 * m - k).factorial : ℝ) * h2
  have hpf : ∀ N : ℕ, (0 : ℝ) < (N.factorial : ℝ) := fun N ↦ Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hL := congrArg Real.log hQ_fac
  rw [Real.log_mul (by positivity) (hpf (m - (k - j))).ne',
    Real.log_mul (by positivity) (hpf (m - j)).ne',
    Real.log_mul hQ_pos.ne' (hpf (2 * m)).ne', Real.log_mul (by positivity) (hpf m).ne',
    Real.log_mul (by positivity) (hpf m).ne',
    Real.log_mul (by positivity) (hpf (2 * m - k)).ne', Real.log_pow] at hL
  have hrob : ∀ N : ℕ, Real.log (N.factorial : ℝ) = (N : ℝ) * Real.log N - N +
      Real.log (2 * Real.pi * N) / 2 + Real.robbinsRem N :=
    fun N ↦ by linarith [Real.robbinsRem_def N]
  have hnmk_c : ((2 * m - k : ℕ) : ℝ) = 2 * M := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; linarith
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show Real.log ((2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((2 * m - k).factorial : ℝ) +
      2 * Real.log (m.factorial : ℝ) - Real.log ((2 * m).factorial : ℝ) -
      Real.log ((m - j).factorial : ℝ) - Real.log ((m - (k - j)).factorial : ℝ) by linarith,
    hrob (2 * m - k), hrob m, hrob (2 * m), hrob (m - j), hrob (m - (k - j)), hnmk_c,
    show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl, ha_c, hb_c,
    Real.log_mul two_ne_zero hM_pos.ne', Real.log_mul two_ne_zero hm_pos.ne',
    Real.log_mul h2p.ne' (mul_pos zero_lt_two hM_pos).ne', Real.log_mul h2p.ne' hm_pos.ne',
    Real.log_mul h2p.ne' (mul_pos zero_lt_two hm_pos).ne', Real.log_mul h2p.ne' ha_p.ne',
    Real.log_mul h2p.ne' hb_p.ne', Real.log_mul two_ne_zero hM_pos.ne',
    Real.log_mul two_ne_zero hm_pos.ne', show (k : ℝ) = 2 * (m : ℝ) - 2 * M by linarith]
  ring

private lemma choose_ratio_P1_P2_bounds {m k M δ : ℝ} (hm_pos : 0 < m) (hk_pos : 0 < k)
    (hkm : 7 * k ≤ m) (hM : M = m - k / 2) (hδ_k16 : |δ| ≤ k / 16) (hδ_sq : δ ^ 2 ≤ k / 16) :
    (-(7 / 26 : ℝ) * (k / (2 * m)) ≤
        2 * M * Real.log M - (M - δ) * Real.log (M - δ) - (M + δ) * Real.log (M + δ) ∧
      2 * M * Real.log M - (M - δ) * Real.log (M - δ) - (M + δ) * Real.log (M + δ) ≤ 0) ∧
    ((1 / 2 : ℝ) * (k / (2 * m)) ≤
        (1 / 2 : ℝ) * (Real.log M + Real.log m - Real.log (M - δ) - Real.log (M + δ)) ∧
      (1 / 2 : ℝ) * (Real.log M + Real.log m - Real.log (M - δ) - Real.log (M + δ)) ≤ 1 / 4) := by
  have hM_ge : (13 / 14 : ℝ) * m ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hδ_le := abs_le.mp hδ_k16
  have ha_p : 0 < M - δ := by linarith
  have hb_p : 0 < M + δ := by linarith
  have hlg : ∀ {u v c : ℝ}, 0 < u → 0 < v → 0 ≤ c →
      c * (Real.log u - Real.log v) ≤ c * (u - v) / v := fun {u v c} hu hv hc ↦ by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hv)) hc
    rwa [Real.log_div hu.ne' hv.ne', show c * (u / v - 1) = c * (u - v) / v by field_simp] at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h3 : 2 * δ ^ 2 / M ≤ (7 / 26 : ℝ) * (k / (2 * m)) := by
      rw [div_le_iff₀ hM_pos]
      have hmul := mul_le_mul_of_nonneg_left hM_ge
        (by positivity : 0 ≤ (7 / 26 : ℝ) * (k / (2 * m)))
      rw [show (7 / 26 : ℝ) * (k / (2 * m)) * ((13 / 14 : ℝ) * m) = k / 8 by
        field_simp [hm_pos.ne']; ring] at hmul
      linarith
    linarith [hlg ha_p hM_pos ha_p.le, hlg hb_p hM_pos hb_p.le,
      show (M - δ) * (M - δ - M) / M + (M + δ) * (M + δ - M) / M = 2 * δ ^ 2 / M by ring]
  · have h1 := hlg hM_pos ha_p ha_p.le
    have h2 := hlg hM_pos hb_p hb_p.le
    rw [mul_div_cancel_left₀ _ ha_p.ne'] at h1
    rw [mul_div_cancel_left₀ _ hb_p.ne'] at h2
    linarith
  · have hlp : Real.log (M - δ) + Real.log (M + δ) ≤ 2 * Real.log M := by
      rw [← Real.log_mul ha_p.ne' hb_p.ne',
        show 2 * Real.log M = Real.log (M ^ 2) by rw [Real.log_pow]; simp]
      exact Real.log_le_log (mul_pos ha_p hb_p) (by nlinarith [sq_nonneg δ])
    have hd := Real.log_le_sub_one_of_pos (div_pos hM_pos hm_pos)
    rw [Real.log_div hM_pos.ne' hm_pos.ne', show M / m - 1 = -(k / (2 * m)) by
      rw [hM]; field_simp [hm_pos.ne']; ring] at hd
    linarith
  · have hqle : (M * m) / ((M - δ) * (M + δ)) ≤ 3 / 2 := by
      rw [div_le_iff₀ (mul_pos ha_p hb_p)]
      have hMm : M * m ≤ m ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right (by linarith : M ≤ m) hm_pos.le
      have hprod : ((9 / 10 : ℝ) * m) * ((9 / 10 : ℝ) * m) ≤ (M - δ) * (M + δ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) ha_p.le
      have hsq : ((9 / 10 : ℝ) * m) * ((9 / 10 : ℝ) * m) = (81 / 100 : ℝ) * m ^ 2 := by ring
      linarith [sq_nonneg m]
    have hlog_eq : Real.log M + Real.log m - Real.log (M - δ) - Real.log (M + δ) =
        Real.log ((M * m) / ((M - δ) * (M + δ))) := by
      rw [Real.log_div (mul_pos hM_pos hm_pos).ne' (mul_pos ha_p hb_p).ne',
        Real.log_mul hM_pos.ne' hm_pos.ne', Real.log_mul ha_p.ne' hb_p.ne']; ring
    linarith [Real.log_le_sub_one_of_pos (div_pos (mul_pos hM_pos hm_pos) (mul_pos ha_p hb_p))]

private lemma choose_ratio_robbinsRem_bounds {m k j : ℕ} (hk16 : 16 ≤ k) (hkm : 7 * k ≤ m)
    (hj_lt : j < k) :
    -(1 / 8 : ℝ) * ((k : ℝ) / (2 * (m : ℝ))) ≤
        Real.robbinsRem (2 * m - k) + 2 * Real.robbinsRem m -
          Real.robbinsRem (2 * m) - Real.robbinsRem (m - j) - Real.robbinsRem (m - (k - j)) ∧
      Real.robbinsRem (2 * m - k) + 2 * Real.robbinsRem m -
        Real.robbinsRem (2 * m) - Real.robbinsRem (m - j) - Real.robbinsRem (m - (k - j)) ≤
        1 / 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk16_r : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hkm_r : 7 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hr : ∀ {N : ℕ}, 1 ≤ N →
      0 < Real.robbinsRem N ∧ Real.robbinsRem N < 1 / (12 * (N : ℝ)) :=
    fun hN ↦ ⟨lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hN),
      Real.robbinsRem_lt_one_div_twelve_mul hN⟩
  obtain ⟨hr1, hr1'⟩ := hr (by omega : 1 ≤ 2 * m - k)
  obtain ⟨hr2, hr2'⟩ := hr (by omega : 1 ≤ m)
  obtain ⟨hr3, hr3'⟩ := hr (by omega : 1 ≤ 2 * m)
  obtain ⟨hr4, hr4'⟩ := hr (by omega : 1 ≤ m - j)
  obtain ⟨hr5, hr5'⟩ := hr (by omega : 1 ≤ m - (k - j))
  refine ⟨?_, ?_⟩
  · have hsub : ∀ {r : ℕ}, r ≤ k → 1 / (12 * ((m - r : ℕ) : ℝ)) ≤
        (7 / 36 : ℝ) * (1 / (2 * (m : ℝ))) := fun {r} hrk ↦ by
      have hge : (6 / 7 : ℝ) * (m : ℝ) ≤ ((m - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith [show (r : ℝ) ≤ k by exact_mod_cast hrk]
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hsum : (17 / 36 : ℝ) * (1 / (2 * m)) ≤ (1 / 8 : ℝ) * ((k : ℝ) / (2 * m)) := by
      rw [mul_one_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [hsub hj_lt.le, hsub (Nat.sub_le k j),
      show 1 / (12 * ((2 * m : ℕ) : ℝ)) = (1 / 12 : ℝ) * (1 / (2 * (m : ℝ))) by push_cast; ring]
  · have hle : ∀ {N : ℕ}, 1 ≤ N → 1 / (12 * (N : ℝ)) ≤ 1 / 12 := fun {N} hN ↦
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    linarith [hle (by omega : 1 ≤ 2 * m - k), hle (by omega : 1 ≤ m)]

private lemma choose_ratio_robbins_bounds {m k j : ℕ} (hk16 : 16 ≤ k) (hkm : 7 * k ≤ m)
    (hja : |2 * (j : ℝ) - (k : ℝ)| ≤ Real.sqrt (k : ℝ) / 2) :
    (1 + (1 / 32 : ℝ) * ((k : ℝ) / (2 * (m : ℝ)))) * ((2 * m).choose m : ℝ) ≤
      (2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) ∧
    (2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) ≤ 3 * ((2 * m).choose m : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkm_r : 7 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) :=
    (Real.le_sqrt (by norm_num) hk_pos.le).mpr (by norm_num; exact_mod_cast hk16)
  have hsqrt_le : Real.sqrt (k : ℝ) / 2 ≤ (k : ℝ) / 8 := by
    have h4 := mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg (k : ℝ))
    rw [Real.mul_self_sqrt hk_pos.le] at h4; linarith
  have hja_k8 : |2 * (j : ℝ) - (k : ℝ)| ≤ (k : ℝ) / 8 := hja.trans hsqrt_le
  have hj_lt : j < k := by exact_mod_cast (show (j : ℝ) < k by linarith [(abs_le.mp hja_k8).2])
  have hcm_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  set M : ℝ := (m : ℝ) - (k : ℝ) / 2 with hM_def
  set δ : ℝ := (j : ℝ) - (k : ℝ) / 2 with hδ_def
  have hM_pos : 0 < M := by linarith
  have h2δ : |2 * (j : ℝ) - (k : ℝ)| = 2 * |δ| := by
    rw [show 2 * (j : ℝ) - (k : ℝ) = 2 * δ by linarith, abs_mul, abs_of_pos zero_lt_two]
  have hδ_abs : |δ| ≤ Real.sqrt (k : ℝ) / 4 := by linarith
  have hδ_k16 : |δ| ≤ (k : ℝ) / 16 := by linarith
  have hδ_sq : δ ^ 2 ≤ (k : ℝ) / 16 := sq_abs δ ▸ (pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
    |>.trans_eq (by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num))
  have ha_p : 0 < M - δ := by linarith [(abs_le.mp hδ_k16).2]
  have hb_p : 0 < M + δ := by linarith [(abs_le.mp hδ_k16).1]
  have hlog_Q := choose_ratio_log_decomp hj_lt.le (by omega) hM_def hδ_def hm_pos hM_pos ha_p hb_p
  obtain ⟨⟨hp1_ge, hp1_le⟩, ⟨hp2_ge, hp2_le⟩⟩ :=
    choose_ratio_P1_P2_bounds hm_pos hk_pos hkm_r hM_def hδ_k16 hδ_sq
  obtain ⟨hR_ge, hR_le⟩ := choose_ratio_robbinsRem_bounds hk16 hkm hj_lt
  have hQ_pos : 0 < (2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ) :=
    div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hcm_pos
  have hQ_le : (2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ) ≤ 3 := by
    have he := mul_le_mul_of_nonneg_right (Real.exp_neg (1 / 2) ▸ Real.add_one_le_exp (-(1 / 2)))
      (Real.exp_pos (1 / 2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at he
    exact (Real.exp_log hQ_pos ▸ Real.exp_le_exp.mpr (by linarith :
      Real.log ((2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ)) ≤
        1 / 2)).trans (by linarith)
  exact ⟨(le_div_iff₀ hcm_pos).mp (by
      linarith [Real.exp_log hQ_pos ▸ Real.add_one_le_exp
        (Real.log ((2 : ℝ) ^ k * ((2 * m - k).choose (m - j) : ℝ) / ((2 * m).choose m : ℝ))),
        show 0 ≤ (k : ℝ) / (2 * (m : ℝ)) by positivity]),
    (div_le_iff₀ hcm_pos).mp hQ_le⟩

private lemma measureReal_zeroSumPartialSum_bounds_of_int {n k : ℕ} (hn : Even n) (hk16 : 16 ≤ k)
    (hkn14 : 14 * k ≤ n) (a : ℤ) (ha : |(a : ℝ)| ≤ Real.sqrt (k : ℝ) / 2) :
    (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v = (a : ℝ)} * (1 + (1 / 32 : ℝ) * ((k : ℝ) / (n : ℝ))) ≤
      (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k (by omega) x = (a : ℝ)} ∧
    (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k (by omega) x = (a : ℝ)} ≤
      3 * (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v = (a : ℝ)} := by
  classical
  by_cases hex : ∃ j : ℕ, j ≤ k ∧ 2 * (j : ℝ) - (k : ℝ) = (a : ℝ)
  · obtain ⟨j, hjk, hja_eq⟩ := hex; obtain ⟨m, hm⟩ := hn; obtain rfl : n = 2 * m := by omega
    rw [← hja_eq] at ha ⊢
    have hiid : (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v = 2 * (j : ℝ) - (k : ℝ)} =
          (k.choose j : ℝ) / (2 : ℝ) ^ k := by
      rw [show {v : Fin k → Bool | iidRademacherPartialSum k v = 2 * (j : ℝ) - (k : ℝ)} =
          (Finset.univ.filter fun v : Fin k → Bool ↦ (Finset.univ.filter fun i ↦ v i).card = j) by
            ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, iidRademacherPartialSum_def, sum_radSign_eq_two_mul_card_sub]
            exact ⟨fun h ↦ by exact_mod_cast (by linarith :
              ((Finset.univ.filter fun i ↦ v i).card : ℝ) = j), fun h ↦ by rw [h]⟩,
        measureReal_def, uniformOn_univ, Measure.count_apply_finset, card_filter_card_true_eq,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ENNReal.toReal_div]; simp
    rw [hiid, measureReal_zeroSumPartialSum_hypergeom ⟨m, by omega⟩ (by omega) (by omega),
      show (2 * m) / 2 = m by omega, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl]
    obtain ⟨hlow, hup⟩ := choose_ratio_robbins_bounds (m := m) hk16 (by omega) ha
    have hcm_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact ⟨by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hcm_pos]
              nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) (k.choose j))],
           by rw [mul_div_assoc', div_le_div_iff₀ hcm_pos (by positivity)]
              nlinarith [mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) (k.choose j))]⟩
  · have hem : ∀ {Ω : Type} (f : Ω → Fin k → Bool),
        {ω : Ω | ∑ i : Fin k, radSign (f ω i) = (a : ℝ)} = ∅ := fun f ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      exact hex ⟨(Finset.univ.filter fun i ↦ f ω i).card,
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k),
        (sum_radSign_eq_two_mul_card_sub (f ω)).symm.trans h⟩
    simp [zeroSumPartialSum_def, iidRademacherPartialSum_def,
      hem (fun (x : Fin n → Bool) (i : Fin k) ↦ x ⟨i.1, by omega⟩),
      hem (fun (v : Fin k → Bool) ↦ v)]

/-- **Local Stirling–Robbins lower bound for zero-sum Rademacher partial sums**: for even `n`,
`16 ≤ k` with `14 * k ≤ n`, and `a : ℤ` with `|(a : ℝ)| ≤ √k / 2`,
`P(R_k = a) * (1 + (1 / 32) * (k / n)) ≤ P(S_k = a)`. -/
theorem measureReal_zeroSumPartialSum_eq_ge {n k : ℕ} (hn : Even n) (hk16 : 16 ≤ k)
    (hkn14 : 14 * k ≤ n) (a : ℤ) (ha : |(a : ℝ)| ≤ Real.sqrt (k : ℝ) / 2) :
    (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v = (a : ℝ)} * (1 + (1 / 32 : ℝ) * ((k : ℝ) / (n : ℝ))) ≤
      (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k (by omega) x = (a : ℝ)} :=
  (measureReal_zeroSumPartialSum_bounds_of_int hn hk16 hkn14 a ha).1

/-- Companion local Stirling–Robbins upper bound `P(S_k = a) ≤ 3 * P(R_k = a)` for even `n`,
`16 ≤ k` with `14 * k ≤ n`, and `|(a : ℝ)| ≤ √k / 2`. -/
theorem measureReal_zeroSumPartialSum_eq_le {n k : ℕ} (hn : Even n) (hk16 : 16 ≤ k)
    (hkn14 : 14 * k ≤ n) (a : ℤ) (ha : |(a : ℝ)| ≤ Real.sqrt (k : ℝ) / 2) :
    (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k (by omega) x = (a : ℝ)} ≤
      3 * (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v = (a : ℝ)} :=
  (measureReal_zeroSumPartialSum_bounds_of_int hn hk16 hkn14 a ha).2

end LocalStirlingRatio

/-! ## Kolmogorov Distance Lower Bounds for the Zero-Sum Rademacher Vector -/

section ZeroSumKolmogorovBounds

private lemma gaussianReal_zero_one_measureReal_Ioc_ge {a b : ℝ}
    (ha : -3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    (b - a) / 5 ≤ (gaussianReal 0 1).real (Set.Ioc a b) := by
  rw [Measure.measureReal_Ioc_eq_cdf_sub (gaussianReal 0 1) hab]
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [show gaussianPDFReal 0 1 = fun u ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ *
        Real.exp (-u ^ 2 / (2 * 1)) from funext fun u ↦ by simp [gaussianPDFReal_def]]; fun_prop
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    (hcont.intervalIntegrable a b)]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    intervalIntegrable_const (hcont.intervalIntegrable a b) fun t ht ↦ by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
      have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
        one_div (3 : ℝ) ▸ inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩)
      have htabs : |t| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hexp : (23 / 32 : ℝ) ≤ Real.exp (-t ^ 2 / 2) :=
        (by nlinarith [sq_abs t, abs_nonneg t] : (23 / 32 : ℝ) ≤ -t ^ 2 / 2 + 1).trans
          (Real.add_one_le_exp _)
      exact (by norm_num : (1 / 5 : ℝ) ≤ (1 / 3) * (23 / 32)).trans
        (mul_le_mul hinv hexp (by norm_num) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

private lemma kolmogorovSmirnovDist_iidRademacher_le {k : ℕ} (hk1 : 1 ≤ k) :
    kolmogorovSmirnovDist ((uniformOn (Set.univ : Set (Fin k → Bool))).map
      fun v ↦ iidRademacherPartialSum k v / Real.sqrt (k : ℝ)) (gaussianReal 0 1) ≤
      27 / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let ν : Measure (Fin k → Bool) := uniformOn Set.univ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Y : ℕ → (Fin k → Bool) → ℝ := fun j v ↦ if hj : j < k then radSign (v ⟨j, hj⟩) else 0
  have hind : iIndepFun ((Finset.range k).restrict Y) ν := by
    have hpi : iIndepFun (fun (i : Fin k) (v : Fin k → Bool) ↦ radSign (v i)) ν := by
      rw [show ν = Measure.pi fun _ : Fin k ↦ uniformOn (Set.univ : Set Bool) by
        dsimp [ν]; rw [show (Set.univ : Set (Fin k → Bool)) = Set.univ.pi fun _ ↦ Set.univ by
          ext; simp, uniformOn_pi]]
      exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
    refine (hpi.precomp (g := fun j : Finset.range k ↦ (⟨j.1, Finset.mem_range.mp j.2⟩ : Fin k))
      fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)).congr fun j ↦ Filter.Eventually.of_forall fun _ ↦ by
        simp [Y, Finset.mem_range.mp j.2]
  have hY_mean : ∀ j < k, ∫ v, Y j v ∂ν = 0 := fun j hj ↦ by
    let negE : (Fin k → Bool) ≃ (Fin k → Bool) :=
      ⟨fun v i ↦ !v i, fun v i ↦ !v i, fun _ ↦ by funext _; simp, fun _ ↦ by funext _; simp⟩
    have hmp : MeasurePreserving negE ν ν := by
      simpa only [Finset.coe_univ] using
        measurePreserving_uniformOn_equiv Finset.univ negE (fun _ ↦ by simp)
    have hneg := (integral_map (μ := ν) Measurable.of_discrete.aemeasurable
      (f := Y j) Measurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
    rw [show (fun v ↦ Y j (negE v)) = fun v ↦ -Y j v from funext fun _ ↦ by simp [Y, hj, negE],
      integral_neg] at hneg; linarith
  have hsum_sq : ∑ j ∈ Finset.range k, ∫ v, Y j v ^ 2 ∂ν = (k : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ by simp [Y, Finset.mem_range.mp hj]]
    simp
  have hsum_cube : ∑ j ∈ Finset.range k, ∫ v, |Y j v| ^ 3 ∂ν = (k : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ by simp [Y, Finset.mem_range.mp hj]]
    simp
  have hsum_Y : ∀ v : Fin k → Bool, ∑ j ∈ Finset.range k, Y j v = iidRademacherPartialSum k v :=
    fun v ↦ by
      rw [iidRademacherPartialSum_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ Y j v)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Y, i.2]
  let Z : (Fin k → Bool) → ℝ := fun v ↦ iidRademacherPartialSum k v / Real.sqrt (k : ℝ)
  have : IsProbabilityMeasure (ν.map Z) := isProbMap ν Z; rw [kolmogorovSmirnovDist_le_iff]; intro x
  rw [Measure.cdf_map ν Z Measurable.of_discrete.aemeasurable x, show (Z ⁻¹' Set.Iic x) =
    {v : Fin k → Bool | (Real.sqrt (∑ j ∈ Finset.range k, ∫ v', Y j v' ^ 2 ∂ν))⁻¹ *
      ∑ j ∈ Finset.range k, Y j v ≤ x} by ext v; simp [Z, hsum_sq, hsum_Y, div_eq_inv_mul]]
  refine (abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) hind (fun _ _ ↦ Integrable.of_finite)
    hY_mean (hsum_sq.symm ▸ hk_pos) x).trans ?_
  rw [hsum_sq, hsum_cube, Real.rpow_neg hk_pos.le, show (k : ℝ) ^ (3 / 2 : ℝ) =
      (k : ℝ) * Real.sqrt (k : ℝ) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num]
  field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']; exact le_rfl

private lemma exists_int_of_sum_radSign {m : ℕ} (u : Fin m → Bool) :
    ∃ a : ℤ, a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) ∧ ∑ i : Fin m, radSign (u i) = (a : ℝ) := by
  let c := (Finset.univ.filter fun i : Fin m ↦ u i).card
  have hc : c ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  refine ⟨2 * (c : ℤ) - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [sum_radSign_eq_two_mul_card_sub]; push_cast; rfl

private lemma no_int_in_quarter_three_quarters (a : ℤ) :
    ¬((1 / 4 : ℝ) < (a : ℝ) ∧ (a : ℝ) ≤ 3 / 4) := by
  rintro ⟨h1, h2⟩; rcases le_or_gt a 0 with ha | ha
  · linarith [show (a : ℝ) ≤ 0 by exact_mod_cast ha]
  · linarith [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast (by omega : 1 ≤ a)]

private lemma kolmogorovSmirnovDist_ge_of_avoid_quarter_interval {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} (hk1 : 1 ≤ k)
    {σ B : ℝ} (hσ1 : 1 ≤ σ) (hσB : σ ≤ B) (S : Ω → ℝ)
    (havoid : ∀ ω, ¬((1 / 4 : ℝ) < S ω ∧ S ω ≤ 3 / 4)) :
    1 / (20 * B * Real.sqrt (k : ℝ)) ≤
      kolmogorovSmirnovDist (μ.map fun ω ↦ S ω / (σ * Real.sqrt (k : ℝ))) (gaussianReal 0 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hden1 : 1 ≤ σ * Real.sqrt (k : ℝ) := one_le_mul_of_one_le_of_one_le hσ1
    (Real.le_sqrt zero_le_one hk_pos.le |>.mpr (by rw [one_pow]; exact_mod_cast hk1))
  have hden_pos : 0 < σ * Real.sqrt (k : ℝ) := by positivity
  let Z : Ω → ℝ := fun ω ↦ S ω / (σ * Real.sqrt (k : ℝ))
  have : IsProbabilityMeasure (μ.map Z) := isProbMap μ Z
  let a : ℝ := 1 / (4 * (σ * Real.sqrt (k : ℝ))); let b : ℝ := 3 / (4 * (σ * Real.sqrt (k : ℝ)))
  have hab : a ≤ b := by dsimp [a, b]; gcongr; norm_num
  have hzero : (μ.map Z).real (Set.Ioc a b) = 0 := by
    rw [map_measureReal_apply Measurable.of_discrete measurableSet_Ioc,
      show Z ⁻¹' Set.Ioc a b = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; rw [lt_div_iff₀ hden_pos] at h1; rw [div_le_iff₀ hden_pos] at h2
        exact havoid ω ⟨by rwa [show a * (σ * Real.sqrt (k : ℝ)) = 1 / 4 by
          dsimp [a]; field_simp [hden_pos.ne']] at h1, by rwa [show b * (σ * Real.sqrt (k : ℝ)) =
          3 / 4 by dsimp [b]; field_simp [hden_pos.ne']] at h2⟩, measureReal_empty]
  have hg := gaussianReal_zero_one_measureReal_Ioc_ge (a := a) (b := b)
    (by dsimp [a]; linarith [show 0 ≤ a by positivity]) hab
    (by dsimp [b]; rw [div_le_iff₀ (by positivity)]; linarith)
  have hks := abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist (μ.map Z)
    (gaussianReal 0 1) hab
  rw [hzero, zero_sub, abs_neg, abs_of_nonneg (measureReal_nonneg (μ := gaussianReal 0 1))] at hks
  have hba : (b - a) / 10 = 1 / (20 * σ * Real.sqrt (k : ℝ)) := by
    dsimp [a, b]; field_simp [hden_pos.ne']; ring
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσB (by norm_num)) hsqk_pos.le)).trans
    (by linarith)

/-- **Anticoncentration Kolmogorov lower bound for `zeroSumRademacherVec`**: for every even `n`
and `1 ≤ k ≤ n`, `1 / (20 * √k) ≤ kolmogorovSmirnovDist (Law(S_k / √k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_zeroSumRademacherVec_ge_inv_sqrt {n k : ℕ} (hn : Even n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 / (20 * Real.sqrt (k : ℝ)) ≤ kolmogorovSmirnovDist ((zeroSumRademacherMeasure n).map
      fun x ↦ zeroSumPartialSum n k hkn x / Real.sqrt (k : ℝ)) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn
  simpa [one_mul, mul_one] using kolmogorovSmirnovDist_ge_of_avoid_quarter_interval
    (zeroSumRademacherMeasure n) hk1 le_rfl le_rfl (zeroSumPartialSum n k hkn) fun x hx ↦ by
      obtain ⟨m, _, hm⟩ := exists_int_of_sum_radSign (fun i : Fin k ↦ x ⟨i.1, by omega⟩)
      rw [zeroSumPartialSum_def, hm] at hx; exact no_int_in_quarter_three_quarters m hx

private lemma measureReal_sum_radSign_div_sqrt_mem_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (f : Ω → Fin k → Bool) (c d : ℝ) :
    μ.real {ω | (∑ i : Fin k, radSign (f ω i)) / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} =
      ∑ a ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
          (fun a : ℤ ↦ (a : ℝ) / Real.sqrt (k : ℝ) ∈ Set.Ioc c d),
        μ.real {ω | ∑ i : Fin k, radSign (f ω i) = (a : ℝ)} := by
  let W := (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun a : ℤ ↦ (a : ℝ) / Real.sqrt (k : ℝ) ∈ Set.Ioc c d
  have hunion : {ω : Ω | (∑ i : Fin k, radSign (f ω i)) / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} =
      ⋃ a ∈ W, {ω | ∑ i : Fin k, radSign (f ω i) = (a : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun hω ↦ ?_, fun ⟨a, haW, hωa⟩ ↦ by rw [hωa]; exact (Finset.mem_filter.mp haW).2⟩
    obtain ⟨a, haIcc, hωa⟩ := exists_int_of_sum_radSign (f ω)
    exact ⟨a, Finset.mem_filter.mpr ⟨haIcc, by rwa [← hωa]⟩, hωa⟩
  rw [hunion, measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦
    hab (by exact_mod_cast ha.symm.trans hb)) (fun _ _ ↦ MeasurableSet.of_discrete)]

private lemma measureReal_Ioc_zeroSum_rel {n k : ℕ} (hn : Even n) (hk16 : 16 ≤ k)
    (hkn14 : 14 * k ≤ n) {c d : ℝ} (hc : -1 / 2 ≤ c) (hd : d ≤ 1 / 2) :
    (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} *
        (1 + (1 / 32 : ℝ) * ((k : ℝ) / (n : ℝ))) ≤
      (zeroSumRademacherMeasure n).real
        {x | zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} ∧
    (zeroSumRademacherMeasure n).real
        {x | zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} ≤
      3 * (uniformOn (Set.univ : Set (Fin k → Bool))).real
        {v | iidRademacherPartialSum k v / Real.sqrt (k : ℝ) ∈ Set.Ioc c d} := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hbd : ∀ a ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
      (fun a : ℤ ↦ (a : ℝ) / Real.sqrt (k : ℝ) ∈ Set.Ioc c d),
      |(a : ℝ)| ≤ Real.sqrt (k : ℝ) / 2 := fun a ha ↦ by
    obtain ⟨_, hl, hr⟩ := by simpa [Set.mem_Ioc] using ha
    rw [lt_div_iff₀ hsqk_pos] at hl; rw [div_le_iff₀ hsqk_pos] at hr
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  simp_rw [iidRademacherPartialSum_def, zeroSumPartialSum_def]
  rw [measureReal_sum_radSign_div_sqrt_mem_eq_sum (uniformOn Set.univ) (fun v ↦ v),
    measureReal_sum_radSign_div_sqrt_mem_eq_sum (zeroSumRademacherMeasure n)
      (fun x (i : Fin k) ↦ x ⟨i.1, by omega⟩), Finset.sum_mul, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a ha ↦ by
      simpa only [zeroSumPartialSum_def, iidRademacherPartialSum_def] using
        measureReal_zeroSumPartialSum_eq_ge hn hk16 hkn14 a (hbd a ha),
    Finset.sum_le_sum fun a ha ↦ by
      simpa only [zeroSumPartialSum_def, iidRademacherPartialSum_def] using
        measureReal_zeroSumPartialSum_eq_le hn hk16 hkn14 a (hbd a ha)⟩

private lemma measureReal_Ioc_edge_zeroSum_le {n k : ℕ} (hn : Even n) (hk16 : 16 ≤ k)
    (hkn14 : 14 * k ≤ n) :
    (zeroSumRademacherMeasure n).real {x | zeroSumPartialSum n k (by omega) x /
      Real.sqrt (k : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 2 / Real.sqrt (k : ℝ))} ≤
      168 / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqk4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) :=
    (Real.le_sqrt (by norm_num) hk_pos.le).mpr (by norm_num; exact_mod_cast hk16)
  have hd : (-1 / 2 : ℝ) + 2 / Real.sqrt (k : ℝ) ≤ 1 / 2 :=
    (by linarith [(div_le_iff₀ hsqk_pos).mpr (by linarith : (2 : ℝ) ≤ (1 / 2) * Real.sqrt (k : ℝ))])
  let ν : Measure (Fin k → Bool) := uniformOn Set.univ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Z : (Fin k → Bool) → ℝ := fun v ↦ iidRademacherPartialSum k v / Real.sqrt (k : ℝ)
  have : IsProbabilityMeasure (ν.map Z) := isProbMap ν Z
  have hlevy := levyConcentrationIcc_le_gaussianReal_add_two_mul_kolmogorovSmirnovDist
    (ν.map Z) 0 zero_lt_one (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (k : ℝ))
  rw [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 by ext; simp, mul_one] at hlevy
  have hIcc : ν.real {v | Z v ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 2 / Real.sqrt (k : ℝ))} ≤
      (2 / Real.sqrt (k : ℝ)) / Real.sqrt (2 * Real.pi) +
        2 * kolmogorovSmirnovDist (ν.map Z) (gaussianReal 0 1) :=
    ((measureReal_mono (μ := ν) (s₂ := Z ⁻¹' Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 2 / Real.sqrt (k : ℝ)))
      (fun _ hv ↦ Set.Ioc_subset_Icc_self hv) (measure_ne_top _ _)).trans_eq
      (map_measureReal_apply Measurable.of_discrete measurableSet_Icc).symm).trans
      ((measureReal_Icc_le_levyConcentrationIcc (ν.map Z) (-1 / 2) _).trans hlevy)
  have hν_le : ν.real {v | Z v ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 2 / Real.sqrt (k : ℝ))} ≤
      56 / Real.sqrt (k : ℝ) := hIcc.trans ((add_le_add (div_le_self (by positivity)
        (by rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]))
        (mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_iidRademacher_le (by omega : 1 ≤ k))
          zero_le_two)).trans_eq (by ring))
  exact (measureReal_Ioc_zeroSum_rel hn hk16 hkn14 le_rfl hd).2.trans
    ((mul_le_mul_of_nonneg_left hν_le (by norm_num)).trans_eq (by ring))

private lemma rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num,
    Real.rpow_ofNat]

private lemma large_regime_aux_bounds {n k : ℕ} (hn_big : 28000 ^ 3 ≤ n)
    (hk_low : 2000 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ)) :
    16 ≤ k ∧ (10 ^ 6 : ℝ) ≤ Real.sqrt (k : ℝ) ∧
      1 / Real.sqrt (k : ℝ) ≤ (1 / 80000 : ℝ) * ((k : ℝ) / (n : ℝ)) ∧
      (1 : ℝ) / ((n : ℝ) - 1) ≤ (1 / 1000 : ℝ) * ((k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn23_ge : (28000 ^ 2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h3 : ((28000 ^ 2 : ℝ)) ^ 3 ≤ (((n : ℝ) ^ (2 / 3 : ℝ))) ^ 3 := by
      rw [rpow_two_thirds_pow_three hn_pos.le,
        show ((28000 ^ 2 : ℝ)) ^ 3 = ((28000 ^ 3 : ℝ)) ^ 2 by norm_num]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn_big) 2
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge h3 (pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num))
  have hk16 : 16 ≤ k := (by exact_mod_cast (by linarith : (16 : ℝ) ≤ k))
  have hk_pos : (0 : ℝ) < k := (by linarith)
  have hk32 : 80000 * (n : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
    have hc1 := pow_le_pow_left₀ (by positivity) hk_low 3
    rw [mul_pow, rpow_two_thirds_pow_three hn_pos.le] at hc1; nlinarith [sq_nonneg (n : ℝ)]
  have hn4 : (4 : ℝ) ≤ n := (by exact_mod_cast (by omega : 4 ≤ n))
  refine ⟨hk16, by rw [Real.le_sqrt (by positivity) hk_pos.le]; linarith,
    by rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hk_pos) hn_pos]; linarith,
    by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hn_pos]; nlinarith⟩

private lemma inv_sqrt_ge_linear_of_le_two_thirds {n k : ℕ} (hn_pos_nat : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk_le : (k : ℝ) ≤ 2000 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    (1 / 100000 : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hk32 : (k : ℝ) * Real.sqrt (k : ℝ) ≤ 100000 * (n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
    have hc1 := pow_le_pow_left₀ hk_pos.le hk_le 3
    rw [mul_pow, rpow_two_thirds_pow_three hn_pos.le] at hc1; nlinarith [sq_nonneg (n : ℝ)]
  rw [mul_div_assoc', div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hk_pos)]; linarith

private lemma measureReal_Ioc_zeroSum_sub_gaussian_ge {n k : ℕ} (hn : Even n)
    (hn_big : 28000 ^ 3 ≤ n) (hk_low : 2000 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ))
    (hkn14 : 14 * k ≤ n) :
    (3 / 1000 : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ (zeroSumRademacherMeasure n).real
        {x | zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ) ∈ Set.Ioc (-1 / 2) (1 / 2)} -
      (gaussianReal 0 1).real (Set.Ioc (-1 / 2) (1 / 2)) := by
  obtain ⟨hk16, hsqk_ge, hinv_sqk, _⟩ := large_regime_aux_bounds hn_big hk_low
  let ν : Measure (Fin k → Bool) := uniformOn Set.univ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn
  let ZR : (Fin k → Bool) → ℝ := fun v ↦ iidRademacherPartialSum k v / Real.sqrt (k : ℝ)
  have : IsProbabilityMeasure (ν.map ZR) := isProbMap ν ZR
  have hΦ := gaussianReal_zero_one_measureReal_Ioc_ge (a := -1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hbe_Ioc : |(ν.map ZR).real (Set.Ioc (-1 / 2) (1 / 2)) -
      (gaussianReal 0 1).real (Set.Ioc (-1 / 2) (1 / 2))| ≤ 54 * (1 / Real.sqrt (k : ℝ)) :=
    (abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
      (ν.map ZR) (gaussianReal 0 1) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)).trans
      ((mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_iidRademacher_le (by omega : 1 ≤ k))
        zero_le_two).trans_eq (by ring))
  have hinv_small : 1 / Real.sqrt (k : ℝ) ≤ 1 / (10 ^ 6 : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hsqk_ge
  have hqS := (measureReal_Ioc_zeroSum_rel hn hk16 hkn14 le_rfl le_rfl).1
  change ν.real (ZR ⁻¹' Set.Ioc (-1 / 2) (1 / 2)) * _ ≤ _ at hqS
  rw [← map_measureReal_apply Measurable.of_discrete measurableSet_Ioc, mul_add, mul_one] at hqS
  nlinarith [mul_le_mul_of_nonneg_left hinv_sqk (by norm_num : (0 : ℝ) ≤ 54), (abs_le.mp hbe_Ioc).1,
    show (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) by positivity]

/-- **Large-`k` Kolmogorov lower bound for `zeroSumRademacherVec`**: for even `n ≥ 28000 ^ 3` and
`2000 * n ^ (2 / 3) ≤ k` with `14 * k ≤ n`,
`(1 / 1000) * (k / n) ≤ kolmogorovSmirnovDist (Law(S_k / √k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_zeroSumRademacherVec_ge_large {n k : ℕ} (hn : Even n)
    (hn_big : 28000 ^ 3 ≤ n) (hk_low : 2000 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ))
    (hkn14 : 14 * k ≤ n) :
    (1 / 1000 : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ kolmogorovSmirnovDist ((zeroSumRademacherMeasure n).map
      fun x ↦ zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ)) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn
  let ZS : (Fin n → Bool) → ℝ := fun x ↦ zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ)
  have : IsProbabilityMeasure ((zeroSumRademacherMeasure n).map ZS) := isProbMap _ ZS
  have hdiff := measureReal_Ioc_zeroSum_sub_gaussian_ge hn hn_big hk_low hkn14
  change _ ≤ (zeroSumRademacherMeasure n).real (ZS ⁻¹' Set.Ioc (-1 / 2) (1 / 2)) - _ at hdiff
  rw [← map_measureReal_apply Measurable.of_discrete measurableSet_Ioc] at hdiff
  linarith [abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
      ((zeroSumRademacherMeasure n).map ZS) (gaussianReal 0 1) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    le_abs_self (((zeroSumRademacherMeasure n).map ZS).real (Set.Ioc (-1 / 2) (1 / 2)) -
      (gaussianReal 0 1).real (Set.Ioc (-1 / 2) (1 / 2))),
    show (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) by positivity]

/-- **Combined linear-rate Kolmogorov lower bound for `zeroSumRademacherVec`**: for every even
`n ≥ 28000 ^ 3` and `1 ≤ k` with `14 * k ≤ n`,
`(1 / 2000000) * (k / n) ≤ kolmogorovSmirnovDist (Law(S_k / √k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_zeroSumRademacherVec_ge {n k : ℕ} (hn : Even n)
    (hn_big : 28000 ^ 3 ≤ n) (hk1 : 1 ≤ k) (hkn14 : 14 * k ≤ n) :
    (1 / 2000000 : ℝ) * ((k : ℝ) / (n : ℝ)) ≤
      kolmogorovSmirnovDist ((zeroSumRademacherMeasure n).map
        fun x ↦ zeroSumPartialSum n k (by omega) x / Real.sqrt (k : ℝ)) (gaussianReal 0 1) := by
  rcases le_or_gt (2000 * (n : ℝ) ^ (2 / 3 : ℝ)) (k : ℝ) with hk_ge | hk_lt
  · linarith [kolmogorovSmirnovDist_zeroSumRademacherVec_ge_large hn hn_big hk_ge hkn14,
      show 0 ≤ (k : ℝ) / (n : ℝ) by positivity]
  · linarith [inv_sqrt_ge_linear_of_le_two_thirds (by omega : 1 ≤ n) hk1 hk_lt.le,
      kolmogorovSmirnovDist_zeroSumRademacherVec_ge_inv_sqrt hn hk1 (by omega),
      show 1 / (20 * Real.sqrt (k : ℝ)) = (1 / 20 : ℝ) * (1 / Real.sqrt (k : ℝ)) by ring]

end ZeroSumKolmogorovBounds

/-! ## Isotropic Perturbation and Linear-Rate Optimality -/

section IsotropicPerturbation

/-- Auxiliary measure on `Fin (n + 1)` placing mass `1 / (n - 1)` at `0` and mass
`(n - 2) / (n * (n - 1))` at `r.succ` for each `r : Fin n`. -/
noncomputable def isotropicPerturbAuxMeasure (n : ℕ) : Measure (Fin (n + 1)) :=
  ENNReal.ofReal (1 / ((n : ℝ) - 1)) • Measure.dirac 0 +
    ENNReal.ofReal (((n : ℝ) - 2) / ((n : ℝ) - 1)) •
      (uniformOn (Set.univ : Set (Fin n))).map Fin.succ
theorem isotropicPerturbAuxMeasure_def (n : ℕ) : isotropicPerturbAuxMeasure n =
    ENNReal.ofReal (1 / ((n : ℝ) - 1)) • Measure.dirac 0 +
      ENNReal.ofReal (((n : ℝ) - 2) / ((n : ℝ) - 1)) •
        (uniformOn (Set.univ : Set (Fin n))).map Fin.succ := by rfl

/-- Product measure `(zeroSumRademacherMeasure n).prod (isotropicPerturbAuxMeasure n)`. -/
noncomputable def isotropicPerturbMeasure (n : ℕ) : Measure ((Fin n → Bool) × Fin (n + 1)) :=
  (zeroSumRademacherMeasure n).prod (isotropicPerturbAuxMeasure n)
theorem isotropicPerturbMeasure_def (n : ℕ) : isotropicPerturbMeasure n =
    (zeroSumRademacherMeasure n).prod (isotropicPerturbAuxMeasure n) := by rfl

/-- Coordinate perturbation `E_i(s) = 1_{s = 0} - (n / (n - 2)) * 1_{s = i.succ}`. -/
noncomputable def isotropicPerturbTerm (n : ℕ) (i : Fin n) (s : Fin (n + 1)) : ℝ :=
  (if s = 0 then 1 else 0) - ((n : ℝ) / ((n : ℝ) - 2)) * (if s = i.succ then 1 else 0)
theorem isotropicPerturbTerm_def (n : ℕ) (i : Fin n) (s : Fin (n + 1)) :
    isotropicPerturbTerm n i s =
      (if s = 0 then 1 else 0) - ((n : ℝ) / ((n : ℝ) - 2)) * (if s = i.succ then 1 else 0) := by rfl

/-- Variance-normalizing factor `σ_n = √(1 + 2 / (n - 2))`. -/
noncomputable def isotropicPerturbSigma (n : ℕ) : ℝ := Real.sqrt (1 + 2 / ((n : ℝ) - 2))
theorem isotropicPerturbSigma_def (n : ℕ) :
    isotropicPerturbSigma n = Real.sqrt (1 + 2 / ((n : ℝ) - 2)) := by rfl

/-- Isotropically perturbed zero-sum Rademacher vector `X_i(x, s) = (radSign (x_i) + E_i(s)) / σ_n`.
-/
noncomputable def isotropicPerturbVec (n : ℕ) : Fin n → ((Fin n → Bool) × Fin (n + 1)) → ℝ :=
  fun i ω ↦ (radSign (ω.1 i) + isotropicPerturbTerm n i ω.2) / isotropicPerturbSigma n
theorem isotropicPerturbVec_def (n : ℕ) : isotropicPerturbVec n =
    fun (i : Fin n) (ω : (Fin n → Bool) × Fin (n + 1)) ↦
      (radSign (ω.1 i) + isotropicPerturbTerm n i ω.2) / isotropicPerturbSigma n := by rfl
@[simp, grind =] lemma isotropicPerturbVec_apply (n : ℕ) (i : Fin n)
    (ω : (Fin n → Bool) × Fin (n + 1)) : isotropicPerturbVec n i ω =
      (radSign (ω.1 i) + isotropicPerturbTerm n i ω.2) / isotropicPerturbSigma n := by rfl

private lemma isotropicPerturbSigma_bounds {n : ℕ} (hn4 : 4 ≤ n) :
    isotropicPerturbSigma n ^ 2 = (n : ℝ) / ((n : ℝ) - 2) ∧
      1 ≤ isotropicPerturbSigma n ∧ isotropicPerturbSigma n ≤ 2 := by
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  have hdiv : 1 + 2 / ((n : ℝ) - 2) = (n : ℝ) / ((n : ℝ) - 2) :=
    (by field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]; ring)
  have hpos : 0 ≤ (n : ℝ) / ((n : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
  refine ⟨by rw [isotropicPerturbSigma_def, Real.sq_sqrt (hdiv.symm ▸ hpos), hdiv],
    by rw [isotropicPerturbSigma_def, Real.le_sqrt zero_le_one (hdiv.symm ▸ hpos), one_pow, hdiv,
      le_div_iff₀ (by linarith)]; linarith,
    by rw [isotropicPerturbSigma_def, Real.sqrt_le_iff]
       exact ⟨by norm_num, by rw [hdiv, div_le_iff₀ (by linarith)]; linarith⟩⟩

private lemma isProbAux {n : ℕ} (hn4 : 4 ≤ n) :
    IsProbabilityMeasure (isotropicPerturbAuxMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin n))).map Fin.succ) :=
    isProbMap _ Fin.succ
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  exact ⟨by rw [isotropicPerturbAuxMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (div_nonneg zero_le_one (by linarith))
        (div_nonneg (by linarith) (by linarith)),
      show 1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) / ((n : ℝ) - 1) = 1 by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring, ENNReal.ofReal_one]⟩

/-- For even `n ≥ 4`, `isotropicPerturbMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_isotropicPerturbMeasure {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsProbabilityMeasure (isotropicPerturbMeasure n) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn; have := isProbAux hn4
  rw [isotropicPerturbMeasure_def]; infer_instance

private lemma auxMeasure_real_zero {n : ℕ} (hn4 : 4 ≤ n) :
    (isotropicPerturbAuxMeasure n).real {0} = 1 / ((n : ℝ) - 1) := by
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  rw [measureReal_def, isotropicPerturbAuxMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 0 MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show Fin.succ ⁻¹' ({0} : Set (Fin (n + 1))) = ∅ by ext r; simp]
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    measure_empty, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))

private lemma auxMeasure_real_succ {n : ℕ} (hn4 : 4 ≤ n) (r : Fin n) :
    (isotropicPerturbAuxMeasure n).real {r.succ} =
      ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  rw [measureReal_def, isotropicPerturbAuxMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 0 MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show Fin.succ ⁻¹' ({r.succ} : Set (Fin (n + 1))) = {r} by ext j; simp, uniformOn_univ,
    Measure.count_singleton, Set.indicator_of_notMem (by simp [(Fin.succ_ne_zero _).symm])]
  simp only [smul_eq_mul, mul_zero, zero_add, Fintype.card_fin, one_div]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]

private lemma integral_auxMeasure {n : ℕ} (hn4 : 4 ≤ n) (g : Fin (n + 1) → ℝ) :
    ∫ s, g s ∂(isotropicPerturbAuxMeasure n) = (1 / ((n : ℝ) - 1)) * g 0 +
      (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ r : Fin n, g r.succ := by
  have := isProbAux hn4; rw [integral_fintype Integrable.of_finite, Fin.sum_univ_succ]
  simp only [smul_eq_mul, auxMeasure_real_zero hn4, auxMeasure_real_succ hn4, ← Finset.mul_sum]

/-- For even `n ≥ 4`, `isotropicPerturbVec n` is exchangeable under `isotropicPerturbMeasure n`. -/
theorem isExchangeableVec_isotropicPerturbVec {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsExchangeableVec (isotropicPerturbMeasure n) (isotropicPerturbVec n) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn; have := isProbAux hn4
  rw [isExchangeableVec_iff]; intro π
  let π_aux : Fin (n + 1) → Fin (n + 1) := Fin.cases 0 fun r ↦ (π.symm r).succ
  have hmp_u : MeasurePreserving π.symm (uniformOn (Set.univ : Set (Fin n))) (uniformOn Set.univ) :=
    by simpa only [Finset.coe_univ] using
      measurePreserving_uniformOn_equiv (Finset.univ : Finset (Fin n)) π.symm (fun _ ↦ by simp)
  have hmp_aux : MeasurePreserving π_aux (isotropicPerturbAuxMeasure n)
      (isotropicPerturbAuxMeasure n) := ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply Measurable.of_discrete hs, isotropicPerturbAuxMeasure_def, add_apply,
      add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 MeasurableSet.of_discrete, Measure.dirac_apply' 0 hs,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete hs,
      show (π_aux ⁻¹' s).indicator (1 : Fin (n + 1) → ℝ≥0∞) 0 = s.indicator 1 0 from rfl,
      show Fin.succ ⁻¹' (π_aux ⁻¹' s) = π.symm ⁻¹' (Fin.succ ⁻¹' s) by ext r; rfl,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmp_u.map_eq]⟩
  have hterm : ∀ (i : Fin n) (s : Fin (n + 1)),
      isotropicPerturbTerm n i (π_aux s) = isotropicPerturbTerm n (π i) s := fun i s ↦ by
    cases s using Fin.cases with
    | zero => simp [π_aux, isotropicPerturbTerm_def, (Fin.succ_ne_zero _).symm]
    | succ r => simp [π_aux, isotropicPerturbTerm_def, Fin.succ_inj, Equiv.symm_apply_eq]
  rw [isotropicPerturbMeasure_def, show (fun ω i ↦ isotropicPerturbVec n (π i) ω) =
      (fun ω i ↦ isotropicPerturbVec n i ω) ∘ Prod.map (fun x : Fin n → Bool ↦ x ∘ π) π_aux by
    funext ω i; simp [Prod.map, hterm i ω.2],
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ((measurePreserving_perm_zeroSumRademacherMeasure n π).prod hmp_aux).map_eq]

/-- Every coordinate of `isotropicPerturbVec n` (`4 ≤ n`) is bounded in absolute value by `3`. -/
theorem abs_isotropicPerturbVec_le_three {n : ℕ} (hn4 : 4 ≤ n) (i : Fin n)
    (ω : (Fin n → Bool) × Fin (n + 1)) : |isotropicPerturbVec n i ω| ≤ 3 := by
  rcases ω with ⟨x, s⟩; have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  obtain ⟨_, hσ1, _⟩ := isotropicPerturbSigma_bounds hn4
  have hE : |isotropicPerturbTerm n i s| ≤ 2 := by
    cases s using Fin.cases with
    | zero => simp [isotropicPerturbTerm_def, (Fin.succ_ne_zero _).symm]
    | succ r =>
      simp only [isotropicPerturbTerm_def, Fin.succ_ne_zero, ↓reduceIte, zero_sub, abs_neg]
      split_ifs
      · rw [mul_one, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_le_iff₀ (by linarith)]; linarith
      · norm_num
  rw [isotropicPerturbVec_apply, abs_div, abs_of_pos (by linarith : 0 < isotropicPerturbSigma n)]
  exact (div_le_self (abs_nonneg _) hσ1).trans
    ((abs_add_le _ _).trans (by rw [abs_radSign]; linarith))

private lemma isotropicPerturbVec_sq_le_nine {n : ℕ} (hn4 : 4 ≤ n) (i : Fin n)
    (ω : (Fin n → Bool) × Fin (n + 1)) : isotropicPerturbVec n i ω ^ 2 ≤ 9 :=
  sq_abs (isotropicPerturbVec n i ω) ▸
    (pow_le_pow_left₀ (abs_nonneg _) (abs_isotropicPerturbVec_le_three hn4 i ω) 2).trans_eq
      (by norm_num)

private lemma isotropicPerturbVec_sq_succ_of_ne {n : ℕ} (hn4 : 4 ≤ n) {i r : Fin n} (hir : r ≠ i)
    (x : Fin n → Bool) : isotropicPerturbVec n i (x, r.succ) ^ 2 = 1 - 2 / (n : ℝ) := by
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  rw [isotropicPerturbVec_apply, show isotropicPerturbTerm n i r.succ = 0 by
    simp [isotropicPerturbTerm_def, hir], add_zero, div_pow, radSign_sq,
    (isotropicPerturbSigma_bounds hn4).1]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]

/-- For even `n ≥ 4`, `isotropicPerturbVec n` is isotropic under `isotropicPerturbMeasure n`. -/
theorem isIsotropicVec_isotropicPerturbVec {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsIsotropicVec (isotropicPerturbMeasure n) (isotropicPerturbVec n) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn; have := isProbAux hn4
  have := isProbabilityMeasure_isotropicPerturbMeasure hn hn4
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  have hn0 : (n : ℝ) ≠ 0 := (by linarith); have hn1 : (n : ℝ) - 1 ≠ 0 := (by linarith)
  have hn2 : (n : ℝ) - 2 ≠ 0 := (by linarith)
  obtain ⟨hσ_sq, _, _⟩ := isotropicPerturbSigma_bounds hn4
  let E := isotropicPerturbTerm n; let σ := isotropicPerturbSigma n
  set ν := isotropicPerturbAuxMeasure n
  have hi : ∀ {f : Fin (n + 1) → ℝ}, Integrable f ν := Integrable.of_finite
  have hE1 : ∀ i : Fin n, ∫ s, E i s ∂ν = 0 := fun i ↦ by
    rw [integral_auxMeasure hn4]
    simp only [E, isotropicPerturbTerm_def, ↓reduceIte, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero,
      zero_sub, Fin.succ_inj, mul_zero, sub_zero]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hn0, hn1, hn2]; ring
  rw [isIsotropicVec_iff]
  refine ⟨fun _ ↦ MemLp.of_discrete, fun i ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_⟩
  · rw [isotropicPerturbMeasure_def, integral_prod _ Integrable.of_finite]
    rw [show (fun x ↦ ∫ s, isotropicPerturbVec n i (x, s) ∂ν) = fun x ↦ radSign (x i) / σ from
      funext fun x ↦ by
        simp only [isotropicPerturbVec_apply, add_div]
        rw [integral_add hi hi, integral_const, probReal_univ, one_smul, integral_div, hE1 i,
          zero_div, add_zero]]
    simp_rw [div_eq_mul_inv, integral_mul_const]
    simpa only [zeroSumRademacherVec_apply, zero_mul] using
      congrArg (· * σ⁻¹) (integral_zeroSumRademacherVec_eq_zero hn i)
  · have hE2 : ∫ s, E i s ^ 2 ∂ν = 2 / ((n : ℝ) - 2) := by
      rw [integral_auxMeasure hn4]
      simp_rw [show ∀ r : Fin n, E i r.succ ^ 2 =
          ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (if r = i then 1 else 0) by
        intro r; simp only [E, isotropicPerturbTerm_def, Fin.succ_ne_zero, ↓reduceIte, zero_sub,
          Fin.succ_inj]; split_ifs <;> ring]
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte, E, isotropicPerturbTerm_def,
        (Fin.succ_ne_zero _).symm, mul_zero, sub_zero, one_pow]; field_simp [hn0, hn1, hn2]; ring
    rw [isotropicPerturbMeasure_def, integral_prod _ Integrable.of_finite,
      show (fun x ↦ ∫ s, isotropicPerturbVec n i (x, s) ^ 2 ∂ν) = fun _ ↦ (1 : ℝ) from
        funext fun x ↦ by
          simp_rw [show ∀ s, isotropicPerturbVec n i (x, s) ^ 2 =
              (1 + 2 * radSign (x i) * E i s + E i s ^ 2) / σ ^ 2 by
            intro s; rw [isotropicPerturbVec_apply, div_pow]; ring_nf; rw [radSign_sq]; ring,
            div_eq_mul_inv, integral_mul_const]
          rw [integral_add hi hi, integral_add hi hi, integral_const, probReal_univ, one_smul,
            integral_const_mul, hE1 i, hE2, mul_zero, add_zero, hσ_sq]; field_simp [hn0, hn2]; ring,
      integral_const, probReal_univ, one_smul]
  · have hE_ij : ∫ s, E i s * E j s ∂ν = 1 / ((n : ℝ) - 1) := by
      rw [integral_auxMeasure hn4]
      simp_rw [show ∀ r : Fin n, E i r.succ * E j r.succ = 0 by
        intro r; simp only [E, isotropicPerturbTerm_def, Fin.succ_ne_zero, ↓reduceIte, zero_sub,
          Fin.succ_inj]; split_ifs with h1 h2 <;> first | exact (h (h1.symm.trans h2)).elim | ring]
      simp [E, isotropicPerturbTerm_def, (Fin.succ_ne_zero _).symm]
    rw [isotropicPerturbMeasure_def, integral_prod _ Integrable.of_finite,
      show (fun x ↦ ∫ s, isotropicPerturbVec n i (x, s) * isotropicPerturbVec n j (x, s) ∂ν) =
          fun x ↦ (radSign (x i) * radSign (x j) + 1 / ((n : ℝ) - 1)) / σ ^ 2 from
        funext fun x ↦ by
          simp_rw [show ∀ s, isotropicPerturbVec n i (x, s) * isotropicPerturbVec n j (x, s) =
              ((radSign (x i) * radSign (x j) + radSign (x i) * E j s) +
                (radSign (x j) * E i s + E i s * E j s)) / σ ^ 2 by
            intro s; simp only [isotropicPerturbVec_apply]; rw [div_mul_div_comm, ← sq]; ring,
            div_eq_mul_inv, integral_mul_const]
          rw [integral_add hi hi, integral_add hi hi, integral_add hi hi, integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_const_mul, hE1 j, hE1 i, hE_ij]
          ring]
    simp_rw [div_eq_mul_inv, integral_mul_const]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul]
    have hcov := integral_zeroSumRademacherVec_mul hn (by omega) h
    simp only [zeroSumRademacherVec_apply] at hcov; rw [hcov]; ring

private lemma integral_abs_perturb_le {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (f : (Fin n → Bool) × Fin (n + 1) → ℝ) {A B : ℝ}
    (h0 : ∀ x, |f (x, 0)| ≤ A) (hs : ∀ x, ∑ r : Fin n, |f (x, r.succ)| ≤ B) :
    ∫ ω, |f ω| ∂(isotropicPerturbMeasure n) ≤ (2 * A + B) / (n : ℝ) := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn; have := isProbAux hn4
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  rw [isotropicPerturbMeasure_def, integral_prod _ Integrable.of_finite]
  refine (integral_mono Integrable.of_finite (integrable_const ((2 * A + B) / (n : ℝ)))
    fun x ↦ ?_).trans_eq (by simp)
  rw [integral_auxMeasure hn4]
  linarith [mul_le_mul (show 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith) (h0 x) (abs_nonneg _)
      (by positivity),
    mul_le_mul (show ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (n : ℝ) by
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]; nlinarith)
      (hs x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity),
    show (2 / (n : ℝ)) * A + (1 / (n : ℝ)) * B = (2 * A + B) / (n : ℝ) by ring]

private lemma vecOsc_subvec_isotropicPerturbVec_le {n m : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    vecOsc hm2 (isotropicPerturbMeasure n)
      (fun j : Fin m ↦ isotropicPerturbVec n ⟨j.1, by omega⟩) ≤ 26 / (n : ℝ) := by
  let Y : Fin m → ((Fin n → Bool) × Fin (n + 1)) → ℝ :=
    fun j ω ↦ isotropicPerturbVec n ⟨j.1, by omega⟩ ω
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  rw [vecOsc_eq_of_sq_eq_one hm2
    ((isIsotropicVec_iff.mp (isIsotropicVec_isotropicPerturbVec hn hn4)).2.2.1 ⟨0, by omega⟩)]
  refine (integral_abs_perturb_le hn hn4 (fun ω ↦ (1 / (m : ℝ)) * (∑ j : Fin m, Y j ω ^ 2) - 1)
    (A := 8) (B := 10) (fun x ↦ ?_) (fun x ↦ ?_)).trans_eq (by ring)
  · have hsum9 : (1 / (m : ℝ)) * ∑ j : Fin m, Y j (x, 0) ^ 2 ≤ 9 :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        isotropicPerturbVec_sq_le_nine hn4 _ (x, 0)) (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne'])
    have hsum0 : 0 ≤ (1 / (m : ℝ)) * ∑ j : Fin m, Y j (x, 0) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hr_le : ∀ r : Fin n, |(1 / (m : ℝ)) * (∑ j : Fin m, Y j (x, r.succ) ^ 2) - 1| ≤
        2 / (n : ℝ) + (8 / (m : ℝ)) *
          ∑ j : Fin m, (if (⟨j.1, by omega⟩ : Fin n) = r then (1 : ℝ) else 0) := fun r ↦ by
      have hpt : ∀ j : Fin m, |Y j (x, r.succ) ^ 2 - 1| ≤
          2 / (n : ℝ) + 8 * (if (⟨j.1, by omega⟩ : Fin n) = r then 1 else 0) := fun j ↦ by
        by_cases hjr : (⟨j.1, by omega⟩ : Fin n) = r
        · simp only [hjr, ↓reduceIte, mul_one, Y]
          have h8 : |isotropicPerturbVec n r (x, r.succ) ^ 2 - 1| ≤ 8 :=
            abs_le.mpr ⟨by linarith [sq_nonneg (isotropicPerturbVec n r (x, r.succ))],
              by linarith [isotropicPerturbVec_sq_le_nine hn4 r (x, r.succ)]⟩
          linarith [show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity]
        · simp only [hjr, ↓reduceIte, mul_zero, add_zero, Y,
            isotropicPerturbVec_sq_succ_of_ne hn4 (Ne.symm hjr) x]
          rw [show 1 - 2 / (n : ℝ) - 1 = -(2 / (n : ℝ)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
      rw [show (1 / (m : ℝ)) * (∑ j : Fin m, Y j (x, r.succ) ^ 2) - 1 =
          (1 / (m : ℝ)) * ∑ j : Fin m, (Y j (x, r.succ) ^ 2 - 1) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hm_pos.ne'], abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hpt j)) (by positivity)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hm_pos.ne']
    refine (Finset.sum_le_sum fun r _ ↦ hr_le r).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [show (n : ℝ) ≠ 0 by linarith, hm_pos.ne']; norm_num

/-- **Oscillation bound for `isotropicPerturbVec`**: for even `n ≥ 4`,
`vecOsc _ (isotropicPerturbMeasure n) (isotropicPerturbVec n) ≤ 26 / n`. -/
theorem vecOsc_isotropicPerturbVec_le {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    vecOsc (by omega : 2 ≤ n) (isotropicPerturbMeasure n) (isotropicPerturbVec n) ≤
      26 / (n : ℝ) := vecOsc_subvec_isotropicPerturbVec_le hn hn4 (by omega) le_rfl

/-- **Fourth cross-moment bound for `isotropicPerturbVec`**: for even `n ≥ 4`,
`|∫ ω, X_0(ω)^2 * X_1(ω)^2 ∂P - 1| ≤ 324 / n`. -/
theorem abs_fourthCross_isotropicPerturbVec_sub_one_le {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    |(∫ ω, isotropicPerturbVec n ⟨0, by omega⟩ ω ^ 2 *
        isotropicPerturbVec n ⟨1, by omega⟩ ω ^ 2 ∂(isotropicPerturbMeasure n)) - 1| ≤
      324 / (n : ℝ) := by
  let P := isotropicPerturbMeasure n; let X := isotropicPerturbVec n
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have := isProbabilityMeasure_isotropicPerturbMeasure hn hn4
  have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
  let H : (Fin n → Bool) × Fin (n + 1) → ℝ := fun ω ↦ X i0 ω ^ 2 * X i1 ω ^ 2 - 1
  have hH80 : ∀ ω, |H ω| ≤ 80 := fun ω ↦ abs_le.mpr
    ⟨by linarith [mul_nonneg (sq_nonneg (X i0 ω)) (sq_nonneg (X i1 ω))], by
      have hp : X i0 ω ^ 2 * X i1 ω ^ 2 ≤ 81 := (mul_le_mul (isotropicPerturbVec_sq_le_nine hn4 i0
        ω) (isotropicPerturbVec_sq_le_nine hn4 i1 ω) (sq_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
      dsimp [H]; linarith⟩
  rw [show (∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P) - 1 = ∫ ω, H ω ∂P by
    rw [show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P by simp,
      ← integral_sub Integrable.of_finite (integrable_const 1)]]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm H).trans ?_
  simp_rw [Real.norm_eq_abs]
  refine (integral_abs_perturb_le hn hn4 H (A := 80) (B := 164)
    (fun x ↦ hH80 (x, 0)) fun x ↦ ?_).trans_eq (by ring)
  have hsucc : ∀ r : Fin n, |H (x, r.succ)| ≤
      4 / (n : ℝ) + 80 * (if r = i0 then 1 else 0) + 80 * (if r = i1 then 1 else 0) := fun r ↦ by
    by_cases hr0 : r = i0
    · subst hr0; simp only [↓reduceIte, mul_one]
      linarith [hH80 (x, i0.succ), show (0 : ℝ) ≤ 4 / (n : ℝ) by positivity,
        show (0 : ℝ) ≤ 80 * (if i0 = i1 then (1 : ℝ) else 0) by split_ifs <;> norm_num]
    · by_cases hr1 : r = i1
      · subst hr1; simp only [hr0, ↓reduceIte, mul_zero, add_zero, mul_one]
        linarith [hH80 (x, i1.succ), show (0 : ℝ) ≤ 4 / (n : ℝ) by positivity]
      · simp only [hr0, hr1, ↓reduceIte, mul_zero, add_zero, H, X,
          isotropicPerturbVec_sq_succ_of_ne hn4 hr0 x, isotropicPerturbVec_sq_succ_of_ne hn4 hr1 x]
        rw [show (1 - 2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) - 1 = -((4 * (n : ℝ) - 4) / (n : ℝ) ^ 2) by
          field_simp [show (n : ℝ) ≠ 0 by linarith]; ring, abs_neg,
          abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
          div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  refine (Finset.sum_le_sum fun r _ ↦ hsucc r).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by linarith)]; norm_num

private lemma sum_isotropicPerturbTerm_succ {n k : ℕ} (hkn : k ≤ n) (r : Fin n) :
    ∑ i : Fin k, isotropicPerturbTerm n ⟨i.1, by omega⟩ r.succ =
      if r.1 < k then -((n : ℝ) / ((n : ℝ) - 2)) else 0 := by
  simp only [isotropicPerturbTerm_def, Fin.succ_ne_zero, ↓reduceIte, zero_sub, Fin.succ_inj]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; by_cases hrk : r.1 < k
  · simp_rw [show ∀ i : Fin k, (r = ⟨i.1, by omega⟩) ↔ i = ⟨r.1, hrk⟩ by
      intro i; simp [Fin.ext_iff, eq_comm]]; simp [hrk]
  · simp [hrk, show ∀ i : Fin k, ¬(r = ⟨i.1, by omega⟩) from
      fun i h ↦ hrk (by have := congrArg Fin.val h; dsimp at this; omega)]

/-- **Anticoncentration Kolmogorov lower bound for `isotropicPerturbVec`**: for every even
`n ≥ 12` and `1 ≤ k ≤ n`,
`1 / (40 * √k) ≤ kolmogorovSmirnovDist (Law((X_0 + ⋯ + X_{k-1}) / √k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_isotropicPerturbVec_ge_inv_sqrt {n k : ℕ} (hn : Even n)
    (hn12 : 12 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 / (40 * Real.sqrt (k : ℝ)) ≤ kolmogorovSmirnovDist ((isotropicPerturbMeasure n).map
      fun ω ↦ (∑ i : Fin k, isotropicPerturbVec n ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
      (gaussianReal 0 1) := by
  have := isProbabilityMeasure_isotropicPerturbMeasure hn (by omega)
  obtain ⟨_, hσ1, hσ2⟩ := isotropicPerturbSigma_bounds (n := n) (by omega)
  have hn_r : (12 : ℝ) ≤ n := (by exact_mod_cast hn12)
  simp_rw [isotropicPerturbVec_apply, ← Finset.sum_div, Finset.sum_add_distrib,
    ← zeroSumPartialSum_def n k hkn, div_div]
  simpa [show (20 : ℝ) * 2 = 40 by norm_num] using
    kolmogorovSmirnovDist_ge_of_avoid_quarter_interval (isotropicPerturbMeasure n) hk1 hσ1 hσ2
      (fun ω ↦ zeroSumPartialSum n k hkn ω.1 +
        ∑ i : Fin k, isotropicPerturbTerm n ⟨i.1, by omega⟩ ω.2) fun ⟨x, s⟩ hmem ↦ by
      obtain ⟨a, _, ha⟩ := exists_int_of_sum_radSign (fun i : Fin k ↦ x ⟨i.1, by omega⟩)
      have ha' : zeroSumPartialSum n k hkn x = (a : ℝ) := (zeroSumPartialSum_def n k hkn x).trans ha
      cases s using Fin.cases with
      | zero =>
        rw [ha', show ∑ i : Fin k, isotropicPerturbTerm n ⟨i.1, by omega⟩ 0 = (k : ℝ) by
          simp [isotropicPerturbTerm_def], ← Int.cast_natCast k, ← Int.cast_add] at hmem
        exact no_int_in_quarter_three_quarters (a + k) hmem
      | succ r =>
        rw [ha', sum_isotropicPerturbTerm_succ hkn r] at hmem; by_cases hrk : r.1 < k
        · simp only [hrk, ↓reduceIte] at hmem
          rw [show (a : ℝ) + -((n : ℝ) / ((n : ℝ) - 2)) = ((a - 1 : ℤ) : ℝ) - 2 / ((n : ℝ) - 2) by
            push_cast; field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]; ring] at hmem
          have hθ0 : 0 ≤ 2 / ((n : ℝ) - 2) := div_nonneg zero_le_two (by linarith)
          have hθ5 : 2 / ((n : ℝ) - 2) ≤ 1 / 5 := (by rw [div_le_iff₀ (by linarith)]; linarith)
          rcases le_or_gt (a - 1) 0 with hm0 | hm1
          · linarith [show ((a - 1 : ℤ) : ℝ) ≤ 0 by exact_mod_cast hm0, hmem.1]
          · linarith [show (1 : ℝ) ≤ ((a - 1 : ℤ) : ℝ) by exact_mod_cast (by omega : 1 ≤ a - 1),
              hmem.2]
        · simp only [hrk, ↓reduceIte, add_zero] at hmem
          exact no_int_in_quarter_three_quarters a hmem

/-- **Combined linear-rate Kolmogorov lower bound for `isotropicPerturbVec`**: for every even
`n ≥ 28000 ^ 3` and `1 ≤ k` with `14 * k ≤ n`,
`(1 / 4000000) * (k / n) ≤ kolmogorovSmirnovDist (Law((X_0 + ⋯ + X_{k-1}) / √k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_isotropicPerturbVec_ge {n k : ℕ} (hn : Even n)
    (hn_big : 28000 ^ 3 ≤ n) (hk1 : 1 ≤ k) (hkn14 : 14 * k ≤ n) :
    (1 / 4000000 : ℝ) * ((k : ℝ) / (n : ℝ)) ≤
      kolmogorovSmirnovDist ((isotropicPerturbMeasure n).map fun ω ↦
        (∑ i : Fin k, isotropicPerturbVec n ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
        (gaussianReal 0 1) := by
  rcases le_or_gt (2000 * (n : ℝ) ^ (2 / 3 : ℝ)) (k : ℝ) with hk_ge | hk_lt
  · obtain ⟨hk16, hsqk_ge, _, hinv_nm1⟩ := large_regime_aux_bounds hn_big hk_ge
    have hn4 : 4 ≤ n := (by omega); have hkn : k ≤ n := (by omega)
    have := isProbabilityMeasure_zeroSumRademacherMeasure hn; have := isProbAux hn4
    have := isProbabilityMeasure_isotropicPerturbMeasure hn hn4
    obtain ⟨_, hσ1, _⟩ := isotropicPerturbSigma_bounds hn4
    have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
    have hn_r : (4 : ℝ) ≤ n := (by exact_mod_cast hn4)
    let ZX : (Fin n → Bool) × Fin (n + 1) → ℝ :=
      fun ω ↦ (∑ i : Fin k, isotropicPerturbVec n ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ)
    have : IsProbabilityMeasure ((isotropicPerturbMeasure n).map ZX) := isProbMap _ ZX
    let A : Set (Fin n → Bool) :=
      {x | zeroSumPartialSum n k hkn x / Real.sqrt (k : ℝ) ∈ Set.Ioc (-1 / 2) (1 / 2)}
    let Aedge : Set (Fin n → Bool) := {x | zeroSumPartialSum n k hkn x / Real.sqrt (k : ℝ) ∈
      Set.Ioc (-1 / 2) (-1 / 2 + 2 / Real.sqrt (k : ℝ))}
    let Bbad : Set (Fin (n + 1)) := {s | ∃ r : Fin n, r.1 < k ∧ s = r.succ}
    have hinc : A ×ˢ (Set.univ : Set (Fin (n + 1))) ⊆ (ZX ⁻¹' Set.Ioc (-1 / 2) (1 / 2)) ∪
        ((Set.univ ×ˢ ({0} : Set (Fin (n + 1)))) ∪ (Aedge ×ˢ Bbad)) := by
      rintro ⟨x, s⟩ ⟨hxA, _⟩; cases s using Fin.cases with
      | zero => exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      | succ r =>
        by_cases hbad : x ∈ Aedge ∧ r.1 < k
        · exact Or.inr (Or.inr ⟨hbad.1, r, hbad.2, rfl⟩)
        · left; simp only [Set.mem_preimage, Set.mem_Ioc, ZX, isotropicPerturbVec_apply,
            ← Finset.sum_div, Finset.sum_add_distrib, ← zeroSumPartialSum_def n k hkn, div_div,
            sum_isotropicPerturbTerm_succ hkn r]
          have hx1 := (lt_div_iff₀ hsqk_pos).mp hxA.1; have hx2 := (div_le_iff₀ hsqk_pos).mp hxA.2
          have hdp : 0 < isotropicPerturbSigma n * Real.sqrt (k : ℝ) := by positivity
          rw [lt_div_iff₀ hdp, div_le_iff₀ hdp]
          have hσg := le_mul_of_one_le_left hsqk_pos.le hσ1
          have hrat : (n : ℝ) / ((n : ℝ) - 2) ≤ 2 := (by rw [div_le_iff₀ (by linarith)]; linarith)
          have hrat0 : 0 ≤ (n : ℝ) / ((n : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
          by_cases hrk : r.1 < k
          · have hgt : -1 / 2 + 2 / Real.sqrt (k : ℝ) <
                zeroSumPartialSum n k hkn x / Real.sqrt (k : ℝ) :=
              (by by_contra hle; push Not at hle; exact hbad ⟨⟨hxA.1, hle⟩, hrk⟩)
            rw [lt_div_iff₀ hsqk_pos, show (-1 / 2 + 2 / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) =
              -(Real.sqrt (k : ℝ) / 2) + 2 by field_simp [hsqk_pos.ne']] at hgt
            simp only [hrk, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
          · simp only [hrk, ↓reduceIte, add_zero]; exact ⟨by linarith, by linarith⟩
    have hpr : ∀ U V, (isotropicPerturbMeasure n).real (U ×ˢ V) =
        (zeroSumRademacherMeasure n).real U * (isotropicPerturbAuxMeasure n).real V := fun U V ↦ by
      rw [measureReal_def, isotropicPerturbMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
    have hBbad : (isotropicPerturbAuxMeasure n).real Bbad ≤ (k : ℝ) / (n : ℝ) := by
      have hsubB : Bbad ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)),
          ({(⟨i.1, by omega⟩ : Fin n).succ} : Set (Fin (n + 1))) :=
        fun s ⟨r, hr, hs⟩ ↦ Set.mem_biUnion (Finset.mem_univ ⟨r.1, hr⟩) (by simpa using hs)
      refine ((measureReal_mono (μ := isotropicPerturbAuxMeasure n) hsubB
        (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
      simp only [auxMeasure_real_succ hn4, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rw [mul_div_assoc', ← div_mul_div_comm]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    have hsub := (measureReal_mono (μ := isotropicPerturbMeasure n) hinc
      (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [hpr, probReal_univ, mul_one, hpr, probReal_univ, one_mul, auxMeasure_real_zero hn4, hpr,
      ← map_measureReal_apply Measurable.of_discrete measurableSet_Ioc] at hsub
    have hedge : (zeroSumRademacherMeasure n).real Aedge *
        (isotropicPerturbAuxMeasure n).real Bbad ≤ (1 / 1000 : ℝ) * ((k : ℝ) / (n : ℝ)) :=
      mul_le_mul ((measureReal_Ioc_edge_zeroSum_le hn hk16 hkn14).trans
        (show 168 / Real.sqrt (k : ℝ) ≤ 1 / 1000 by rw [div_le_iff₀ hsqk_pos]; linarith))
        hBbad measureReal_nonneg (by norm_num)
    dsimp only [A] at hsub
    have hks := abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
      ((isotropicPerturbMeasure n).map ZX) (gaussianReal 0 1) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    linarith [measureReal_Ioc_zeroSum_sub_gaussian_ge hn hn_big hk_ge hkn14,
      le_abs_self (((isotropicPerturbMeasure n).map ZX).real (Set.Ioc (-1 / 2) (1 / 2)) -
        (gaussianReal 0 1).real (Set.Ioc (-1 / 2) (1 / 2))),
      show 0 ≤ (k : ℝ) / (n : ℝ) by positivity]
  · linarith [inv_sqrt_ge_linear_of_le_two_thirds (by omega : 1 ≤ n) hk1 hk_lt.le,
      kolmogorovSmirnovDist_isotropicPerturbVec_ge_inv_sqrt hn (by omega) hk1 (by omega),
      show 1 / (40 * Real.sqrt (k : ℝ)) = (1 / 40 : ℝ) * (1 / Real.sqrt (k : ℝ)) by ring]

/-- **Optimality of the linear `O(k / m)` Berry–Esseen error term and the `k = O(m^{2/3})`
threshold**: for `m ≥ 28000 ^ 3`, restricting `isotropicPerturbVec (14 * m)` to its first `m`
coordinates yields a finite probability space `(Ω, P)` and an exchangeable, isotropic random vector
`Y : Fin m → Ω → ℝ` bounded by `3` with `vecOsc ≤ 2 / m` and `|∫ Y_0^2 * Y_1^2 ∂P - 1| ≤ 24 / m`
such that `(1 / 56000000) * (k / m) ≤ d_K(Z_k, N(0, 1))` for all `1 ≤ k ≤ m`, and any `B / √k`
bound forces `k ≤ (56000000 * B)^{2/3} * m^{2/3}`. -/
theorem exists_linear_rate_optimality_vec {m : ℕ} (hm : 28000 ^ 3 ≤ m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Fin m → Ω → ℝ),
      IsExchangeableVec P Y ∧ IsIsotropicVec P Y ∧ (∀ j ω, |Y j ω| ≤ 3) ∧
        vecOsc (by omega : 2 ≤ m) P Y ≤ 2 / (m : ℝ) ∧
        |(∫ ω, Y ⟨0, by omega⟩ ω ^ 2 * Y ⟨1, by omega⟩ ω ^ 2 ∂P) - 1| ≤ 24 / (m : ℝ) ∧
        (∀ k : ℕ, 1 ≤ k → (hk : k ≤ m) →
          (1 / 56000000 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤ kolmogorovSmirnovDist
            (P.map fun ω ↦ (∑ i : Fin k, Y ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
            (gaussianReal 0 1)) ∧
        (∀ (k : ℕ) (B : ℝ), 1 ≤ k → (hk : k ≤ m) → 0 ≤ B →
          kolmogorovSmirnovDist
            (P.map fun ω ↦ (∑ i : Fin k, Y ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
            (gaussianReal 0 1) ≤ B / Real.sqrt (k : ℝ) →
          (k : ℝ) ≤ (56000000 * B) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) := by
  let n : ℕ := 14 * m; have hn : Even n := ⟨7 * m, by omega⟩
  have hn4 : 4 ≤ n := (by omega); have hn_big : 28000 ^ 3 ≤ n := (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_eq : (n : ℝ) = 14 * (m : ℝ) := (by dsimp [n]; push_cast; rfl)
  let P := isotropicPerturbMeasure n
  let Y : Fin m → ((Fin n → Bool) × Fin (n + 1)) → ℝ :=
    fun j ω ↦ isotropicPerturbVec n ⟨j.1, by omega⟩ ω
  have hIsoX := isIsotropicVec_iff.mp (isIsotropicVec_isotropicPerturbVec hn hn4)
  have hExchY : IsExchangeableVec P Y := isExchangeableVec_iff.mpr fun π ↦ by
    let π' : Equiv.Perm (Fin n) :=
      ⟨fun i ↦ if hi : i.1 < m then ⟨(π ⟨i.1, hi⟩).1, by omega⟩ else i,
       fun i ↦ if hi : i.1 < m then ⟨(π.symm ⟨i.1, hi⟩).1, by omega⟩ else i,
       fun i ↦ by by_cases hi : i.1 < m <;> simp [hi],
       fun i ↦ by by_cases hi : i.1 < m <;> simp [hi]⟩
    have hres : Measurable (fun (z : Fin n → ℝ) (j : Fin m) ↦ z ⟨j.1, by omega⟩) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [show (fun ω j ↦ Y (π j) ω) = (fun (z : Fin n → ℝ) (j : Fin m) ↦ z ⟨j.1, by omega⟩) ∘
          fun ω i ↦ isotropicPerturbVec n (π' i) ω by funext ω j; simp [Y, π', j.2],
      ← Measure.map_map hres Measurable.of_discrete,
      isExchangeableVec_iff.mp (isExchangeableVec_isotropicPerturbVec hn hn4) π',
      Measure.map_map hres Measurable.of_discrete]; rfl
  have hLin : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ m) → (1 / 56000000 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤
      kolmogorovSmirnovDist
        (P.map fun ω ↦ (∑ i : Fin k, Y ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
        (gaussianReal 0 1) := fun k hk1 hkm ↦ by
    have h := kolmogorovSmirnovDist_isotropicPerturbVec_ge hn hn_big hk1 (by omega : 14 * k ≤ n)
    rwa [show (1 / 4000000 : ℝ) * ((k : ℝ) / (n : ℝ)) =
      (1 / 56000000 : ℝ) * ((k : ℝ) / (m : ℝ)) by rw [hn_eq]; ring] at h
  refine ⟨(Fin n → Bool) × Fin (n + 1), inferInstance, P,
    isProbabilityMeasure_isotropicPerturbMeasure hn hn4, Y, hExchY,
    isIsotropicVec_iff.mpr ⟨fun j ↦ hIsoX.1 ⟨j.1, by omega⟩, fun j ↦ hIsoX.2.1 ⟨j.1, by omega⟩,
      fun j ↦ hIsoX.2.2.1 ⟨j.1, by omega⟩, fun i j hij ↦
        hIsoX.2.2.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ fun h ↦ hij (Fin.ext (Fin.mk.inj h))⟩,
    fun j ω ↦ abs_isotropicPerturbVec_le_three hn4 _ ω,
    (vecOsc_subvec_isotropicPerturbVec_le hn hn4 (by omega) (by omega)).trans
      (by rw [hn_eq, div_le_div_iff₀ (by positivity) hm_pos]; linarith),
    (abs_fourthCross_isotropicPerturbVec_sub_one_le hn hn4).trans
      (by rw [hn_eq, div_le_div_iff₀ (by positivity) hm_pos]; linarith),
    hLin, fun k B hk1 hkm hB0 hks_le ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; have hcomb := (hLin k hk1 hkm).trans hks_le
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hk_pos)] at hcomb
  refine (pow_le_pow_iff_left₀ hk_pos.le (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  have hsq := pow_le_pow_left₀ (by positivity)
    (by linarith : (k : ℝ) * Real.sqrt (k : ℝ) ≤ 56000000 * B * (m : ℝ)) 2
  rw [mul_pow, Real.sq_sqrt hk_pos.le, show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring] at hsq
  rwa [mul_pow, rpow_two_thirds_pow_three (by positivity),
    rpow_two_thirds_pow_three hm_pos.le, ← mul_pow]
end IsotropicPerturbation
end Papers.arxiv_2205_00708
