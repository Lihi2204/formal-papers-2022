module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.UnknownFlipDisproofPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Flip Recovery and Case-2 Disproofs of Theorem 6 for Algorithm 1

High-flip recovery corollary and formal Case-2 disproofs of Theorem
`\ref{thm: Estimation error for algorithm}` (`arXiv:2206.02455`
`markov-estimation-arxiv.tex:918-944`, Eqs. (12)--(13)) under standard Lean axioms for
`arXiv:2206.02455` (using the scale constructions, `thm6_standing_hypotheses_nonempty`, and 1D
toolkit from `UnknownFlipDisproofPrep.lean`):

1. **Constant-flip recovery**: `unknownFlipEstimator_highFlip_highProb_le` establishes that
   verbatim Algorithm 1 (`unknownFlipEstimator`) recovers Eq. (12)/(13) (up to `√(lamδ * lamθ)`
   and numerical constants) whenever `1 / 32 ≤ δ ≤ 1 / 2`.
2. **Step-C gain-mismatch sensitivity**: `abs_gainSecondMoment_sub_ge_of_le` lower-bounds
   `|gainSecondMoment k δ - gainSecondMoment k δ'|` by `(3 / 8) * k * |δ - δ'|`.
3. **Case-2 disproofs of Theorem 6**:
   - `not_thm6_stepC_mismatch` refutes Eq. (12) for `unknownFlipEstimatorWith cB` for every
     `cB : ℝ`, `lamθ, lamδ ≥ 1`, and `c₁, Cp ≥ 0` via the Step-C gain-mismatch bias `(1 / δ)` at
     `‖θ‖ = √δ`.
   - `not_thm6_unknownFlipEstimator` specializes to literal Algorithm 1 (`cB = 64`), universally
     quantified over sample-size thresholds `N₀`.
   - `not_thm6_literal_stepB_threshold` proves that literal Algorithm 1 (`cB = 64`) also fails on
     Eq. (12) inside the intermediate regime `t_mid < ‖θ‖ ≤ √δ` where Step B halts prematurely.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section `\ref{sec:Mean-estimation-under}`,
    Algorithm `\ref{alg:Mean estimation with unknown delta}`,
    Theorem `\ref{thm: Estimation error for algorithm}`, Eqs. (12)--(13).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2206_02455

/-! ### 1. Constant-Flip Recovery Corollary (`1 / 32 ≤ δ ≤ 1 / 2`) -/

section HighFlipCorollary

/-- When the flip probability is bounded away from zero (`1 / 32 ≤ δ ≤ 1 / 2`), literal Algorithm
1 (`unknownFlipEstimator`) recovers the target piecewise rate of Theorem 6 up to a factor
`25000 * √(lamδ * lamθ) * log n`. -/
theorem unknownFlipEstimator_highFlip_highProb_le {n d : ℕ} {lamθ lamδ δ : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hδ_low : 1 / 32 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hlamθ : 35 ≤ lamθ) (hlamδ : 1 ≤ lamδ)
    (hdim : (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16)
    (θ : EuclideanSpace ℝ (Fin d)) :
    1 - 24 / (n : ℝ) ≤
      (gaussianMarkovMeasure (3 * n) d δ θ).real
        {X | signLoss (unknownFlipEstimator lamθ lamδ X) θ ≤
          25000 * Real.sqrt (lamδ * lamθ) * Real.log n *
            thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖} := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ_low' : 1 / (n : ℝ) ≤ δ :=
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn)).trans hδ_low
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) hδ_low
  refine (unknownFlipEstimatorWith_mismatch_highProb_le (cB := 64) hn hd hδ_low' hδ1
    (le_refl 64) hlamθ hlamδ hdim θ).trans (measureReal_mono (fun X hX ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hX ⊢; rw [unknownFlipEstimator_def]
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
  set T := thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖; set K := Real.sqrt (lamδ * lamθ)
  have ⟨_, hL, hdn_le, hr70, _, _, _, _⟩ := thm6_dim_regime_bounds hn hd hlamθ hdim
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hT0 : 0 ≤ T := thm6TargetRate_nonneg (norm_nonneg θ)
  have hK1 : 1 ≤ K := Real.one_le_sqrt.mpr (by nlinarith only [hlamθ, hlamδ])
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hinv_δ : 1 / δ ≤ 32 := (div_le_iff₀ hδ_pos).mpr (by linarith only [hδ_low])
  have hsqrt_inv_δ : Real.sqrt (1 / δ) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hinv_δ]⟩
  set qmid : ℝ := Real.sqrt (24 * lamδ * lamθ * L) * ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4)
  set t1 : ℝ := if U < ‖θ‖ ∧ ‖θ‖ < 1 then L * (1 / (δ * ‖θ‖)) * r else 0
  set t2 : ℝ := if Real.sqrt (δ * d) < ‖θ‖ ∧ U < ‖θ‖ ∧ ‖θ‖ < 1 then
    L * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0
  set t3 : ℝ := if 1 < ‖θ‖ ∧ ‖θ‖ ≤ qmid then L * r else 0
  set t4 : ℝ := if qmid < ‖θ‖ ∧ ‖θ‖ ≤ Real.sqrt ((3 / 2 : ℝ) * 64 * lamδ * lamθ * L) *
    ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then L * (1 / ‖θ‖) * r else 0
  have htmid_eq : qmid =
      Real.sqrt (8 * lamδ * (3 * lamθ) * L) * ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) := by
    dsimp [qmid]; ring_nf
  have ht1_le : t1 ≤ 192 * K * L * T := by
    dsimp only [t1]; split_ifs with h1
    · have ⟨_, hsdT⟩ := r_and_inv_le_thm6TargetRate hn hd hδ_pos hδ1 hlamθ hlamδ hL hdim h1.2 h1.1
      have hr_eq : r = Real.sqrt (1 / δ) * Real.sqrt (δ * d / n) := by
        dsimp [r]; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hδ_pos.ne']
      have hcoef : 1 / δ * Real.sqrt (1 / δ) ≤ 192 * K :=
        (mul_le_mul hinv_δ hsqrt_inv_δ (Real.sqrt_nonneg _) (by norm_num)).trans
          (by nlinarith only [hK1])
      exact (show L * (1 / (δ * ‖θ‖)) * r = L * (1 / δ * Real.sqrt (1 / δ)) *
          ((1 / ‖θ‖) * Real.sqrt (δ * d / n)) by rw [hr_eq]; ring).symm ▸
        (mul_le_mul (mul_le_mul_of_nonneg_left hcoef hL0) hsdT
          (by positivity) (by positivity)).trans_eq (by ring)
    · positivity
  have ht2_le : t2 ≤ 6 * K * L * T := by
    dsimp only [t2]; split_ifs with h2
    · have ⟨hrT, _⟩ :=
        r_and_inv_le_thm6TargetRate hn hd hδ_pos hδ1 hlamθ hlamδ hL hdim h2.2.2 h2.2.1
      have hrad : Real.sqrt (1 / (δ * n)) ≤ 6 * r := Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [mul_pow, Real.sq_sqrt (by positivity), show (1 : ℝ) / (δ * n) = (1 / δ) / n by ring]
        exact (div_le_div_of_nonneg_right (by linarith only [hinv_δ, hd1] : 1 / δ ≤ 36 * d)
          hn_pos.le).trans_eq (by ring)⟩
      have hθr : ‖θ‖ * Real.sqrt (1 / (δ * n)) ≤ 6 * T :=
        ((mul_le_mul (le_of_lt h2.2.2) hrad (Real.sqrt_nonneg _) zero_le_one).trans_eq
          (one_mul _)).trans (by linarith only [hrT])
      nlinarith only [hK1, mul_nonneg hL0 hT0, mul_le_mul_of_nonneg_left hθr hL0]
    · positivity
  have ht3_le : t3 ≤ 20 * K * L * T := by
    dsimp only [t3]; split_ifs with h3
    · by_cases h3U : ‖θ‖ ≤ 3 * lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
      · have hrT : r ≤ T := by
          linarith only [hr70, h3.1,
            thm6TargetRate_eq_self (δ := δ) (lamδ := lamδ) (by simpa [L] using h3U)]
        nlinarith only [hK1, mul_nonneg hL0 hT0, mul_le_mul_of_nonneg_left hrT hL0]
      · have hT_eq : T = (1 / ‖θ‖) * r :=
          thm6TargetRate_eq_inv (by simpa [L] using h3U) (htmid_eq ▸ h3.2)
        have hsqrt_dn : Real.sqrt ((d : ℝ) / (δ ^ 2 * n)) ≤ 1 / (2 * lamθ * L * δ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [show (d : ℝ) / (δ ^ 2 * n) = ((d : ℝ) / n) / δ ^ 2 by ring]
            exact (div_le_div_of_nonneg_right hdn_le (sq_nonneg δ)).trans_eq (by ring)⟩
        have htmid_sq : qmid ^ 2 ≤ (20 * K) ^ 2 := by
          dsimp only [qmid]
          rw [mul_pow, Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left hsqrt_dn (by positivity : 0 ≤ 24 * lamδ * lamθ * L)
          have h2 : 24 * lamδ * lamθ * L * (1 / (2 * lamθ * L * δ)) = 12 * lamδ * (1 / δ) := by
            field_simp [(by linarith only [hlamθ] : 0 < lamθ).ne',
              (by linarith only [hL] : 0 < L).ne', hδ_pos.ne']; ring
          have h4' : 384 * lamδ ≤ (20 * K) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [hlamθ, hlamδ]
          linarith only [h1, h2, (by nlinarith only [hinv_δ, hlamδ] :
            12 * lamδ * (1 / δ) ≤ 384 * lamδ), h4']
        have hθ_le : ‖θ‖ ≤ 20 * K :=
          h3.2.trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) htmid_sq)
        rw [show r = ‖θ‖ * T from by rw [hT_eq]; field_simp [(zero_lt_one.trans h3.1).ne']]
        nlinarith only [hL0, hT0, mul_le_mul_of_nonneg_right hθ_le hT0]
    · positivity
  have ht4_le : t4 ≤ 6 * K * L * T := by
    dsimp only [t4]; split_ifs with h4
    · have hsdT := inv_mul_sqrt_delta_le_thm6TargetRate_of_tmid_lt (by omega) hδ_pos
        (by linarith only [hδ1]) (by linarith only [hlamθ]) hlamδ hL (htmid_eq ▸ h4.1)
      have hrad : r ≤ 6 * Real.sqrt (δ * d / n) := by
        have h1 : (d : ℝ) / n ≤ 36 * (δ * d / n) := by
          have := mul_le_mul_of_nonneg_right (by linarith only [hδ_low] : 1 ≤ 36 * δ)
            (by positivity : 0 ≤ (d : ℝ) / n)
          linarith only [this, show 36 * δ * ((d : ℝ) / n) = 36 * (δ * d / n) by ring]
        exact (Real.sqrt_le_sqrt h1).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)])
      have h2 : (1 / ‖θ‖) * r ≤ 6 * T :=
        ((mul_le_mul_of_nonneg_left hrad (by positivity)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left hsdT (by norm_num))
      nlinarith only [hK1, mul_nonneg hL0 hT0, mul_le_mul_of_nonneg_left h2 hL0]
    · positivity
  have h1 : 9100 * L * T ≤ 9100 * K * L * T := by nlinarith only [hK1, mul_nonneg hL0 hT0]
  have hfinal : 9100 * L * T + 52 * t1 + 14 * t2 + 234 * t3 + 134 * t4 ≤ 25000 * K * L * T := by
    linarith only [h1, ht1_le, ht2_le, ht3_le, ht4_le, mul_nonneg hK0 (mul_nonneg hL0 hT0)]
  exact hX.trans (hfinal.trans_eq (by ring))

end HighFlipCorollary

/-! ### 2. Gain-Mismatch Sensitivity -/

section GainSensitivity

private lemma two_mul_sum_fin_sub : ∀ k : ℕ, 2 * ∑ j : Fin k, (k - j.val) = k * (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]; linarith [two_mul_sum_fin_sub k]

private lemma three_mul_sum_max_sub_min : ∀ k : ℕ,
    3 * (∑ j₁ : Fin k, ∑ j₂ : Fin k, (max j₁.val j₂.val - min j₁.val j₂.val)) + k = k ^ 3
  | 0 => by simp
  | k + 1 => by
    have hR : ∑ x : Fin k, (max k x.val - min k x.val) = ∑ x : Fin k, (k - x.val) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [max_eq_left x.isLt.le, min_eq_right x.isLt.le]
    have hL : ∑ x : Fin k, (max x.val k - min x.val k) = ∑ x : Fin k, (k - x.val) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [max_eq_right x.isLt.le, min_eq_left x.isLt.le]
    have hsplit : ∑ j₁ : Fin (k + 1), ∑ j₂ : Fin (k + 1),
          (max j₁.val j₂.val - min j₁.val j₂.val) =
        (∑ j₁ : Fin k, ∑ j₂ : Fin k, (max j₁.val j₂.val - min j₁.val j₂.val)) +
          2 * ∑ j : Fin k, (k - j.val) := by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, max_self, min_self, Nat.sub_self, add_zero,
        Finset.sum_add_distrib]
      rw [hL, hR]; ring
    rw [hsplit, two_mul_sum_fin_sub]; linarith [three_mul_sum_max_sub_min k]

private lemma pow_sub_pow_ge_mul_pow {a b c : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b)
    (hba : b ≤ a) (hc1 : c ≤ 1) : ∀ m : ℕ, (m : ℝ) * c ^ m * (a - b) ≤ a ^ m - b ^ m
  | 0 => by simp
  | m + 1 => by
    have h1 := mul_le_mul (hcb.trans hba) (pow_sub_pow_ge_mul_pow hc0 hcb hba hc1 m)
      (by positivity) (hc0.trans (hcb.trans hba))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hcb m) (sub_nonneg.mpr hba)
    have h3 : ((m + 1 : ℕ) : ℝ) * c ^ (m + 1) * (a - b) ≤
        ((m : ℝ) * c + 1) * c ^ m * (a - b) := by
      rw [show ((m + 1 : ℕ) : ℝ) * c ^ (m + 1) * (a - b) =
        ((m : ℝ) * c + c) * c ^ m * (a - b) from by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hc1]) (pow_nonneg hc0 m)) (sub_nonneg.mpr hba)
    linarith only [h1, h2, h3, show c * ((m : ℝ) * c ^ m * (a - b)) + c ^ m * (a - b) =
      ((m : ℝ) * c + 1) * c ^ m * (a - b) by ring,
      show a * (a ^ m - b ^ m) + b ^ m * (a - b) = a ^ (m + 1) - b ^ (m + 1) by ring]

private lemma gainSecondMoment_sub_ge_of_le {k : ℕ} (hk : 2 ≤ k) {δ δ' : ℝ}
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' ≤ δ) (hkδ : 8 * δ * (k : ℝ) ≤ 1) :
    (3 / 8 : ℝ) * (k : ℝ) * (δ - δ') ≤ gainSecondMoment k δ' - gainSecondMoment k δ := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hδ_le : 16 * δ ≤ 1 := by nlinarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk, hkδ]
  have hc0 : 0 ≤ 1 - 2 * δ := by linarith only [hδ_le]
  have hc1 : 1 - 2 * δ ≤ 1 := by linarith only [hδ'0, hδ'δ]
  have hpow_k : (3 / 4 : ℝ) ≤ (1 - 2 * δ) ^ k :=
    (by linarith only [hkδ] : (3 / 4 : ℝ) ≤ 1 + (k : ℝ) * (-2 * δ)).trans
      ((one_add_mul_le_pow (by linarith only [hδ_le]) k).trans_eq (by ring))
  have hterm : ∀ j₁ j₂ : Fin k,
      (3 / 2 : ℝ) * ((max j₁.val j₂.val - min j₁.val j₂.val : ℕ) : ℝ) * (δ - δ') ≤
        markovCorr δ' ^ (max j₁.val j₂.val - min j₁.val j₂.val) -
          markovCorr δ ^ (max j₁.val j₂.val - min j₁.val j₂.val) := fun j₁ j₂ ↦ by
    set m := max j₁.val j₂.val - min j₁.val j₂.val
    have hcm : (3 / 4 : ℝ) ≤ (1 - 2 * δ) ^ m :=
      hpow_k.trans (pow_le_pow_of_le_one hc0 hc1 (by omega))
    have hpow := pow_sub_pow_ge_mul_pow hc0 (le_refl _) (by linarith only [hδ'δ] :
      1 - 2 * δ ≤ 1 - 2 * δ') hc1 m
    rw [← markovCorr_def, ← markovCorr_def, show markovCorr δ' - markovCorr δ = 2 * (δ - δ') from
      by rw [markovCorr_def, markovCorr_def]; ring] at hpow
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcm (Nat.cast_nonneg m))
      (sub_nonneg.mpr hδ'δ)
    exact (by linarith only [h1] : (3 / 2 : ℝ) * (m : ℝ) * (δ - δ') ≤
      (m : ℝ) * (1 - 2 * δ) ^ m * (2 * (δ - δ'))).trans hpow
  have hsum_real : (k : ℝ) ^ 3 / 4 ≤
      ∑ j₁ : Fin k, ∑ j₂ : Fin k, ((max j₁.val j₂.val - min j₁.val j₂.val : ℕ) : ℝ) := by
    have hcast : ((k ^ 3 : ℕ) : ℝ) ≤
        ((4 * ∑ j₁ : Fin k, ∑ j₂ : Fin k, (max j₁.val j₂.val - min j₁.val j₂.val) : ℕ) : ℝ) := by
      exact_mod_cast (by
        have := three_mul_sum_max_sub_min k
        have : 4 * k ≤ k ^ 3 := by have : 4 ≤ k * k := Nat.mul_le_mul hk hk; nlinarith
        omega : k ^ 3 ≤ 4 * ∑ j₁ : Fin k, ∑ j₂ : Fin k, (max j₁.val j₂.val - min j₁.val j₂.val))
    push_cast at hcast; linarith only [hcast]
  rw [gainSecondMoment_eq_sum k hδ'0 (hδ'δ.trans (by linarith only [hδ_le])),
    gainSecondMoment_eq_sum k (hδ'0.trans hδ'δ) (by linarith only [hδ_le]),
    ← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  have hLHS : (3 / 2 : ℝ) * ((k : ℝ) ^ 3 / 4) * (δ - δ') ≤ ∑ j₁ : Fin k, ∑ j₂ : Fin k,
      ((3 / 2 : ℝ) * ((max j₁.val j₂.val - min j₁.val j₂.val : ℕ) : ℝ) * (δ - δ')) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_real (by norm_num))
      (sub_nonneg.mpr hδ'δ)
  exact (show (k : ℝ)⁻¹ ^ 2 * ((3 / 2 : ℝ) * ((k : ℝ) ^ 3 / 4) * (δ - δ')) =
      (3 / 8 : ℝ) * (k : ℝ) * (δ - δ') from by field_simp [hk0.ne']; ring) ▸
    mul_le_mul_of_nonneg_left (hLHS.trans (Finset.sum_le_sum fun j₁ _ ↦
      Finset.sum_le_sum fun j₂ _ ↦ hterm j₁ j₂)) (by positivity)

/-- When `8 * max δ δ' * k ≤ 1` and `2 ≤ k`, the second-moment gain function `gainSecondMoment k`
is strictly sensitive to perturbations in `δ` with slope at least `(3 / 8) * k`. -/
lemma abs_gainSecondMoment_sub_ge_of_le {k : ℕ} (hk : 2 ≤ k) {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδ'0 : 0 ≤ δ') (hkδ : 8 * max δ δ' * (k : ℝ) ≤ 1) :
    (3 / 8 : ℝ) * (k : ℝ) * |δ - δ'| ≤ |gainSecondMoment k δ - gainSecondMoment k δ'| := by
  rcases le_total δ' δ with hδ'δ | hδδ'
  · rw [abs_of_nonneg (sub_nonneg.mpr hδ'δ)]
    exact (gainSecondMoment_sub_ge_of_le hk hδ'0 hδ'δ (max_eq_left hδ'δ ▸ hkδ)).trans
      ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · rw [abs_sub_comm δ δ', abs_of_nonneg (sub_nonneg.mpr hδδ')]
    exact (gainSecondMoment_sub_ge_of_le hk hδ0 hδδ' (max_eq_right hδδ' ▸ hkδ)).trans
      (le_abs_self _)

end GainSensitivity

/-! ### 3. Case-2 Disproofs of Theorem 6 via Step-C Gain Mismatch -/

section StepCMismatchDisproof

private lemma measureReal_inter_two_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} {a b : ℝ} (ha : a ≤ μ.real A) (hb : μ.real Bᶜ ≤ b) :
    a - b ≤ μ.real (A ∩ B) := by
  have hsub : A ⊆ A ∩ B ∪ Bᶜ := fun x hx ↦ by by_cases hxB : x ∈ B <;> [left; right] <;> simp_all
  have hmu := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith only [ha, hb, hmu]

private lemma prob_signLoss_le_lt_of_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B C q : ℝ} {E : Set Ω}
    (hq : q ≤ μ.real E) (hsub : ∀ x ∈ E, B < f x) (hC : C < q) :
    μ.real {x | f x ≤ B} < 1 - C := by
  have hm : μ.real E ≤ μ.real {x | B < f x} :=
    measureReal_mono (fun x hx ↦ hsub x hx) (measure_ne_top _ _)
  have hcompl : μ.real {x | f x ≤ B} = 1 - μ.real {x | B < f x} := by
    rw [show {x | f x ≤ B} = {x | B < f x}ᶜ from by ext x; simp [not_lt],
      probReal_compl_eq_one_sub (measurableSet_lt measurable_const hf)]
  linarith only [hq, hm, hcompl, hC]

private lemma stepC_S1_prob_and_bds {R n : ℕ} {δ lamθ : ℝ} (hR : 4096 ≤ R) (hn32 : 32 ≤ n)
    (hn_eq : n = R ^ 16) (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹) (hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096)
    (hsqrtR_u : Real.sqrt R * (R : ℝ)⁻¹ ≤ 1 / 64)
    (hq4 : ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) = (R : ℝ)⁻¹ ^ 4)
    (hs8 : Real.sqrt (1 / (n : ℝ)) = (R : ℝ)⁻¹ ^ 8)
    (hlog_le : Real.log n ≤ 32 * Real.sqrt R) (hlamθ_log : lamθ * Real.log n ≤ (1 / 8 : ℝ) * R) :
    let u := (R : ℝ)⁻¹
    let S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) :=
      {x₁ | |maxEigenval (empBlockCov 1 n x₁) - (u ^ 2 + 1)| < 100 * u ^ 7}
    MeasurableSet S₁ ∧
      (1 / 2 : ℝ) ≤ (gaussianMarkovMeasure (1 * n) 1 δ (unitVec1 u)).real S₁ ∧
      ∀ x₁ ∈ S₁, |‖θAfn1 n x₁‖ ^ 2 - u ^ 2| < 100 * u ^ 7 ∧
        (99 / 100 : ℝ) * u ^ 2 ≤ ‖θAfn1 n x₁‖ ^ 2 ∧
        ‖θAfn1 n x₁‖ ^ 2 ≤ (101 / 100 : ℝ) * u ^ 2 ∧
        2 * lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θAfn1 n x₁‖ ∧
        ‖θAfn1 n x₁‖ < 1 / 2 := by
  intro u S₁
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < u := by positivity
  have hS₁_meas : MeasurableSet S₁ := measurableSet_lt
    (continuous_abs.measurable.comp ((measurable_maxEigenval.comp measurable_empBlockCov).sub
      measurable_const)) measurable_const
  have hθ_norm : ‖unitVec1 u‖ = u := norm_unitVec1 hu0.le
  have hprob : (1 / 2 : ℝ) ≤ (gaussianMarkovMeasure (1 * n) 1 δ (unitVec1 u)).real S₁ := by
    have hgood := one_sub_div_le_measureReal_empiricalGoodEvent_half (d := 1) (k := 1) (ℓ := n)
      Nat.one_pos (by omega) le_rfl (by omega) (by
        have hn_pos : (0 : ℝ) < n := by positivity
        have : (1 : ℝ) / (2 * (1 : ℕ) * n) ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; norm_num; linarith only [hn_pos]
        exact this.trans hδ_low) (by linarith only [hδ1])
    rw [Nat.cast_one, one_mul] at hgood
    have h5 : 5 / (n : ℝ) ≤ 1 / 2 := by
      have : (32 : ℝ) ≤ n := by exact_mod_cast hn32
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [this]
    have hhalf : (1 / 2 : ℝ) ≤
        (gaussianMarkovJointMeasure (1 * n) 1 δ).real (empiricalGoodEvent 1 1 n δ) := by
      linarith only [hgood, h5]
    rw [gaussianMarkovMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_gaussianMarkovSample (unitVec1 u)) hS₁_meas,
      ← Measure.real_def]
    refine hhalf.trans (measureReal_mono (fun sz hsz ↦ ?_) (measure_ne_top _ _))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁]
    have heig := abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent (d := 1) (k := 1)
      (ℓ := n) le_rfl (by omega) (unitVec1 u) hsz
    rw [gainSecondMoment_one, hθ_norm, one_mul (u ^ 2), Nat.cast_one,
      one_mul (n : ℝ), inv_one] at heig
    have hpsi : psiRate 1 1 n δ u ≤ 14 * u ^ 8 := by
      have hδu : δ = u ^ 2 := by rw [hδ_eq]; dsimp [u]; ring
      have hu_def : (R : ℝ)⁻¹ = u := rfl
      rw [psiRate_def, Nat.cast_one, one_mul, mul_one, one_pow, mul_one, hδu, hs8, hu_def]
      have hn16 : (1 : ℝ) / n = u ^ 16 := by rw [hn_eq]; push_cast; dsimp [u]; ring
      have hs_du : Real.sqrt (u ^ 2 / n) = u ^ 9 := by
        rw [show u ^ 2 / n = (u ^ 9) ^ 2 from by rw [hn_eq]; push_cast; dsimp [u]; ring,
          Real.sqrt_sq (by positivity)]
      rw [hs_du, mul_one, div_eq_mul_inv, ← one_div, hn16]
      have hu1 : u ≤ 1 := by linarith only [hu_le, hu_def]
      have hu_le' : u ≤ 1 / 4096 := hu_def ▸ hu_le
      have h11 : u ^ 11 ≤ (1 / 4096 : ℝ) * u ^ 8 := by
        have hu3 : u ^ 3 ≤ 1 / 4096 :=
          ((pow_le_pow_of_le_one hu0.le hu1 (by omega : 1 ≤ 3)).trans_eq
            (pow_one u)).trans hu_le'
        exact (show u ^ 11 = u ^ 3 * u ^ 8 by ring) ▸ mul_le_mul_of_nonneg_right hu3 (by positivity)
      have h9 : u ^ 9 ≤ (1 / 4096 : ℝ) * u ^ 8 :=
        (show u ^ 9 = u * u ^ 8 by ring) ▸ mul_le_mul_of_nonneg_right hu_le' (by positivity)
      have h16 : u ^ 16 ≤ (1 / 4096 : ℝ) * u ^ 8 := by
        have hu8 : u ^ 8 ≤ 1 / 4096 :=
          ((pow_le_pow_of_le_one hu0.le hu1 (by omega : 1 ≤ 8)).trans_eq
            (pow_one u)).trans hu_le'
        exact (show u ^ 16 = u ^ 8 * u ^ 8 by ring) ▸ mul_le_mul_of_nonneg_right hu8 (by positivity)
      linarith only [h11, h9, h16, pow_pos hu0 8, show u ^ 9 * u ^ 2 = u ^ 11 by ring,
        show u ^ 8 * u = u ^ 9 by ring]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 7)) hpsi
      (psiRate_nonneg hu0.le) (by positivity)
    have h4 : 7 * (32 * Real.sqrt R) * (14 * u ^ 8) ≤ 49 * u ^ 7 := by
      rw [show 7 * (32 * Real.sqrt R) * (14 * u ^ 8) =
        3136 * (Real.sqrt R * u) * u ^ 7 by ring]
      nlinarith only [hsqrtR_u, pow_pos hu0 7]
    exact heig.trans_lt (by linarith only [h1, h4, pow_pos hu0 7])
  refine ⟨hS₁_meas, hprob, fun x₁ hx₁ ↦ ?_⟩
  simp only [S₁, Set.mem_ofPred_eq] at hx₁
  have h100 : 100 * u ^ 7 ≤ (1 / 100 : ℝ) * u ^ 2 := by
    have : u ^ 5 ≤ (1 / 4096 : ℝ) ^ 5 := pow_le_pow_left₀ hu0.le hu_le 5
    nlinarith only [this, pow_pos hu0 2]
  have hpos : 0 < maxEigenval (empBlockCov 1 n x₁) - 1 := by
    linarith only [(abs_lt.mp hx₁).1, h100, pow_pos hu0 2]
  have hsq : ‖θAfn1 n x₁‖ ^ 2 = maxEigenval (empBlockCov 1 n x₁) - 1 := by
    have h := norm_pcaEstimator_sq_eq (d := 1) (k := 1) (ℓ := n) (δ := 1 / 2) le_rfl
      (by rw [gainSecondMoment_one]; norm_num) x₁
    rw [gainSecondMoment_one, div_one, Nat.cast_one, inv_one, max_eq_left hpos.le] at h
    rwa [θAfn1_def]
  have habs : |‖θAfn1 n x₁‖ ^ 2 - u ^ 2| < 100 * u ^ 7 := by
    rw [hsq, show maxEigenval (empBlockCov 1 n x₁) - 1 - u ^ 2 =
      maxEigenval (empBlockCov 1 n x₁) - (u ^ 2 + 1) by ring]
    exact hx₁
  have hlo2 : (99 / 100 : ℝ) * u ^ 2 ≤ ‖θAfn1 n x₁‖ ^ 2 := by
    linarith only [(abs_lt.mp habs).1, h100]
  have hhi2 : ‖θAfn1 n x₁‖ ^ 2 ≤ (101 / 100 : ℝ) * u ^ 2 := by
    linarith only [(abs_lt.mp habs).2, h100]
  have hlt_lo := oneDim_stepA_thr_lt hR hlamθ_log hq4 (r := u) (by
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu_le])
    nlinarith only [hu0, this]) hlo2
  have hlt_half : ‖θAfn1 n x₁‖ < 1 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    have : u ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
    nlinarith only [hhi2, this])
  exact ⟨habs, hlo2, hhi2, hlt_lo, hlt_half⟩

private lemma stepC_S2_scalar_bds {u θA2 inv_sm d_mc d_sp d_c0 d_c1 yB : ℝ}
    (hu0 : 0 < u) (hu_le : u ≤ 1 / 4096) (hΔA : |θA2 - u ^ 2| < 100 * u ^ 7)
    (hlo2 : (99 / 100 : ℝ) * u ^ 2 ≤ θA2) (hhi2 : θA2 ≤ (101 / 100 : ℝ) * u ^ 2)
    (hsm_lo : (7 / 5 : ℝ) * u ^ 8 ≤ inv_sm) (hsm_hi : inv_sm ≤ (3 / 2 : ℝ) * u ^ 8)
    (hmc : |d_mc| ≤ 1) (hsp : |d_sp| ≤ u ^ 8) (hc0 : |d_c0| ≤ 20) (hc1 : |d_c1| ≤ 20)
    (hyb_lo : 1 / 2 ≤ (if 0 ≤ (u ^ 2 - θA2) * d_mc then 1 else -1) * yB)
    (hyb_hi : (if 0 ≤ (u ^ 2 - θA2) * d_mc then 1 else -1) * yB ≤ 16) :
    (1 / 5 : ℝ) * u ^ 6 ≤ |(u ^ 2 - θA2) * d_mc + inv_sm * yB + u ^ 2 * d_sp +
        u * inv_sm * d_c0 + u * inv_sm * d_c1| / (2 * θA2) ∧
      |(u ^ 2 - θA2) * d_mc + inv_sm * yB + u ^ 2 * d_sp +
        u * inv_sm * d_c0 + u * inv_sm * d_c1| / (2 * θA2) ≤ u ^ 2 / 4 := by
  set cA := (u ^ 2 - θA2) * d_mc
  set sgn : ℝ := if 0 ≤ cA then 1 else -1
  set main := cA + inv_sm * yB
  set err := u ^ 2 * d_sp + u * inv_sm * d_c0 + u * inv_sm * d_c1
  have hsum : (u ^ 2 - θA2) * d_mc + inv_sm * yB + u ^ 2 * d_sp +
      u * inv_sm * d_c0 + u * inv_sm * d_c1 = main + err := by dsimp [main, err, cA]; ring
  have herr : |err| ≤ (1 / 50 : ℝ) * u ^ 8 := by
    have h1 : |u ^ 2 * d_sp| ≤ u ^ 10 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul_of_nonneg_left hsp (sq_nonneg u)).trans_eq (by ring)
    have h2 : ∀ {d_c : ℝ}, |d_c| ≤ 20 → |u * inv_sm * d_c| ≤ 30 * u ^ 9 := fun {d_c} hcr ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hu0.le,
        abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (7 / 5 : ℝ) * u ^ 8).trans hsm_lo)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsm_hi hu0.le) hcr (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hu10 : u ^ 10 + 60 * u ^ 9 ≤ (1 / 50 : ℝ) * u ^ 8 := by
      calc u ^ 10 + 60 * u ^ 9 = (u ^ 2 + 60 * u) * u ^ 8 := by ring
        _ ≤ ((1 / 4096 : ℝ) ^ 2 + 60 * (1 / 4096)) * u ^ 8 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hu0, hu_le]) (pow_nonneg hu0.le 8)
        _ ≤ (1 / 50 : ℝ) * u ^ 8 := by linarith only [pow_pos hu0 8]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (h2 hc1)).trans
      (by linarith only [h1, h2 hc0, hu10]))
  have hcA_abs : |cA| ≤ 100 * u ^ 7 := by
    dsimp only [cA]; rw [abs_mul, abs_sub_comm (u ^ 2)]
    exact (mul_le_mul hΔA.le hmc (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hsgn_cA0 : 0 ≤ sgn * cA := by dsimp only [sgn]; split_ifs with hc <;> linarith only [hc]
  have hsgn_cA_le : sgn * cA ≤ 100 * u ^ 7 := by
    dsimp only [sgn]; split_ifs
    · linarith only [(abs_le.mp hcA_abs).2]
    · linarith only [(abs_le.mp hcA_abs).1]
  have hsgn_main_lo : (7 / 10 : ℝ) * u ^ 8 ≤ sgn * main := by
    have hmul := mul_le_mul hsm_lo hyb_lo (by norm_num)
      ((by positivity : (0 : ℝ) ≤ (7 / 5 : ℝ) * u ^ 8).trans hsm_lo)
    have hrew : sgn * main = sgn * cA + inv_sm * (sgn * yB) := by dsimp only [main]; ring
    linarith only [hsgn_cA0, hmul, hrew]
  have hsgn_main_hi : sgn * main ≤ 100 * u ^ 7 + 24 * u ^ 8 := by
    have hmul := mul_le_mul hsm_hi hyb_hi (by linarith only [hyb_lo]) (by positivity)
    have hrew : sgn * main = sgn * cA + inv_sm * (sgn * yB) := by dsimp only [main]; ring
    linarith only [hsgn_cA_le, hmul, hrew]
  have hmain_abs : |main| = sgn * main := by
    have hpm : 0 ≤ sgn * main := (by positivity : (0 : ℝ) ≤ (7 / 10 : ℝ) * u ^ 8).trans
      hsgn_main_lo
    rw [← abs_of_nonneg hpm, abs_mul,
      show |sgn| = 1 from by dsimp only [sgn]; split_ifs <;> norm_num, one_mul]
  have hnum_lo : (17 / 25 : ℝ) * u ^ 8 ≤ |main + err| := by
    have htri := abs_sub_abs_le_abs_sub main (-err)
    rw [sub_neg_eq_add, abs_neg] at htri; linarith only [hmain_abs, hsgn_main_lo, herr, htri]
  have hnum_hi : |main + err| ≤ 101 * u ^ 7 := by
    have : 25 * u ^ 8 ≤ u ^ 7 := by nlinarith only [hu0, hu_le, pow_pos hu0 7]
    linarith only [hmain_abs, hsgn_main_hi, herr, abs_add_le main err, this, pow_pos hu0 8]
  rw [hsum]; constructor
  · rw [le_div_iff₀ (by nlinarith only [hlo2, pow_pos hu0 2])]
    have h1 : (1 / 5 : ℝ) * u ^ 6 * (2 * θA2) ≤
        (1 / 5 : ℝ) * u ^ 6 * (2 * ((101 / 100) * u ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi2 zero_le_two) (by positivity)
    linarith only [h1, hnum_lo, show (1 / 5 : ℝ) * u ^ 6 * (2 * ((101 / 100) * u ^ 2)) ≤
      (17 / 25 : ℝ) * u ^ 8 by nlinarith only [pow_pos hu0 8]]
  · rw [div_le_iff₀ (by nlinarith only [hlo2, pow_pos hu0 2])]
    have hu3 : u ^ 3 ≤ (1 / 4096 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu_le 3
    have h2 : 101 * u ^ 7 ≤ u ^ 2 / 4 * (2 * ((99 / 100 : ℝ) * u ^ 2)) := by
      nlinarith only [hu3, pow_pos hu0 4, pow_pos hu0 7]
    exact hnum_hi.trans (h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlo2 zero_le_two) (by positivity)))

private lemma stepC_S2_prob {R m : ℕ} {δ : ℝ} (hm6 : 6 ≤ m) (hR : 4096 ≤ R)
    (h2m : 2 * (m : ℝ) = (R : ℝ) ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹)
    (hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096)
    (hm_lo : (7 / 5 : ℝ) * (R : ℝ)⁻¹ ^ 8 ≤ (Real.sqrt m)⁻¹)
    (hm_hi : (Real.sqrt m)⁻¹ ≤ (3 / 2 : ℝ) * (R : ℝ)⁻¹ ^ 8)
    (θA : EuclideanSpace ℝ (Fin 1)) (hΔA : |‖θA‖ ^ 2 - (R : ℝ)⁻¹ ^ 2| < 100 * (R : ℝ)⁻¹ ^ 7)
    (hlo2 : (99 / 100 : ℝ) * (R : ℝ)⁻¹ ^ 2 ≤ ‖θA‖ ^ 2)
    (hhi2 : ‖θA‖ ^ 2 ≤ (101 / 100 : ℝ) * (R : ℝ)⁻¹ ^ 2) :
    let u := (R : ℝ)⁻¹
    (1 / 20 : ℝ) ≤ (gaussianMarkovMeasure (2 * m) 1 δ (unitVec1 u)).real
      {x₂ | (1 / 5 : ℝ) * u ^ 6 ≤ |flipEstimator m θA x₂ - δ| ∧
        |flipEstimator m θA x₂ - δ| ≤ δ / 4} := by
  intro u
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < u := by positivity
  have hδu : δ = u ^ 2 := by rw [hδ_eq]; dsimp [u]; ring
  have hδ0 : 0 ≤ δ := by rw [hδu]; positivity
  have hδ1 : δ ≤ 1 := hδu ▸ pow_le_one₀ hu0.le (by linarith only [hu_le])
  have hθA_ne : θA ≠ 0 :=
    norm_ne_zero_iff.mp (sq_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo2))
  let cA := (u ^ 2 - ‖θA‖ ^ 2) * markovCorr δ
  let YBset : Set (Fin (2 * m) → ℝ) :=
    if 0 ≤ cA then {w | 1 / 2 ≤ oneDimYB m w ∧ oneDimYB m w ≤ 16}
    else {w | 1 / 2 ≤ -oneDimYB m w ∧ -oneDimYB m w ≤ 16}
  have hYB_meas : MeasurableSet YBset := by
    dsimp only [YBset]; split_ifs
    · exact (measurableSet_le measurable_const (measurable_oneDimYB _)).inter
        (measurableSet_le (measurable_oneDimYB _) measurable_const)
    · exact (measurableSet_le measurable_const (measurable_oneDimYB _).neg).inter
        (measurableSet_le (measurable_oneDimYB _).neg measurable_const)
  have hYB_prob : (31 / 512 : ℝ) ≤ (stdGaussPi (2 * m)).real YBset := by
    dsimp only [YBset]; split_ifs <;>
      [exact (oneDim_Y_B_lower_tail hm6).1; exact (oneDim_Y_B_lower_tail hm6).2]
  have hflip_m : Measurable (fun x₂ : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) ↦
      flipEstimator m θA x₂ - δ) :=
    ((measurable_flipEstimator_prod m 1).comp (measurable_const.prodMk measurable_id)).sub
      measurable_const
  have hA_meas : MeasurableSet {x₂ | (1 / 5 : ℝ) * u ^ 6 ≤ |flipEstimator m θA x₂ - δ| ∧
      |flipEstimator m θA x₂ - δ| ≤ δ / 4} :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hflip_m)).inter
      (measurableSet_le (continuous_abs.measurable.comp hflip_m) measurable_const)
  refine oneDim_stepB_slice_prob hm6 hR h2m hδ_eq hA_meas hYB_meas (by norm_num) (by norm_num)
    hYB_prob fun s z hs hw hc₀ hc₁' ↦ ?_
  have hyb : 1 / 2 ≤ (if 0 ≤ (u ^ 2 - ‖θA‖ ^ 2) * markovCorr δ then 1 else -1) *
      oneDimYB m (fun j ↦ (z j).ofLp 0) ∧
      (if 0 ≤ (u ^ 2 - ‖θA‖ ^ 2) * markovCorr δ then 1 else -1) *
        oneDimYB m (fun j ↦ (z j).ofLp 0) ≤ 16 := by
    dsimp only [YBset, cA] at hw; split_ifs at hw ⊢ <;> simpa using hw
  have hsub := oneDim_flipEstimator_sub (by omega : 1 ≤ m) (r := u) θA hθA_ne δ s z
  dsimp only at hsub; simp only [Set.mem_ofPred_eq]
  rw [hsub, abs_neg, abs_mul, abs_inv, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖θA‖ ^ 2),
    inv_mul_eq_div, show δ / 4 = u ^ 2 / 4 from by rw [hδu]]
  exact stepC_S2_scalar_bds hu0 hu_le hΔA hlo2 hhi2 hm_lo hm_hi
    (abs_markovCorr_le_one hδ0 hδ1) hs hc₀ hc₁' hyb.1 hyb.2

private lemma stepC_S2_params {R n : ℕ} {δ cB lamθ lamδ δB θA2 : ℝ} (hR : 4096 ≤ R)
    (hn_eq : n = R ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹) (hlog_ge : 1 ≤ Real.log n)
    (hsqrt_le : Real.sqrt R ≤ R) (hlog_le : Real.log n ≤ 32 * Real.sqrt R)
    (hcBR : 64 * cB * lamδ * lamθ ≤ R)
    (hs8 : Real.sqrt (1 / (n : ℝ)) = (R : ℝ)⁻¹ ^ 8) (hlo2 : (99 / 100 : ℝ) * (R : ℝ)⁻¹ ^ 2 ≤ θA2)
    (hδB_hi_diff : |δB - δ| ≤ δ / 4) :
    let u := (R : ℝ)⁻¹; let kC := stepCBlockLen n δB
    (3 / 4 : ℝ) * u ^ 2 ≤ δB ∧ δB ≤ (5 / 4 : ℝ) * u ^ 2 ∧
      cB * lamδ * lamθ * (Real.log n / θA2) * Real.sqrt ((1 : ℝ) / n) < δB ∧
      2 ≤ kC ∧ (R : ℝ) ^ 2 / 21 ≤ (kC : ℝ) ∧ (kC : ℝ) ≤ (R : ℝ) ^ 2 / 12 ∧
      8 * δ * (kC : ℝ) ≤ 1 ∧ 8 * δB * (kC : ℝ) ≤ 1 := by
  intro u kC
  have hR_pos : (0 : ℝ) < R := by positivity
  have hR4096 : (4096 : ℝ) ≤ R := by exact_mod_cast hR
  have hu0 : 0 < u := by positivity
  have hRu : (R : ℝ) * u = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hRu2 : (R : ℝ) ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hRu, one_pow]
  have hδu : δ = u ^ 2 := by rw [hδ_eq]; dsimp [u]; ring
  have hδB_lo : (3 / 4 : ℝ) * u ^ 2 ≤ δB := by linarith only [(abs_le.mp hδB_hi_diff).1, hδu]
  have hδB_hi : δB ≤ (5 / 4 : ℝ) * u ^ 2 := by linarith only [(abs_le.mp hδB_hi_diff).2, hδu]
  have hδB0 : 0 < δB := lt_of_lt_of_le (by positivity) hδB_lo
  have hthr_lt : cB * lamδ * lamθ * (Real.log n / θA2) * Real.sqrt ((1 : ℝ) / n) < δB := by
    have hcB_log : cB * lamδ * lamθ * Real.log n ≤ (1 / 2 : ℝ) * (R : ℝ) ^ 2 := by
      have h32 : Real.log n ≤ 32 * R := hlog_le.trans (by linarith only [hsqrt_le])
      have h1 := mul_le_mul (by linarith only [hcBR] : cB * lamδ * lamθ ≤ R / 64)
        h32 (by linarith only [hlog_ge]) (by positivity)
      linarith only [h1, show (R / 64 : ℝ) * (32 * R) = (1 / 2 : ℝ) * R ^ 2 by ring]
    have hden : cB * lamδ * lamθ * Real.log n / θA2 ≤ (50 / 99 : ℝ) * (R : ℝ) ^ 2 / u ^ 2 :=
      (div_le_div₀ (by positivity) hcB_log (by positivity) hlo2).trans_eq (by ring)
    have hmul : cB * lamδ * lamθ * (Real.log n / θA2) * u ^ 8 ≤ (50 / 99 : ℝ) * u ^ 4 := by
      calc cB * lamδ * lamθ * (Real.log n / θA2) * u ^ 8
          = (cB * lamδ * lamθ * Real.log n / θA2) * u ^ 8 := by ring
        _ ≤ ((50 / 99 : ℝ) * (R : ℝ) ^ 2 / u ^ 2) * u ^ 8 :=
            mul_le_mul_of_nonneg_right hden (by positivity)
        _ = (50 / 99 : ℝ) * ((R : ℝ) ^ 2 * u ^ 2) * u ^ 4 := by field_simp [hu0.ne']
        _ = (50 / 99 : ℝ) * u ^ 4 := by rw [hRu2, mul_one]
    have hu_le : u ≤ 1 / 4096 := (one_div (4096 : ℝ)).symm ▸ inv_anti₀ (by norm_num) hR4096
    have h4 : (50 / 99 : ℝ) * u ^ 4 < (3 / 4 : ℝ) * u ^ 2 := by
      have : u ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
      nlinarith only [this, pow_pos hu0 2]
    rw [hs8]; exact (hmul.trans_lt h4).trans_le hδB_lo
  have hfl_lo : (R : ℝ) ^ 2 / 20 ≤ 1 / (16 * δB) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc (1 : ℝ) * 20 = 20 * ((R : ℝ) ^ 2 * u ^ 2) := by rw [hRu2]; ring
      _ ≥ (R : ℝ) ^ 2 * (16 * δB) := by nlinarith only [hδB_hi, sq_nonneg (R : ℝ)]
  have hfl_hi : 1 / (16 * δB) ≤ (R : ℝ) ^ 2 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc (1 : ℝ) * 12 = 12 * ((R : ℝ) ^ 2 * u ^ 2) := by rw [hRu2]; ring
      _ ≤ (R : ℝ) ^ 2 * (16 * δB) := by nlinarith only [hδB_lo, sq_nonneg (R : ℝ)]
  have hfl_lt_n : 1 / (16 * δB) < (n : ℝ) := by
    have hRn : (R : ℝ) ^ 2 < (R : ℝ) ^ 16 :=
      pow_lt_pow_right₀ (by linarith only [hR4096]) (by omega)
    rw [hn_eq]; push_cast; linarith only [hfl_hi, hRn, sq_nonneg (R : ℝ)]
  have hk2_real : ((2 : ℕ) : ℝ) ≤ 1 / (16 * δB) := by push_cast; nlinarith only [hfl_lo, hR4096]
  have hk2_fl : 2 ≤ Nat.floor (1 / (16 * δB)) := Nat.le_floor hk2_real
  have hk_eq : kC = Nat.floor (1 / (16 * δB)) := by
    rw [show kC = stepCBlockLen n δB from rfl, stepCBlockLen_def,
      min_eq_right ((Nat.floor_lt (by positivity)).mpr hfl_lt_n).le,
      max_eq_right (Nat.le_trans (by omega) hk2_fl)]
  have hk_hi : (kC : ℝ) ≤ (R : ℝ) ^ 2 / 12 := (hk_eq ▸ Nat.floor_le (by positivity)).trans hfl_hi
  have hk_lo : (R : ℝ) ^ 2 / 21 ≤ (kC : ℝ) := by
    have h1 : 1 / (16 * δB) < (kC : ℝ) + 1 := by simpa [hk_eq] using Nat.lt_floor_add_one _
    nlinarith only [h1, hfl_lo, hR4096]
  have h8δk : 8 * δ * (kC : ℝ) ≤ 1 := by
    have : (R : ℝ) ^ 2 * δ = 1 := by rw [hδ_eq]; field_simp [hR_pos.ne']
    nlinarith only [hk_hi, hδu, pow_nonneg hu0.le 2, this]
  have h8δBk : 8 * δB * (kC : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hk_eq ▸ Nat.floor_le (by positivity)) (by positivity)).trans (by
      have : 8 * δB * (1 / (16 * δB)) = 1 / 2 := by field_simp [hδB0.ne']; norm_num
      linarith only [this])
  exact ⟨hδB_lo, hδB_hi, hthr_lt, hk_eq ▸ hk2_fl, hk_lo, hk_hi, h8δk, h8δBk⟩

private lemma stepC_S3_prob {R n : ℕ} {δ δB : ℝ} (hR : 4096 ≤ R) (hn32 : 32 ≤ n)
    (hn_eq : n = R ^ 16) (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹) (hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096)
    (hsqrtR_u : Real.sqrt R * (R : ℝ)⁻¹ ≤ 1 / 64) (hlog_le : Real.log n ≤ 32 * Real.sqrt R)
    (hδB_diff_lo : (1 / 5 : ℝ) * (R : ℝ)⁻¹ ^ 6 ≤ |δB - δ|)
    (hδB_lo : (3 / 4 : ℝ) * (R : ℝ)⁻¹ ^ 2 ≤ δB) (hδB_hi : δB ≤ (5 / 4 : ℝ) * (R : ℝ)⁻¹ ^ 2)
    (hk2 : 2 ≤ stepCBlockLen n δB) (hk_lo : (R : ℝ) ^ 2 / 21 ≤ (stepCBlockLen n δB : ℝ))
    (hk_hi : (stepCBlockLen n δB : ℝ) ≤ (R : ℝ) ^ 2 / 12)
    (h8δk : 8 * δ * (stepCBlockLen n δB : ℝ) ≤ 1)
    (h8δBk : 8 * δB * (stepCBlockLen n δB : ℝ) ≤ 1) :
    let u := (R : ℝ)⁻¹; let θ : EuclideanSpace ℝ (Fin 1) := unitVec1 u
    (1 / 2 : ℝ) ≤ (gaussianMarkovMeasure n 1 δ θ).real
      {x₃ | (1 / 1400 : ℝ) * u ^ 5 < signLoss (stepCEstimatorRaw δB x₃) θ} := by
  intro u θ; set kC := stepCBlockLen n δB; set ℓC := stepCBlockCount n kC
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < u := by positivity
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hδB0 : 0 ≤ δB := le_trans (by positivity) hδB_lo
  have hδB1 : δB ≤ 1 := hδB_hi.trans (by nlinarith only [hu0, hu_le])
  have hθ_norm : ‖θ‖ = u := norm_unitVec1 hu0.le
  have hkℓ_le := stepCBlockLen_mul_stepCBlockCount_le n δB
  have hℓ_pos : 1 ≤ ℓC := one_le_stepCBlockCount (by omega) δB
  have hkl_half : (n : ℝ) / 2 ≤ (kC : ℝ) * ℓC := by
    have : (n : ℝ) < 2 * ((kC : ℝ) * ℓC) := by
      exact_mod_cast lt_two_mul_stepCBlockLen_mul_stepCBlockCount (n := n) (by omega) δB
    linarith only [this]
  have hkl_inv : ((kC : ℝ) * ℓC)⁻¹ ≤ 2 * u ^ 16 := by
    have hn16 : (n : ℝ)⁻¹ = u ^ 16 := by rw [hn_eq]; push_cast; rw [inv_pow]
    exact (inv_anti₀ (by positivity) hkl_half).trans_eq
      (by rw [inv_div, div_eq_mul_inv, hn16])
  have hk_inv : (kC : ℝ)⁻¹ ≤ 21 * u ^ 2 :=
    (inv_anti₀ (by positivity) hk_lo).trans_eq
      (by rw [inv_div, div_eq_mul_inv, show ((R : ℝ) ^ 2)⁻¹ = u ^ 2 from by rw [inv_pow]])
  have hξ_lo := half_le_gainSecondMoment (by omega : 1 ≤ kC) hδ0 (by linarith only [hδ1]) h8δk
  have hξB_lo := half_le_gainSecondMoment (by omega : 1 ≤ kC) hδB0 hδB1 h8δBk
  have hξ_hi := gainSecondMoment_le_one kC δ; have hξB_hi := gainSecondMoment_le_one kC δB
  have hξ_diff : (1 / 280 : ℝ) * u ^ 4 ≤ |gainSecondMoment kC δ - gainSecondMoment kC δB| := by
    have hmax : 8 * max δ δB * (kC : ℝ) ≤ 1 := by
      rcases le_total δ δB with h | h
      · rw [max_eq_right h]; exact h8δBk
      · rw [max_eq_left h]; exact h8δk
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hk_lo (by norm_num : (0 : ℝ) ≤ 3 / 8))
      (abs_sub_comm δB δ ▸ hδB_diff_lo) (by positivity) (by positivity)
    have hcalc : (1 / 280 : ℝ) * u ^ 4 = (3 / 8 : ℝ) * ((R : ℝ) ^ 2 / 21) * ((1 / 5 : ℝ) * u ^ 6) :=
      by dsimp [u]; field_simp [hR_pos.ne']; ring
    exact hcalc.trans_le (hmul.trans (abs_gainSecondMoment_sub_ge_of_le hk2 hδ0 hδB0 hmax))
  have hpre_eq : {x₃ | (1 / 1400 : ℝ) * u ^ 5 < signLoss (stepCEstimatorRaw δB x₃) θ} =
      {x₃ | (1 / 1400 : ℝ) * u ^ 5 < signLoss (pcaEstimator kC ℓC δB
        (fun j ↦ x₃ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkℓ_le⟩)) θ} := by
    ext x₃; simp only [Set.mem_ofPred_eq, stepCEstimatorRaw_eq_pcaEstimator]; rfl
  have h10 : (1 / 2 : ℝ) ≤ 1 - 10 / (n : ℝ) := by
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10) (by norm_num) this]
  let S₃ : Set (Fin (kC * ℓC) → EuclideanSpace ℝ (Fin 1)) :=
    {y | (1 / 1400 : ℝ) * u ^ 5 < signLoss (pcaEstimator kC ℓC δB y) θ}
  have hmS₃ := (measurable_signLoss (d := 1)).comp ((measurable_pcaEstimator (d := 1) δB).prodMk
    (measurable_const : Measurable fun _ : Fin (kC * ℓC) → EuclideanSpace ℝ (Fin 1) ↦ θ))
  have hS₃_m : MeasurableSet S₃ := measurableSet_lt measurable_const hmS₃
  rw [hpre_eq]
  have hset_eq : {x₃ : Fin n → EuclideanSpace ℝ (Fin 1) |
      (1 / 1400 : ℝ) * u ^ 5 < signLoss (pcaEstimator kC ℓC δB
        (fun j ↦ x₃ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkℓ_le⟩)) θ} =
      {x₃ : Fin n → EuclideanSpace ℝ (Fin 1) |
        (fun j : Fin (kC * ℓC) ↦ x₃ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkℓ_le⟩) ∈ S₃} :=
    by ext x₃; simp only [S₃, Set.mem_ofPred_eq]
  rw [hset_eq]
  have hsub_S₃ : ∀ sz ∈ empiricalGoodEvent 1 kC ℓC δ, gaussianMarkovSample θ sz ∈ S₃ := by
    intro sz hsz
    have hkl3 : 3 ≤ kC * ℓC := by
      have : (32 : ℝ) ≤ n := by exact_mod_cast hn32
      exact_mod_cast (by push_cast; linarith only [hkl_half, this] :
        ((3 : ℕ) : ℝ) ≤ ((kC * ℓC : ℕ) : ℝ))
    have heig := abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent le_rfl hkl3 θ hsz
    rw [hθ_norm] at heig
    have hpsi : psiRate 1 kC ℓC δ u ≤ 96 * u ^ 9 := by
      rw [psiRate_def, Nat.cast_one]
      have h1 : Real.sqrt (δ * (kC : ℝ) ^ 2 / ((kC : ℝ) * ℓC)) ≤ (1 / 8 : ℝ) * u ^ 7 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          have hdk2 : δ * (kC : ℝ) ^ 2 ≤ (1 / 144 : ℝ) * u⁻¹ ^ 2 := by
            refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_hi 2)
              hδ0).trans_eq ?_
            rw [hδ_eq]; dsimp [u]; rw [inv_inv]; field_simp [hR_pos.ne']; norm_num
          calc δ * (kC : ℝ) ^ 2 / ((kC : ℝ) * ℓC) ≤ ((1 / 144 : ℝ) * u⁻¹ ^ 2) * (2 * u ^ 16) :=
                mul_le_mul hdk2 hkl_inv (by positivity) (by positivity)
            _ = (1 / 72 : ℝ) * u ^ 14 := by field_simp [hu0.ne']; ring
            _ ≤ ((1 / 8 : ℝ) * u ^ 7) ^ 2 := by nlinarith only [pow_pos hu0 14]⟩
      have h2 : Real.sqrt ((1 : ℝ) / ((kC : ℝ) * ℓC)) ≤ (3 / 2 : ℝ) * u ^ 8 :=
        Real.sqrt_le_iff.mpr ⟨by positivity,
          by rw [one_div]; exact hkl_inv.trans (by nlinarith only [pow_pos hu0 16])⟩
      have h3 : Real.sqrt ((1 : ℝ) / ((kC : ℝ) * ℓC * kC)) ≤ 7 * u ^ 9 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [one_div, mul_inv]
          exact (mul_le_mul hkl_inv hk_inv (by positivity) (by positivity)).trans
            (by nlinarith only [pow_pos hu0 18])⟩
      have h4 : 10 * (1 : ℝ) / ((kC : ℝ) * ℓC) ≤ u ^ 9 := by
        have hu7 : u ^ 7 ≤ (1 / 4096 : ℝ) ^ 7 := pow_le_pow_left₀ hu0.le hu_le 7
        rw [mul_one, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left hkl_inv (by norm_num)).trans
          (by nlinarith only [hu7, pow_pos hu0 9, show u ^ 16 = u ^ 7 * u ^ 9 by ring])
      calc 2 * Real.sqrt (δ * (kC : ℝ) ^ 2 / ((kC : ℝ) * ℓC)) * u ^ 2 +
            2 * Real.sqrt (1 / ((kC : ℝ) * ℓC)) * u +
            13 * Real.sqrt (1 / ((kC : ℝ) * ℓC * kC)) + 10 * 1 / ((kC : ℝ) * ℓC)
          ≤ 2 * ((1 / 8 : ℝ) * u ^ 7) * u ^ 2 + 2 * ((3 / 2 : ℝ) * u ^ 8) * u +
              13 * (7 * u ^ 9) + u ^ 9 := by gcongr
        _ = (381 / 4 : ℝ) * u ^ 9 := by ring
        _ ≤ 96 * u ^ 9 := by linarith only [pow_pos hu0 9]
    have hlog_psi : 7 * Real.log (kC * ℓC) * psiRate 1 kC ℓC δ u ≤ 336 * u ^ 8 := by
      have hlog_kl : Real.log (kC * ℓC) ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega) hℓ_pos) (by exact_mod_cast hkℓ_le)
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hlog_kl.trans hlog_le) (by norm_num : (0 : ℝ) ≤ 7))
        hpsi (psiRate_nonneg hu0.le) (by positivity)
      rw [show 7 * (32 * Real.sqrt R) * (96 * u ^ 9) = 21504 * (Real.sqrt R * u) * u ^ 8 by ring]
        at h1
      nlinarith only [h1, hsqrtR_u, pow_pos hu0 8]
    set θC := pcaEstimator kC ℓC δB (gaussianMarkovSample θ sz)
    set eig := maxEigenval (empBlockCov kC ℓC (gaussianMarkovSample θ sz))
    have hΔ : |eig - (kC : ℝ)⁻¹ - gainSecondMoment kC δ * u ^ 2| ≤ 336 * u ^ 8 := by
      rw [show eig - (kC : ℝ)⁻¹ - gainSecondMoment kC δ * u ^ 2 =
        eig - (gainSecondMoment kC δ * u ^ 2 + (kC : ℝ)⁻¹) by ring]
      exact heig.trans hlog_psi
    have hu6 : u ^ 6 ≤ (1 / 4096 : ℝ) ^ 6 := pow_le_pow_left₀ hu0.le hu_le 6
    have h336 : 336 * u ^ 8 ≤ (1 / 4 : ℝ) * u ^ 2 := by
      nlinarith only [hu6, pow_pos hu0 2]
    have hpos_eig : 0 < eig - (kC : ℝ)⁻¹ := by
      have hξu : (1 / 2 : ℝ) * u ^ 2 ≤ gainSecondMoment kC δ * u ^ 2 :=
        mul_le_mul_of_nonneg_right hξ_lo (sq_nonneg u)
      linarith only [(abs_le.mp hΔ).1, hξu, h336, pow_pos hu0 2]
    have hθC2 : ‖θC‖ ^ 2 = (eig - (kC : ℝ)⁻¹) / gainSecondMoment kC δB := by
      have hsq_eq := norm_pcaEstimator_sq_eq (d := 1) (k := kC) (ℓ := ℓC) le_rfl
        (by linarith only [hξB_lo]) (gaussianMarkovSample θ sz)
      rw [max_eq_left hpos_eig.le] at hsq_eq; exact hsq_eq
    have hθC_le : ‖θC‖ ≤ 2 * u := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by
      rw [hθC2, div_le_iff₀ (by linarith only [hξB_lo])]
      have heig_le : eig - (kC : ℝ)⁻¹ ≤ 2 * u ^ 2 := by
        have hξu : gainSecondMoment kC δ * u ^ 2 ≤ 1 * u ^ 2 :=
          mul_le_mul_of_nonneg_right hξ_hi (sq_nonneg u)
        linarith only [(abs_le.mp hΔ).2, hξu, h336, sq_nonneg u]
      have h2u : 2 * u ^ 2 ≤ (2 * u) ^ 2 * gainSecondMoment kC δB := by
        have h := mul_le_mul_of_nonneg_left hξB_lo (sq_nonneg (2 * u))
        linarith only [h, show (2 * u) ^ 2 * (1 / 2 : ℝ) = 2 * u ^ 2 by ring]
      exact heig_le.trans h2u)
    have hdiff2 : (1 / 300 : ℝ) * u ^ 6 ≤ |‖θC‖ ^ 2 - u ^ 2| := by
      rw [show ‖θC‖ ^ 2 - u ^ 2 = ((gainSecondMoment kC δ - gainSecondMoment kC δB) * u ^ 2 +
          (eig - (kC : ℝ)⁻¹ - gainSecondMoment kC δ * u ^ 2)) / gainSecondMoment kC δB by
        rw [hθC2]; field_simp [(by linarith only [hξB_lo] : gainSecondMoment kC δB ≠ 0)]; ring,
        abs_div, abs_of_pos (by linarith only [hξB_lo] : 0 < gainSecondMoment kC δB),
        le_div_iff₀ (by linarith only [hξB_lo] : 0 < gainSecondMoment kC δB)]
      have htri := abs_sub_abs_le_abs_sub ((gainSecondMoment kC δ - gainSecondMoment kC δB) * u ^ 2)
        (-(eig - (kC : ℝ)⁻¹ - gainSecondMoment kC δ * u ^ 2))
      rw [sub_neg_eq_add, abs_neg] at htri
      have h1 : (1 / 280 : ℝ) * u ^ 6 ≤
          |(gainSecondMoment kC δ - gainSecondMoment kC δB) * u ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
        exact (mul_le_mul_of_nonneg_right hξ_diff (sq_nonneg u)).trans_eq' (by ring)
      have hu2 : u ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
      have h336' : 336 * u ^ 8 ≤ (1 / 4200 : ℝ) * u ^ 6 := by nlinarith only [hu2, pow_pos hu0 6]
      have hnum_ge : (1 / 300 : ℝ) * u ^ 6 ≤
          |(gainSecondMoment kC δ - gainSecondMoment kC δB) * u ^ 2 +
            (eig - (kC : ℝ)⁻¹ - gainSecondMoment kC δ * u ^ 2)| := by
        linarith only [h1, hΔ, htri, h336']
      exact (mul_le_mul_of_nonneg_left hξB_hi (by positivity)).trans ((mul_one _).trans_le hnum_ge)
    have hnorm_diff : (1 / 900 : ℝ) * u ^ 5 ≤ |‖θC‖ - u| := by
      have hprod : |‖θC‖ - u| * (‖θC‖ + u) = |‖θC‖ ^ 2 - u ^ 2| := by
        rw [← abs_of_pos (by positivity : 0 < ‖θC‖ + u), ← abs_mul]; congr 1; ring
      have h3u : 0 < ‖θC‖ + u := by positivity
      have hdiv := (div_le_iff₀ h3u).mpr (hdiff2.trans_eq hprod.symm)
      refine le_trans ?_ hdiv
      rw [le_div_iff₀ h3u]
      have h3 : ‖θC‖ + u ≤ 3 * u := by linarith only [hθC_le]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
    simp only [S₃, Set.mem_ofPred_eq]
    exact (by linarith only [pow_pos hu0 5] :
        (1 / 1400 : ℝ) * u ^ 5 < (1 / 900 : ℝ) * u ^ 5).trans_le
      (hnorm_diff.trans (hθ_norm ▸ abs_norm_sub_le_signLoss θC θ))
  have hpref := one_sub_ten_div_le_prefix_of_empiricalGoodEvent (k := kC) (ℓ := ℓC)
    (by omega) hℓ_pos le_rfl hn32 hkℓ_le
    (lt_two_mul_stepCBlockLen_mul_stepCBlockCount (n := n) (by omega) δB)
    hδ_low hδ1 θ hS₃_m hsub_S₃
  exact h10.trans hpref

private lemma not_thm6_stepC_mismatch_ge (N₀ : ℕ) {cB lamθ lamδ c₁ Cp : ℝ}
    (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) :
    ∃ (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      max 32 N₀ ≤ n ∧ 1 ≤ d ∧ Even n ∧
      (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 ∧
      1 / (n : ℝ) ≤ δ ∧ δ ≤ 1 / 2 ∧
      (d : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * n ∧
      (gaussianMarkovMeasure (3 * n) d δ θ).real
        {X | signLoss (unknownFlipEstimatorWith cB lamθ lamδ X) θ ≤
          c₁ * Real.log n * thm6LowDimRate n d δ lamθ lamδ ‖θ‖} < 1 - Cp / (n : ℝ) := by
  let M0 := max (N₀ : ℝ) (max (320 * Cp) (max (1000000 * c₁ ^ 2) (64 * cB * lamδ * lamθ)))
  obtain ⟨R, n, δ, hR, hR_even, hM0, hlamR, hn_eq, hn32, hn_even, hδ_low, hδ1, hδ_eq,
    hlog_le, hdim, hlow⟩ := disproof_scale_exists M0 lamθ lamδ hlamθ hlamδ
  have hN0_R : (N₀ : ℝ) ≤ R := (le_max_left _ _).trans hM0
  have hCpR : 320 * Cp ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hM0
  have hc₁R : 1000000 * c₁ ^ 2 ≤ R :=
    ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hM0
  have hcBR : 64 * cB * lamδ * lamθ ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hM0
  obtain ⟨hu0, hu_le, hRu, _, _, hsqrt_le, hsqrtR_u, _, hm6, h2m_real, hm_lo, hm_hi, hq4, hq3,
    hs8, hs9, hlog_ge⟩ := disproof_scale_derived hR hR_even hn_eq hδ_eq
  obtain ⟨hlamθ_log, _, hK_hi, hc1_log, hCp_n⟩ := disproof_scale_param_bounds hR hn_eq hlog_ge
    hlog_le hlamθ hlamδ hlamR hCpR hc₁R
  set u := (R : ℝ)⁻¹; let θ : EuclideanSpace ℝ (Fin 1) := unitVec1 u
  have hR_pos : (0 : ℝ) < R := by positivity
  have hθ_norm : ‖θ‖ = u := norm_unitVec1 hu0.le
  have hclaim_lt :
      c₁ * Real.log n * thm6LowDimRate n 1 δ lamθ lamδ ‖θ‖ < (1 / 1400 : ℝ) * u ^ 5 := by
    have ht1_lt : lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < u := by
      rw [hq4]; have h1 := mul_le_mul_of_nonneg_right hlamθ_log (pow_nonneg hu0.le 4)
      rw [show (1 / 8 : ℝ) * R * u ^ 4 = (1 / 8 : ℝ) * (R * u) * u ^ 3 by ring,
        hRu, mul_one] at h1
      nlinarith only [hu0, hu_le, pow_pos hu0 2, h1]
    have ht2_lt : Real.sqrt (8 * lamδ * lamθ * Real.log n) *
        ((1 : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < u := by
      rw [hq3]
      have h1 := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hK_hi).trans hsqrt_le)
        (pow_nonneg hu0.le 3)
      rw [show (R : ℝ) * u ^ 3 = (R * u) * u ^ 2 by ring, hRu, one_mul] at h1
      nlinarith only [hu0, hu_le, h1]
    have hrate := oneDim_thm6LowDimRate_claim_le hR hn_eq hs9 (by linarith only [hlamθ]) hc1_log
      (r := ‖θ‖) (hθ_norm ▸ ht1_lt) (hθ_norm ▸ ht2_lt)
      (by rw [hθ_norm, hδ_eq, Real.sqrt_inv, Real.sqrt_sq hR_pos.le])
    rw [hθ_norm] at hrate ⊢
    have hu2 : u ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
    rw [show (1 / 30 : ℝ) * u⁻¹ * u ^ 8 = (1 / 30 : ℝ) * u ^ 7 by field_simp [hu0.ne']] at hrate
    nlinarith only [hrate, hu2, hu0, pow_pos hu0 5]
  obtain ⟨hS₁_meas, hS₁_prob, hθA_bds⟩ := stepC_S1_prob_and_bds hR hn32 hn_eq hδ_low hδ1
    hδ_eq hu_le hsqrtR_u hq4 hs8 hlog_le hlamθ_log
  set S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) :=
    {x₁ | |maxEigenval (empBlockCov 1 n x₁) - (u ^ 2 + 1)| < 100 * u ^ 7}
  set S₂ : Set ((Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1))) :=
    {p | (1 / 5 : ℝ) * u ^ 6 ≤ |δBfn1 n p - δ| ∧ |δBfn1 n p - δ| ≤ δ / 4}
  set S₃ : Set (StageQ n 1) :=
    {q | (1 / 1400 : ℝ) * u ^ 5 < signLoss (stepCEstimatorRaw (δBfn1 n q.1) q.2) θ}
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_δBfn1 n).sub measurable_const))).inter (measurableSet_le
      (continuous_abs.measurable.comp ((measurable_δBfn1 n).sub measurable_const))
      measurable_const)
  have hmS₃ := (measurable_signLoss (d := 1)).comp (((measurable_stepCEstimatorRaw n 1).comp
    (((measurable_δBfn1 n).comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_const : Measurable fun _ : StageQ n 1 ↦ θ))
  have hS₃_meas : MeasurableSet S₃ := measurableSet_lt measurable_const hmS₃
  have h₂_prob : ∀ x₁ ∈ S₁, (1 / 20 : ℝ) ≤
      (gaussianMarkovMeasure (2 * (n / 2)) 1 δ θ).real {x₂ | (x₁, x₂) ∈ S₂} := fun x₁ hx₁ ↦ by
    obtain ⟨hΔA, hlo2, hhi2, _, _⟩ := hθA_bds x₁ hx₁
    simpa only [S₂, Set.mem_ofPred_eq, δBfn1_def] using
      stepC_S2_prob hm6 hR h2m_real hδ_eq hu_le hm_lo hm_hi (θAfn1 n x₁) hΔA hlo2 hhi2
  have h₃_prob : ∀ x₁ ∈ S₁, ∀ x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1),
      (x₁, x₂) ∈ S₂ → (1 / 2 : ℝ) ≤ (gaussianMarkovMeasure n 1 δ θ).real
        {x₃ | ((x₁, x₂), x₃) ∈ S₃} := fun x₁ hx₁ x₂ hx₂ ↦ by
    obtain ⟨_, hlo2, _, _, _⟩ := hθA_bds x₁ hx₁
    simp only [S₂, Set.mem_ofPred_eq] at hx₂
    obtain ⟨hδB_lo, hδB_hi, _, hk2, hk_lo, hk_hi, h8δk, h8δBk⟩ := stepC_S2_params hR hn_eq hδ_eq
      hlog_ge hsqrt_le hlog_le hcBR hs8 hlo2 hx₂.2
    simpa only [S₃, Set.mem_ofPred_eq] using stepC_S3_prob hR hn32 hn_eq hδ_low hδ1 hδ_eq hu_le
      hsqrtR_u hlog_le hx₂.1 hδB_lo hδB_hi hk2 hk_lo hk_hi h8δk h8δBk
  have hsplit := threeStage_signInvariant_prob_mul_le (S₁ := S₁) (S₂ := S₂) (S₃ := S₃)
    θ hS₁_meas hS₂_meas hS₃_meas
    (by norm_num) (by norm_num) (by norm_num) hS₁_prob
    (fun _ _ _ ↦ by simp only [S₂, Set.mem_ofPred_eq, δBfn1_neg]) h₂_prob
    (fun _ _ _ _ _ ↦ by simp only [S₃, Set.mem_ofPred_eq, stepCEstimatorRaw_neg]) h₃_prob
  have hmeas_loss : Measurable (fun X : Fin (3 * n) → EuclideanSpace ℝ (Fin 1) ↦
      signLoss (unknownFlipEstimatorWith cB lamθ lamδ X) θ) :=
    Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        signLoss p.1 p.2)
      (f := fun X : Fin (3 * n) → EuclideanSpace ℝ (Fin 1) ↦
        (unknownFlipEstimatorWith cB lamθ lamδ X, θ))
      (measurable_signLoss (d := 1))
      ((measurable_unknownFlipEstimatorWith cB lamθ lamδ n 1).prodMk measurable_const)
  have hsub : ∀ X, sampleBlockA X ∈ S₁ → (sampleBlockA X, sampleBlockB X) ∈ S₂ →
      ((sampleBlockA X, sampleBlockB X), sampleBlockCRaw X) ∈ S₃ →
      c₁ * Real.log n * thm6LowDimRate n 1 δ lamθ lamδ ‖θ‖ <
        signLoss (unknownFlipEstimatorWith cB lamθ lamδ X) θ := by
    intro X hx₁ hx₂ hx₃
    obtain ⟨_, hlo2, _, hlt_lo, hlt_half⟩ := hθA_bds (sampleBlockA X) hx₁
    simp only [S₂, Set.mem_ofPred_eq] at hx₂
    have ⟨_, _, hthr_lt, _⟩ := stepC_S2_params hR hn_eq hδ_eq hlog_ge hsqrt_le hlog_le hcBR
      hs8 hlo2 hx₂.2
    have hest : unknownFlipEstimatorWith cB lamθ lamδ X =
        stepCEstimatorRaw (δBfn1 n (sampleBlockA X, sampleBlockB X)) (sampleBlockCRaw X) := by
      rw [unknownFlipEstimatorWith_eq_stepCEstimatorRaw]; dsimp only
      simp only [Nat.cast_one]
      have hA_eq : pcaEstimator (d := 1) 1 n (1 / 2) (sampleBlockA X) =
          θAfn1 n (sampleBlockA X) := (congrFun (θAfn1_def n) (sampleBlockA X)).symm
      have hB_eq : flipEstimator (n / 2) (θAfn1 n (sampleBlockA X)) (sampleBlockB X) =
          δBfn1 n (sampleBlockA X, sampleBlockB X) :=
        (δBfn1_def n (sampleBlockA X, sampleBlockB X)).symm
      split_ifs with h1 h2 h3
      · rw [hA_eq] at h1; exact absurd h1 hlt_lo.not_ge
      · rw [hA_eq] at h2; exact absurd h2 hlt_half.not_ge
      · rw [hA_eq, hB_eq] at h3; exact absurd h3 hthr_lt.not_ge
      · rw [hA_eq, hB_eq]
    simp only [Set.mem_ofPred_eq, S₃] at hx₃
    rw [hest]; exact hclaim_lt.trans hx₃
  have hlt := prob_signLoss_le_lt_of_gt hmeas_loss hsplit
    (fun X hX ↦ hsub X hX.1 hX.2.1 hX.2.2)
    (by linarith only [hCp_n] : Cp / (n : ℝ) < 1 / 2 * (1 / 20) * (1 / 2))
  exact ⟨n, 1, δ, θ, max_le hn32 (le_trans (by exact_mod_cast hN0_R)
      (hn_eq ▸ Nat.le_self_pow (by omega) R)), le_rfl, hn_even,
    Nat.cast_one (R := ℝ).symm ▸ hdim, hδ_low, hδ1, Nat.cast_one (R := ℝ).symm ▸ hlow, hlt⟩

/-- Refutation of Theorem 6 (`\ref{thm: Estimation error for algorithm}`) Eq. (12) for
`unknownFlipEstimatorWith cB` at every Step-B stopping multiplier `cB : ℝ`, via Step-C gain
mismatch `(1 / δ)` at `‖θ‖ = √δ`. -/
theorem not_thm6_stepC_mismatch (cB : ℝ) :
    ¬ ∃ (lamθ lamδ c₁ Cp : ℝ), 1 ≤ lamθ ∧ 1 ≤ lamδ ∧ 0 ≤ c₁ ∧ 0 ≤ Cp ∧
      ∀ (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
        32 ≤ n → 1 ≤ d → Even n →
        (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 →
        1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 →
        (d : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * n →
        1 - Cp / (n : ℝ) ≤
          (gaussianMarkovMeasure (3 * n) d δ θ).real
            {X | signLoss (unknownFlipEstimatorWith cB lamθ lamδ X) θ ≤
              c₁ * Real.log n * thm6LowDimRate n d δ lamθ lamδ ‖θ‖} := by
  rintro ⟨lamθ, lamδ, c₁, Cp, hlamθ, hlamδ, _, _, hall⟩
  obtain ⟨n, d, δ, θ, hn, hd, heven, hdim, hδ_low, hδ1, hlow, hlt⟩ :=
    not_thm6_stepC_mismatch_ge 32 hlamθ hlamδ
  have hge := hall n d δ θ (le_trans (le_max_left 32 32) hn) hd heven hdim hδ_low hδ1 hlow
  exact hlt.not_ge hge

/-- Refutation of Theorem 6 (`\ref{thm: Estimation error for algorithm}`) Eq. (12) for literal
Algorithm 1 (`unknownFlipEstimator`, `cB = 64`), holding uniformly for all sample-size thresholds
`N₀` and tuning constants `lamθ, lamδ ≥ 1`, `c₁, Cp ≥ 0`. -/
theorem not_thm6_unknownFlipEstimator :
    ¬ ∃ (N₀ : ℕ) (lamθ lamδ c₁ Cp : ℝ), 1 ≤ lamθ ∧ 1 ≤ lamδ ∧ 0 ≤ c₁ ∧ 0 ≤ Cp ∧
      ∀ (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
        max 32 N₀ ≤ n → 1 ≤ d → Even n →
        (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 →
        1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 →
        (d : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * n →
        1 - Cp / (n : ℝ) ≤
          (gaussianMarkovMeasure (3 * n) d δ θ).real
            {X | signLoss (unknownFlipEstimator lamθ lamδ X) θ ≤
              c₁ * Real.log n * thm6LowDimRate n d δ lamθ lamδ ‖θ‖} := by
  rintro ⟨N₀, lamθ, lamδ, c₁, Cp, hlamθ, hlamδ, _, _, hall⟩
  obtain ⟨n, d, δ, θ, hn, hd, heven, hdim, hδ_low, hδ1, hlow, hlt⟩ :=
    not_thm6_stepC_mismatch_ge N₀ hlamθ hlamδ
  have hge := hall n d δ θ hn hd heven hdim hδ_low hδ1 hlow
  simp_rw [unknownFlipEstimator_def] at hge
  exact hlt.not_ge hge

end StepCMismatchDisproof

/-! ### 4. Case-2 Disproof of Literal Step-B Stopping Threshold (`cB = 64`) -/

section StepBThresholdDisproof

private lemma stepB_S1_prob_and_bds {R n : ℕ} {δ lamθ KB r : ℝ} (hR : 4096 ≤ R)
    (hn_pos : 16 ≤ 1 * n) (hlamθ_log : lamθ * Real.log n ≤ (1 / 8 : ℝ) * R)
    (hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096) (hq4 : ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) = (R : ℝ)⁻¹ ^ 4)
    (hs8 : Real.sqrt (1 / (n : ℝ)) = (R : ℝ)⁻¹ ^ 8) (hK_lo : 8 ≤ KB)
    (hr_eq : r = (6 / 5 : ℝ) * Real.sqrt KB * (R : ℝ)⁻¹ ^ 3)
    (hr_lt_tenth : r < (R : ℝ)⁻¹ / 10) :
    let u := (R : ℝ)⁻¹; let θ : EuclideanSpace ℝ (Fin 1) := unitVec1 r
    let S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) :=
      {x₁ | (1 / 4 : ℝ) * u ^ 8 ≤ |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| ∧
        |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| ≤ 11 * u ^ 8}
    MeasurableSet S₁ ∧ (1 / 8 : ℝ) ≤ (gaussianMarkovMeasure (1 * n) 1 δ θ).real S₁ ∧
      ∀ x₁ ∈ S₁, |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| ≤ 11 * u ^ 8 ∧
        (99 / 100 : ℝ) * r ^ 2 ≤ ‖θAfn1 n x₁‖ ^ 2 ∧
        ‖θAfn1 n x₁‖ ^ 2 ≤ (101 / 100 : ℝ) * r ^ 2 ∧
        2 * lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θAfn1 n x₁‖ ∧
        ‖θAfn1 n x₁‖ < 1 / 2 ∧ (1 / 10 : ℝ) * r⁻¹ * u ^ 8 ≤ signLoss (θAfn1 n x₁) θ := by
  intro u θ S₁
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < u := by positivity
  have hsqrtKB_pos : 0 < Real.sqrt KB := Real.sqrt_pos.mpr (by linarith only [hK_lo])
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hKB8 : 2 < Real.sqrt KB := Real.lt_sqrt_of_sq_lt (by linarith only [hK_lo])
  have hr_lo : u ^ 3 ≤ r := by
    have : 1 ≤ (6 / 5 : ℝ) * Real.sqrt KB := by linarith only [hKB8]
    rw [hr_eq]; nlinarith only [this, pow_pos hu0 3]
  have h11_r2 : (288 / 25 : ℝ) * u ^ 6 ≤ r ^ 2 := by
    rw [hr_eq, mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hK_lo])]
    nlinarith only [hK_lo, pow_pos hu0 6]
  have h11_le : 11 * u ^ 8 ≤ (1 / 100 : ℝ) * r ^ 2 := by
    have : u ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
    nlinarith only [h11_r2, this, pow_pos hu0 6]
  have hθ_norm : ‖θ‖ = r := norm_unitVec1 hr_pos.le
  have hθA_m : Measurable (θAfn1 n) := measurable_θAfn1 n
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((hθA_m.norm.pow_const 2).sub measurable_const))).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((hθA_m.norm.pow_const 2).sub measurable_const)) measurable_const)
  have hprob : (1 / 8 : ℝ) ≤ (gaussianMarkovMeasure (1 * n) 1 δ θ).real S₁ := by
    let Gz : (Fin (1 * n + 1) → Bool) → Set (Fin (1 * n) → ℝ) := fun s ↦
      {w | 1 / 2 ≤ |oneDimYA (1 * n) w| ∧ |oneDimYA (1 * n) w| ≤ 10} ∩
      {w | |oneDimCross (Function.Embedding.refl (Fin (1 * n)))
        (fun j ↦ signVal (s j.succ)) w| ≤ 20}
    have hGz_meas : ∀ s, MeasurableSet (Gz s) := fun s ↦
      ((measurableSet_le measurable_const (continuous_abs.measurable.comp
        (measurable_oneDimYA (1 * n)))).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_oneDimYA (1 * n)))
          measurable_const)).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_oneDimCross _ _))
          measurable_const)
    refine (by norm_num : (1 / 8 : ℝ) ≤ 1 * (1 / 8 : ℝ)).trans
      (prob_oneDim_gaussianMarkov_ge_of_slice θ hS₁_meas hGz_meas (fun s _ z hz ↦ ?_)
        zero_le_one (by norm_num) (by rw [probReal_univ]) (fun s _ ↦ ?_))
    · set w : Fin (1 * n) → ℝ := fun j ↦ (z j).ofLp 0
      have heig := oneDim_empBlockCov_one_zero_zero (by omega) r s z
      dsimp only at heig
      rw [← maxEigenval_one_eq (isHermitian_empBlockCov 1 n _)] at heig
      have hsq1n : (Real.sqrt (1 * n : ℕ))⁻¹ = u ^ 8 := by
        rw [one_mul, ← hs8, one_div, Real.sqrt_inv]
      rw [hsq1n] at heig
      have hcross : |2 * r * u ^ 8 * oneDimCross (Function.Embedding.refl (Fin (1 * n)))
          (fun j ↦ signVal (s j.succ)) w| ≤ (1 / 4 : ℝ) * u ^ 8 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hr_pos.le,
          abs_of_nonneg (pow_nonneg hu0.le 8)]
        have hc := hz.2; simp only [Set.mem_ofPred_eq] at hc
        have h2r20 : 2 * r * 20 ≤ 1 / 4 := by nlinarith only [hr_lt_tenth, hu_le]
        calc 2 * r * u ^ 8 * |oneDimCross _ _ w| ≤ 2 * r * u ^ 8 * 20 :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (2 * r * 20) * u ^ 8 := by ring
          _ ≤ (1 / 4 : ℝ) * u ^ 8 := mul_le_mul_of_nonneg_right h2r20 (by positivity)
      have hYA : (1 / 2 : ℝ) * u ^ 8 ≤ |u ^ 8 * oneDimYA (1 * n) w| ∧
          |u ^ 8 * oneDimYA (1 * n) w| ≤ 10 * u ^ 8 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0.le 8)]
        have hy := hz.1; simp only [Set.mem_ofPred_eq] at hy
        exact ⟨by nlinarith only [hy.1, pow_pos hu0 8], by nlinarith only [hy.2, pow_pos hu0 8]⟩
      have hpos : 0 < maxEigenval (empBlockCov 1 n (gaussianMarkovSample θ (s, z))) - 1 := by
        linarith only [heig, (abs_le.mp hcross).1, (abs_le.mp hYA.2).1, h11_le, h11_r2,
          pow_pos hu0 6]
      have hθA2 : ‖θAfn1 n (gaussianMarkovSample θ (s, z))‖ ^ 2 =
          maxEigenval (empBlockCov 1 n (gaussianMarkovSample θ (s, z))) - 1 := by
        have h := norm_pcaEstimator_sq_eq (d := 1) (k := 1) (ℓ := n) (δ := 1 / 2) le_rfl
          (by rw [gainSecondMoment_one]; norm_num) (gaussianMarkovSample θ (s, z))
        rw [gainSecondMoment_one, div_one, Nat.cast_one, inv_one, max_eq_left hpos.le] at h
        rwa [θAfn1_def]
      have hdiff_eq : ‖θAfn1 n (gaussianMarkovSample θ (s, z))‖ ^ 2 - r ^ 2 =
          u ^ 8 * oneDimYA (1 * n) w + 2 * r * u ^ 8 *
            oneDimCross (Function.Embedding.refl (Fin (1 * n)))
              (fun j ↦ signVal (s j.succ)) w := by
        rw [hθA2, heig]; ring
      simp only [Set.mem_ofPred_eq, S₁]; rw [hdiff_eq]; constructor
      · have htri := abs_sub_abs_le_abs_sub (u ^ 8 * oneDimYA (1 * n) w)
          (-(2 * r * u ^ 8 * oneDimCross (Function.Embedding.refl (Fin (1 * n)))
            (fun j ↦ signVal (s j.succ)) w))
        rw [sub_neg_eq_add, abs_neg] at htri
        linarith only [hYA.1, hcross, htri]
      · exact (abs_add_le _ _).trans (by linarith only [hYA.2, hcross, pow_pos hu0 8])
    · have hYA := oneDim_Y_A_lower_tail hn_pos
      have hcr : (stdGaussPi (1 * n)).real {w | |oneDimCross (Function.Embedding.refl (Fin (1 * n)))
          (fun j ↦ signVal (s j.succ)) w| ≤ 20}ᶜ ≤ 1 / 400 := by
        rw [show {w | |oneDimCross (Function.Embedding.refl (Fin (1 * n)))
            (fun j ↦ signVal (s j.succ)) w| ≤ 20}ᶜ =
            {w | 20 < |oneDimCross (Function.Embedding.refl (Fin (1 * n)))
              (fun j ↦ signVal (s j.succ)) w|} from by ext w; simp [not_le]]
        exact (oneDim_cross_tail (by omega) _ _ (fun _ ↦ signVal_sq _)
          (by norm_num : (0 : ℝ) < 20)).trans (by norm_num)
      rw [← stdGaussPi_def]
      linarith only [measureReal_inter_two_ge hYA hcr]
  refine ⟨hS₁_meas, hprob, fun x₁ hx₁ ↦ ?_⟩
  simp only [S₁, Set.mem_ofPred_eq] at hx₁
  have hlo2 : (99 / 100 : ℝ) * r ^ 2 ≤ ‖θAfn1 n x₁‖ ^ 2 := by
    linarith only [(abs_le.mp hx₁.2).1, h11_le]
  have hhi2 : ‖θAfn1 n x₁‖ ^ 2 ≤ (101 / 100 : ℝ) * r ^ 2 := by
    linarith only [(abs_le.mp hx₁.2).2, h11_le]
  have hlt_lo := oneDim_stepA_thr_lt hR hlamθ_log hq4 hr_lo hlo2
  have hlt_half : ‖θAfn1 n x₁‖ < 1 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    have hru : r ^ 2 ≤ u ^ 2 / 100 := by nlinarith only [hr_lt_tenth, hr_pos]
    nlinarith only [hhi2, hru, hu_le, hu0])
  have hle_32 : ‖θAfn1 n x₁‖ ≤ (3 / 2 : ℝ) * r := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
    (by positivity) (by nlinarith only [hhi2, sq_nonneg r])
  have hnorm_diff : (1 / 10 : ℝ) * r⁻¹ * u ^ 8 ≤ |‖θAfn1 n x₁‖ - r| := by
    have hprod : |‖θAfn1 n x₁‖ - r| * (‖θAfn1 n x₁‖ + r) = |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| := by
      rw [← abs_of_pos (by positivity : 0 < ‖θAfn1 n x₁‖ + r), ← abs_mul]; congr 1; ring
    have h52r : (0 : ℝ) < ‖θAfn1 n x₁‖ + r := by positivity
    have := (div_le_iff₀ h52r).mpr (hx₁.1.trans_eq hprod.symm)
    refine le_trans ?_ this; rw [le_div_iff₀ h52r]
    calc (1 / 10 : ℝ) * r⁻¹ * u ^ 8 * (‖θAfn1 n x₁‖ + r)
        ≤ (1 / 10 : ℝ) * r⁻¹ * u ^ 8 * ((3 / 2 : ℝ) * r + r) :=
          mul_le_mul_of_nonneg_left (by linarith only [hle_32]) (by positivity)
      _ = (1 / 4 : ℝ) * (r⁻¹ * r) * u ^ 8 := by ring
      _ = (1 / 4 : ℝ) * u ^ 8 := by rw [inv_mul_cancel₀ hr_pos.ne', mul_one]
  exact ⟨hx₁.2, hlo2, hhi2, hlt_lo, hlt_half,
    hnorm_diff.trans (hθ_norm ▸ abs_norm_sub_le_signLoss _ _)⟩

private lemma stepB_S2_prob {R m : ℕ} {δ r : ℝ} (hm6 : 6 ≤ m) (hR : 4096 ≤ R)
    (h2m : 2 * (m : ℝ) = (R : ℝ) ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹)
    (hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096) (hm_hi : (Real.sqrt m)⁻¹ ≤ (3 / 2 : ℝ) * (R : ℝ)⁻¹ ^ 8)
    (hr_pos : 0 < r) (hr_lt_tenth : r < (R : ℝ)⁻¹ / 10)
    (h11_r2 : (288 / 25 : ℝ) * (R : ℝ)⁻¹ ^ 6 ≤ r ^ 2)
    (θA : EuclideanSpace ℝ (Fin 1)) (hΔA : |‖θA‖ ^ 2 - r ^ 2| ≤ 11 * (R : ℝ)⁻¹ ^ 8)
    (hlo2 : (99 / 100 : ℝ) * r ^ 2 ≤ ‖θA‖ ^ 2) :
    let θ : EuclideanSpace ℝ (Fin 1) := unitVec1 r
    (1 / 2 : ℝ) ≤ (gaussianMarkovMeasure (2 * m) 1 δ θ).real
      {x₂ | flipEstimator m θA x₂ ≤ 2 * δ} := by
  intro θ; set u := (R : ℝ)⁻¹
  have hu0 : 0 < u := by positivity
  have hR4096 : (4096 : ℝ) ≤ R := by exact_mod_cast hR
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_eq]; exact inv_le_one_of_one_le₀ (by nlinarith only [hR4096])
  have hθA_ne : θA ≠ 0 :=
    norm_ne_zero_iff.mp (sq_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo2))
  let YBset : Set (Fin (2 * m) → ℝ) := {w | |oneDimYB m w| ≤ 2}
  have hYB_meas : MeasurableSet YBset :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_oneDimYB _)) measurable_const
  have hYB_prob : (3 / 4 : ℝ) ≤ (stdGaussPi (2 * m)).real YBset := by
    have hc := oneDim_Y_B_upper_tail (m := m) (by omega) (by norm_num : (0 : ℝ) < 2)
    rw [show {w | (2 : ℝ) < |oneDimYB m w|} = YBsetᶜ from by
      ext w; simp [YBset, not_le], probReal_compl_eq_one_sub hYB_meas] at hc
    linarith only [hc]
  have hmA := (measurable_flipEstimator_prod m 1).comp
    ((measurable_const : Measurable fun _ : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) ↦ θA).prodMk
      measurable_id)
  have hA_meas : MeasurableSet {x₂ : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) |
      flipEstimator m θA x₂ ≤ 2 * δ} := measurableSet_le hmA measurable_const
  have hsuff : ∀ (s : Fin (2 * m + 1) → Bool) (z : Fin (2 * m) → EuclideanSpace ℝ (Fin 1)),
      let w : Fin (2 * m) → ℝ := fun j ↦ (z j).ofLp 0
      |signPairAvg m s - markovCorr δ| ≤ (R : ℝ)⁻¹ ^ 8 → w ∈ YBset →
      |oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w| ≤ 20 →
      |oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤ 20 →
      gaussianMarkovSample (unitVec1 r) (s, z) ∈
        {x₂ : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) | flipEstimator m θA x₂ ≤ 2 * δ} := by
    intro s z w hs hw hc₀ hc₁'
    have hsub' := oneDim_flipEstimator_sub (by omega : 1 ≤ m) (r := r) θA hθA_ne δ s z
    dsimp only at hsub'; simp only [Set.mem_ofPred_eq, YBset] at hw
    have hnum : |(r ^ 2 - ‖θA‖ ^ 2) * markovCorr δ + (Real.sqrt m)⁻¹ * oneDimYB m w +
        r ^ 2 * (signPairAvg m s - markovCorr δ) +
        r * (Real.sqrt m)⁻¹ *
          oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w +
        r * (Real.sqrt m)⁻¹ *
          oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤
        17 * u ^ 8 := by
      have h1 : |(r ^ 2 - ‖θA‖ ^ 2) * markovCorr δ| ≤ 11 * u ^ 8 := by
        rw [abs_mul, abs_sub_comm (r ^ 2) (‖θA‖ ^ 2)]
        exact (mul_le_mul hΔA (abs_markovCorr_le_one hδ0 hδ1)
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h2 : |(Real.sqrt m)⁻¹ * oneDimYB m w| ≤ 3 * u ^ 8 := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact (mul_le_mul hm_hi hw (abs_nonneg _) (by positivity)).trans_eq (by dsimp [u]; ring)
      have h3 : |r ^ 2 * (signPairAvg m s - markovCorr δ)| ≤ u ^ 8 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr_lt_tenth, hr_pos, hu_le]
        exact (mul_le_mul hr2 hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h45 : ∀ {g : Fin m ↪ Fin (2 * m)} {c : Fin m → ℝ},
          |oneDimCross g c w| ≤ 20 → |r * (Real.sqrt m)⁻¹ * oneDimCross g c w| ≤ u ^ 8 :=
        fun {g c} hcr ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg hr_pos.le,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have : r * ((3 / 2 : ℝ) * u ^ 8) * 20 ≤ u ^ 8 := by
            nlinarith only [hr_lt_tenth, hu_le, pow_pos hu0 8]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hm_hi hr_pos.le) hcr (abs_nonneg _)
            (by positivity)).trans this
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (h45 hc₁')).trans
        ((add_le_add (add_le_add (abs_add_le _ _) (h45 hc₀)) le_rfl).trans
        (by linarith only [h1, h2, h3, (abs_add_le _ _).trans (add_le_add h1 h2)])))
    have hden : 22 * u ^ 6 ≤ 2 * ‖θA‖ ^ 2 := by nlinarith only [hlo2, h11_r2]
    have habs_δB : |flipEstimator m θA (gaussianMarkovSample (unitVec1 r) (s, z)) - δ| ≤ δ := by
      rw [hsub', abs_neg, abs_mul, abs_inv, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖θA‖ ^ 2),
        inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have hδu : δ = u ^ 2 := by rw [hδ_eq, inv_pow]
      have h17 : (17 : ℝ) * u ^ 8 ≤ u ^ 2 * (22 * u ^ 6) := by nlinarith only [pow_pos hu0 8]
      have hnum' : |(r ^ 2 - ‖θA‖ ^ 2) * markovCorr δ +
          (Real.sqrt m)⁻¹ * oneDimYB m (fun j ↦ (z j).ofLp 0) +
          r ^ 2 * (signPairAvg m s - markovCorr δ) +
          r * (Real.sqrt m)⁻¹ *
            oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩))
              (fun j ↦ (z j).ofLp 0) +
          r * (Real.sqrt m)⁻¹ *
            oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩))
              (fun j ↦ (z j).ofLp 0)| ≤ 17 * u ^ 8 := hnum
      exact hnum'.trans (h17.trans (by rw [← hδu]; exact mul_le_mul_of_nonneg_left hden hδ0))
    simp only [Set.mem_ofPred_eq]; linarith only [(abs_le.mp habs_δB).2]
  dsimp only [θ]
  have hslice := oneDim_stepB_slice_prob (A := {x₂ | flipEstimator m θA x₂ ≤ 2 * δ})
    (YBset := YBset) hm6 hR h2m hδ_eq hA_meas hYB_meas (pyb := 3 / 4) (p := 1 / 2)
    (by norm_num) (by norm_num) hYB_prob hsuff
  exact hslice

/-- Refutation of Theorem 6 Eq. (12) in the intermediate regime `t_mid < ‖θ‖ ≤ √δ` showing that
literal Algorithm 1 (`unknownFlipEstimator`, `cB = 64`) halts prematurely at Step B and returns
`θA` with error `Ω((‖θ‖)⁻¹ n^(-1/2))` exceeding the claimed `O(log n · (‖θ‖)⁻¹ √(δ / n))`
rate. -/
theorem not_thm6_literal_stepB_threshold :
    ¬ ∃ (N₀ : ℕ) (lamθ lamδ c₁ Cp : ℝ), 1 ≤ lamθ ∧ 1 ≤ lamδ ∧ 0 ≤ c₁ ∧ 0 ≤ Cp ∧
      ∀ (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
        max 32 N₀ ≤ n → 1 ≤ d → Even n →
        (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 →
        1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 →
        (d : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * n →
        Real.sqrt (8 * lamδ * lamθ * Real.log n) * ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < ‖θ‖ →
        ‖θ‖ ≤ Real.sqrt δ →
        1 - Cp / (n : ℝ) ≤
          (gaussianMarkovMeasure (3 * n) d δ θ).real
            {X | signLoss (unknownFlipEstimator lamθ lamδ X) θ ≤
              c₁ * Real.log n * thm6LowDimRate n d δ lamθ lamδ ‖θ‖} := by
  rintro ⟨N₀, lamθ, lamδ, c₁, Cp, hlamθ, hlamδ, _, _, hall⟩
  let M0 := max (N₀ : ℝ) (max (320 * Cp) (1000000 * c₁ ^ 2))
  obtain ⟨R, n, δ, hR, hR_even, hM0, hlamR, hn_eq, hn32, hn_even, hδ_low, hδ1, hδ_eq,
    hlog_le, hdim, hlow⟩ := disproof_scale_exists M0 lamθ lamδ hlamθ hlamδ
  have hN0_R : (N₀ : ℝ) ≤ R := (le_max_left _ _).trans hM0
  have hCpR : 320 * Cp ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hM0
  have hc₁R : 1000000 * c₁ ^ 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hM0
  obtain ⟨hu0, hu_le, hRu, _, _, _, hsqrtR_u, _, hm6, h2m_real, _, hm_hi, hq4, hq3,
    hs8, hs9, hlog_ge⟩ := disproof_scale_derived hR hR_even hn_eq hδ_eq
  obtain ⟨hlamθ_log, hK_lo, hK_hi, hc1_log, hCp_n⟩ := disproof_scale_param_bounds hR hn_eq
    hlog_ge hlog_le hlamθ hlamδ hlamR hCpR hc₁R
  set u : ℝ := (R : ℝ)⁻¹
  have hR_pos : (0 : ℝ) < R := by positivity
  set KB : ℝ := 8 * lamδ * lamθ * Real.log n
  set r : ℝ := (6 / 5 : ℝ) * Real.sqrt KB * u ^ 3
  let θ : EuclideanSpace ℝ (Fin 1) := unitVec1 r
  have hsqrtKB_pos : 0 < Real.sqrt KB := Real.sqrt_pos.mpr (by linarith only [hK_lo])
  have hr_pos : 0 < r := by positivity
  have hθ_norm : ‖θ‖ = r := norm_unitVec1 hr_pos.le
  have hsqrt_δ : Real.sqrt δ = u := by rw [hδ_eq, Real.sqrt_inv, Real.sqrt_sq hR_pos.le]
  have hr_gt_mid : Real.sqrt KB * ((1 : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < ‖θ‖ := by
    rw [hθ_norm, hq3]; dsimp only [r]; nlinarith only [hsqrtKB_pos, pow_pos hu0 3]
  have hr_lt_tenth : r < u / 10 := by
    calc r = (6 / 5 : ℝ) * Real.sqrt KB * u ^ 3 := rfl
      _ ≤ (6 / 5 : ℝ) * Real.sqrt R * u ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK_hi) (by norm_num)) (by positivity)
      _ = (6 / 5 : ℝ) * (Real.sqrt R * u) * u * u := by ring
      _ ≤ (6 / 5 : ℝ) * (1 / 64 : ℝ) * (1 / 4096 : ℝ) * u := by
          have h1 : Real.sqrt R * u * u ≤ (1 / 64 : ℝ) * (1 / 4096 : ℝ) :=
            mul_le_mul hsqrtR_u hu_le hu0.le (by norm_num)
          have h2 : (6 / 5 : ℝ) * (Real.sqrt R * u) * u * u =
              (6 / 5 : ℝ) * (Real.sqrt R * u * u) * u := by ring
          rw [h2]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6 / 5))
            hu0.le).trans_eq (by ring)
      _ < u / 10 := by linarith only [hu0]
  have hr_le_sqrtδ : ‖θ‖ ≤ Real.sqrt δ := by rw [hθ_norm, hsqrt_δ]; linarith only [hr_lt_tenth, hu0]
  have h11_r2 : (288 / 25 : ℝ) * u ^ 6 ≤ r ^ 2 := by
    dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hK_lo])]
    nlinarith only [hK_lo, pow_pos hu0 6]
  have hr_lo1 : lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < r := by
    rw [hq4]
    have h1 : lamθ * Real.log n * u ^ 4 ≤ (1 / 8 : ℝ) * u ^ 3 := by
      calc lamθ * Real.log n * u ^ 4 ≤ ((1 / 8 : ℝ) * R) * u ^ 4 :=
            mul_le_mul_of_nonneg_right hlamθ_log (by positivity)
        _ = (1 / 8 : ℝ) * (R * u) * u ^ 3 := by ring
        _ = (1 / 8 : ℝ) * u ^ 3 := by rw [hRu, mul_one]
    have hKB8 : 2 < Real.sqrt KB := Real.lt_sqrt_of_sq_lt (by linarith only [hK_lo])
    nlinarith only [h1, hKB8, pow_pos hu0 3, show r = (6 / 5 : ℝ) * Real.sqrt KB * u ^ 3 from rfl]
  have hclaim_le := oneDim_thm6LowDimRate_claim_le hR hn_eq hs9 (by linarith only [hlamθ]) hc1_log
    hr_lo1 (hθ_norm ▸ hr_gt_mid) (hθ_norm ▸ hr_le_sqrtδ)
  rw [← hθ_norm] at hclaim_le
  obtain ⟨hS₁_meas, hS₁_prob, hθA_bds⟩ := stepB_S1_prob_and_bds (δ := δ) hR (by omega) hlamθ_log
    hu_le hq4 hs8 hK_lo rfl hr_lt_tenth
  set S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) :=
    {x₁ | (1 / 4 : ℝ) * u ^ 8 ≤ |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| ∧
      |‖θAfn1 n x₁‖ ^ 2 - r ^ 2| ≤ 11 * u ^ 8}
  set S₂ : Set ((Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1))) := {p | δBfn1 n p ≤ 2 * δ}
  have hS₂_meas : MeasurableSet S₂ := measurableSet_le (measurable_δBfn1 n) measurable_const
  have h₂_prob : ∀ x₁ ∈ S₁, (1 / 2 : ℝ) ≤
      (gaussianMarkovMeasure (2 * (n / 2)) 1 δ θ).real {x₂ | (x₁, x₂) ∈ S₂} := fun x₁ hx₁ ↦ by
    obtain ⟨hΔA, hlo2, _, _, _, _⟩ := hθA_bds x₁ hx₁
    simpa only [S₂, Set.mem_ofPred_eq, δBfn1_def] using
      stepB_S2_prob hm6 hR h2m_real hδ_eq hu_le hm_hi hr_pos hr_lt_tenth h11_r2
        (θAfn1 n x₁) hΔA hlo2
  have hsplit := threeStage_signInvariant_prob_mul_le (S₁ := S₁) (S₂ := S₂) (S₃ := Set.univ)
    θ hS₁_meas hS₂_meas MeasurableSet.univ
    (by norm_num) (by norm_num) zero_le_one hS₁_prob
    (fun _ _ _ ↦ by simp only [S₂, Set.mem_ofPred_eq, δBfn1_neg]) h₂_prob
    (fun _ _ _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ ↦ by simp only [Set.mem_univ, Set.ofPred_true, probReal_univ, le_refl])
  have hmeas_loss : Measurable (fun X : Fin (3 * n) → EuclideanSpace ℝ (Fin 1) ↦
      signLoss (unknownFlipEstimator lamθ lamδ X) θ) :=
    Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        signLoss p.1 p.2)
      (f := fun X : Fin (3 * n) → EuclideanSpace ℝ (Fin 1) ↦
        (unknownFlipEstimator lamθ lamδ X, θ))
      (measurable_signLoss (d := 1))
      ((measurable_unknownFlipEstimator lamθ lamδ n 1).prodMk measurable_const)
  have hsub : ∀ X, sampleBlockA X ∈ S₁ → (sampleBlockA X, sampleBlockB X) ∈ S₂ →
      c₁ * Real.log n * thm6LowDimRate n 1 δ lamθ lamδ ‖θ‖ <
        signLoss (unknownFlipEstimator lamθ lamδ X) θ := by
    intro X hx₁ hx₂
    obtain ⟨_, _, hhi2, hlt_lo, hlt_half, hloss⟩ := hθA_bds (sampleBlockA X) hx₁
    simp only [S₂, Set.mem_ofPred_eq] at hx₂
    have hthr_ge : δBfn1 n (sampleBlockA X, sampleBlockB X) ≤
        64 * lamδ * lamθ * (Real.log n / ‖θAfn1 n (sampleBlockA X)‖ ^ 2) *
          Real.sqrt ((1 : ℝ) / n) := by
      have h64 : 64 * lamδ * lamθ * Real.log n * Real.sqrt ((1 : ℝ) / n) = 8 * KB * u ^ 8 := by
        rw [hs8]; dsimp [KB]; ring
      have hnum_eq : 64 * lamδ * lamθ * (Real.log n / ‖θAfn1 n (sampleBlockA X)‖ ^ 2) *
          Real.sqrt ((1 : ℝ) / n) = (8 * KB * u ^ 8) / ‖θAfn1 n (sampleBlockA X)‖ ^ 2 := by
        rw [← h64]; ring
      have hden_le :
          ‖θAfn1 n (sampleBlockA X)‖ ^ 2 ≤ (101 / 100 : ℝ) * (36 / 25 : ℝ) * KB * u ^ 6 := by
        refine hhi2.trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hK_lo])]; ring
      have h2δ : 2 * δ ≤ (8 * KB * u ^ 8) / ((101 / 100 : ℝ) * (36 / 25 : ℝ) * KB * u ^ 6) := by
        rw [le_div_iff₀ (by positivity), hδ_eq]
        have hRu2 : u ^ 2 = ((R : ℝ) ^ 2)⁻¹ := by rw [show u = (R : ℝ)⁻¹ from rfl, inv_pow]
        rw [← hRu2]
        have : (0 : ℝ) < KB * u ^ 8 := by positivity
        nlinarith only [this, hK_lo]
      have hposA : 0 < ‖θAfn1 n (sampleBlockA X)‖ := by
        have hlog0 : 0 ≤ Real.log n := by linarith only [hlog_ge]
        exact lt_of_le_of_lt (by positivity) hlt_lo
      exact hx₂.trans (h2δ.trans ((div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hposA) hden_le).trans_eq hnum_eq.symm))
    have hest : unknownFlipEstimator lamθ lamδ X = θAfn1 n (sampleBlockA X) := by
      rw [unknownFlipEstimator_def, unknownFlipEstimatorWith_eq_stepCEstimatorRaw]; dsimp only
      simp only [Nat.cast_one]
      have hA_eq : pcaEstimator (d := 1) 1 n (1 / 2) (sampleBlockA X) =
          θAfn1 n (sampleBlockA X) := (congrFun (θAfn1_def n) (sampleBlockA X)).symm
      have hB_eq : flipEstimator (n / 2) (θAfn1 n (sampleBlockA X)) (sampleBlockB X) =
          δBfn1 n (sampleBlockA X, sampleBlockB X) :=
        (δBfn1_def n (sampleBlockA X, sampleBlockB X)).symm
      split_ifs with h1 h2 h3
      · rw [hA_eq] at h1; exact absurd h1 hlt_lo.not_ge
      · rw [hA_eq] at h2; exact absurd h2 hlt_half.not_ge
      · exact hA_eq
      · rw [hA_eq, hB_eq] at h3; exact absurd hthr_ge h3
    rw [hest]
    have hclaim_le' : c₁ * Real.log n * thm6LowDimRate n 1 δ lamθ lamδ ‖θ‖ ≤
        (1 / 30 : ℝ) * r⁻¹ * (R : ℝ)⁻¹ ^ 8 := hclaim_le.trans_eq (by rw [hθ_norm])
    have hloss' : (1 / 10 : ℝ) * r⁻¹ * u ^ 8 ≤ signLoss (θAfn1 n (sampleBlockA X)) θ := hloss
    have hgap : (1 / 30 : ℝ) * r⁻¹ * (R : ℝ)⁻¹ ^ 8 < (1 / 10 : ℝ) * r⁻¹ * u ^ 8 := by
      have hpos : 0 < r⁻¹ * u ^ 8 := mul_pos (inv_pos.mpr hr_pos) (pow_pos hu0 8)
      change (1 / 30 : ℝ) * r⁻¹ * u ^ 8 < (1 / 10 : ℝ) * r⁻¹ * u ^ 8
      linarith only [hpos]
    exact hclaim_le'.trans_lt (hgap.trans_le hloss')
  have hlt := prob_signLoss_le_lt_of_gt hmeas_loss hsplit
    (fun X hX ↦ hsub X hX.1 hX.2.1)
    (by linarith only [hCp_n] : Cp / (n : ℝ) < 1 / 8 * (1 / 2) * 1)
  have hge := hall n 1 δ θ (max_le hn32 (le_trans (by exact_mod_cast hN0_R)
      (hn_eq ▸ Nat.le_self_pow (by omega) R))) le_rfl hn_even
    (Nat.cast_one (R := ℝ).symm ▸ hdim) hδ_low hδ1
    (Nat.cast_one (R := ℝ).symm ▸ hlow) (by simpa only [KB, Nat.cast_one] using hr_gt_mid)
    hr_le_sqrtδ
  linarith only [hge, hlt]

end StepBThresholdDisproof

end Papers.arxiv_2206_02455
