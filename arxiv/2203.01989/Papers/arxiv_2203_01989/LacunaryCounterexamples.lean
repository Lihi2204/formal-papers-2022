module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.ShiftApproxBounds

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Case-1 Typo Disproof and Lacunary Counterexamples to Corollaries 1 and 2

This module provides:

1. **Case-1 Outer-Exponent Typo Disproof (`main.tex:1895`)**:
   `weightedLpNorm_literal_not_homogeneous` proves that the literal outer exponent `^ p` printed
   in `main.tex:1895` fails homogeneity at `p = 2, β₁ = 0, β₂ = 0, f = 1, c = 2` (yielding
   `16 ≠ 2`), whereas `weightedLpNorm2D_const_mul` verifies homogeneity for the repaired `1 / p`
   norm `weightedLpNorm2D`.
2. **Case-2 Refutations of Corollaries 1 and 2 (`main.tex:1859–1889`)**:
   Using the 1D lacunary Weierstrass cosine series
   `g(y) = ∑' k, ((1 / 4) ^ β) ^ k * cos (4 ^ k * y)` lifted to `T2`, we prove
   `exists_counterexample_corollary1`, `not_corollary1`, `exists_counterexample_corollary2`,
   `not_corollary2`, and `not_corollary2_iso`, verifying `MemGeneralizedHolder` /
   `InHolderClass` membership of `approxErr f m n` so no `sSup` norm is totalized.
3. **Non-Vacuity Witness**:
   `corollary_counterexamples_nonvacuous` exhibits a genuine non-constant `T2 → ℝ` function
   simultaneously satisfying the standing hypotheses `InLipExp` (for all `1 ≤ p ≤ ⊤`) and
   `InHolderClass`.

## Source correspondence

Corresponds to Corollary 1 (`main.tex:1859–1872`), Corollary 2 (`main.tex:1876–1889`), and the
weighted $L^p$ norm definition (`main.tex:1895`) of `arXiv:2203.01989`.

## Formalization Notes

Documents the Case-1 outer-exponent typo at `main.tex:1895` and the Case-2 refutations of
Corollary 1 (`main.tex:1859–1872`) and Corollary 2 (`main.tex:1876–1889`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Case-1 Outer-Exponent Typo Disproof (`main.tex:1895`) -/

/-- Repaired weighted `L^p(T2)` norm `weightedLpNorm2D` (with outer exponent `1 / p` for
`1 ≤ p < ∞` and essential supremum for `p = ∞`) is positively homogeneous. -/
theorem weightedLpNorm2D_const_mul (c : ℝ) (f : T2 → ℝ) (p : ℝ≥0∞) (β₁ β₂ : ℝ) :
    weightedLpNorm2D (fun z ↦ c * f z) p β₁ β₂ = |c| * weightedLpNorm2D f p β₁ β₂ := by
  rw [weightedLpNorm2D_def, weightedLpNorm2D_def]
  have heq : (fun z ↦ weight2D β₁ β₂ z * (c * f z)) =
      fun z ↦ c * (weight2D β₁ β₂ z * f z) := by ext z; ring
  rw [heq, lpNorm2D_const_mul]

/-- Case-1 disproof of the literal `^ p` outer exponent printed at `main.tex:1895`:
at `p = 2, β₁ = 0, β₂ = 0, f = 1, c = 2`, the literal expression evaluates to `16` on `c * f`
and `2` on `|c| * ‖f‖`, violating homogeneity (`16 ≠ 2`). -/
theorem weightedLpNorm_literal_not_homogeneous :
    (((1 / (2 * Real.pi) ^ 2) *
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
          |(2 : ℝ) * ((fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y))| ^ (2 : ℝ) *
            |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
            |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ) =
      16) ∧
    (|(2 : ℝ)| *
      ((1 / (2 * Real.pi) ^ 2) *
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
          |(fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y)| ^ (2 : ℝ) *
            |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
            |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ) =
      2) ∧
    (((1 / (2 * Real.pi) ^ 2) *
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
          |(2 : ℝ) * ((fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y))| ^ (2 : ℝ) *
            |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
            |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ) ≠
      |(2 : ℝ)| *
        ((1 / (2 * Real.pi) ^ 2) *
          ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            |(fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y)| ^ (2 : ℝ) *
              |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
              |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  have hLHS : ((1 / (2 * Real.pi) ^ 2) *
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        |(2 : ℝ) * ((fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y))| ^ (2 : ℝ) *
          |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
          |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ) = 16 := by
    have hsimp (x y : ℝ) :
        |(2 : ℝ) * ((fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y))| ^ (2 : ℝ) *
          |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
          |Real.sin (y / 2)| ^ ((0 : ℝ) * 2) = 4 := by norm_num
    simp_rw [hsimp, intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hval : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (2 * Real.pi * 4)) = 4 := by
      field_simp [hpi]
    rw [hval]; norm_num
  have hRHS : |(2 : ℝ)| *
      ((1 / (2 * Real.pi) ^ 2) *
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
          |(fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y)| ^ (2 : ℝ) *
            |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
            |Real.sin (y / 2)| ^ ((0 : ℝ) * 2)) ^ (2 : ℝ) = 2 := by
    have hsimp (x y : ℝ) :
        |(fun _ : T2 ↦ (1 : ℝ)) (mkT2 x y)| ^ (2 : ℝ) *
          |Real.sin (x / 2)| ^ ((0 : ℝ) * 2) *
          |Real.sin (y / 2)| ^ ((0 : ℝ) * 2) = 1 := by norm_num
    simp_rw [hsimp, intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hval : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (2 * Real.pi * 1)) = 1 := by
      field_simp [hpi]
    rw [hval]; norm_num
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

/-! ### 2. Lacunary Cosine Series and Regularity Bounds -/

private def lacunaryFun (ρ : ℝ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)

private lemma lacunaryTerm_norm_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (k : ℕ) (y : ℝ) :
    ‖ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)‖ ≤ ρ ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hρ0 k)]
  calc
    ρ ^ k * |Real.cos (((4 ^ k : ℕ) : ℝ) * y)| ≤ ρ ^ k * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hρ0 k)
    _ = ρ ^ k := mul_one _

private lemma summable_lacunaryTerm {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (y : ℝ) :
    Summable fun k : ℕ ↦ ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hρ0 hρ1)
    (fun k ↦ lacunaryTerm_norm_le hρ0 k y)

private lemma lacunaryFun_continuous {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous (lacunaryFun ρ) := by
  unfold lacunaryFun
  refine continuous_tsum ?_ (summable_geometric_of_lt_one hρ0 hρ1)
    (fun k y ↦ lacunaryTerm_norm_le hρ0 k y)
  intro k; fun_prop

private lemma lacunaryFun_periodic (ρ y : ℝ) :
    lacunaryFun ρ (y + 2 * Real.pi) = lacunaryFun ρ y := by
  unfold lacunaryFun
  refine tsum_congr fun k ↦ ?_
  rw [mul_add, Real.cos_add_nat_mul_two_pi]

private lemma abs_lacunaryFun_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (y : ℝ) :
    |lacunaryFun ρ y| ≤ (1 - ρ)⁻¹ := by
  unfold lacunaryFun
  have hsum : Summable fun k : ℕ ↦ ‖ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ lacunaryTerm_norm_le hρ0 k y) (summable_geometric_of_lt_one hρ0 hρ1)
  calc
    |∑' k : ℕ, ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)| ≤
        ∑' k : ℕ, ‖ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ρ ^ k :=
      hsum.tsum_le_tsum (fun k ↦ lacunaryTerm_norm_le hρ0 k y)
        (summable_geometric_of_lt_one hρ0 hρ1)
    _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0 hρ1

private lemma lacunaryFun_zero_sub_pi {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    lacunaryFun ρ 0 - lacunaryFun ρ Real.pi = 2 := by
  unfold lacunaryFun
  have hs0 := summable_lacunaryTerm hρ0 hρ1 0
  have hspi := summable_lacunaryTerm hρ0 hρ1 Real.pi
  rw [← hs0.tsum_sub hspi]
  have hterm : ∀ k : ℕ,
      ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * 0) -
        ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * Real.pi) =
      if k = 0 then 2 else 0 := by
    intro k
    rcases k with _ | j
    · norm_num
    · have harg : (((4 ^ (j + 1) : ℕ) : ℝ) * Real.pi) =
          ((2 * 4 ^ j : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have hcos : Real.cos (((4 ^ (j + 1) : ℕ) : ℝ) * Real.pi) = 1 := by
        rw [harg, ← zero_add (((2 * 4 ^ j : ℕ) : ℝ) * (2 * Real.pi)),
          Real.cos_add_nat_mul_two_pi, Real.cos_zero]
      rw [mul_zero, Real.cos_zero, mul_one, hcos, mul_one, sub_self,
        ite_eq_right (Nat.succ_ne_zero j)]
  simp_rw [hterm]
  rw [tsum_eq_single 0] <;> simp

private lemma exists_dyadic_bracket {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ K : ℕ, (1 / 4 : ℝ) ^ (K + 1) ≤ t ∧ t < (1 / 4 : ℝ) ^ K := by
  have htend : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds ht0)).exists
  have hEx : ∃ n : ℕ, (1 / 4 : ℝ) ^ n ≤ t := ⟨N, hN.le⟩
  classical
  let n := Nat.find hEx
  have hn_spec : (1 / 4 : ℝ) ^ n ≤ t := Nat.find_spec hEx
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hn_spec
    linarith
  let K := n - 1
  have hKn : K + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn_ne)
  have hK_lt : K < n := by omega
  have hnot : ¬ ((1 / 4 : ℝ) ^ K ≤ t) := Nat.find_min hEx hK_lt
  push Not at hnot
  exact ⟨K, hKn ▸ hn_spec, hnot⟩

private lemma abs_lacunaryFun_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ y t : ℝ,
      |lacunaryFun ((1 / 4 : ℝ) ^ β) (y + t) - lacunaryFun ((1 / 4 : ℝ) ^ β) y| ≤
        C * |t| ^ β := by
  set ρ : ℝ := (1 / 4 : ℝ) ^ β
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) β
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ0
  have hquarter_lt_ρ : (1 / 4 : ℝ) < ρ := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hβ1
    simpa [ρ] using h
  have h4ρ_gt_one : 1 < 4 * ρ := by linarith
  have h4ρ_sub_pos : 0 < 4 * ρ - 1 := sub_pos.mpr h4ρ_gt_one
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
  let C : ℝ := 4 / (4 * ρ - 1) + 2 / (1 - ρ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun y t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Real.zero_rpow hβ0.ne']
  have habs_pos : 0 < |t| := abs_pos.mpr ht0
  by_cases ht1 : 1 ≤ |t|
  · have h1_le : 1 ≤ |t| ^ β := Real.one_le_rpow ht1 hβ0.le
    have h2 : 2 * (1 - ρ)⁻¹ ≤ C := by
      have : 2 * (1 - ρ)⁻¹ = 2 / (1 - ρ) := by ring
      dsimp only [C]
      linarith [show 0 < 4 / (4 * ρ - 1) by positivity]
    calc
      |lacunaryFun ρ (y + t) - lacunaryFun ρ y| ≤
          |lacunaryFun ρ (y + t)| + |lacunaryFun ρ y| := abs_sub _ _
      _ ≤ (1 - ρ)⁻¹ + (1 - ρ)⁻¹ :=
          add_le_add (abs_lacunaryFun_le hρ_pos.le hρ_lt_one (y + t))
            (abs_lacunaryFun_le hρ_pos.le hρ_lt_one y)
      _ = 2 * (1 - ρ)⁻¹ := by ring
      _ ≤ C := h2
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * |t| ^ β := mul_le_mul_of_nonneg_left h1_le hC_pos.le
  · push Not at ht1
    obtain ⟨K, hK_lo, hK_hi⟩ := exists_dyadic_bracket habs_pos ht1
    have hρK_le : ρ ^ (K + 1) ≤ |t| ^ β := by
      have h1 : ((1 / 4 : ℝ) ^ (K + 1)) ^ β ≤ |t| ^ β :=
        Real.rpow_le_rpow (by positivity) hK_lo hβ0.le
      have h2 : ρ ^ (K + 1) = ((1 / 4 : ℝ) ^ (K + 1)) ^ β := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ β) (K + 1),
          ← Real.rpow_natCast (1 / 4 : ℝ) (K + 1),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
      linarith
    have h4K_mul : (4 : ℝ) ^ (K + 1) * |t| ≤ 4 := by
      have hmul : (4 : ℝ) ^ K * |t| < 1 := by
        have := mul_lt_mul_of_pos_left hK_hi (pow_pos (by norm_num : (0 : ℝ) < 4) K)
        have hinv : (4 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = 1 := by
          rw [← mul_pow]; norm_num
        linarith
      calc
        (4 : ℝ) ^ (K + 1) * |t| = 4 * ((4 : ℝ) ^ K * |t|) := by rw [pow_succ']; ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hmul.le (by norm_num)
        _ = 4 := mul_one 4
    let diffTerm : ℕ → ℝ := fun k ↦
      ρ ^ k * (Real.cos (((4 ^ k : ℕ) : ℝ) * (y + t)) - Real.cos (((4 ^ k : ℕ) : ℝ) * y))
    have hdiff_sum : Summable diffTerm := by
      have heq : diffTerm = fun k ↦
          ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * (y + t)) -
            ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y) := by
        ext k; dsimp only [diffTerm]; ring
      rw [heq]
      exact (summable_lacunaryTerm hρ_pos.le hρ_lt_one (y + t)).sub
        (summable_lacunaryTerm hρ_pos.le hρ_lt_one y)
    have hdiff_eq : lacunaryFun ρ (y + t) - lacunaryFun ρ y = ∑' k : ℕ, diffTerm k := by
      unfold lacunaryFun
      rw [← (summable_lacunaryTerm hρ_pos.le hρ_lt_one (y + t)).tsum_sub
        (summable_lacunaryTerm hρ_pos.le hρ_lt_one y)]
      refine tsum_congr fun k ↦ ?_
      dsimp only [diffTerm]; ring
    rw [hdiff_eq, ← hdiff_sum.sum_add_tsum_nat_add (K + 1)]
    have hhead : |∑ k ∈ Finset.range (K + 1), diffTerm k| ≤
        (4 / (4 * ρ - 1)) * |t| ^ β := by
      have hterm_le : ∀ k : ℕ, |diffTerm k| ≤ (4 * ρ) ^ k * |t| := by
        intro k
        dsimp only [diffTerm]
        rw [abs_mul, abs_of_nonneg (pow_nonneg hρ_pos.le k)]
        have hcos := Real.abs_cos_sub_cos_le
          (((4 ^ k : ℕ) : ℝ) * (y + t)) (((4 ^ k : ℕ) : ℝ) * y)
        have harg : |((4 ^ k : ℕ) : ℝ) * (y + t) - ((4 ^ k : ℕ) : ℝ) * y| =
            (4 : ℝ) ^ k * |t| := by
          have : ((4 ^ k : ℕ) : ℝ) * (y + t) - ((4 ^ k : ℕ) : ℝ) * y = (4 : ℝ) ^ k * t := by
            push_cast; ring
          rw [this, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
        calc
          ρ ^ k * |Real.cos (((4 ^ k : ℕ) : ℝ) * (y + t)) -
              Real.cos (((4 ^ k : ℕ) : ℝ) * y)| ≤ ρ ^ k * ((4 : ℝ) ^ k * |t|) :=
            mul_le_mul_of_nonneg_left (hcos.trans_eq harg) (pow_nonneg hρ_pos.le k)
          _ = (4 * ρ) ^ k * |t| := by rw [mul_pow]; ring
      have hgeom : ∑ k ∈ Finset.range (K + 1), (4 * ρ) ^ k ≤
          (4 * ρ) ^ (K + 1) / (4 * ρ - 1) := by
        rw [geom_sum_eq h4ρ_gt_one.ne']
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) h4ρ_sub_pos.le
      calc
        |∑ k ∈ Finset.range (K + 1), diffTerm k| ≤
            ∑ k ∈ Finset.range (K + 1), |diffTerm k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1), (4 * ρ) ^ k * |t| :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (∑ k ∈ Finset.range (K + 1), (4 * ρ) ^ k) * |t| := by rw [← Finset.sum_mul]
        _ ≤ ((4 * ρ) ^ (K + 1) / (4 * ρ - 1)) * |t| :=
            mul_le_mul_of_nonneg_right hgeom (abs_nonneg t)
        _ = ((4 : ℝ) ^ (K + 1) * |t|) * ρ ^ (K + 1) / (4 * ρ - 1) := by
            rw [mul_pow]; ring
        _ ≤ 4 * |t| ^ β / (4 * ρ - 1) := by
            refine div_le_div_of_nonneg_right ?_ h4ρ_sub_pos.le
            exact mul_le_mul h4K_mul hρK_le (pow_nonneg hρ_pos.le _) (by norm_num)
        _ = (4 / (4 * ρ - 1)) * |t| ^ β := by ring
    have htail : |∑' j : ℕ, diffTerm (j + (K + 1))| ≤ (2 / (1 - ρ)) * |t| ^ β := by
      have hterm_tail : ∀ j : ℕ, ‖diffTerm (j + (K + 1))‖ ≤ 2 * ρ ^ (K + 1) * ρ ^ j := by
        intro j
        dsimp only [diffTerm]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hρ_pos.le _)]
        have hcos2 : |Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * (y + t)) -
            Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * y)| ≤ 2 := by
          calc
            |Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * (y + t)) -
                Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * y)| ≤
                |Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * (y + t))| +
                  |Real.cos (((4 ^ (j + (K + 1)) : ℕ) : ℝ) * y)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        calc
          ρ ^ (j + (K + 1)) * _ ≤ ρ ^ (j + (K + 1)) * 2 :=
            mul_le_mul_of_nonneg_left hcos2 (pow_nonneg hρ_pos.le _)
          _ = 2 * ρ ^ (K + 1) * ρ ^ j := by rw [pow_add]; ring
      have hgeom_tail : Summable fun j : ℕ ↦ 2 * ρ ^ (K + 1) * ρ ^ j :=
        (summable_geometric_of_lt_one hρ_pos.le hρ_lt_one).mul_left (2 * ρ ^ (K + 1))
      have hsum_norm : Summable fun j : ℕ ↦ ‖diffTerm (j + (K + 1))‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail hgeom_tail
      calc
        |∑' j : ℕ, diffTerm (j + (K + 1))| ≤ ∑' j : ℕ, ‖diffTerm (j + (K + 1))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' j : ℕ, 2 * ρ ^ (K + 1) * ρ ^ j := hsum_norm.tsum_le_tsum hterm_tail hgeom_tail
        _ = 2 * ρ ^ (K + 1) * (1 - ρ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt_one]
        _ ≤ 2 * |t| ^ β * (1 - ρ)⁻¹ := by gcongr
        _ = (2 / (1 - ρ)) * |t| ^ β := by ring
    calc
      |(∑ k ∈ Finset.range (K + 1), diffTerm k) + ∑' j : ℕ, diffTerm (j + (K + 1))| ≤
          |∑ k ∈ Finset.range (K + 1), diffTerm k| + |∑' j : ℕ, diffTerm (j + (K + 1))| :=
        abs_add_le _ _
      _ ≤ (4 / (4 * ρ - 1)) * |t| ^ β + (2 / (1 - ρ)) * |t| ^ β := add_le_add hhead htail
      _ = C * |t| ^ β := by dsimp only [C]; ring

private def lacunaryLift (β : ℝ) : T2 → ℝ :=
  periodicLift2D (fun _ y ↦ lacunaryFun ((1 / 4 : ℝ) ^ β) y)
    (fun _ _ ↦ rfl) (fun _ y ↦ lacunaryFun_periodic _ y)

private lemma lacunaryLift_mkT2 (β x y : ℝ) :
    lacunaryLift β (mkT2 x y) = lacunaryFun ((1 / 4 : ℝ) ^ β) y := by
  unfold lacunaryLift
  exact periodicLift2D_mkT2 _ _ _ x y

private lemma lacunaryLift_continuous {β : ℝ} (hβ0 : 0 < β) :
    Continuous (lacunaryLift β) := by
  unfold lacunaryLift
  have hρ0 : 0 ≤ (1 / 4 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) β
  have hρ1 : (1 / 4 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ0
  exact continuous_periodicLift2D ((lacunaryFun_continuous hρ0 hρ1).comp continuous_snd) _ _

private lemma exists_mkT2_eq (z : T2) : ∃ x y : ℝ, z = mkT2 x y := by
  rcases QuotientAddGroup.mk_surjective z.1 with ⟨x, hx⟩
  rcases QuotientAddGroup.mk_surjective z.2 with ⟨y, hy⟩
  exact ⟨x, y, Prod.ext (by simp [hx]) (by simp [hy])⟩

private lemma memLp_haarT2_of_continuous {ψ : T2 → ℝ} (hψ : Continuous ψ) (p : ℝ≥0∞) :
    MemLp ψ p haarT2 := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  exact MemLp.of_bound hψ.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z ↦ hB z (mem_univ z))

private lemma integrable_haarT2_of_continuous {ψ : T2 → ℝ} (hψ : Continuous ψ) :
    Integrable ψ haarT2 :=
  (memLp_haarT2_of_continuous hψ 1).integrable le_rfl

private lemma lacunaryLift_memLp {β : ℝ} (hβ0 : 0 < β) (p : ℝ≥0∞) :
    MemLp (lacunaryLift β) p haarT2 :=
  memLp_haarT2_of_continuous (lacunaryLift_continuous hβ0) p

private lemma lpNorm2D_le_of_forall_abs_le {h : T2 → ℝ} (hh : Continuous h) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ z : T2, |h z| ≤ M) (p : ℝ≥0∞) :
    lpNorm2D h p ≤ M := by
  rw [lpNorm2D_def]
  have he : eLpNorm h p haarT2 ≤ ENNReal.ofReal M := by
    have h1 := eLpNorm_le_of_ae_bound (μ := haarT2) (p := p) hh.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hle z)
    simpa [measure_univ] using h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hM).le

private lemma lacunaryLift_inHolderClass {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    InHolderClass (lacunaryLift β) α β := by
  obtain ⟨C, hC, hbound⟩ := abs_lacunaryFun_sub_le hβ0 hβ1
  rw [inHolderClass_def]
  refine ⟨lacunaryLift_continuous hβ0, C, hC, fun z t₁ t₂ ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
  rw [shiftDiff2D_apply, ← mkT2_add, lacunaryLift_mkT2, lacunaryLift_mkT2]
  have h1 : 0 ≤ |t₁| ^ α := Real.rpow_nonneg (abs_nonneg t₁) α
  exact (hbound y t₂).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1) hC.le)

private lemma lacunaryLift_inLipExp {p : ℝ≥0∞} {α β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    InLipExp (lacunaryLift β) p α β := by
  have hHolder := lacunaryLift_inHolderClass (α := α) hβ0 hβ1
  rw [inHolderClass_def] at hHolder
  rcases hHolder with ⟨hfCont, C, hC, hbound⟩
  rw [inLipExp_def]
  refine ⟨lacunaryLift_memLp hβ0 p, C, hC, fun t₁ t₂ ↦ ?_⟩
  have hM : 0 ≤ C * (|t₁| ^ α + |t₂| ^ β) :=
    mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg (abs_nonneg t₁) α)
      (Real.rpow_nonneg (abs_nonneg t₂) β))
  have hcont_diff : Continuous (shiftDiff2D t₁ t₂ (lacunaryLift β)) := by
    have heq : shiftDiff2D t₁ t₂ (lacunaryLift β) =
        fun z ↦ lacunaryLift β (z + mkT2 t₁ t₂) - lacunaryLift β z := by
      ext z; exact shiftDiff2D_apply _ _ _ _
    rw [heq]
    exact (hfCont.comp (continuous_id.add continuous_const)).sub hfCont
  exact lpNorm2D_le_of_forall_abs_le hcont_diff hM (fun z ↦ hbound z t₁ t₂) p

private lemma lacunaryLift_memGeneralizedHolder_iso {p : ℝ≥0∞} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    MemGeneralizedHolder (lacunaryLift β) p
      (ModulusOfContinuity.pow β hβ0 hβ1.le)
      (ModulusOfContinuity.pow β hβ0 hβ1.le) := by
  have hLip := lacunaryLift_inLipExp (p := p) (α := β) hβ0 hβ1
  rw [inLipExp_def] at hLip
  rcases hLip with ⟨hfLp, C, hC, hbound⟩
  rw [memGeneralizedHolder_iff_exists_bound]
  refine ⟨hfLp, C, hC.le, fun t₁ t₂ _ _ ↦ ?_⟩
  simpa [ModulusOfContinuity.pow_apply] using hbound t₁ t₂

/-! ### 3. Trigonometric Orthogonality and Fourier Structure of `y`-Only Functions -/

private lemma integral_cos_int_mul_symm (n : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * u) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp [sub_neg_eq_add, two_mul]
  · have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hcomp : ∫ u in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * u) =
        (n : ℝ)⁻¹ * ∫ x in ((n : ℝ) * (-Real.pi))..((n : ℝ) * Real.pi), Real.cos x := by
      simpa [smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hn0
          (a := -Real.pi) (b := Real.pi))
    rw [hcomp, integral_cos]
    have h1 : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
    have h2 : Real.sin ((n : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
    rw [h1, h2, sub_self, mul_zero]

private lemma integral_sin_int_mul_symm (n : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * u) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hcomp : ∫ u in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * u) =
        (n : ℝ)⁻¹ * ∫ x in ((n : ℝ) * (-Real.pi))..((n : ℝ) * Real.pi), Real.sin x := by
      simpa [smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x) hn0
          (a := -Real.pi) (b := Real.pi))
    rw [hcomp, integral_sin, mul_neg, Real.cos_neg, sub_self, mul_zero]

private lemma integral_cos_nat_mul_cos_eq (k M : ℕ) (hM : 0 < M) :
    ∫ y in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * y) * Real.cos ((M : ℝ) * y) =
      if k = M then Real.pi else 0 := by
  have hint : ∀ m : ℤ,
      IntervalIntegrable (fun y ↦ Real.cos ((m : ℝ) * y)) volume (-Real.pi) Real.pi :=
    fun m ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hsplit : (fun y : ℝ ↦ Real.cos ((k : ℝ) * y) * Real.cos ((M : ℝ) * y)) =
      fun y ↦ (1 / 2 : ℝ) * (Real.cos ((((k : ℤ) - M : ℤ) : ℝ) * y) +
        Real.cos ((((k + M : ℕ) : ℤ) : ℝ) * y)) := by
    ext y
    have h2 := Real.two_mul_cos_mul_cos ((k : ℝ) * y) ((M : ℝ) * y)
    have h1 : (k : ℝ) * y - (M : ℝ) * y = (((k : ℤ) - M : ℤ) : ℝ) * y := by push_cast; ring
    have h2' : (k : ℝ) * y + (M : ℝ) * y = (((k + M : ℕ) : ℤ) : ℝ) * y := by push_cast; ring
    rw [h1, h2'] at h2; linarith
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint ((k : ℤ) - M)) (hint (k + M : ℕ)),
    integral_cos_int_mul_symm ((k : ℤ) - M),
    integral_cos_int_mul_symm ((k + M : ℕ) : ℤ)]
  have hsum_ne : (((k + M : ℕ) : ℤ)) ≠ 0 := by omega
  rw [ite_eq_right hsum_ne, add_zero]
  by_cases hkM : k = M
  · subst hkM; rw [ite_eq_left (sub_self _), ite_eq_left rfl]; ring
  · have hsub : (k : ℤ) - M ≠ 0 := by omega
    rw [ite_eq_right hsub, ite_eq_right hkM, mul_zero]

private lemma integral_sin_nat_mul_cos_eq_zero (k M : ℕ) :
    ∫ y in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * y) * Real.cos ((M : ℝ) * y) = 0 := by
  have hint : ∀ m : ℤ,
      IntervalIntegrable (fun y ↦ Real.sin ((m : ℝ) * y)) volume (-Real.pi) Real.pi :=
    fun m ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hsplit : (fun y : ℝ ↦ Real.sin ((k : ℝ) * y) * Real.cos ((M : ℝ) * y)) =
      fun y ↦ (1 / 2 : ℝ) * (Real.sin ((((k : ℤ) - M : ℤ) : ℝ) * y) +
        Real.sin ((((k + M : ℕ) : ℤ) : ℝ) * y)) := by
    ext y
    have h2 := Real.two_mul_sin_mul_cos ((k : ℝ) * y) ((M : ℝ) * y)
    have h1 : (k : ℝ) * y - (M : ℝ) * y = (((k : ℤ) - M : ℤ) : ℝ) * y := by push_cast; ring
    have h2' : (k : ℝ) * y + (M : ℝ) * y = (((k + M : ℕ) : ℤ) : ℝ) * y := by push_cast; ring
    rw [h1, h2'] at h2; linarith
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint ((k : ℤ) - M)) (hint (k + M : ℕ)),
    integral_sin_int_mul_symm, integral_sin_int_mul_symm]
  ring

private lemma fourierCoeffA_eq_zero_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) {k : ℕ} (hk : 0 < k) (l : ℕ) :
    fourierCoeffA f k l = 0 := by
  rw [fourierCoeffA_def]
  have h1 : (fun u ↦ ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * Real.cos ((k : ℝ) * u) * Real.cos ((l : ℝ) * v)) =
      fun u ↦ Real.cos ((k : ℝ) * u) *
        ∫ v in (-Real.pi)..Real.pi, g v * Real.cos ((l : ℝ) * v) := by
    ext u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v _ ↦ ?_)
    rw [hf u v]; ring
  rw [h1, intervalIntegral.integral_mul_const]
  have h0 : ∫ u in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * u) = 0 := by
    have h := integral_cos_int_mul_symm (k : ℤ)
    rw [ite_eq_right (by omega)] at h
    simpa using h
  rw [h0, zero_mul, mul_zero]

private lemma fourierCoeffB_eq_zero_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) (k l : ℕ) :
    fourierCoeffB f k l = 0 := by
  rw [fourierCoeffB_def]
  have h1 : (fun u ↦ ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * Real.sin ((k : ℝ) * u) * Real.cos ((l : ℝ) * v)) =
      fun u ↦ Real.sin ((k : ℝ) * u) *
        ∫ v in (-Real.pi)..Real.pi, g v * Real.cos ((l : ℝ) * v) := by
    ext u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v _ ↦ ?_)
    rw [hf u v]; ring
  rw [h1, intervalIntegral.integral_mul_const]
  have h0 : ∫ u in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * u) = 0 := by
    simpa using integral_sin_int_mul_symm (k : ℤ)
  rw [h0, zero_mul, mul_zero]

private lemma fourierCoeffC_eq_zero_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) {k : ℕ} (hk : 0 < k) (l : ℕ) :
    fourierCoeffC f k l = 0 := by
  rw [fourierCoeffC_def]
  have h1 : (fun u ↦ ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * Real.cos ((k : ℝ) * u) * Real.sin ((l : ℝ) * v)) =
      fun u ↦ Real.cos ((k : ℝ) * u) *
        ∫ v in (-Real.pi)..Real.pi, g v * Real.sin ((l : ℝ) * v) := by
    ext u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v _ ↦ ?_)
    rw [hf u v]; ring
  rw [h1, intervalIntegral.integral_mul_const]
  have h0 : ∫ u in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * u) = 0 := by
    have h := integral_cos_int_mul_symm (k : ℤ)
    rw [ite_eq_right (by omega)] at h
    simpa using h
  rw [h0, zero_mul, mul_zero]

private lemma fourierCoeffD_eq_zero_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) (k l : ℕ) :
    fourierCoeffD f k l = 0 := by
  rw [fourierCoeffD_def]
  have h1 : (fun u ↦ ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * Real.sin ((k : ℝ) * u) * Real.sin ((l : ℝ) * v)) =
      fun u ↦ Real.sin ((k : ℝ) * u) *
        ∫ v in (-Real.pi)..Real.pi, g v * Real.sin ((l : ℝ) * v) := by
    ext u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v _ ↦ ?_)
    rw [hf u v]; ring
  rw [h1, intervalIntegral.integral_mul_const]
  have h0 : ∫ u in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * u) = 0 := by
    simpa using integral_sin_int_mul_symm (k : ℤ)
  rw [h0, zero_mul, mul_zero]

private def yTrigTerm (f : T2 → ℝ) (l : ℕ) (y : ℝ) : ℝ :=
  fourierLambda 0 l *
    (fourierCoeffA f 0 l * Real.cos ((l : ℝ) * y) +
     fourierCoeffC f 0 l * Real.sin ((l : ℝ) * y))

private lemma doubleFourierPartialSum_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) (i j : ℕ) (x y : ℝ) :
    doubleFourierPartialSum f i j (mkT2 x y) =
      ∑ l ∈ Finset.range (j + 1), yTrigTerm f l y := by
  rw [doubleFourierPartialSum_mkT2]
  have hzero : ∀ k ∈ Finset.range (i + 1), k ≠ 0 →
      (∑ l ∈ Finset.range (j + 1), fourierLambda k l * (
        fourierCoeffA f k l * Real.cos ((k : ℝ) * x) * Real.cos ((l : ℝ) * y) +
        fourierCoeffB f k l * Real.sin ((k : ℝ) * x) * Real.cos ((l : ℝ) * y) +
        fourierCoeffC f k l * Real.cos ((k : ℝ) * x) * Real.sin ((l : ℝ) * y) +
        fourierCoeffD f k l * Real.sin ((k : ℝ) * x) * Real.sin ((l : ℝ) * y))) = 0 := by
    intro k _ hk0
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [fourierCoeffA_eq_zero_of_yOnly hf hk l, fourierCoeffB_eq_zero_of_yOnly hf k l,
      fourierCoeffC_eq_zero_of_yOnly hf hk l, fourierCoeffD_eq_zero_of_yOnly hf k l]
    ring
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos i)) hzero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [yTrigTerm]

private lemma approxErr_indep_x_of_yOnly {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) (m n : ℕ) (x₁ x₂ y : ℝ) :
    approxErr f m n (mkT2 x₁ y) = approxErr f m n (mkT2 x₂ y) := by
  have hCes : ∀ p q : ℤ,
      doubleFourierCesaroMean f p q (mkT2 x₁ y) = doubleFourierCesaroMean f p q (mkT2 x₂ y) := by
    intro p q
    simp only [doubleFourierCesaroMean_def, seqCesaroMean_def]
    split_ifs
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [doubleFourierPartialSum_of_yOnly hf i j x₁ y,
        doubleFourierPartialSum_of_yOnly hf i j x₂ y]
    · rfl
  rw [approxErr_def, approxErr_def, doubleFourierDelayedMean_def, doubleFourierDelayedMean_def,
    seqDelayedMean_def, seqDelayedMean_def]
  simp only [← doubleFourierCesaroMean_def]
  rw [hCes _ _, hCes _ _, hCes _ _, hCes _ _, hf x₁ y, hf x₂ y]

private lemma integral_yTrigTerm_shift_mul_cos {f : T2 → ℝ} {l M : ℕ}
    (hlM : l < M) (h : ℝ) :
    ∫ y in (-Real.pi)..Real.pi,
      yTrigTerm f l (y + h) * Real.cos ((M : ℝ) * y) = 0 := by
  have hM : 0 < M := Nat.zero_lt_of_lt hlM
  have hlne : l ≠ M := hlM.ne
  have hcos_add : (fun y ↦ Real.cos ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y)) =
      fun y ↦ Real.cos ((l : ℝ) * h) * (Real.cos ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) -
        Real.sin ((l : ℝ) * h) * (Real.sin ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) := by
    ext y; rw [mul_add, Real.cos_add]; ring
  have hsin_add : (fun y ↦ Real.sin ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y)) =
      fun y ↦ Real.sin ((l : ℝ) * h) * (Real.cos ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) +
        Real.cos ((l : ℝ) * h) * (Real.sin ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) := by
    ext y; rw [mul_add, Real.sin_add]; ring
  have hIcc : IntervalIntegrable
      (fun y ↦ Real.cos ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hIsc : IntervalIntegrable
      (fun y ↦ Real.sin ((l : ℝ) * y) * Real.cos ((M : ℝ) * y)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hIc : ∫ y in (-Real.pi)..Real.pi,
      Real.cos ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y) = 0 := by
    rw [hcos_add, intervalIntegral.integral_sub (hIcc.const_mul _) (hIsc.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_cos_eq l M hM, integral_sin_nat_mul_cos_eq_zero l M,
      ite_eq_right hlne]
    ring
  have hIs : ∫ y in (-Real.pi)..Real.pi,
      Real.sin ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y) = 0 := by
    rw [hsin_add, intervalIntegral.integral_add (hIcc.const_mul _) (hIsc.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_cos_eq l M hM, integral_sin_nat_mul_cos_eq_zero l M,
      ite_eq_right hlne]
    ring
  have hsplit : (fun y ↦ yTrigTerm f l (y + h) * Real.cos ((M : ℝ) * y)) =
      fun y ↦ fourierLambda 0 l * (
        fourierCoeffA f 0 l * (Real.cos ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y)) +
        fourierCoeffC f 0 l * (Real.sin ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y))) := by
    ext y; dsimp only [yTrigTerm]; ring
  have hInt1 : IntervalIntegrable
      (fun y ↦ Real.cos ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y))
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have hInt2 : IntervalIntegrable
      (fun y ↦ Real.sin ((l : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y))
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hInt1.const_mul _) (hInt2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIc, hIs]
  ring

private lemma integral_cesaro_shift_mul_cos {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) (p q : ℤ) {M : ℕ} (hq : q < M) (x h : ℝ) :
    ∫ y in (-Real.pi)..Real.pi,
      doubleFourierCesaroMean f p q (mkT2 x (y + h)) * Real.cos ((M : ℝ) * y) = 0 := by
  simp_rw [doubleFourierCesaroMean_def, seqCesaroMean_def]
  by_cases hpq : 0 ≤ p ∧ 0 ≤ q
  · simp_rw [ite_eq_left hpq]
    have hsum : (fun y ↦
        (1 / (((p.toNat + 1 : ℕ) : ℝ) * ((q.toNat + 1 : ℕ) : ℝ))) *
          (∑ i ∈ Finset.range (p.toNat + 1), ∑ j ∈ Finset.range (q.toNat + 1),
            doubleFourierPartialSum f i j (mkT2 x (y + h))) *
          Real.cos ((M : ℝ) * y)) =
        fun y ↦ (1 / (((p.toNat + 1 : ℕ) : ℝ) * ((q.toNat + 1 : ℕ) : ℝ))) *
          ∑ i ∈ Finset.range (p.toNat + 1), ∑ j ∈ Finset.range (q.toNat + 1),
            ∑ l ∈ Finset.range (j + 1), yTrigTerm f l (y + h) * Real.cos ((M : ℝ) * y) := by
      ext y
      simp_rw [doubleFourierPartialSum_of_yOnly hf]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hsum, intervalIntegral.integral_const_mul]
    have hint_term : ∀ l : ℕ, IntervalIntegrable
        (fun y ↦ yTrigTerm f l (y + h) * Real.cos ((M : ℝ) * y)) volume (-Real.pi) Real.pi := by
      intro l; dsimp only [yTrigTerm]; exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_finsetSum]
    · have hzero_i : ∀ i ∈ Finset.range (p.toNat + 1),
          (∫ y in (-Real.pi)..Real.pi, ∑ j ∈ Finset.range (q.toNat + 1),
            ∑ l ∈ Finset.range (j + 1),
              yTrigTerm f l (y + h) * Real.cos ((M : ℝ) * y)) = 0 := by
        intro i _
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hj_lt : j < q.toNat + 1 := Finset.mem_range.mp hj
            have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            have hlM : l < M := by omega
            exact integral_yTrigTerm_shift_mul_cos hlM h
          · intro l _; exact hint_term l
        · intro j _
          dsimp only [yTrigTerm]
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      rw [Finset.sum_eq_zero hzero_i, mul_zero]
    · intro i _
      dsimp only [yTrigTerm]
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · simp_rw [ite_eq_right hpq]
    simp

private lemma integral_delayedMean_shiftDiff_mul_cos {f : T2 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y, f (mkT2 x y) = g y) {m M : ℕ} (hm : 0 < m) (hmM : 3 * m ≤ M) (x h : ℝ) :
    ∫ y in (-Real.pi)..Real.pi,
      shiftDiff2D h h (doubleFourierDelayedMean f m (2 * m) m (2 * m)) (mkT2 x y) *
        Real.cos ((M : ℝ) * y) = 0 := by
  have hC_int : ∀ p q : ℤ, ∀ x' h' : ℝ, IntervalIntegrable
      (fun y ↦ doubleFourierCesaroMean f p q (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y))
      volume (-Real.pi) Real.pi := by
    intro p q x' h'
    have hcont : Continuous (fun y : ℝ ↦
        doubleFourierCesaroMean f p q (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y)) := by
      have hmk : Continuous (fun y : ℝ ↦ mkT2 x' (y + h')) := by
        simp only [mkT2_def]
        exact continuous_const.prodMk (QuotientAddGroup.continuous_mk.comp (continuous_id.add
          continuous_const))
      exact ((continuous_doubleFourierCesaroMean f p q).comp hmk).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable _ _
  have hD_int : ∀ x' h' : ℝ, IntervalIntegrable
      (fun y ↦ doubleFourierDelayedMean f m (2 * m) m (2 * m) (mkT2 x' (y + h')) *
        Real.cos ((M : ℝ) * y)) volume (-Real.pi) Real.pi := by
    intro x' h'
    have hmk : Continuous (fun y : ℝ ↦ mkT2 x' (y + h')) := by
      simp only [mkT2_def]
      exact continuous_const.prodMk (QuotientAddGroup.continuous_mk.comp (continuous_id.add
        continuous_const))
    exact (((continuous_doubleFourierDelayedMean f m (2 * m) m (2 * m)).comp hmk).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hzero_shift : ∀ x' h' : ℝ,
      ∫ y in (-Real.pi)..Real.pi,
        doubleFourierDelayedMean f m (2 * m) m (2 * m) (mkT2 x' (y + h')) *
          Real.cos ((M : ℝ) * y) = 0 := by
    intro x' h'
    have h1 : ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) < M := by omega
    have h2 : ((m : ℤ) - 1) < M := by omega
    have hexpand : (fun y ↦
        doubleFourierDelayedMean f m (2 * m) m (2 * m) (mkT2 x' (y + h')) *
          Real.cos ((M : ℝ) * y)) =
        fun y ↦
          (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) *
            (doubleFourierCesaroMean f ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1)
              ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y)) -
          (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) * ((m : ℝ) / ((2 * m : ℕ) : ℝ)) *
            (doubleFourierCesaroMean f ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) ((m : ℤ) - 1)
              (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y)) -
          ((m : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) *
            (doubleFourierCesaroMean f ((m : ℤ) - 1) ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1)
              (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y)) +
          (((m : ℝ) * m) / (((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ))) *
            (doubleFourierCesaroMean f ((m : ℤ) - 1) ((m : ℤ) - 1)
              (mkT2 x' (y + h')) * Real.cos ((M : ℝ) * y)) := by
      ext y
      rw [doubleFourierDelayedMean_def, seqDelayedMean_def]
      simp only [← doubleFourierCesaroMean_def]
      ring
    rw [hexpand]
    have hi1 := (hC_int ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1)
      ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) x' h').const_mul
      ((1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)))
    have hi2 := (hC_int ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) ((m : ℤ) - 1) x' h').const_mul
      ((1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)) * ((m : ℝ) / ((2 * m : ℕ) : ℝ)))
    have hi3 := (hC_int ((m : ℤ) - 1) ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) x' h').const_mul
      (((m : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 + (m : ℝ) / ((2 * m : ℕ) : ℝ)))
    have hi4 := (hC_int ((m : ℤ) - 1) ((m : ℤ) - 1) x' h').const_mul
      (((m : ℝ) * m) / (((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ)))
    rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cesaro_shift_mul_cos hf _ _ h1 x' h',
      integral_cesaro_shift_mul_cos hf _ _ h2 x' h',
      integral_cesaro_shift_mul_cos hf _ _ h1 x' h',
      integral_cesaro_shift_mul_cos hf _ _ h2 x' h']
    ring
  have hsplit : (fun y ↦
      shiftDiff2D h h (doubleFourierDelayedMean f m (2 * m) m (2 * m)) (mkT2 x y) *
        Real.cos ((M : ℝ) * y)) =
      fun y ↦
        doubleFourierDelayedMean f m (2 * m) m (2 * m) (mkT2 (x + h) (y + h)) *
          Real.cos ((M : ℝ) * y) -
        doubleFourierDelayedMean f m (2 * m) m (2 * m) (mkT2 x (y + 0)) *
          Real.cos ((M : ℝ) * y) := by
    ext y
    rw [shiftDiff2D_apply, ← mkT2_add, add_zero]
    ring
  rw [hsplit, intervalIntegral.integral_sub (hD_int (x + h) h) (hD_int x 0),
    hzero_shift (x + h) h, hzero_shift x 0, sub_zero]

/-! ### 4. Lower Bound on `approxErr` for the Lacunary Counterexample -/

private lemma integral_lacunary_diff_mul_cos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∫ y in (-Real.pi)..Real.pi,
      (lacunaryFun ρ (y + Real.pi / ((4 ^ (K + 1) : ℕ) : ℝ)) - lacunaryFun ρ y) *
        Real.cos (((4 ^ (K + 1) : ℕ) : ℝ) * y) =
      -2 * ρ ^ (K + 1) * Real.pi := by
  let M : ℕ := 4 ^ (K + 1)
  let h : ℝ := Real.pi / (M : ℝ)
  have hM_pos : 0 < M := pow_pos (by norm_num) (K + 1)
  let F : ℕ → ℝ → ℝ := fun k y ↦
    ρ ^ k * (Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) - Real.cos (((4 ^ k : ℕ) : ℝ) * y)) *
      Real.cos ((M : ℝ) * y)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    (by dsimp only [F]; fun_prop : Continuous (F k)).integrableOn_Ioc
  have hF_norm_le : ∀ k : ℕ, ∫ y, ‖F k y‖ ∂μ ≤ 4 * Real.pi * ρ ^ k := by
    intro k
    have hpt : ∀ y : ℝ, ‖F k y‖ ≤ 2 * ρ ^ k := by
      intro y
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 k)]
      have hcos2 : |Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) -
          Real.cos (((4 ^ k : ℕ) : ℝ) * y)| ≤ 2 := by
        calc
          _ ≤ |Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h))| +
              |Real.cos (((4 ^ k : ℕ) : ℝ) * y)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      calc
        ρ ^ k * |Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) -
            Real.cos (((4 ^ k : ℕ) : ℝ) * y)| * |Real.cos ((M : ℝ) * y)| ≤
            ρ ^ k * 2 * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = 2 * ρ ^ k := by ring
    calc
      ∫ y, ‖F k y‖ ∂μ ≤ ∫ _ : ℝ, (2 * ρ ^ k) ∂μ :=
        integral_mono (hF_int k).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hpt
      _ = (μ Set.univ).toReal * (2 * ρ ^ k) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]
      _ = 4 * Real.pi * ρ ^ k := by
          simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
          rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          ring
  have hF_sum : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le ?_
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * Real.pi)
  have htsum_pt : ∀ y : ℝ,
      ∑' k : ℕ, F k y = (lacunaryFun ρ (y + h) - lacunaryFun ρ y) * Real.cos ((M : ℝ) * y) := by
    intro y
    have h1 : (fun k : ℕ ↦ F k y) = fun k ↦
        (ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) -
          ρ ^ k * Real.cos (((4 ^ k : ℕ) : ℝ) * y)) * Real.cos ((M : ℝ) * y) := by
      ext k; dsimp only [F]; ring
    rw [h1, tsum_mul_right]
    congr 1
    unfold lacunaryFun
    rw [← (summable_lacunaryTerm hρ0 hρ1 (y + h)).tsum_sub
      (summable_lacunaryTerm hρ0 hρ1 y)]
  change ∫ y in (-Real.pi)..Real.pi,
    (lacunaryFun ρ (y + h) - lacunaryFun ρ y) * Real.cos ((M : ℝ) * y) = -2 * ρ ^ (K + 1) * Real.pi
  simp_rw [← htsum_pt]
  rw [intervalIntegral.integral_of_le hle]
  change ∫ y, ∑' k : ℕ, F k y ∂μ = -2 * ρ ^ (K + 1) * Real.pi
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_int : ∀ k : ℕ,
      ∫ y, F k y ∂μ = if k = K + 1 then -2 * ρ ^ (K + 1) * Real.pi else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le hle]
    split_ifs with hk
    · subst hk
      have hMh : (M : ℝ) * h = Real.pi := by
        dsimp only [h]
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        field_simp [hM_ne]
      have heq : F (K + 1) =
          fun y ↦ (-2 * ρ ^ (K + 1)) * (Real.cos ((M : ℝ) * y) * Real.cos ((M : ℝ) * y)) := by
        ext y; dsimp only [F, M]; rw [mul_add, hMh, Real.cos_add_pi]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos_eq M M hM_pos,
        ite_eq_left rfl]
    · have h4ne : 4 ^ k ≠ M := fun heq ↦ hk (Nat.pow_right_injective (by norm_num : 1 < 4) heq)
      have hcos_add : (fun y ↦ Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y)) =
          fun y ↦ Real.cos (((4 ^ k : ℕ) : ℝ) * h) *
            (Real.cos (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y)) -
            Real.sin (((4 ^ k : ℕ) : ℝ) * h) *
              (Real.sin (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y)) := by
        ext y; rw [mul_add, Real.cos_add]; ring
      have heq : F k = fun y ↦ ρ ^ k * (
          Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y) -
          Real.cos (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y)) := by
        ext y; dsimp only [F]; ring
      have hi1 : IntervalIntegrable
          (fun y ↦ Real.cos (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y))
          volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable
          (fun y ↦ Real.sin (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y))
          volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi_add : IntervalIntegrable
          (fun y ↦ Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y))
          volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
      have h0_add : ∫ y in (-Real.pi)..Real.pi,
          Real.cos (((4 ^ k : ℕ) : ℝ) * (y + h)) * Real.cos ((M : ℝ) * y) = 0 := by
        rw [hcos_add, intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_nat_mul_cos_eq (4 ^ k) M hM_pos,
          integral_sin_nat_mul_cos_eq_zero (4 ^ k) M, ite_eq_right h4ne]
        ring
      have h0_base : ∫ y in (-Real.pi)..Real.pi,
          Real.cos (((4 ^ k : ℕ) : ℝ) * y) * Real.cos ((M : ℝ) * y) = 0 := by
        rw [integral_cos_nat_mul_cos_eq (4 ^ k) M hM_pos, ite_eq_right h4ne]
      rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hi_add hi1, h0_add, h0_base]
      ring
  simp_rw [hterm_int]
  rw [tsum_eq_single (K + 1)]
  · simp
  · intro k hk; simp [hk]

private lemma lpNorm2D_shiftDiff2D_approxErr_lacunary_ge
    {p : ℝ≥0∞} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (K : ℕ) :
    ((1 / 4 : ℝ) ^ β) ^ (K + 1) ≤
      lpNorm2D (shiftDiff2D (Real.pi / ((4 ^ (K + 1) : ℕ) : ℝ))
        (Real.pi / ((4 ^ (K + 1) : ℕ) : ℝ))
        (approxErr (lacunaryLift β) (4 ^ K) (4 ^ K))) p := by
  set ρ : ℝ := (1 / 4 : ℝ) ^ β
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) β
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ0
  set m : ℕ := 4 ^ K
  set M : ℕ := 4 ^ (K + 1)
  let h : ℝ := Real.pi / (M : ℝ)
  have hm_pos : 0 < m := pow_pos (by norm_num) K
  have hmM : 3 * m ≤ M := by dsimp only [m, M]; rw [pow_succ']; omega
  let testCos : T2 → ℝ :=
    periodicLift2D (fun _ y ↦ Real.cos ((M : ℝ) * y))
      (fun _ _ ↦ rfl) (fun _ y ↦ by rw [mul_add, Real.cos_add_nat_mul_two_pi])
  have htest_cont : Continuous testCos :=
    continuous_periodicLift2D
      ((Real.continuous_cos.comp (continuous_const.mul continuous_snd))) _ _
  have htest_mk : ∀ x y : ℝ, testCos (mkT2 x y) = Real.cos ((M : ℝ) * y) :=
    fun x y ↦ periodicLift2D_mkT2 _ _ _ x y
  have htest_le : ∀ z : T2, |testCos z| ≤ 1 := by
    intro z
    obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
    rw [htest_mk]
    exact Real.abs_cos_le_one _
  let φ : T2 → ℝ := shiftDiff2D h h (approxErr (lacunaryLift β) m m)
  have hφ_cont : Continuous φ := by
    have herr : Continuous (approxErr (lacunaryLift β) m m) :=
      continuous_approxErr (lacunaryLift_continuous hβ0) m m
    have heq : φ = fun z ↦ approxErr (lacunaryLift β) m m (z + mkT2 h h) -
        approxErr (lacunaryLift β) m m z := by
      ext z; exact shiftDiff2D_apply _ _ _ _
    rw [heq]
    exact (herr.comp (continuous_id.add continuous_const)).sub herr
  have hprod_int : Integrable (fun z ↦ φ z * testCos z) haarT2 :=
    integrable_haarT2_of_continuous (hφ_cont.mul htest_cont)
  have hφ_int : Integrable φ haarT2 := integrable_haarT2_of_continuous hφ_cont
  have hI_eval : ∫ z, φ z * testCos z ∂haarT2 = ρ ^ (K + 1) := by
    rw [integral_haarT2_eq_intervalIntegral hprod_int]
    have hinner : ∀ x : ℝ,
        (∫ y in (-Real.pi)..Real.pi, φ (mkT2 x y) * testCos (mkT2 x y)) =
          2 * ρ ^ (K + 1) * Real.pi := by
      intro x
      have hsplit : (fun y : ℝ ↦ φ (mkT2 x y) * testCos (mkT2 x y)) =
          fun y ↦
            shiftDiff2D h h (doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m))
              (mkT2 x y) * Real.cos ((M : ℝ) * y) -
            (lacunaryFun ρ (y + h) - lacunaryFun ρ y) * Real.cos ((M : ℝ) * y) := by
        ext y
        dsimp only [φ]
        rw [htest_mk, shiftDiff2D_apply, shiftDiff2D_apply, approxErr_def, approxErr_def,
          ← mkT2_add, lacunaryLift_mkT2, lacunaryLift_mkT2]
        ring
      have hi1 : IntervalIntegrable (fun y ↦
          shiftDiff2D h h (doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m))
            (mkT2 x y) * Real.cos ((M : ℝ) * y)) volume (-Real.pi) Real.pi := by
        have hmk : Continuous (fun y : ℝ ↦ mkT2 x y) := by
          simp only [mkT2_def]
          exact continuous_const.prodMk QuotientAddGroup.continuous_mk
        have hs : Continuous (fun y : ℝ ↦
            shiftDiff2D h h (doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m))
              (mkT2 x y)) := by
          have heq : (fun y : ℝ ↦
              shiftDiff2D h h (doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m))
                (mkT2 x y)) =
              fun y ↦ doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m)
                  (mkT2 x y + mkT2 h h) -
                doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m) (mkT2 x y) := by
            ext y; exact shiftDiff2D_apply _ _ _ _
          rw [heq]
          exact ((continuous_doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m)).comp
            (hmk.add continuous_const)).sub
            ((continuous_doubleFourierDelayedMean (lacunaryLift β) m (2 * m) m (2 * m)).comp hmk)
        exact (hs.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          _ _
      have hi2 : IntervalIntegrable (fun y ↦
          (lacunaryFun ρ (y + h) - lacunaryFun ρ y) * Real.cos ((M : ℝ) * y))
          volume (-Real.pi) Real.pi :=
        (((lacunaryFun_continuous hρ0 hρ1).comp (continuous_id.add continuous_const)).sub
          (lacunaryFun_continuous hρ0 hρ1) |>.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
        integral_delayedMean_shiftDiff_mul_cos (lacunaryLift_mkT2 β) hm_pos hmM x h,
        integral_lacunary_diff_mul_cos hρ0 hρ1 K]
      ring
    simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    rw [hlen]
    field_simp [hpi]
  have habs_le : ρ ^ (K + 1) ≤ ∫ z, |φ z| ∂haarT2 := by
    calc
      ρ ^ (K + 1) = |∫ z, φ z * testCos z ∂haarT2| := by
          rw [hI_eval, abs_of_nonneg (pow_nonneg hρ0 _)]
      _ ≤ ∫ z, |φ z * testCos z| ∂haarT2 := abs_integral_le_integral_abs
      _ ≤ ∫ z, |φ z| ∂haarT2 := by
          refine integral_mono hprod_int.abs hφ_int.abs fun z ↦ ?_
          rw [abs_mul]
          calc
            |φ z| * |testCos z| ≤ |φ z| * 1 :=
              mul_le_mul_of_nonneg_left (htest_le z) (abs_nonneg _)
            _ = |φ z| := mul_one _
  have h1_eq : ∫ z, |φ z| ∂haarT2 = lpNorm2D φ 1 := by
    rw [lpNorm2D_def, eLpNorm_one_eq_lintegral_eNorm hφ_cont.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        hφ_cont.abs.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
  have hp_le : lpNorm2D φ 1 ≤ lpNorm2D φ p := by
    have hmem := memLp_haarT2_of_continuous hφ_cont p
    rw [lpNorm2D_def, lpNorm2D_def]
    exact ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
  exact habs_le.trans (h1_eq.le.trans hp_le)

private lemma lacunary_approxErr_memGeneralizedHolder
    {p : ℝ≥0∞} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    MemGeneralizedHolder (approxErr (lacunaryLift β) m n) p
      (ModulusOfContinuity.pow β hβ0 hβ1.le)
      (ModulusOfContinuity.pow β hβ0 hβ1.le) := by
  let v := ModulusOfContinuity.pow β hβ0 hβ1.le
  have hmono : MonotoneOn (fun t ↦ v t / v t) (Ioc 0 (2 * Real.pi)) := by
    intro a ha b hb _
    simp only [v, ModulusOfContinuity.pow_apply]
    rw [div_self (Real.rpow_pos_of_pos ha.1 β).ne', div_self (Real.rpow_pos_of_pos hb.1 β).ne']
  have hmem := memGeneralizedHolder_evenApproxErr hmono hp
    (lacunaryLift_memGeneralizedHolder_iso (p := p) hβ0 hβ1) hm one_pos hn one_pos
  have heq : evenApproxErr (lacunaryLift β) m (2 * 1) n (2 * 1) =
      approxErr (lacunaryLift β) m n := by
    ext z; simp only [evenApproxErr_def, approxErr_def, mul_one]
  rwa [heq] at hmem

private lemma lacunary_approxErr_inHolderClass
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    InHolderClass (approxErr (lacunaryLift β) m n) α β := by
  have hβ1 : β < 1 := hβα.trans_le hα1
  have hmem_top := lacunary_approxErr_memGeneralizedHolder (p := ⊤) le_top hβ0 hβ1 m n hm hn
  have herr_cont : Continuous (approxErr (lacunaryLift β) m n) :=
    continuous_approxErr (lacunaryLift_continuous hβ0) m n
  have hIso := (inHolderClass_iff_memGeneralizedHolder_top hβ0 hβ1.le hβ0 hβ1.le herr_cont).mpr
    hmem_top
  rw [inHolderClass_def] at hIso ⊢
  rcases hIso with ⟨_, C, hC, hbound⟩
  refine ⟨herr_cont, C, hC, fun z t₁ t₂ ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
  have hshift_eq : shiftDiff2D t₁ t₂ (approxErr (lacunaryLift β) m n) (mkT2 x y) =
      shiftDiff2D 0 t₂ (approxErr (lacunaryLift β) m n) (mkT2 x y) := by
    rw [shiftDiff2D_apply, shiftDiff2D_apply, ← mkT2_add, ← mkT2_add, add_zero]
    rw [approxErr_indep_x_of_yOnly (lacunaryLift_mkT2 β) m n (x + t₁) x (y + t₂)]
  rw [hshift_eq]
  have hle := hbound (mkT2 x y) 0 t₂
  simp only [abs_zero, Real.zero_rpow hβ0.ne', zero_add] at hle
  have h1 : 0 ≤ |t₁| ^ α := Real.rpow_nonneg (abs_nonneg t₁) α
  exact hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1) hC.le)

private lemma four_pow_succ_inv_rpow (β : ℝ) (K : ℕ) :
    ((1 / ((4 ^ (K + 1) : ℕ) : ℝ)) : ℝ) ^ β = ((1 / 4 : ℝ) ^ β) ^ (K + 1) := by
  have h1 : (1 / ((4 ^ (K + 1) : ℕ) : ℝ)) = (1 / 4 : ℝ) ^ (K + 1) := by
    push_cast; rw [one_div_pow]
  rw [h1, ← Real.rpow_natCast ((1 / 4 : ℝ) ^ β) (K + 1),
    ← Real.rpow_natCast (1 / 4 : ℝ) (K + 1),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]

private lemma lacunary_holderModulusNorm_ge
    {p : ℝ≥0∞} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (K : ℕ) :
    1 / (2 * Real.pi ^ β) ≤
      holderModulusNorm (approxErr (lacunaryLift β) (4 ^ K) (4 ^ K)) p
        (ModulusOfContinuity.pow β hβ0 hβ1.le)
        (ModulusOfContinuity.pow β hβ0 hβ1.le) := by
  let v := ModulusOfContinuity.pow β hβ0 hβ1.le
  set m : ℕ := 4 ^ K
  set M : ℕ := 4 ^ (K + 1)
  let h : ℝ := Real.pi / (M : ℝ)
  have hm_pos : 0 < m := pow_pos (by norm_num) K
  have hM_pos : 0 < M := pow_pos (by norm_num) (K + 1)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr hM_pos)
  have hmem := lacunary_approxErr_memGeneralizedHolder hp hβ0 hβ1 m m hm_pos hm_pos
  rw [memGeneralizedHolder_def] at hmem
  have hlow := lpNorm2D_shiftDiff2D_approxErr_lacunary_ge hp hβ0 K
  have hden_eq : v |h| + v |h| = 2 * Real.pi ^ β * ((1 / 4 : ℝ) ^ β) ^ (K + 1) := by
    simp only [v, ModulusOfContinuity.pow_apply, abs_of_pos hh_pos, h]
    rw [div_eq_mul_one_div, Real.mul_rpow Real.pi_pos.le (by positivity),
      four_pow_succ_inv_rpow β K]
    ring
  have hden_pos : 0 < v |h| + v |h| := by
    rw [hden_eq]
    exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos β))
      (pow_pos (Real.rpow_pos_of_pos (by norm_num) β) (K + 1))
  have hquot_le : lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) p /
        (v |h| + v |h|) ≤
      holderModulusSeminorm (approxErr (lacunaryLift β) m m) p v v := by
    rw [holderModulusSeminorm_def]
    refine le_csSup hmem.2 ?_
    rw [holderQuotientSet_def]
    exact ⟨h, h, hh_pos.ne', hh_pos.ne', rfl⟩
  have hdiv_ge : 1 / (2 * Real.pi ^ β) ≤
      lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) p / (v |h| + v |h|) := by
    have hpow_pos : 0 < ((1 / 4 : ℝ) ^ β) ^ (K + 1) :=
      pow_pos (Real.rpow_pos_of_pos (by norm_num) β) (K + 1)
    have hpi_pos : 0 < Real.pi ^ β := Real.rpow_pos_of_pos Real.pi_pos β
    calc
      1 / (2 * Real.pi ^ β) =
          ((1 / 4 : ℝ) ^ β) ^ (K + 1) / (2 * Real.pi ^ β * ((1 / 4 : ℝ) ^ β) ^ (K + 1)) := by
        field_simp [hpow_pos.ne', hpi_pos.ne']
      _ = ((1 / 4 : ℝ) ^ β) ^ (K + 1) / (v |h| + v |h|) := by rw [← hden_eq]
      _ ≤ lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) p / (v |h| + v |h|) :=
        div_le_div_of_nonneg_right hlow hden_pos.le
  rw [holderModulusNorm_def]
  linarith [lpNorm2D_nonneg (approxErr (lacunaryLift β) m m) p]

private lemma lacunary_holderClassNorm_ge
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    1 / (2 * Real.pi ^ β) ≤
      holderClassNorm (approxErr (lacunaryLift β) (4 ^ K) (4 ^ K)) α β := by
  have hβ1 : β < 1 := hβα.trans_le hα1
  have hα0 : 0 < α := hβ0.trans hβα
  set m : ℕ := 4 ^ K
  set M : ℕ := 4 ^ (K + 1)
  let h : ℝ := Real.pi / (M : ℝ)
  have hm_pos : 0 < m := pow_pos (by norm_num) K
  have hM_ge : (16 : ℕ) ≤ M := by
    dsimp only [M]
    calc
      16 = 4 ^ (1 + 1) := by norm_num
      _ ≤ 4 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hK 1)
  have hh_pos : 0 < h := div_pos Real.pi_pos (by positivity)
  have hh_lt_one : h < 1 := by
    have hM_gt_pi : Real.pi < (M : ℝ) := by
      have : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      linarith [Real.pi_lt_four]
    exact (div_lt_one (by positivity)).mpr hM_gt_pi
  have hh_rpow : h ^ α ≤ h ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh_lt_one.le hβα.le
  have herr_cont : Continuous (approxErr (lacunaryLift β) m m) :=
    continuous_approxErr (lacunaryLift_continuous hβ0) m m
  have herr_Holder := lacunary_approxErr_inHolderClass hβ0 hβα hα1 m m hm_pos hm_pos
  have hmem_top := (inHolderClass_iff_memGeneralizedHolder_top hα0 hα1 hβ0 hβ1.le herr_cont).mp
    herr_Holder
  rw [memGeneralizedHolder_def] at hmem_top
  rw [holderClassNorm_eq_holderModulusNorm_top hα0 hα1 hβ0 hβ1.le herr_cont,
    holderModulusNorm_def]
  have hlow := lpNorm2D_shiftDiff2D_approxErr_lacunary_ge (p := ⊤) le_top hβ0 K
  let ω₁ := ModulusOfContinuity.pow α hα0 hα1
  let ω₂ := ModulusOfContinuity.pow β hβ0 hβ1.le
  have hden_le : ω₁ |h| + ω₂ |h| ≤ 2 * Real.pi ^ β * ((1 / 4 : ℝ) ^ β) ^ (K + 1) := by
    simp only [ω₁, ω₂, ModulusOfContinuity.pow_apply, abs_of_pos hh_pos]
    have hh_eq : h ^ β = Real.pi ^ β * ((1 / 4 : ℝ) ^ β) ^ (K + 1) := by
      dsimp only [h]
      rw [div_eq_mul_one_div, Real.mul_rpow Real.pi_pos.le (by positivity),
        four_pow_succ_inv_rpow β K]
    linarith
  have hden_pos : 0 < ω₁ |h| + ω₂ |h| :=
    add_pos (ω₁.pos_of_pos (abs_pos.mpr hh_pos.ne')) (ω₂.pos_of_pos (abs_pos.mpr hh_pos.ne'))
  have hquot_le : lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) ⊤ /
        (ω₁ |h| + ω₂ |h|) ≤
      holderModulusSeminorm (approxErr (lacunaryLift β) m m) ⊤ ω₁ ω₂ := by
    rw [holderModulusSeminorm_def]
    refine le_csSup hmem_top.2 ?_
    rw [holderQuotientSet_def]
    exact ⟨h, h, hh_pos.ne', hh_pos.ne', rfl⟩
  have hdiv_ge : 1 / (2 * Real.pi ^ β) ≤
      lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) ⊤ / (ω₁ |h| + ω₂ |h|) := by
    have hpow_pos : 0 < ((1 / 4 : ℝ) ^ β) ^ (K + 1) :=
      pow_pos (Real.rpow_pos_of_pos (by norm_num) β) (K + 1)
    have hpi_pos : 0 < Real.pi ^ β := Real.rpow_pos_of_pos Real.pi_pos β
    calc
      1 / (2 * Real.pi ^ β) =
          ((1 / 4 : ℝ) ^ β) ^ (K + 1) / (2 * Real.pi ^ β * ((1 / 4 : ℝ) ^ β) ^ (K + 1)) := by
        field_simp [hpow_pos.ne', hpi_pos.ne']
      _ ≤ ((1 / 4 : ℝ) ^ β) ^ (K + 1) / (ω₁ |h| + ω₂ |h|) :=
        div_le_div_of_nonneg_left hpow_pos.le hden_pos hden_le
      _ ≤ lpNorm2D (shiftDiff2D h h (approxErr (lacunaryLift β) m m)) ⊤ / (ω₁ |h| + ω₂ |h|) :=
        div_le_div_of_nonneg_right hlow hden_pos.le
  linarith [lpNorm2D_nonneg (approxErr (lacunaryLift β) m m) ⊤]

private lemma not_dyadic_decay_bound {α β : ℝ} (hβα : β < α)
    (F : ℕ → ℕ → ℝ) (hF : ∀ K : ℕ, 1 ≤ K → 1 / (2 * Real.pi ^ β) ≤ F (4 ^ K) (4 ^ K)) :
    ¬ (∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      F m n ≤ C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  rintro ⟨C, hC, hbound⟩
  have hc0 : 0 < 1 / (2 * Real.pi ^ β) :=
    div_pos one_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos β))
  have hr0 : 0 ≤ (1 / 4 : ℝ) ^ (α - β) := Real.rpow_nonneg (by norm_num) (α - β)
  have hr1 : (1 / 4 : ℝ) ^ (α - β) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hβα)
  have hε : 0 < (1 / (2 * Real.pi ^ β)) / (2 * C) := div_pos hc0 (mul_pos two_pos hC)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hε hr1
  let K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hKK₀ : K₀ ≤ K := le_max_left K₀ 1
  have hrK_lt : ((1 / 4 : ℝ) ^ (α - β)) ^ K < (1 / (2 * Real.pi ^ β)) / (2 * C) :=
    (pow_le_pow_of_le_one hr0 hr1.le hKK₀).trans_lt hK₀
  have hm_pos : 0 < (4 ^ K : ℕ) := pow_pos (by norm_num) K
  have h1 := hF K hK1
  have h2 := hbound (4 ^ K) (4 ^ K) hm_pos hm_pos
  have hrpow_eq : ((4 ^ K : ℕ) : ℝ) ^ (-(α - β)) = ((1 / 4 : ℝ) ^ (α - β)) ^ K := by
    have h4 : ((4 ^ K : ℕ) : ℝ) = (4 : ℝ) ^ K := by push_cast; rfl
    rw [h4, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← inv_pow,
      one_div, ← Real.rpow_natCast ((4 : ℝ)⁻¹ ^ (α - β)) K,
      ← Real.rpow_natCast (4 : ℝ)⁻¹ K,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
  rw [hrpow_eq] at h2
  have h3 : 2 * C * ((1 / 4 : ℝ) ^ (α - β)) ^ K < 1 / (2 * Real.pi ^ β) := by
    have := mul_lt_mul_of_pos_left hrK_lt (mul_pos two_pos hC)
    have hmul : 2 * C * ((1 / (2 * Real.pi ^ β)) / (2 * C)) = 1 / (2 * Real.pi ^ β) := by
      field_simp [hC.ne']
    linarith
  linarith

/-! ### 5. Case-2 Refutations of Corollaries 1 and 2 (`main.tex:1859–1889`) -/

/-- Counterexample for Corollary 1 (`main.tex:1859–1872`): for every `p ≥ 1` and
`0 < β < α ≤ 1`, the lacunary function `f(x, y) = ∑' k, (1 / 4)^(β k) cos(4^k y)` satisfies
`InLipExp f p α β`, every approximation error `approxErr f m n` belongs to `H_p^{(v, v)}`
(so `holderModulusNorm` uses a genuinely bounded `sSup`), yet `‖approxErr f m n‖_p^{(v, v)}`
fails the claimed `O(m^(-(α - β)) + n^(-(α - β)))` decay. -/
theorem exists_counterexample_corollary1 {p : ℝ≥0∞} {α β : ℝ}
    (hp : 1 ≤ p) (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ f : T2 → ℝ,
      InLipExp f p α β ∧
      (∀ m n : ℕ, 0 < m → 0 < n →
        MemGeneralizedHolder (approxErr f m n) p
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1))
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1))) ∧
      ¬ (∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderModulusNorm (approxErr f m n) p
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1))
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1)) ≤
            C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  have hβ1 : β < 1 := hβα.trans_le hα1
  refine ⟨lacunaryLift β, lacunaryLift_inLipExp hβ0 hβ1,
    fun m n hm hn ↦ lacunary_approxErr_memGeneralizedHolder hp hβ0 hβ1 m n hm hn, ?_⟩
  exact not_dyadic_decay_bound hβα
    (fun m n ↦ holderModulusNorm (approxErr (lacunaryLift β) m n) p
      (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1))
      (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1)))
    (fun K _ ↦ lacunary_holderModulusNorm_ge hp hβ0 hβ1 K)

/-- Literal refutation of Corollary 1 (`main.tex:1859–1872`). -/
theorem not_corollary1 :
    ¬ (∀ (p : ℝ≥0∞) (α β : ℝ) (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
      (f : T2 → ℝ), 1 ≤ p → InLipExp f p α β →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderModulusNorm (approxErr f m n) p
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1))
          (ModulusOfContinuity.pow β hβ0 (hβα.le.trans hα1)) ≤
            C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  intro hAll
  obtain ⟨f, hfLip, _, hnot⟩ := exists_counterexample_corollary1
    (p := 2) (α := 3 / 4) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hnot (hAll 2 (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) f
    (by norm_num) hfLip)

/-- Counterexample for Corollary 2 (`main.tex:1876–1889`): for every `0 < β < α ≤ 1`,
`f(x, y) = ∑' k, (1 / 4)^(β k) cos(4^k y)` satisfies `InHolderClass f α β`, every
approximation error `approxErr f m n` remains in `InHolderClass _ α β` (non-totalized `sSup`),
yet `‖approxErr f m n‖_{α, β}` fails the claimed `O(m^(-(α - β)) + n^(-(α - β)))` decay. -/
theorem exists_counterexample_corollary2 {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ f : T2 → ℝ,
      InHolderClass f α β ∧
      (∀ m n : ℕ, 0 < m → 0 < n → InHolderClass (approxErr f m n) α β) ∧
      ¬ (∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderClassNorm (approxErr f m n) α β ≤
          C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  have hβ1 : β < 1 := hβα.trans_le hα1
  refine ⟨lacunaryLift β, lacunaryLift_inHolderClass hβ0 hβ1,
    fun m n hm hn ↦ lacunary_approxErr_inHolderClass hβ0 hβα hα1 m n hm hn, ?_⟩
  exact not_dyadic_decay_bound hβα
    (fun m n ↦ holderClassNorm (approxErr (lacunaryLift β) m n) α β)
    (fun K hK ↦ lacunary_holderClassNorm_ge hβ0 hβα hα1 hK)

/-- Literal refutation of Corollary 2 (`main.tex:1876–1889`). -/
theorem not_corollary2 :
    ¬ (∀ (α β : ℝ), 0 < β → β < α → α ≤ 1 → ∀ (f : T2 → ℝ), InHolderClass f α β →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderClassNorm (approxErr f m n) α β ≤
          C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  intro hAll
  obtain ⟨f, hfH, _, hnot⟩ := exists_counterexample_corollary2
    (α := 3 / 4) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact hnot (hAll (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) f hfH)

/-- Literal `0 ≤ β < α ≤ 1` refutation of Corollary 2 (`main.tex:1876–1889`). -/
theorem not_corollary2_literal :
    ¬ (∀ (α β : ℝ), 0 ≤ β → β < α → α ≤ 1 → ∀ (f : T2 → ℝ), InHolderClass f α β →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderClassNorm (approxErr f m n) α β ≤
          C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) :=
  fun hAll ↦ not_corollary2 fun α β hβ ↦ hAll α β hβ.le

/-- Isotropic `H_{(β, β)}` refutation of Corollary 2: even replacing `‖·‖_{α, β}` by the
isotropic norm `‖·‖_{β, β}` (matching `‖·‖_∞^{(t^β, t^β)}` from Corollary 1 at `p = ∞`)
still fails the `O(m^(-(α - β)) + n^(-(α - β)))` decay bound. -/
theorem not_corollary2_iso :
    ¬ (∀ (α β : ℝ), 0 < β → β < α → α ≤ 1 → ∀ (f : T2 → ℝ), InHolderClass f α β →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        holderClassNorm (approxErr f m n) β β ≤
          C * ((m : ℝ) ^ (-(α - β)) + (n : ℝ) ^ (-(α - β)))) := by
  intro hAll
  have hα : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβα : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfH := lacunaryLift_inHolderClass (α := 3 / 4) hβ0 hβ1
  have hfail : ¬ (∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      holderClassNorm (approxErr (lacunaryLift (1 / 2)) m n) (1 / 2) (1 / 2) ≤
        C * ((m : ℝ) ^ (-((3 / 4 : ℝ) - 1 / 2)) + (n : ℝ) ^ (-((3 / 4 : ℝ) - 1 / 2)))) := by
    refine not_dyadic_decay_bound hβα _ fun K _ ↦ ?_
    have herr_cont := continuous_approxErr (lacunaryLift_continuous hβ0) (4 ^ K) (4 ^ K)
    rw [holderClassNorm_eq_holderModulusNorm_top hβ0 hβ1.le hβ0 hβ1.le herr_cont]
    exact lacunary_holderModulusNorm_ge (p := ⊤) le_top hβ0 hβ1 K
  exact hfail (hAll (3 / 4) (1 / 2) hβ0 hβα hα (lacunaryLift (1 / 2)) hfH)

/-! ### 6. Non-Vacuity of Corollary 1 and Corollary 2 Standing Hypotheses -/

/-- Non-vacuity witness for the standing hypotheses of Corollaries 1 and 2: there exists a
genuine non-constant `f : T2 → ℝ` belonging simultaneously to `InLipExp f p (3 / 4) (1 / 2)`
for every `1 ≤ p ≤ ∞` and to `InHolderClass f (3 / 4) (1 / 2)`. -/
theorem corollary_counterexamples_nonvacuous :
    ∃ f : T2 → ℝ, (∃ z₁ z₂ : T2, f z₁ ≠ f z₂) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → InLipExp f p (3 / 4) (1 / 2)) ∧
      InHolderClass f (3 / 4) (1 / 2) := by
  refine ⟨lacunaryLift (1 / 2), ⟨mkT2 0 0, mkT2 0 Real.pi, ?_⟩,
    fun p _ ↦ lacunaryLift_inLipExp (p := p) (by norm_num) (by norm_num),
    lacunaryLift_inHolderClass (by norm_num) (by norm_num)⟩
  rw [lacunaryLift_mkT2, lacunaryLift_mkT2]
  have hρ0 : 0 ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hρ1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hdiff := lacunaryFun_zero_sub_pi hρ0 hρ1
  intro heq
  rw [heq, sub_self] at hdiff
  norm_num at hdiff

end Papers.arxiv_2203_01989
