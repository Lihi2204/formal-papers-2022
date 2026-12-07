module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05210.MonotoneTaylorHardy

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Property $(\star)$ for Weighted Bergman Spaces ($1 < p < \infty$)

Establishes the discrete tail Hardy inequality, uniform two-sided radial Beta asymptotics, and
polar $L^p$ radial-mean criteria, proving repaired Remark 6.1(3)
(`mem_diskWeightedBergman_iff_summable_of_antitone`,
`hasMonotoneTaylorProperty_diskWeightedBergman`) and the Proposition 6.2 corollary for
`DiskWeightedBergmanSpace p α` from Section 6 of Jianjun Jin, Shuan Tang, and Xiaogao Feng,
*Hilbert-type operators acting between weighted Fock spaces* (`arXiv:2205.05210v5`, *Complex Anal.
Oper. Theory* **16**, 103 (2022)) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».hardyTailConst`,
  `Papers.«arxiv-2205.05210».discrete_hardy_tail`: tail discrete Hardy inequality for $p > 1$.
* `Papers.«arxiv-2205.05210».summable_rpow_of_radialWeight_lower`,
  `Papers.«arxiv-2205.05210».memLp_weightedDiskAreaMeasure_of_radialMean_upper`: shared
  radial-weight $L^p((1 - |z|^2)^\alpha\,\mathrm{d}A)$ criteria.
* `Papers.«arxiv-2205.05210».mem_diskWeightedBergman_iff_summable_of_antitone`,
  `Papers.«arxiv-2205.05210».hasMonotoneTaylorProperty_diskWeightedBergman`,
  `Papers.«arxiv-2205.05210».one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedBergman`:
  repaired Remark 6.1(3) with explicit exponent $G = p - 3 - \alpha$ and Proposition 6.2 necessary
  bound $1 \le \lambda$.

## Source correspondence

From `main.tex`, Section 6, lines 470--514.

## Formalization notes

* Remark 6.1(3) (`main.tex` L471): proves the true repaired explicit-exponent characterization and
  Property $(\star)$ with $G = p - 3 - \alpha$ for $A^p_\alpha(\mathbb{D})$ ($1 < p < \infty$,
  $-1 < \alpha < p - 2$) instead of the printed $2p - 3 - \alpha$.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Discrete Tail Hardy Inequality -/

/-- Constant appearing in the discrete tail Hardy inequality for `p > 1`. -/
def hardyTailConst (p : ℝ) : ℝ :=
  p / min 1 ((p - 1) * min 1 ((2 : ℝ) ^ (2 - p)))

theorem hardyTailConst_def (p : ℝ) :
    hardyTailConst p = p / min 1 ((p - 1) * min 1 ((2 : ℝ) ^ (2 - p))) := by rfl

/-- Positivity of `hardyTailConst p` for `1 < p`. -/
theorem hardyTailConst_pos {p : ℝ} (hp : 1 < p) : 0 < hardyTailConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmin : 0 < min 1 ((p - 1) * min 1 ((2 : ℝ) ^ (2 - p))) :=
    lt_min one_pos (mul_pos hp1 (lt_min one_pos (Real.rpow_pos_of_pos two_pos _)))
  exact div_pos hp0 hmin

private lemma discrete_hardy_tail_fin {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (p - 2) *
        (∑ n ∈ Finset.Ico (k + 1) (N + 1), c n) ^ p ≤
      hardyTailConst p ^ p *
        ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let κ : ℝ := min 1 ((p - 1) * min 1 ((2 : ℝ) ^ (2 - p)))
  have hκ_pos : 0 < κ := lt_min one_pos
    (mul_pos hp1 (lt_min one_pos (Real.rpow_pos_of_pos two_pos _)))
  let T : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (k + 1) (N + 1), c n
  let B : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) ^ (p - 1)
  have hT_nn : ∀ k, 0 ≤ T k := fun k ↦ Finset.sum_nonneg fun n _ ↦ hc n
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ by
    dsimp only [B]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, (B (k + 1) - B k) * T k ^ p =
      ∑ k ∈ Finset.range M, B (k + 1) * (T k ^ p - T (k + 1) ^ p) +
        B M * T M ^ p - B 0 * T 0 ^ p := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have htele_eq : ∑ k ∈ Finset.range N, (B (k + 1) - B k) * T k ^ p =
      ∑ k ∈ Finset.range N, B (k + 1) * (T k ^ p - T (k + 1) ^ p) := by
    have hN : T N = 0 := by simp [T]
    have h0 : B 0 = 0 := by simp [B]
    rw [htele N, hN, h0, Real.zero_rpow hp0.ne']; ring
  have hw_le : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) ≤ κ⁻¹ * (B (k + 1) - B k) := fun k ↦ by
    refine (le_inv_mul_iff₀ hκ_pos).mpr ?_
    cases k with
    | zero =>
      have hB1 : B 1 - B 0 = 1 := by simp [B]
      rw [hB1]; simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one]
      exact min_le_left _ _
    | succ j =>
      have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj2 : ((j + 1 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (j + 1)
      have hB_eq : B (j + 2) - B (j + 1) =
          ((j + 2 : ℕ) : ℝ) ^ (p - 1) - ((j + 1 : ℕ) : ℝ) ^ (p - 1) := by
        simp [B]
      have hf_cont : ContinuousOn (fun x : ℝ ↦ x ^ (p - 1))
          (Icc ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ)) :=
        continuousOn_id.rpow_const fun x hx ↦ Or.inl (hj1.trans_le hx.1).ne'
      have hf_deriv : ∀ x ∈ Ioo ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) ((p - 1) * x ^ (p - 2)) x := fun x hx ↦ by
        have hx0 : 0 < x := hj1.trans hx.1
        convert Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := p - 1) using 1
        rw [show (p - 1) - 1 = p - 2 by ring, mul_comm]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hj2 hf_cont hf_deriv
      have hden : ((j + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one, ← hB_eq] at hslope
      have hξ0 : 0 < ξ := hj1.trans hξ.1
      rw [show (j + 1 + 1 : ℕ) = j + 2 from rfl, ← hslope]
      rcases le_or_gt 2 p with hp2 | hp2
      · have hhalf : ((j + 2 : ℕ) : ℝ) / 2 ≤ ξ := by
          have hle2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
          linarith [hξ.1]
        have hrpow : (2 : ℝ) ^ (2 - p) * ((j + 2 : ℕ) : ℝ) ^ (p - 2) ≤ ξ ^ (p - 2) := by
          calc (2 : ℝ) ^ (2 - p) * ((j + 2 : ℕ) : ℝ) ^ (p - 2)
              = ((2 : ℝ)⁻¹) ^ (p - 2) * ((j + 2 : ℕ) : ℝ) ^ (p - 2) := by
                rw [show (2 : ℝ) - p = -(p - 2) by ring, Real.rpow_neg zero_le_two,
                  Real.inv_rpow zero_le_two]
            _ = (((j + 2 : ℕ) : ℝ) / 2) ^ (p - 2) := by
                rw [← Real.mul_rpow (by positivity) (by positivity), div_eq_inv_mul]
            _ ≤ ξ ^ (p - 2) := Real.rpow_le_rpow (by positivity) hhalf (sub_nonneg.mpr hp2)
        have hκ_le : κ ≤ (p - 1) * (2 : ℝ) ^ (2 - p) :=
          (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp1.le)
        calc κ * ((j + 2 : ℕ) : ℝ) ^ (p - 2)
            ≤ ((p - 1) * (2 : ℝ) ^ (2 - p)) * ((j + 2 : ℕ) : ℝ) ^ (p - 2) :=
              mul_le_mul_of_nonneg_right hκ_le (Real.rpow_nonneg (by positivity) _)
          _ = (p - 1) * ((2 : ℝ) ^ (2 - p) * ((j + 2 : ℕ) : ℝ) ^ (p - 2)) := by ring
          _ ≤ (p - 1) * ξ ^ (p - 2) := mul_le_mul_of_nonneg_left hrpow hp1.le
      · have hrpow : ((j + 2 : ℕ) : ℝ) ^ (p - 2) ≤ ξ ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (sub_nonpos.mpr hp2.le)
        have hκ_le : κ ≤ p - 1 :=
          (min_le_right _ _).trans ((mul_le_of_le_one_right hp1.le (min_le_left _ _)))
        exact mul_le_mul hκ_le hrpow (Real.rpow_nonneg (by positivity) _) hp1.le
  let L : ℝ := ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * T k ^ p
  have hy_term : ∀ k ∈ Finset.range N,
      κ⁻¹ * (B (k + 1) * (T k ^ p - T (k + 1) ^ p)) ≤
        (1 / p) * (hardyTailConst p ^ p * (((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p)) +
          ((p - 1) / p) * (((k + 1 : ℕ) : ℝ) ^ (p - 2) * T k ^ p) := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsub : T k - T (k + 1) = c (k + 1) := by
      dsimp only [T]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k + 1 < N + 1)]; ring
    have hrpow := rpow_sub_rpow_le hp (hT_nn (k + 1)) (hT_nn k)
    rw [hsub] at hrpow
    have hB_succ : B (k + 1) = ((k + 1 : ℕ) : ℝ) ^ (p - 1) := by simp [B]
    have hA_le : κ⁻¹ * (B (k + 1) * (T k ^ p - T (k + 1) ^ p)) ≤
        hardyTailConst p * (((k + 1 : ℕ) : ℝ) ^ (p - 1) * c (k + 1) * T k ^ (p - 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow
        (mul_nonneg (inv_pos.mpr hκ_pos).le (hB_nn (k + 1)))
      calc κ⁻¹ * (B (k + 1) * (T k ^ p - T (k + 1) ^ p))
          = (κ⁻¹ * B (k + 1)) * (T k ^ p - T (k + 1) ^ p) := by ring
        _ ≤ (κ⁻¹ * B (k + 1)) * (p * c (k + 1) * T k ^ (p - 1)) := h1
        _ = _ := by rw [hB_succ]; dsimp only [hardyTailConst, κ]; rw [div_eq_inv_mul]; ring
    have hC_pos : 0 < hardyTailConst p := hardyTailConst_pos hp
    have hp1_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ ((2 * p - 2) / p) * c (k + 1) :=
      mul_nonneg (Real.rpow_nonneg hk1.le _) (hc (k + 1))
    have hp2_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * T k :=
      mul_nonneg (Real.rpow_nonneg hk1.le _) (hT_nn k)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
      (p₁ := (hardyTailConst p * (((k + 1 : ℕ) : ℝ) ^ ((2 * p - 2) / p) * c (k + 1))) ^ p)
      (p₂ := (((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * T k) ^ p)
      (by positivity) (div_nonneg hp1.le hp0.le)
      (Real.rpow_nonneg (mul_nonneg hC_pos.le hp1_nn) p)
      (Real.rpow_nonneg hp2_nn p) (by field_simp [hp0.ne']; ring)
    rw [← Real.rpow_mul (mul_nonneg hC_pos.le hp1_nn), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hp2_nn, show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne'],
      Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hT_nn k), ← Real.rpow_mul hk1.le,
      show (p - 2) / p * (p - 1) = (p - 2) * (p - 1) / p by ring] at hgm
    have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ ((2 * p - 2) / p) *
          ((k + 1 : ℕ) : ℝ) ^ ((p - 2) * (p - 1) / p) =
        ((k + 1 : ℕ) : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_add hk1]; congr 1; field_simp [hp0.ne']; ring
    have hlhs : hardyTailConst p * (((k + 1 : ℕ) : ℝ) ^ ((2 * p - 2) / p) * c (k + 1)) *
          (((k + 1 : ℕ) : ℝ) ^ ((p - 2) * (p - 1) / p) * T k ^ (p - 1)) =
        hardyTailConst p * (((k + 1 : ℕ) : ℝ) ^ (p - 1) * c (k + 1) * T k ^ (p - 1)) := by
      calc _ = hardyTailConst p * ((((k + 1 : ℕ) : ℝ) ^ ((2 * p - 2) / p) *
            ((k + 1 : ℕ) : ℝ) ^ ((p - 2) * (p - 1) / p)) * c (k + 1) * T k ^ (p - 1)) := by ring
        _ = _ := by rw [hpow_eq]
    rw [hlhs, Real.mul_rpow hC_pos.le hp1_nn, Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hc _),
      ← Real.rpow_mul hk1.le, show (2 * p - 2) / p * p = 2 * p - 2 by field_simp [hp0.ne'],
      Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hT_nn k), ← Real.rpow_mul hk1.le,
      show (p - 2) / p * p = p - 2 by field_simp [hp0.ne']] at hgm
    nlinarith
  have hL_le : L ≤ (1 / p) * (hardyTailConst p ^ p *
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p) +
      ((p - 1) / p) * L := by
    calc L ≤ ∑ k ∈ Finset.range N, (κ⁻¹ * (B (k + 1) - B k)) * T k ^ p :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hw_le k) (Real.rpow_nonneg (hT_nn k) p)
      _ = κ⁻¹ * ∑ k ∈ Finset.range N, (B (k + 1) - B k) * T k ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = κ⁻¹ * ∑ k ∈ Finset.range N, B (k + 1) * (T k ^ p - T (k + 1) ^ p) := by rw [htele_eq]
      _ = ∑ k ∈ Finset.range N, κ⁻¹ * (B (k + 1) * (T k ^ p - T (k + 1) ^ p)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N,
            ((1 / p) * (hardyTailConst p ^ p *
                (((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p)) +
              ((p - 1) / p) * (((k + 1 : ℕ) : ℝ) ^ (p - 2) * T k ^ p)) :=
          Finset.sum_le_sum fun k hk ↦ hy_term k hk
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1p : (1 / p) * L ≤ (1 / p) * (hardyTailConst p ^ p *
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p) := by
    have hsplit : L - ((p - 1) / p) * L = (1 / p) * L := by
      calc L - ((p - 1) / p) * L = (1 - (p - 1) / p) * L := by ring
        _ = (1 / p) * L := by rw [show (1 : ℝ) - (p - 1) / p = 1 / p by field_simp [hp0.ne']; ring]
    linarith [hL_le, hsplit]
  have hL_bound : L ≤ hardyTailConst p ^ p *
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left h1p hp0.le
    rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul,
      ← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at hmul
  have hshift_le :
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p ≤
        ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c 0 ^ p :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hc 0) _)
    have hsum : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p ≤
        ∑ k ∈ Finset.range N, ((k + 1 + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c (k + 1) ^ p :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (k + 1))
          (by linarith))
        (Real.rpow_nonneg (hc (k + 1)) _)
    linarith
  exact hL_bound.trans (mul_le_mul_of_nonneg_left hshift_le
    (Real.rpow_nonneg (hardyTailConst_pos hp).le p))

/-- Tail discrete Hardy inequality for non-negative sequences and $p > 1$. -/
theorem discrete_hardy_tail {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c)
    (hc_wsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p)) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p) ∧
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p ≤
        hardyTailConst p ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbd : ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p ≤
        hardyTailConst p ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p := by
    intro K
    have hM_le : ∀ M : ℕ,
        ∑ k ∈ Finset.range K,
            ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑ n ∈ Finset.range M, c (n + k + 1)) ^ p ≤
          hardyTailConst p ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * c n ^ p := by
      intro M
      let N : ℕ := M + K
      have h1 : ∑ k ∈ Finset.range K,
            ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑ n ∈ Finset.range M, c (n + k + 1)) ^ p ≤
          ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (p - 2) *
            (∑ n ∈ Finset.Ico (k + 1) (N + 1), c n) ^ p := by
        have hsub : ∑ k ∈ Finset.range K,
              ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑ n ∈ Finset.range M, c (n + k + 1)) ^ p ≤
            ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (p - 2) *
              (∑ n ∈ Finset.Ico (k + 1) (N + 1), c n) ^ p := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (Real.rpow_nonneg (by positivity) _)
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hc _) ?_ hp0.le
          have hkK : k < K := Finset.mem_range.mp hk
          have heq : ∑ n ∈ Finset.range M, c (n + k + 1) =
              ∑ j ∈ Finset.Ico (k + 1) (M + k + 1), c j := by
            rw [Finset.sum_Ico_eq_sum_range, show M + k + 1 - (k + 1) = M by omega]
            refine Finset.sum_congr rfl fun n _ ↦ by ring_nf
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (by omega : M + k + 1 ≤ N + 1)) fun _ _ _ ↦ hc _
        refine hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : K ≤ N)) fun _ _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hc _) _))
      have h2 := (discrete_hardy_tail_fin hp hc N).trans (mul_le_mul_of_nonneg_left
        (hc_wsum.sum_le_tsum (Finset.range (N + 1)) fun n _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hc n) _))
        (Real.rpow_nonneg (hardyTailConst_pos hp).le p))
      exact h1.trans h2
    have hlim_each : ∀ k : ℕ, Tendsto (fun M : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (p - 2) *
          (∑ n ∈ Finset.range M, c (n + k + 1)) ^ p) atTop
        (𝓝 (((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p)) := by
      intro k
      have hs_k : Summable (fun n : ℕ ↦ c (n + k + 1)) := by
        simpa [add_assoc] using (summable_nat_add_iff (k + 1)).mpr hc_sum
      exact tendsto_const_nhds.mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousAt.tendsto.comp
          hs_k.hasSum.tendsto_sum_nat)
    have hlim : ∀ J : ℕ, Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range J,
          ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑ n ∈ Finset.range M, c (n + k + 1)) ^ p) atTop
        (𝓝 (∑ k ∈ Finset.range J,
          ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p)) := by
      intro J
      induction J with
      | zero => simp
      | succ J ih => simpa only [Finset.sum_range_succ] using ih.add (hlim_each J)
    exact le_of_tendsto (hlim K) (Eventually.of_forall hM_le)
  have hs : Summable
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' n : ℕ, c (n + k + 1)) ^ p) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (tsum_nonneg fun n ↦ hc _) p)) hbd
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbd⟩

/-! ### 2. Uniform Two-Sided Beta Asymptotics and Polar $L^p$ Integrability -/

private lemma integrableOn_radialWeight {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume := by
  let : Fact (-1 < α) := ⟨hα⟩
  have h := Complex.integrableOn_radial_circleAverage_weighted (α := α)
    (integrable_const (1 : ℝ))
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [Real.circleAverage_const, mul_one]

private lemma setIntegral_Ioo_radialWeight {α : ℝ} (hα : -1 < α) :
    ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α = (α + 1)⁻¹ := by
  let : Fact (-1 < α) := ⟨hα⟩
  have h := Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real (α := α)
    (integrable_const (1 : ℝ))
  rw [integral_const, Complex.weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul,
    mul_one] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [Real.circleAverage_const, mul_one]

private lemma setIntegral_Ioo_split_r {g : ℝ → ℝ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) :
    ∫ r in Ioo (0 : ℝ) 1, g r = (∫ r in Ioo (0 : ℝ) R, g r) + ∫ r in Ioo R 1, g r := by
  have hunion : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) R ∪ Ioo R 1 := by
    have hdiff : (Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) R ∪ Ioo R 1)) ⊆ {R} := fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx
      exact mem_singleton_iff.mpr (le_antisymm
        (hx.2.2.resolve_right (not_le.mpr hx.1.2))
        (hx.2.1.resolve_left (not_le.mpr hx.1.1)))
    have hdiff_empty : (Ioo (0 : ℝ) R ∪ Ioo R 1) \ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
        hx.2 ((union_subset (Ioo_subset_Ioo_right hR1.le) (Ioo_subset_Ioo_left hR0.le)) hx.1)
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton R),
      by rw [hdiff_empty, measure_empty]⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ioo R 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2.le hx2.1
  rw [setIntegral_congr_set hunion, setIntegral_union hdisj measurableSet_Ioo
    (hg.mono_set (Ioo_subset_Ioo_right hR1.le)) (hg.mono_set (Ioo_subset_Ioo_left hR0.le))]

private lemma integrableOn_radialWeight_mul_rpow {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ s) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ s)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun r (hr : r ∈ Ioo 0 1) ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne')).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs)
  refine (integrableOn_radialWeight hα).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hnn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α * r ^ s :=
    mul_nonneg (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg h1r _))
      (Real.rpow_nonneg hr.1.le _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_right
    (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg h1r _))
    (Real.rpow_le_one hr.1.le hr.2.le hs)

private def betaLowerConst (α : ℝ) : ℝ :=
  2⁻¹ * min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1) * (2 : ℝ) ^ (-α - 1)

private lemma betaLowerConst_pos (α : ℝ) : 0 < betaLowerConst α := by
  dsimp only [betaLowerConst]; positivity

private lemma integral_Ioo_radialWeight_rpow_lower {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) :
    betaLowerConst α * (s + 1) ^ (-α - 1) ≤
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s := by
  have hs2_pos : 0 < s + 2 := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  let a : ℝ := 1 - (s + 2)⁻¹
  let b : ℝ := 1 - (2 * (s + 2))⁻¹
  have ha0 : (2 : ℝ)⁻¹ ≤ a := by
    have : (s + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
    dsimp only [a]; linarith
  have hab : a < b := by
    have : (2 * (s + 2))⁻¹ < (s + 2)⁻¹ := inv_strictAnti₀ hs2_pos (by linarith)
    dsimp only [a, b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith [inv_pos.mpr (mul_pos two_pos hs2_pos)]
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by linarith) hb1.le
  have h_pt : ∀ r ∈ Ioo a b,
      min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1) * (s + 2) ^ (-α) ≤
        2 * r * (1 - r ^ 2) ^ α * r ^ s := fun r hr ↦ by
    have hr_half : (2 : ℝ)⁻¹ < r := lt_of_le_of_lt ha0 hr.1
    have hr1 : r < 1 := hr.2.trans hb1
    have h1mr_lo : (2 * (s + 2))⁻¹ < 1 - r := by dsimp only [b] at hr; linarith [hr.2]
    have h1mr_hi : 1 - r < (s + 2)⁻¹ := by dsimp only [a] at hr; linarith [hr.1]
    have h1r2_lo : (2 * (s + 2))⁻¹ < 1 - r ^ 2 := by
      rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; nlinarith
    have h1r2_hi : 1 - r ^ 2 < 2 * (s + 2)⁻¹ := by
      rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; nlinarith
    have hpow_w : min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * (s + 2) ^ (-α) ≤ (1 - r ^ 2) ^ α := by
      rcases le_or_gt 0 α with hα0 | hα0
      · calc min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * (s + 2) ^ (-α)
            ≤ (2 : ℝ) ^ (-α) * (s + 2) ^ (-α) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs2_pos.le _)
          _ = (2 * (s + 2))⁻¹ ^ α := by
              rw [← Real.mul_rpow zero_le_two hs2_pos.le, Real.rpow_neg (by positivity),
                Real.inv_rpow (by positivity)]
          _ ≤ (1 - r ^ 2) ^ α := Real.rpow_le_rpow (by positivity) h1r2_lo.le hα0
      · calc min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * (s + 2) ^ (-α)
            ≤ (2 : ℝ) ^ α * (s + 2) ^ (-α) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hs2_pos.le _)
          _ = (2 * (s + 2)⁻¹) ^ α := by
              rw [Real.rpow_neg hs2_pos.le, ← Real.inv_rpow hs2_pos.le,
                ← Real.mul_rpow zero_le_two (inv_pos.mpr hs2_pos).le]
          _ ≤ (1 - r ^ 2) ^ α := Real.rpow_le_rpow_of_nonpos (by nlinarith) h1r2_hi.le hα0.le
    have ha_ge_exp : Real.exp (-((s + 1)⁻¹)) ≤ a := by
      have ha_eq : a = (s + 1) / (s + 2) := by dsimp only [a]; field_simp [hs2_pos.ne']; ring
      have hexp : a⁻¹ ≤ Real.exp ((s + 1)⁻¹) := by
        rw [ha_eq, inv_div, show (s + 2) / (s + 1) = (s + 1)⁻¹ + 1 by
          field_simp [hs1_pos.ne']; ring]
        exact Real.add_one_le_exp _
      calc Real.exp (-(s + 1)⁻¹) = (Real.exp ((s + 1)⁻¹))⁻¹ := Real.exp_neg _
        _ ≤ (a⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (by linarith)) hexp
        _ = a := inv_inv a
    have hrpow_s : Real.exp (-1) ≤ r ^ s := by
      have h1 : Real.exp (-1) ≤ Real.exp (-(s + 1)⁻¹ * s) := by
        refine Real.exp_le_exp.mpr ?_
        have : s / (s + 1) ≤ 1 := (div_le_one hs1_pos).mpr (by linarith)
        linarith [show -(s + 1)⁻¹ * s = -(s / (s + 1)) by ring]
      have h2 : Real.exp (-(s + 1)⁻¹ * s) = (Real.exp (-(s + 1)⁻¹)) ^ s := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      exact h1.trans (h2.symm ▸ (Real.rpow_le_rpow (Real.exp_pos _).le ha_ge_exp hs).trans
        (Real.rpow_le_rpow (by linarith) hr.1.le hs))
    calc min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1) * (s + 2) ^ (-α)
        = 1 * (min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * (s + 2) ^ (-α)) * Real.exp (-1) := by ring
      _ ≤ (2 * r) * (1 - r ^ 2) ^ α * r ^ s :=
          mul_le_mul (mul_le_mul (by linarith) hpow_w (by positivity) (by positivity)) hrpow_s
            (Real.exp_pos _).le (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
  have hint_ab := (integrableOn_radialWeight_mul_rpow hα hs).mono_set hsub
  have hconst_le := setIntegral_mono_on (integrableOn_const (by simp)) hint_ab
    measurableSet_Ioo h_pt
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at hconst_le
  have hlen : b - a = 2⁻¹ * (s + 2)⁻¹ := by dsimp only [a, b]; field_simp [hs2_pos.ne']; ring
  have hs2_pow : (s + 2)⁻¹ * (s + 2) ^ (-α) = (s + 2) ^ (-α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs2_pos]; congr 1; ring
  have hs1_le : (2 : ℝ) ^ (-α - 1) * (s + 1) ^ (-α - 1) ≤ (s + 2) ^ (-α - 1) := by
    rw [← Real.mul_rpow zero_le_two hs1_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hs2_pos (by linarith) (by linarith)
  have hIoo_le : ∫ r in Ioo a b, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s :=
    setIntegral_mono_set (integrableOn_radialWeight_mul_rpow hα hs)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (mul_nonneg (by linarith [hr.1])
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
          (Real.rpow_nonneg hr.1.le _)) hsub.eventuallySubset
  have hcomb : betaLowerConst α * (s + 1) ^ (-α - 1) ≤
      (b - a) * (min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1) * (s + 2) ^ (-α)) := by
    calc betaLowerConst α * (s + 1) ^ (-α - 1)
        = (2⁻¹ * (min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1))) *
            ((2 : ℝ) ^ (-α - 1) * (s + 1) ^ (-α - 1)) := by dsimp only [betaLowerConst]; ring
      _ ≤ (2⁻¹ * (min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1))) * (s + 2) ^ (-α - 1) :=
          mul_le_mul_of_nonneg_left hs1_le (by positivity)
      _ = (b - a) * (min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α) * Real.exp (-1) * (s + 2) ^ (-α)) := by
          rw [hlen, ← hs2_pow]; ring
  exact hcomb.trans (hconst_le.trans hIoo_le)

private def betaUpperConst (α : ℝ) : ℝ :=
  let N : ℕ := Nat.ceil (max (α + 2) 0)
  (2 : ℝ) ^ (α + 1) / (α + 1) + (N.factorial : ℝ) * 6 ^ N / ((N : ℝ) - α - 1)

private lemma betaUpperConst_pos {α : ℝ} (hα : -1 < α) : 0 < betaUpperConst α := by
  let N : ℕ := Nat.ceil (max (α + 2) 0)
  have hN : α + 2 ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hden : 0 < (N : ℝ) - α - 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  dsimp only [betaUpperConst]; positivity

private lemma integral_Ioo_radialWeight_rpow_upper {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) :
    ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
      betaUpperConst α * (s + 1) ^ (-α - 1) := by
  have hα1 : 0 < α + 1 := by linarith
  let N : ℕ := Nat.ceil (max (α + 2) 0)
  have hN : α + 2 ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hN_sub : 1 ≤ (N : ℝ) - α - 1 := by linarith
  rcases le_or_gt s 1 with hs1 | hs1
  · have hle_w : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α :=
      setIntegral_mono_on (integrableOn_radialWeight_mul_rpow hα hs) (integrableOn_radialWeight hα)
        measurableSet_Ioo fun r hr ↦ mul_le_of_le_one_right
          (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
          (Real.rpow_le_one hr.1.le hr.2.le hs)
    rw [setIntegral_Ioo_radialWeight hα] at hle_w
    have h2 : (2 : ℝ) ^ (-α - 1) ≤ (s + 1) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hC : (2 : ℝ) ^ (α + 1) / (α + 1) ≤ betaUpperConst α := by
      dsimp only [betaUpperConst]
      have : 0 ≤ (N.factorial : ℝ) * 6 ^ N / ((N : ℝ) - α - 1) := by positivity
      linarith
    have heq : (α + 1)⁻¹ = ((2 : ℝ) ^ (α + 1) / (α + 1)) * (2 : ℝ) ^ (-α - 1) := by
      rw [show (-α - 1 : ℝ) = -(α + 1) by ring, Real.rpow_neg zero_le_two]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne']
    exact hle_w.trans (heq.symm ▸ mul_le_mul hC h2 (by positivity) (betaUpperConst_pos hα).le)
  · have hs_pos : 0 < s := lt_trans zero_lt_one hs1
    have hs2_pos : 0 < s + 2 := by linarith
    have hs1_pos : 0 < s + 1 := by linarith
    let R : ℝ := 1 - (s + 2)⁻¹
    have hR0 : 0 < R := by
      have : (s + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      dsimp only [R]; linarith
    have hR1 : R < 1 := by dsimp only [R]; linarith [inv_pos.mpr hs2_pos]
    have hsplit := setIntegral_Ioo_split_r hR0 hR1 (integrableOn_radialWeight_mul_rpow hα hs)
    have htail : ∫ r in Ioo R 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
        ((2 : ℝ) ^ (α + 1) / (α + 1)) * (s + 1) ^ (-α - 1) := by
      have h1 : ∫ r in Ioo R 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
          ∫ r in Ioo R 1, 2 * r * (1 - r ^ 2) ^ α :=
        setIntegral_mono_on ((integrableOn_radialWeight_mul_rpow hα hs).mono_set
            (Ioo_subset_Ioo_left hR0.le))
          ((integrableOn_radialWeight hα).mono_set (Ioo_subset_Ioo_left hR0.le))
          measurableSet_Ioo fun r hr ↦ mul_le_of_le_one_right
            (mul_nonneg (by linarith [hR0.trans hr.1])
              (Real.rpow_nonneg (by nlinarith [hR0.trans hr.1, hr.2]) _))
            (Real.rpow_le_one (hR0.trans hr.1).le hr.2.le hs)
      have hsplit_w := setIntegral_Ioo_split_r hR0 hR1 (integrableOn_radialWeight hα)
      rw [setIntegral_Ioo_radialWeight hα,
        Complex.setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow hα hR0 hR1] at hsplit_w
      have heval : ∫ r in Ioo R 1, 2 * r * (1 - r ^ 2) ^ α = (1 - R ^ 2) ^ (α + 1) / (α + 1) := by
        have : (α + 1)⁻¹ = 1 / (α + 1) := (one_div (α + 1)).symm
        linarith [show (1 : ℝ) / (α + 1) - (1 - (1 - R ^ 2) ^ (α + 1)) / (α + 1) =
          (1 - R ^ 2) ^ (α + 1) / (α + 1) by ring]
      have h1R2 : 1 - R ^ 2 ≤ 2 * (s + 2)⁻¹ := by
        have h1mR : 1 - R = (s + 2)⁻¹ := by dsimp only [R]; ring
        rw [show 1 - R ^ 2 = (1 - R) * (1 + R) by ring, h1mR, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hs2_pos).le
      have hpow : (1 - R ^ 2) ^ (α + 1) ≤ (2 : ℝ) ^ (α + 1) * (s + 1) ^ (-α - 1) := by
        calc (1 - R ^ 2) ^ (α + 1) ≤ (2 * (s + 2)⁻¹) ^ (α + 1) :=
              Real.rpow_le_rpow (by nlinarith) h1R2 hα1.le
          _ = (2 : ℝ) ^ (α + 1) * (s + 2) ^ (-α - 1) := by
              rw [Real.mul_rpow zero_le_two (inv_pos.mpr hs2_pos).le,
                Real.inv_rpow hs2_pos.le, ← Real.rpow_neg hs2_pos.le]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (α + 1) * (s + 1) ^ (-α - 1) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hs1_pos (by linarith) (by linarith)) (by positivity)
      calc ∫ r in Ioo R 1, 2 * r * (1 - r ^ 2) ^ α * r ^ s
          ≤ (1 - R ^ 2) ^ (α + 1) / (α + 1) := h1.trans_eq heval
        _ ≤ ((2 : ℝ) ^ (α + 1) * (s + 1) ^ (-α - 1)) / (α + 1) := by gcongr
        _ = ((2 : ℝ) ^ (α + 1) / (α + 1)) * (s + 1) ^ (-α - 1) := by ring
    have hhead : ∫ r in Ioo (0 : ℝ) R, 2 * r * (1 - r ^ 2) ^ α * r ^ s ≤
        ((N.factorial : ℝ) * 6 ^ N / ((N : ℝ) - α - 1)) * (s + 1) ^ (-α - 1) := by
      let C₁ : ℝ := (N.factorial : ℝ) * (2 / s) ^ N
      have hpt : ∀ r ∈ Ioo (0 : ℝ) R,
          2 * r * (1 - r ^ 2) ^ α * r ^ s ≤ C₁ * (2 * r * (1 - r ^ 2) ^ (α - N)) := by
        intro r hr
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2.trans hR1
        have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
        have hr_le_exp : r ≤ Real.exp (-((1 - r ^ 2) / 2)) := by
          have h1mr : (1 - r ^ 2) / 2 ≤ 1 - r := by
            have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
            have : (1 - r) * (1 + r) ≤ (1 - r) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            linarith
          exact (show r ≤ -((1 - r ^ 2) / 2) + 1 by linarith).trans (Real.add_one_le_exp _)
        have hrpow_le : r ^ s ≤ (Real.exp (s * (1 - r ^ 2) / 2))⁻¹ := by
          have h2 : (Real.exp (-((1 - r ^ 2) / 2))) ^ s = (Real.exp (s * (1 - r ^ 2) / 2))⁻¹ := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_neg]; congr 1; ring
          exact (Real.rpow_le_rpow hr0.le hr_le_exp hs).trans_eq h2
        have hx_pos : 0 < s * (1 - r ^ 2) / 2 := by positivity
        have hexp_inv : (Real.exp (s * (1 - r ^ 2) / 2))⁻¹ ≤
            (N.factorial : ℝ) * (2 / s) ^ N * (1 - r ^ 2) ^ (-(N : ℝ)) := by
          have h1 := inv_anti₀ (by positivity : 0 < (s * (1 - r ^ 2) / 2) ^ N / (N.factorial : ℝ))
            (Real.pow_div_factorial_le_exp (s * (1 - r ^ 2) / 2) hx_pos.le N)
          have hpow_mul : (s * (1 - r ^ 2) / 2) ^ N * (2 / s) ^ N = (1 - r ^ 2) ^ N := by
            rw [← mul_pow]; congr 1; field_simp [hs_pos.ne']
          calc (Real.exp (s * (1 - r ^ 2) / 2))⁻¹
              ≤ ((s * (1 - r ^ 2) / 2) ^ N / (N.factorial : ℝ))⁻¹ := h1
            _ = (N.factorial : ℝ) * (2 / s) ^ N * ((1 - r ^ 2) ^ N)⁻¹ := by
                rw [inv_div, ← hpow_mul]
                field_simp [hs_pos.ne', h1r2_pos.ne',
                  (show (s * (1 - r ^ 2) / 2) ^ N ≠ 0 by positivity)]
            _ = (N.factorial : ℝ) * (2 / s) ^ N * (1 - r ^ 2) ^ (-(N : ℝ)) := by
                rw [Real.rpow_neg h1r2_pos.le, Real.rpow_natCast]
        have hr_pow_eq : (1 - r ^ 2) ^ α * (1 - r ^ 2) ^ (-(N : ℝ)) = (1 - r ^ 2) ^ (α - N) := by
          rw [← Real.rpow_add h1r2_pos, ← sub_eq_add_neg]
        calc 2 * r * (1 - r ^ 2) ^ α * r ^ s
            ≤ 2 * r * (1 - r ^ 2) ^ α *
                ((N.factorial : ℝ) * (2 / s) ^ N * (1 - r ^ 2) ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_left (hrpow_le.trans hexp_inv) (by positivity)
          _ = C₁ * (2 * r * ((1 - r ^ 2) ^ α * (1 - r ^ 2) ^ (-(N : ℝ)))) := by
              dsimp only [C₁]; ring
          _ = C₁ * (2 * r * (1 - r ^ 2) ^ (α - N)) := by rw [hr_pow_eq]
      have hg_cont : ContinuousOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ (α - N)) (Icc 0 R) :=
        (continuousOn_const.mul continuousOn_id).mul
          ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun r hr ↦
            Or.inl (by nlinarith [hr.1, hr.2, hR1] : 0 < 1 - r ^ 2).ne')
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ ↦ -((1 - x ^ 2) ^ (α - N + 1)) / (α - N + 1))
            (2 * r * (1 - r ^ 2) ^ (α - N)) r := fun r hr ↦ by
        rw [uIcc_of_le hR0.le] at hr
        have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2, hR1]
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
        convert (hsub.rpow_const (p := α - N + 1) (Or.inl hpos.ne')).neg.div_const
          (α - N + 1) using 1
        rw [show α - N + 1 - 1 = α - N by ring]; field_simp [(by linarith : α - N + 1 ≠ 0)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hg_cont.intervalIntegrable_of_Icc hR0.le)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.one_rpow] at hftc
      have heval_le : ∫ r in Ioo (0 : ℝ) R, 2 * r * (1 - r ^ 2) ^ (α - N) ≤
          (1 - R ^ 2) ^ (α - N + 1) / ((N : ℝ) - α - 1) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hR0.le, hftc,
          show (-((1 - R ^ 2) ^ (α - N + 1)) / (α - N + 1)) - (-1 / (α - N + 1)) =
            ((1 - R ^ 2) ^ (α - N + 1) - 1) / ((N : ℝ) - α - 1) by
            field_simp [(by linarith : α - N + 1 ≠ 0), (by linarith : (N : ℝ) - α - 1 ≠ 0)]; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h1R2_ge : (s + 2)⁻¹ ≤ 1 - R ^ 2 := by
        have h1mR : 1 - R = (s + 2)⁻¹ := by dsimp only [R]; ring
        rw [show 1 - R ^ 2 = (1 - R) * (1 + R) by ring, h1mR]
        exact le_mul_of_one_le_right (inv_pos.mpr hs2_pos).le (by linarith)
      have h1R2_pow : (1 - R ^ 2) ^ (α - N + 1) ≤ (s + 2) ^ ((N : ℝ) - α - 1) := by
        calc (1 - R ^ 2) ^ (α - N + 1) ≤ ((s + 2)⁻¹) ^ (α - N + 1) :=
              Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hs2_pos) h1R2_ge (by linarith)
          _ = (s + 2) ^ ((N : ℝ) - α - 1) := by
              rw [Real.inv_rpow hs2_pos.le, ← Real.rpow_neg hs2_pos.le]; congr 2; ring
      have h2s_le : (2 / s) ^ N ≤ 6 ^ N * (s + 2) ^ (-(N : ℝ)) := by
        have hbase : 2 / s ≤ 6 * (s + 2)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hs_pos hs2_pos]; linarith
        calc (2 / s) ^ N ≤ (6 * (s + 2)⁻¹) ^ N := pow_le_pow_left₀ (by positivity) hbase N
          _ = 6 ^ N * (s + 2) ^ (-(N : ℝ)) := by
              rw [mul_pow, Real.rpow_neg hs2_pos.le, Real.rpow_natCast, inv_pow]
      have hint_head := (integrableOn_radialWeight_mul_rpow hα hs).mono_set
        (Ioo_subset_Ioo_right hR1.le)
      have hint_rhs :=
        (hg_cont.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
      calc ∫ r in Ioo (0 : ℝ) R, 2 * r * (1 - r ^ 2) ^ α * r ^ s
          ≤ ∫ r in Ioo (0 : ℝ) R, C₁ * (2 * r * (1 - r ^ 2) ^ (α - N)) :=
            setIntegral_mono_on hint_head (hint_rhs.const_mul _) measurableSet_Ioo hpt
        _ = C₁ * ∫ r in Ioo (0 : ℝ) R, 2 * r * (1 - r ^ 2) ^ (α - N) := integral_const_mul _ _
        _ ≤ C₁ * ((1 - R ^ 2) ^ (α - N + 1) / ((N : ℝ) - α - 1)) :=
            mul_le_mul_of_nonneg_left heval_le (by positivity)
        _ ≤ ((N.factorial : ℝ) * (6 ^ N * (s + 2) ^ (-(N : ℝ)))) *
              ((s + 2) ^ ((N : ℝ) - α - 1) / ((N : ℝ) - α - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2s_le (Nat.cast_nonneg _))
              (div_le_div_of_nonneg_right h1R2_pow (by linarith))
              (div_nonneg (Real.rpow_nonneg (by nlinarith [hR0, hR1]) _) (by linarith))
              (by positivity)
        _ = ((N.factorial : ℝ) * 6 ^ N / ((N : ℝ) - α - 1)) * (s + 2) ^ (-α - 1) := by
            have : (s + 2) ^ (-(N : ℝ)) * (s + 2) ^ ((N : ℝ) - α - 1) = (s + 2) ^ (-α - 1) := by
              rw [← Real.rpow_add hs2_pos, show -(N : ℝ) + ((N : ℝ) - α - 1) = -α - 1 by ring]
            rw [← this]; ring
        _ ≤ ((N.factorial : ℝ) * 6 ^ N / ((N : ℝ) - α - 1)) * (s + 1) ^ (-α - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hs1_pos (by linarith) (by linarith))
              (div_nonneg (by positivity) (by linarith))
    rw [hsplit]
    exact (add_le_add hhead htail).trans_eq (by dsimp only [betaUpperConst]; ring)

/-- Equality between `Real.circleAverage` and `DiskHardySpace.radialMean` for functions agreeing on
`Metric.ball (0 : ℂ) 1`. -/
theorem circleAverage_norm_rpow_eq_radialMean_of_eqOn {p : ℝ} {f g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = Complex.DiskHardySpace.radialMean p g r := by
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  rw [hfg _ hmem]; simp only [circleMap_zero, mul_comm (θ : ℂ) Complex.I]

private lemma memLp_weightedDiskAreaMeasure_of_lintegral_radialMean_lt_top {p α : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfin : ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
          Complex.DiskHardySpace.radialMean p g r) < ⊤) :
    MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  classical
  let g₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hg₀_meas : Measurable g₀ := by
    have hpw : (ball (0 : ℂ) 1).piecewise g 0 = g₀ := funext fun z ↦ by
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [g₀, hz]
    rw [← hpw]
    exact hg_diff.continuousOn.measurable_piecewise continuous_zero.continuousOn
      isOpen_ball.measurableSet
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hint_meas : Measurable (fun z : ℂ ↦ ‖g₀ z‖ₑ ^ p * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    (hg₀_meas.eNorm.pow_const p).mul hw_meas
  have hlint_eq : ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p g r) := by
    have hae : ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
        ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
      lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [g₀, hz])
    rw [hae, weightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas (hg₀_meas.eNorm.pow_const p),
      show (∫⁻ a, ((fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) *
          fun z ↦ ‖g₀ z‖ₑ ^ p) a ∂diskAreaMeasure) =
        ∫⁻ z, ‖g₀ z‖ₑ ^ p * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure from
        lintegral_congr fun _ ↦ mul_comm _ _,
      lintegral_diskAreaMeasure_eq_polar _ hint_meas,
      ← lintegral_const_mul' (ENNReal.ofReal Real.pi⁻¹) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
    have hnorm_circ : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
    have hg_circ_eq : ∀ θ : ℝ, g₀ (circleMap 0 r θ) = g (circleMap 0 r θ) := fun θ ↦
      indicator_of_mem (by rw [mem_ball_zero_iff, hnorm_circ]; exact hr1) g
    have hcirc_cont : Continuous (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ p) := by
      have hsub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
        rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
      exact ((hg_diff.continuousOn.mono hsub).comp_continuous (continuous_circleMap 0 r)
        fun θ ↦ circleMap_mem_sphere' 0 r θ).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hint_eq : ∫ θ in Ioo (-Real.pi) Real.pi, ‖g (circleMap 0 r θ)‖ ^ p =
        2 * Real.pi * Complex.DiskHardySpace.radialMean p g r := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ p) (2 * Real.pi) :=
        fun θ ↦ by dsimp only; rw [periodic_circleMap]
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      rw [hshift, ← circleAverage_norm_rpow_eq_radialMean_of_eqOn hr0.le hr1 (fun _ _ ↦ rfl),
        Real.circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne',
        one_mul]
    have hinner : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖g₀ (circleMap 0 r θ)‖ₑ ^ p * ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) =
        ENNReal.ofReal ((1 - r ^ 2) ^ α) *
          ENNReal.ofReal (2 * Real.pi * Complex.DiskHardySpace.radialMean p g r) := by
      simp_rw [hnorm_circ, hg_circ_eq, mul_comm _ (ENNReal.ofReal ((1 - r ^ 2) ^ α))]
      rw [lintegral_const_mul' (ENNReal.ofReal ((1 - r ^ 2) ^ α)) _ ENNReal.ofReal_ne_top]
      congr 1
      rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal
        ((hcirc_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    have hmean_nn : 0 ≤ Complex.DiskHardySpace.radialMean p g r := by
      rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      exact mul_nonneg (inv_pos.mpr Real.two_pi_pos).le
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _)
    rw [hinner, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith) _),
      ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]
    congr 1; field_simp [Real.pi_ne_zero]
  have hlint_lt : ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α < ⊤ := hlint_eq ▸ hfin
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg_diff.continuousOn),
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hlint_lt.ne

/-! ### 3. Shared Radial-Weight Criteria and Weighted Bergman Property $(\star)$ -/

/-- Radial lower-bound criterion for weighted power-series coefficient summability. -/
theorem summable_rpow_of_radialWeight_lower {p α G : ℝ} (hp0 : 0 < p) (hα : -1 < α)
    (shift : ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {g : ℂ → ℂ} {M C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hg_int : Integrable (fun z : ℂ ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure α))
    (hg_bd : ∫ z : ℂ, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α ≤ M)
    (hlow : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ K : ℕ,
      ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p ≤
        C₀ * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p) := by
  let : Fact (-1 < α) := ⟨hα⟩
  let cβ : ℝ := betaLowerConst α * (p * ((shift + 1 : ℕ) : ℝ) + 1) ^ (-α - 1)
  have hcβ_pos : 0 < cβ := mul_pos (betaLowerConst_pos α) (Real.rpow_pos_of_pos (by positivity) _)
  refine summable_of_sum_range_le (c := (C₀ / cβ) * M)
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hw n) p))
    fun K ↦ ?_
  have hterm_int : ∀ n : ℕ,
      IntegrableOn (fun r : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
        (2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ)))) (Ioo (0 : ℝ) 1) volume :=
    fun n ↦ (integrableOn_radialWeight_mul_rpow hα (by positivity)).const_mul _
  have hsum_int :
      ∑ n ∈ Finset.range K, ∫ r in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
          (2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ))) ≤
        C₀ * M := by
    rw [← MeasureTheory.integral_finsetSum (Finset.range K) fun n _ ↦ hterm_int n]
    have h_rhs : C₀ * ∫ z : ℂ, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ r in Ioo (0 : ℝ) 1,
          C₀ * (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) := by
      rw [integral_const_mul,
        ← Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hg_int]
    refine (setIntegral_mono_on (integrable_finsetSum (Finset.range K) fun n _ ↦ hterm_int n)
      ((Complex.integrableOn_radial_circleAverage_weighted hg_int).const_mul C₀) measurableSet_Ioo
      fun r hr ↦ ?_).trans (h_rhs ▸ mul_le_mul_of_nonneg_left hg_bd hC₀)
    have hw_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α :=
      mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
    have hsum_eq : ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
          (2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ))) =
        (2 * r * (1 - r ^ 2) ^ α) * ∑ n ∈ Finset.range K,
          ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Real.mul_rpow (hw n) (pow_nonneg hr.1.le _), ← Real.rpow_natCast r (n + shift),
        ← Real.rpow_mul hr.1.le, mul_comm ((n + shift : ℕ) : ℝ) p]; ring
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left (hlow hr.1 hr.2 K) hw_nn).trans_eq (by ring)
  have hlow_each : ∀ n : ℕ, cβ * ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p ≤
      ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ)) := by
    intro n
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbeta := integral_Ioo_radialWeight_rpow_lower hα
      (mul_nonneg hp0.le (Nat.cast_nonneg _) : 0 ≤ p * ((n + shift : ℕ) : ℝ))
    have hpow_le : (p * ((shift + 1 : ℕ) : ℝ) + 1) ^ (-α - 1) * ((n + 1 : ℕ) : ℝ) ^ (-α - 1) ≤
        (p * ((n + shift : ℕ) : ℝ) + 1) ^ (-α - 1) := by
      have hnat : n + shift ≤ (n + 1) * (shift + 1) := by nlinarith
      have hcast : ((n + shift : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((shift + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [← Real.mul_rpow (by positivity) hn1.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have hexp : ((n + 1 : ℕ) : ℝ) ^ G * ((n + 1 : ℕ) : ℝ) ^ (-α - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) := by
      rw [← Real.rpow_add hn1]; congr 1; ring
    have h1 : cβ * ((n + 1 : ℕ) : ℝ) ^ (-α - 1) ≤
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_left hpow_le (betaLowerConst_pos α).le).trans' (by
        dsimp only [cβ]; rw [mul_assoc]) |>.trans hbeta
    calc cβ * ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p
        = (((n + 1 : ℕ) : ℝ) ^ G * w n ^ p) * (cβ * ((n + 1 : ℕ) : ℝ) ^ (-α - 1)) := by
          rw [← hexp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (Real.rpow_nonneg hn1.le _) (Real.rpow_nonneg (hw n) _))
  have hsum_terms : cβ * ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p ≤
      C₀ * M := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans hsum_int
    rw [integral_const_mul, ← mul_assoc]
    exact (hlow_each n).trans_eq (by ring)
  exact ((le_div_iff₀' hcβ_pos).mpr hsum_terms).trans_eq (by ring)

/-- Radial upper-bound criterion for membership in
$L^p(\mathbb{D}, (1 - |z|^2)^\alpha\,\mathrm{d}A)$. -/
theorem memLp_weightedDiskAreaMeasure_of_radialMean_upper {p α G : ℝ} (hp : 1 < p)
    (hα : -1 < α) (shift : ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hw_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p))
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {C₀ c₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀)
    (hr_sum : ∀ {r : ℝ}, 0 < r → r < 1 →
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p))
    (hr_up : ∀ {r : ℝ}, 0 < r → r < 1 →
      Complex.DiskHardySpace.radialMean p f r ≤
        C₀ * (c₀ + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p)) :
    MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine memLp_weightedDiskAreaMeasure_of_lintegral_radialMean_lt_top hp0 hf_diff ?_
  let term : ℕ → ℝ → ℝ := fun n r ↦ ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
    (2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ)))
  have hterm_nn : ∀ n : ℕ, ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ term n r := fun n r hr ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hw n) _))
      (mul_nonneg (mul_nonneg (by linarith [hr.1])
        (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)) (Real.rpow_nonneg hr.1.le _))
  have hle_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p f r) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (c₀ * (2 * r * (1 - r ^ 2) ^ α)) +
          ∑' n : ℕ, ENNReal.ofReal (term n r)) := fun r hr ↦ by
    have hw_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α :=
      mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
    have hterm_eq : ∀ n : ℕ, term n r = (2 * r * (1 - r ^ 2) ^ α) *
        (((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p) := fun n ↦ by
      dsimp only [term]
      rw [Real.mul_rpow (hw n) (pow_nonneg hr.1.le _), ← Real.rpow_natCast r (n + shift),
        ← Real.rpow_mul hr.1.le, mul_comm ((n + shift : ℕ) : ℝ) p]; ring
    have hs_r : Summable (fun n : ℕ ↦ term n r) :=
      ((hr_sum hr.1 hr.2).mul_left (2 * r * (1 - r ^ 2) ^ α)).congr fun n ↦ (hterm_eq n).symm
    have hsum_eq : ∑' n : ℕ, term n r = (2 * r * (1 - r ^ 2) ^ α) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p := by
      simp_rw [hterm_eq, tsum_mul_left]
    have hreal : 2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p f r ≤
        C₀ * (c₀ * (2 * r * (1 - r ^ 2) ^ α) + ∑' n : ℕ, term n r) := by
      calc 2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p f r
          ≤ 2 * r * (1 - r ^ 2) ^ α * (C₀ * (c₀ +
              ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ G * (w n * r ^ (n + shift)) ^ p)) :=
            mul_le_mul_of_nonneg_left (hr_up hr.1 hr.2) hw_nn
        _ = C₀ * (c₀ * (2 * r * (1 - r ^ 2) ^ α) + ∑' n : ℕ, term n r) := by
            rw [hsum_eq]; ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul hC₀, ENNReal.ofReal_add (mul_nonneg hc₀ hw_nn)
      (tsum_nonneg fun n ↦ hterm_nn n r hr),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n r hr) hs_r]
  have hmeas_term : ∀ n : ℕ, Measurable (fun r : ℝ ↦ ENNReal.ofReal (term n r)) := fun n ↦ by
    dsimp only [term]; fun_prop
  have hterm_int_le : ∀ n : ℕ,
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (term n r) ≤
        ENNReal.ofReal (betaUpperConst α *
          (((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p)) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hi := (integrableOn_radialWeight_mul_rpow hα
      (mul_nonneg hp0.le (Nat.cast_nonneg _) : 0 ≤ p * ((n + shift : ℕ) : ℝ))).const_mul
      (((n + 1 : ℕ) : ℝ) ^ G * w n ^ p)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hterm_nn n r hr), integral_const_mul]
    have hup := integral_Ioo_radialWeight_rpow_upper hα
      (mul_nonneg hp0.le (Nat.cast_nonneg _) : 0 ≤ p * ((n + shift : ℕ) : ℝ))
    have hge : ((n + 1 : ℕ) : ℝ) ≤ p * ((n + shift : ℕ) : ℝ) + 1 := by
      cases n with
      | zero => simp only [zero_add, Nat.cast_one, le_add_iff_nonneg_left]; positivity
      | succ k => push_cast; nlinarith
    have hpow_le : (p * ((n + shift : ℕ) : ℝ) + 1) ^ (-α - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hn1 hge (by linarith)
    have hexp : ((n + 1 : ℕ) : ℝ) ^ G * ((n + 1 : ℕ) : ℝ) ^ (-α - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) := by
      rw [← Real.rpow_add hn1]; congr 1; ring
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p *
            ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ (p * ((n + shift : ℕ) : ℝ))
        ≤ ((n + 1 : ℕ) : ℝ) ^ G * w n ^ p * (betaUpperConst α * ((n + 1 : ℕ) : ℝ) ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left (hup.trans (mul_le_mul_of_nonneg_left hpow_le
            (betaUpperConst_pos hα).le))
            (mul_nonneg (Real.rpow_nonneg hn1.le _) (Real.rpow_nonneg (hw n) _))
      _ = betaUpperConst α * (((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p) := by
          rw [← hexp]; ring
  have hbound :
      ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p f r) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (c₀ * (α + 1)⁻¹) + ENNReal.ofReal (betaUpperConst α *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p)) := by
    have hmeas_c0 : Measurable (fun r : ℝ ↦ ENNReal.ofReal (c₀ * (2 * r * (1 - r ^ 2) ^ α))) := by
      fun_prop
    calc ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Complex.DiskHardySpace.radialMean p f r)
        ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal C₀ * (ENNReal.ofReal (c₀ * (2 * r * (1 - r ^ 2) ^ α)) +
              ∑' n : ℕ, ENNReal.ofReal (term n r)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hle_r)
      _ = ENNReal.ofReal C₀ *
            ((∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₀ * (2 * r * (1 - r ^ 2) ^ α))) +
              ∑' n : ℕ, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (term n r)) := by
          rw [lintegral_const_mul' (ENNReal.ofReal C₀) _ ENNReal.ofReal_ne_top,
            lintegral_add_left' hmeas_c0.aemeasurable,
            MeasureTheory.lintegral_tsum fun n ↦ (hmeas_term n).aemeasurable]
      _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (c₀ * (α + 1)⁻¹) +
            ∑' n : ℕ, ENNReal.ofReal (betaUpperConst α *
              (((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (tsum_le_tsum hterm_int_le)) bot_le
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_radialWeight hα).const_mul c₀)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ mul_nonneg hc₀
              (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))),
            integral_const_mul, setIntegral_Ioo_radialWeight hα]
      _ = ENNReal.ofReal C₀ * (ENNReal.ofReal (c₀ * (α + 1)⁻¹) +
            ENNReal.ofReal (betaUpperConst α *
              ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (G - α - 1) * w n ^ p)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (betaUpperConst_pos hα).le
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hw n) _)))
            (hw_sum.mul_left (betaUpperConst α)), tsum_mul_left]
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))

/-- **Remark 6.1(3) (repaired exponent)**: explicit-exponent monotone Taylor coefficient
characterization for `DiskWeightedBergmanSpace p α` ($1 < p < \infty$, $-1 < \alpha$), with true
repaired exponent $G = p - 3 - \alpha$. -/
theorem mem_diskWeightedBergman_iff_summable_of_antitone (p α : ℝ) (hp : 1 < p) (hα : -1 < α)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) :
    (∃ g : DiskWeightedBergmanSpace p α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 3 - α) * a (n + 1) ^ p) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (-1 < α) := ⟨hα⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ha_sum ↦ ?_⟩
  · have hfg : ∀ z ∈ ball (0 : ℂ) 1, g z = powerSeriesFun a z := fun z hz ↦
      (hg z hz).unique (hasSum_powerSeriesFun ha_nn ha_anti hz)
    refine (summable_rpow_of_radialWeight_lower (G := p - 2) hp0 hα 1 (fun n ↦ ha_nn (n + 1))
      (g := g) (M := ‖g‖ ^ p)
      (C₀ := (2 * Real.pi) * (p / (p - 1)) ^ p * ((4 * Real.pi) ^ p * (4 / Real.pi)))
      (by positivity) g.integrable_norm_rpow g.norm_rpow_eq_integral.symm.le
      fun hr0 hr1 K ↦ ?_).congr fun n ↦ by congr 2; ring
    rw [circleAverage_norm_rpow_eq_radialMean_of_eqOn hr0.le hr1 hfg]
    exact powerSeriesFun_radialMean_lower hp ha_nn ha_anti hr0.le hr1 K
  · let f := powerSeriesFun a
    have hf_diff := (differentiableOn_powerSeriesFun ha_nn ha_anti).1
    have hf_memLp := memLp_weightedDiskAreaMeasure_of_radialMean_upper (G := p - 2) hp hα 1
      (fun n ↦ ha_nn (n + 1)) (ha_sum.congr fun n ↦ by congr 2; ring) hf_diff
      (C₀ := (1 + Real.pi) ^ p * (1 + 2 * Real.pi⁻¹ * (2 * p) ^ p * max 1 ((2 : ℝ) ^ (p - 2))))
      (c₀ := a 0 ^ p) (by positivity) (Real.rpow_nonneg (ha_nn 0) _)
      (fun {r} hr0 hr1 ↦ by
        have h := (summable_rpow_mul_antitone_mul_pow hp0 (p - 2) (fun n ↦ ha_nn (n + 1))
          (fun _ _ hmn ↦ ha_anti (Nat.add_le_add_right hmn 1)) hr0.le hr1).mul_left (r ^ p)
        refine h.congr fun n ↦ ?_
        have h1 : (a (n + 1) * r ^ (n + 1)) ^ p = r ^ p * (a (n + 1) * r ^ n) ^ p := by
          rw [pow_succ', mul_left_comm, Real.mul_rpow hr0.le
            (mul_nonneg (ha_nn _) (pow_nonneg hr0.le n))]
        rw [h1]; ring)
      (fun hr0 hr1 ↦ powerSeriesFun_radialMean_upper hp ha_nn ha_anti hr0.le hr1)
    let g := Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f hf_diff hf_memLp
    refine ⟨g, fun z hz ↦ ?_⟩
    rw [Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
      p α f hf_diff hf_memLp hz]
    exact hasSum_powerSeriesFun ha_nn ha_anti hz

/-- **Remark 6.1(3) (repaired exponent)**: Property $(\star)$ (`HasMonotoneTaylorProperty`) on
`DiskWeightedBergmanSpace p α` for all $1 < p < \infty$ and $-1 < \alpha < p - 2$, with true
exponent $G = p - 3 - \alpha$. -/
theorem hasMonotoneTaylorProperty_diskWeightedBergman (p α : ℝ) (hp : 1 < p) [Fact (-1 < α)]
    (hα : α < p - 2) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    HasMonotoneTaylorProperty (DiskWeightedBergmanSpace p α) p := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  exact ⟨⟨p - 3 - α, by linarith, fun _ ha_nn ha_anti ↦
    mem_diskWeightedBergman_iff_summable_of_antitone p α hp Fact.out ha_nn ha_anti⟩⟩

/-- Corollary of Proposition 6.2 for `DiskWeightedBergmanSpace p α`
($1 < p < \infty$, $-1 < \alpha < p - 2$). -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedBergman (p α : ℝ) (hp : 1 < p)
    [Fact (-1 < α)] (hα : α < p - 2) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : have : Fact (1 ≤ p) := ⟨hp.le⟩
      IsBoundedDiskHilbertTypeOp (DiskWeightedBergmanSpace p α) lam) : 1 ≤ lam := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have : HasMonotoneTaylorProperty (DiskWeightedBergmanSpace p α) p :=
    hasMonotoneTaylorProperty_diskWeightedBergman p α hp hα
  exact one_le_of_isBoundedDiskHilbertTypeOp (zero_lt_one.trans hp) hlam hbdd


end Papers.arxiv_2205_05210
