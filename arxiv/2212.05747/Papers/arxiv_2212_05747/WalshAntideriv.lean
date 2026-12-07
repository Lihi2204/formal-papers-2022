module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.WalshKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Walsh Antiderivatives and Dyadic Cell Integrals

Binary bit decomposition (`topBit1`, `topRem`, `secondBit1`, `secondRem`), piecewise-linear
Walsh antiderivatives `walshAntideriv`, tent-function cell integrals, and the integration-by-parts
formula `rho1D_eq_six_mul_integral` supporting Lemma 10 (`main.tex:352–363`, `arXiv:2212.05747v1`).

## Main declarations

- `Papers.arxiv_2212_05747.topBit1`, `topRem`, `secondBit1`, `secondRem`: top two 1-indexed
  binary bit positions and remainders.
- `walshAntideriv`, `tentFun`, `rho1D_eq_six_mul_integral`, `integral_walshAntideriv_eq`,
  `integral_walsh2_mul_walshAntideriv`: piecewise-linear Walsh antiderivatives and exact dyadic
  cell integrals.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 3, lines 342--363, Lemma 10): `topBit1`, `topRem`,
  `secondBit1`, `secondRem`, `walshAntideriv`, `rho1D_eq_six_mul_integral`.

-/

public section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 4. Exact Closed Form for $\rho(k, l)$ and Counterexamples -/

/-- One-indexed position $a_1$ of the most significant binary digit of $k$ (`0` for `k = 0`). -/
@[expose] def topBit1 (k : ℕ) : ℕ := QMC.digitLen 2 k

theorem topBit1_def (k : ℕ) : topBit1 k = QMC.digitLen 2 k := by rfl

/-- Remainder $k' = k - 2^{a_1 - 1}$ after removing the leading binary digit of $k$. -/
@[expose] def topRem (k : ℕ) : ℕ := k - 2 ^ (QMC.digitLen 2 k - 1)

theorem topRem_def (k : ℕ) : topRem k = k - 2 ^ (QMC.digitLen 2 k - 1) := by rfl

/-- One-indexed position $a_2$ of the second highest binary digit of $k$ (`0` if $v \le 1$). -/
@[expose] def secondBit1 (k : ℕ) : ℕ := QMC.digitLen 2 (topRem k)

theorem secondBit1_def (k : ℕ) : secondBit1 k = QMC.digitLen 2 (topRem k) := by rfl

/-- Remainder $k'' = k' - 2^{a_2 - 1}$ after removing the two highest binary digits of $k$. -/
@[expose] def secondRem (k : ℕ) : ℕ := topRem k - 2 ^ (QMC.digitLen 2 (topRem k) - 1)

theorem secondRem_def (k : ℕ) :
    secondRem k = topRem k - 2 ^ (QMC.digitLen 2 (topRem k) - 1) := by rfl

@[simp, grind =] lemma topBit1_zero : topBit1 0 = 0 := by simp [topBit1]
@[simp, grind =] lemma topRem_zero : topRem 0 = 0 := by simp [topRem]
@[simp, grind =] lemma secondBit1_zero : secondBit1 0 = 0 := by simp [secondBit1]
@[simp, grind =] lemma secondRem_zero : secondRem 0 = 0 := by simp [secondRem]

lemma topBit1_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ topBit1 k := by
  have hk0 : k ≠ 0 := by omega
  simp [topBit1_def, QMC.digitLen_def, hk0]

lemma pow_topBit1_sub_one_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ (topBit1 k - 1) ≤ k := by
  have hk0 : k ≠ 0 := by omega
  have h : topBit1 k - 1 = Nat.log 2 k := by simp [topBit1_def, QMC.digitLen_def, hk0]
  rw [h]
  exact Nat.pow_log_le_self 2 hk0

lemma lt_pow_topBit1 (k : ℕ) : k < 2 ^ topBit1 k :=
  QMC.lt_pow_digitLen (by norm_num)

lemma topRem_lt {k : ℕ} (hk : 1 ≤ k) : topRem k < 2 ^ (topBit1 k - 1) := by
  have h1 := lt_pow_topBit1 k
  have h2 := pow_topBit1_sub_one_le hk
  have hpos := topBit1_pos hk
  have hpow : 2 ^ topBit1 k = 2 * 2 ^ (topBit1 k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  rw [topRem_def, ← topBit1_def]
  omega

lemma topRem_add_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (topBit1 k - 1) + topRem k = k := by
  rw [topRem_def, ← topBit1_def]
  exact Nat.add_sub_of_le (pow_topBit1_sub_one_le hk)

lemma secondBit1_lt_topBit1 {k : ℕ} (hk : 1 ≤ k) : secondBit1 k < topBit1 k := by
  have hle : secondBit1 k ≤ topBit1 k - 1 := QMC.digitLen_le_of_lt_pow (topRem_lt hk)
  have hpos := topBit1_pos hk
  omega

lemma secondRem_lt {k : ℕ} (hkr : 0 < topRem k) :
    secondRem k < 2 ^ (secondBit1 k - 1) := by
  simpa [secondRem_def, secondBit1_def, topBit1_def, topRem_def] using topRem_lt hkr

/-- Antiderivative $\int_0^x \mathrm{wal}_k(t)\,dt$ of the $k$-th base-2 Walsh function. -/
noncomputable def walshAntideriv (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, walsh2 k t

private lemma intervalIntegrable_walsh2_of_mem {k : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (walsh2 k) volume a b :=
  (intervalIntegrable_walsh2 k).mono_set
    (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma aestronglyMeasurable_walshAntideriv_Icc (k : ℕ) :
    AEStronglyMeasurable (walshAntideriv k) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (walshAntideriv k) (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq, walshAntideriv, walshAntideriv,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_walsh2_of_mem ⟨le_rfl, zero_le_one⟩ hy)
        (intervalIntegrable_walsh2_of_mem ⟨le_rfl, zero_le_one⟩ hx),
      ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := 1)
      (f := walsh2 k) fun t _ ↦ by rw [Real.norm_eq_abs, walsh2_abs_eq_one]
    rw [one_mul, ← Real.dist_eq] at hbd
    exact hbd.trans_lt hxy
  exact hcont.aestronglyMeasurable measurableSet_Icc

private lemma abs_walshAntideriv_le_one {k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |walshAntideriv k x| ≤ 1 := by
  rw [walshAntideriv, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x) (C := 1)
    (f := walsh2 k) fun t _ ↦ by rw [Real.norm_eq_abs, walsh2_abs_eq_one]
  rw [one_mul, sub_zero, abs_of_nonneg hx.1] at hbd
  exact hbd.trans hx.2

private lemma walshAntideriv_one {k : ℕ} (hk : 1 ≤ k) : walshAntideriv k 1 = 0 := by
  have h := walsh2_orthonormal k 0
  simp only [walsh2_zero, mul_one, show k ≠ 0 by omega, ↓reduceIte] at h
  exact h

private lemma walshAntideriv_eq_neg_integral_to_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    walshAntideriv k x = -(∫ t in x..1, walsh2 k t) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := 1)
    (intervalIntegrable_walsh2_of_mem (k := k) ⟨le_rfl, zero_le_one⟩ hx)
    (intervalIntegrable_walsh2_of_mem (k := k) hx ⟨zero_le_one, le_rfl⟩)
  change walshAntideriv k x + ∫ t in x..1, walsh2 k t = walshAntideriv k 1 at hadd
  rw [walshAntideriv_one hk] at hadd
  linarith

private lemma ae_prod_Icc_mem :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬p.1 ∈ Set.Icc (0 : ℝ) 1} =
        (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by ext p; simp
    rw [hset, Measure.prod_prod]
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬p.2 ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := by ext p; simp
    rw [hset, Measure.prod_prod]
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
  exact h1.and h2

private lemma setIntegral_Icc_walsh2_mul_antideriv {u : ℝ → ℝ} {l : ℕ}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hu_b : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ C)
    (hl : 1 ≤ l) :
    ∫ y in Set.Icc (0 : ℝ) 1, walsh2 l y * (∫ x in Set.Icc 0 y, u x) =
      -(∫ x in Set.Icc (0 : ℝ) 1, u x * walshAntideriv l x) := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  rcases hu_b with ⟨C, hC⟩
  let F : ℝ → ℝ → ℝ := fun x y ↦ if x ≤ y then u x * walsh2 l y else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hu_fst : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1) (μ.prod μ) :=
      hu_m.comp_measurePreserving measurePreserving_fst
    have hw_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ walsh2 l p.2) (μ.prod μ) :=
      (aestronglyMeasurable_walsh2_Icc l).comp_measurePreserving measurePreserving_snd
    exact ((hu_fst.mul hw_snd).indicator hset).congr (Filter.Eventually.of_forall fun p ↦ by
      by_cases hp : p.1 ≤ p.2 <;> simp [F, Function.uncurry, Set.indicator, hp])
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine Integrable.of_bound hF_meas (max C 0) ?_
    filter_upwards [ae_prod_Icc_mem] with p hp
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs]
    split_ifs with hp12
    · rw [abs_mul, walsh2_abs_eq_one, mul_one]
      exact (hC p.1 hp.1).trans (le_max_left C 0)
    · rw [abs_zero]; exact le_max_right C 0
  have hswap := integral_integral_swap hF_int
  have hLHS : (∫ y, ∫ x, F x y ∂μ ∂μ) =
      ∫ y in Set.Icc (0 : ℝ) 1, walsh2 l y * (∫ x in Set.Icc 0 y, u x) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy0 : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = Set.Icc 0 y := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hy.2⟩, h3⟩⟩
    have hEq : ∫ x in Set.Icc (0 : ℝ) 1, F x y =
        ∫ x in Set.Icc (0 : ℝ) 1, (Set.Iic y).indicator (fun x ↦ u x * walsh2 l y) x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      by_cases hxy : x ≤ y <;> simp [F, hxy]
    rw [hEq, setIntegral_indicator (measurableSet_Iic (a := y)), hy0]
    simp_rw [mul_comm (u _) (walsh2 l y)]
    rw [integral_const_mul]
  have hRHS : (∫ x, ∫ y, F x y ∂μ ∂μ) =
      -(∫ x in Set.Icc (0 : ℝ) 1, u x * walshAntideriv l x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hx1 : Set.Icc (0 : ℝ) 1 ∩ Set.Ici x = Set.Icc x 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans h1, h2⟩, h1⟩⟩
    have hEq : ∫ y in Set.Icc (0 : ℝ) 1, F x y =
        ∫ y in Set.Icc (0 : ℝ) 1, (Set.Ici x).indicator (fun y ↦ u x * walsh2 l y) y := by
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      by_cases hxy : x ≤ y <;> simp [F, hxy]
    rw [hEq, setIntegral_indicator (measurableSet_Ici (a := x)), hx1, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2,
      walshAntideriv_eq_neg_integral_to_one hl hx]
    ring
  rw [← hLHS, ← hRHS, hswap]

private lemma integral_Icc_kernel_left_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, kernel1D t y * walsh2 k t =
      -(6 * (∫ x in Set.Icc 0 y, walshAntideriv k x)) +
        (3 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) -
        (6 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) +
        (6 * y * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) := by
  have h1 : ∫ t in Set.Icc (0 : ℝ) 1, walsh2 k t * t =
      -(∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x) := by
    have hs := setIntegral_Icc_walsh2_mul_antideriv (u := fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const ⟨1, fun _ _ ↦ by norm_num⟩ hk
    have hL : Set.EqOn (fun t ↦ walsh2 k t * ∫ _ in Set.Icc 0 t, (1 : ℝ))
        (fun t ↦ walsh2 k t * t) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by simp [ht.1]
    rw [setIntegral_congr_fun measurableSet_Icc hL] at hs
    simpa only [one_mul] using hs
  have h2 : ∫ t in Set.Icc (0 : ℝ) 1, walsh2 k t * t ^ 2 =
      -(2 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) := by
    have hs := setIntegral_Icc_walsh2_mul_antideriv (u := fun x ↦ 2 * x)
      (continuous_const.mul continuous_id).aestronglyMeasurable
      ⟨2, fun x hx ↦ by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hx.1]; linarith [hx.2]⟩ hk
    have hL : Set.EqOn (fun t ↦ walsh2 k t * ∫ x in Set.Icc 0 t, 2 * x)
        (fun t ↦ walsh2 k t * t ^ 2) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      have hder : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := fun x _ ↦ by
        simpa using (hasDerivAt_pow 2 x)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.mul continuous_id).intervalIntegrable 0 t)]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hL] at hs
    have hR : ∫ x in Set.Icc (0 : ℝ) 1, (2 * x) * walshAntideriv k x =
        2 * ∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x := by
      simp_rw [mul_assoc]; exact integral_const_mul 2 _
    rw [hR] at hs; exact hs
  have h3 : ∫ t in Set.Icc (0 : ℝ) 1, walsh2 k t * min t y =
      -(∫ x in Set.Icc 0 y, walshAntideriv k x) := by
    classical
    let u : ℝ → ℝ := fun x ↦ if x ≤ y then 1 else 0
    have hu_ind : u = (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ≤ y <;> simp [u, hx]
    have hu_m : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [hu_ind]; exact aestronglyMeasurable_const.indicator measurableSet_Iic
    have hs := setIntegral_Icc_walsh2_mul_antideriv (u := u) hu_m
      ⟨1, fun x _ ↦ by dsimp [u]; split_ifs <;> norm_num⟩ hk
    have hL : Set.EqOn (fun t ↦ walsh2 k t * ∫ x in Set.Icc 0 t, u x)
        (fun t ↦ walsh2 k t * min t y) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      have hset : Set.Icc 0 t ∩ Set.Iic y = Set.Icc 0 (min t y) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]
        tauto
      rw [hu_ind, setIntegral_indicator measurableSet_Iic, hset]
      simp [le_min ht.1 hy.1]
    have hR : ∫ x in Set.Icc (0 : ℝ) 1, u x * walshAntideriv k x =
        ∫ x in Set.Icc 0 y, walshAntideriv k x := by
      have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = Set.Icc 0 y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hy.2⟩, h3⟩⟩
      rw [show (fun x ↦ u x * walshAntideriv k x) =
          (Set.Iic y).indicator (walshAntideriv k) by
          ext x; by_cases hx : x ≤ y <;> simp [u, hx],
        setIntegral_indicator measurableSet_Iic, hset]
    rw [setIntegral_congr_fun measurableSet_Icc hL, hR] at hs
    exact hs
  have hker : Set.EqOn (fun t ↦ kernel1D t y * walsh2 k t)
      (fun t ↦ (3 / 2 - 3 * y + 3 * y ^ 2) * walsh2 k t +
        (-3 - 6 * y) * (walsh2 k t * t) + 3 * (walsh2 k t * t ^ 2) +
        6 * (walsh2 k t * min t y)) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [kernel1D_eq ht hy]
    rcases le_total t y with hty | hyt
    · rw [abs_of_nonpos (sub_nonpos.mpr hty), min_eq_left hty]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyt), min_eq_right hyt]; ring
  have hi0 : IntegrableOn (fun t ↦ (3 / 2 - 3 * y + 3 * y ^ 2) * walsh2 k t)
      (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) (aestronglyMeasurable_walsh2_Icc k) 1
      (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, walsh2_abs_eq_one])).const_mul _
  have hi1 : IntegrableOn (fun t ↦ (-3 - 6 * y) * (walsh2 k t * t))
      (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) ((aestronglyMeasurable_walsh2_Icc k).mul
      continuous_id.aestronglyMeasurable) 1 (ae_restrict_of_forall_mem measurableSet_Icc
        fun t ht ↦ by
          change |walsh2 k t * t| ≤ 1
          rw [abs_mul, walsh2_abs_eq_one, one_mul, abs_of_nonneg ht.1]; exact ht.2)).const_mul _
  have hi2 : IntegrableOn (fun t ↦ 3 * (walsh2 k t * t ^ 2)) (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) ((aestronglyMeasurable_walsh2_Icc k).mul
      (continuous_id.pow 2).aestronglyMeasurable) 1 (ae_restrict_of_forall_mem measurableSet_Icc
        fun t ht ↦ by
          change |walsh2 k t * t ^ 2| ≤ 1
          rw [abs_mul, walsh2_abs_eq_one, one_mul, abs_of_nonneg (sq_nonneg t)]
          nlinarith [ht.1, ht.2])).const_mul _
  have hi3 : IntegrableOn (fun t ↦ 6 * (walsh2 k t * min t y)) (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) ((aestronglyMeasurable_walsh2_Icc k).mul
      (continuous_id.min continuous_const).aestronglyMeasurable) 1
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        change |walsh2 k t * min t y| ≤ 1
        rw [abs_mul, walsh2_abs_eq_one, one_mul, abs_of_nonneg (le_min ht.1 hy.1)]
        exact (min_le_left t y).trans ht.2)).const_mul _
  have hsplit : ∫ t in Set.Icc (0 : ℝ) 1,
      ((3 / 2 - 3 * y + 3 * y ^ 2) * walsh2 k t + (-3 - 6 * y) * (walsh2 k t * t) +
        3 * (walsh2 k t * t ^ 2) + 6 * (walsh2 k t * min t y)) =
      (∫ t in Set.Icc (0 : ℝ) 1, (3 / 2 - 3 * y + 3 * y ^ 2) * walsh2 k t) +
      (∫ t in Set.Icc (0 : ℝ) 1, (-3 - 6 * y) * (walsh2 k t * t)) +
      (∫ t in Set.Icc (0 : ℝ) 1, 3 * (walsh2 k t * t ^ 2)) +
      (∫ t in Set.Icc (0 : ℝ) 1, 6 * (walsh2 k t * min t y)) := by
    have s1 := integral_add hi0 hi1
    have s2 := integral_add (hi0.add hi1) hi2
    have s3 := integral_add ((hi0.add hi1).add hi2) hi3
    simp only [Pi.add_apply] at s1 s2 s3
    rw [s3, s2, s1]
  have hw0 : ∫ t in Set.Icc (0 : ℝ) 1, walsh2 k t = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact walshAntideriv_one hk
  rw [setIntegral_congr_fun measurableSet_Icc hker, hsplit,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hw0, mul_zero, zero_add, h1, h2, h3]
  ring

lemma rho1D_eq_six_mul_integral {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    rho1D k l = 6 * ((∫ x in (0 : ℝ)..1, walshAntideriv k x * walshAntideriv l x) -
      (∫ x in (0 : ℝ)..1, walshAntideriv k x) * (∫ x in (0 : ℝ)..1, walshAntideriv l x)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hswap_xy : rho1D k l =
      ∫ y in Set.Icc (0 : ℝ) 1,
        walsh2 l y * ∫ x in Set.Icc (0 : ℝ) 1, kernel1D x y * walsh2 k x := by
    rw [rho1D_def, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hinner : Set.EqOn
        (fun x ↦ ∫ y in (0 : ℝ)..1, kernel1D x y * walsh2 k x * walsh2 l y)
        (fun x ↦ ∫ y in Set.Icc (0 : ℝ) 1, kernel1D x y * walsh2 k x * walsh2 l y)
        (Set.Icc (0 : ℝ) 1) := fun x _ ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Icc hinner]
    let H : ℝ → ℝ → ℝ := fun x y ↦ kernel1D x y * walsh2 k x * walsh2 l y
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) := by
      have hc : Continuous fun p : ℝ × ℝ ↦ 3 * (1 / 2 - |p.1 - p.2| + (p.1 - p.2) ^ 2) := by
        fun_prop
      have hEq : (fun p : ℝ × ℝ ↦
          (3 * (1 / 2 - |p.1 - p.2| + (p.1 - p.2) ^ 2)) * walsh2 k p.1 * walsh2 l p.2) =ᵐ[μ.prod μ]
          Function.uncurry H := by
        filter_upwards [ae_prod_Icc_mem] with p hp
        simp only [Function.uncurry, H, kernel1D_eq hp.1 hp.2]
      exact ((hc.aestronglyMeasurable.mul
        ((aestronglyMeasurable_walsh2_Icc k).comp_measurePreserving measurePreserving_fst)).mul
        ((aestronglyMeasurable_walsh2_Icc l).comp_measurePreserving
          measurePreserving_snd)).congr hEq
    have hH_int : Integrable (Function.uncurry H) (μ.prod μ) := by
      refine Integrable.of_bound hH_meas 2 ?_
      filter_upwards [ae_prod_Icc_mem] with p hp
      rw [Real.norm_eq_abs]
      simp only [Function.uncurry, H, abs_mul, walsh2_abs_eq_one, mul_one, kernel1D_eq hp.1 hp.2]
      have h1 : |p.1 - p.2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hsq : (p.1 - p.2) ^ 2 = |p.1 - p.2| ^ 2 := (sq_abs _).symm
      have h0 : 0 ≤ 1 / 2 - |p.1 - p.2| + (p.1 - p.2) ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg (|p.1 - p.2| - 1 / 2)]
      have h2 : 1 / 2 - |p.1 - p.2| + (p.1 - p.2) ^ 2 ≤ 1 / 2 := by
        rw [hsq]; nlinarith [abs_nonneg (p.1 - p.2)]
      rw [abs_of_nonneg h0, show |(3 : ℝ)| = 3 by norm_num]
      linarith
    have hswap := integral_integral_swap hH_int
    change ∫ x, ∫ y, H x y ∂μ ∂μ = _
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    simp_rw [H, mul_comm (kernel1D _ y * walsh2 k _) (walsh2 l y)]
    rw [integral_const_mul]
  rw [hswap_xy]
  have hcongr : Set.EqOn
      (fun y ↦ walsh2 l y * ∫ x in Set.Icc (0 : ℝ) 1, kernel1D x y * walsh2 k x)
      (fun y ↦ -(6 : ℝ) * (walsh2 l y * ∫ x in Set.Icc 0 y, walshAntideriv k x) +
        (3 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x) -
          6 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) * walsh2 l y +
        (6 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) * (walsh2 l y * y))
      (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
    dsimp only
    rw [integral_Icc_kernel_left_eq hk hy]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  have hiA : IntegrableOn (fun y ↦ -(6 : ℝ) * (walsh2 l y * ∫ x in Set.Icc 0 y, walshAntideriv k x))
      (Set.Icc (0 : ℝ) 1) volume := by
    have hW_int : Integrable (Function.uncurry
        (fun x y : ℝ ↦ if x ≤ y then walshAntideriv k x else 0)) (μ.prod μ) := by
      have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        (isClosed_le continuous_fst continuous_snd).measurableSet
      have hm : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then walshAntideriv k p.1 else 0) (μ.prod μ) :=
        (((aestronglyMeasurable_walshAntideriv_Icc k).comp_measurePreserving
          measurePreserving_fst).indicator hS).congr
          (Filter.Eventually.of_forall fun p ↦ by
            by_cases hp : p.1 ≤ p.2 <;> simp [Set.indicator, hp])
      refine Integrable.of_bound hm 1 ?_
      filter_upwards [ae_prod_Icc_mem] with p hp
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs]; split_ifs
      · exact abs_walshAntideriv_le_one hp.1
      · simp
    have hm_y : AEStronglyMeasurable (fun y ↦ ∫ x in Set.Icc 0 y, walshAntideriv k x)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have hEq : Set.EqOn (fun y ↦ ∫ x in Set.Icc 0 y, walshAntideriv k x)
          (fun y ↦ ∫ x, (if x ≤ y then walshAntideriv k x else 0) ∂μ) (Set.Icc (0 : ℝ) 1) :=
        fun y hy ↦ by
          have hy0 : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = Set.Icc 0 y := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hy.2⟩, h3⟩⟩
          dsimp only
          rw [← hy0, ← setIntegral_indicator (measurableSet_Iic (a := y))]
          refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
          by_cases hxy : x ≤ y <;> simp [hxy]
      exact (hW_int.integral_prod_right.aestronglyMeasurable).congr
        ((ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun y hy ↦ (hEq hy).symm))
    refine (IntegrableOn.of_bound (by simp)
      ((aestronglyMeasurable_walsh2_Icc l).mul hm_y) 1 ?_).const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change |walsh2 l y * ∫ x in Set.Icc 0 y, walshAntideriv k x| ≤ 1
    rw [abs_mul, walsh2_abs_eq_one, one_mul]
    calc |∫ x in Set.Icc 0 y, walshAntideriv k x|
        ≤ ∫ x in Set.Icc 0 y, 1 := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le
            (IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
              aestronglyMeasurable_const 1 (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by
                simp))
            (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact abs_walshAntideriv_le_one ⟨hx.1, hx.2.trans hy.2⟩)
      _ ≤ 1 := by simp [hy.1, hy.2]
  have hiB : IntegrableOn (fun y ↦
      (3 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x) -
        6 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) * walsh2 l y)
      (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) (aestronglyMeasurable_walsh2_Icc l) 1
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, walsh2_abs_eq_one])).const_mul _
  have hiC : IntegrableOn (fun y ↦
      (6 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) * (walsh2 l y * y))
      (Set.Icc (0 : ℝ) 1) volume :=
    (IntegrableOn.of_bound (by simp) ((aestronglyMeasurable_walsh2_Icc l).mul
      continuous_id.aestronglyMeasurable) 1 (ae_restrict_of_forall_mem measurableSet_Icc
        fun y hy ↦ by
          change |walsh2 l y * y| ≤ 1
          rw [abs_mul, walsh2_abs_eq_one, one_mul, abs_of_nonneg hy.1]
          exact hy.2)).const_mul _
  have hsplit_int :
      ∫ y in Set.Icc (0 : ℝ) 1,
        (-(6 : ℝ) * (walsh2 l y * ∫ x in Set.Icc 0 y, walshAntideriv k x) +
          (3 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x) -
            6 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) * walsh2 l y +
          (6 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) * (walsh2 l y * y)) =
        (∫ y in Set.Icc (0 : ℝ) 1,
          -(6 : ℝ) * (walsh2 l y * ∫ x in Set.Icc 0 y, walshAntideriv k x)) +
        (∫ y in Set.Icc (0 : ℝ) 1,
          (3 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x) -
            6 * (∫ x in Set.Icc (0 : ℝ) 1, x * walshAntideriv k x)) * walsh2 l y) +
        (∫ y in Set.Icc (0 : ℝ) 1,
          (6 * (∫ x in Set.Icc (0 : ℝ) 1, walshAntideriv k x)) * (walsh2 l y * y)) := by
    have h1 := integral_add hiA hiB
    have h2 := integral_add (hiA.add hiB) hiC
    simp only [Pi.add_apply] at h1 h2
    rw [h2, h1]
  rw [hsplit_int, integral_const_mul, integral_const_mul, integral_const_mul]
  have hw_l0 : ∫ y in Set.Icc (0 : ℝ) 1, walsh2 l y = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact walshAntideriv_one hl
  have h1_swap := setIntegral_Icc_walsh2_mul_antideriv
    (aestronglyMeasurable_walshAntideriv_Icc k) ⟨1, fun x hx ↦ abs_walshAntideriv_le_one hx⟩ hl
  have h2_eq : ∫ y in Set.Icc (0 : ℝ) 1, walsh2 l y * y =
      ∫ y in Set.Icc (0 : ℝ) 1, walsh2 l y * ∫ _ in Set.Icc 0 y, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    simp [hy.1]
  have h2_swap := setIntegral_Icc_walsh2_mul_antideriv (u := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const ⟨1, fun _ _ ↦ by norm_num⟩ hl
  rw [← h2_eq] at h2_swap
  rw [hw_l0, mul_zero, add_zero, h1_swap, h2_swap]
  simp only [one_mul, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  ring

/-- Unit tent function $\min(u, 1 - u)$ modeling normalized Walsh antiderivatives on $[0, 1]$. -/
def tentFun (u : ℝ) : ℝ := min u (1 - u)

theorem tentFun_def (u : ℝ) : tentFun u = min u (1 - u) := by rfl

private lemma walsh2_topBit_split {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    walsh2 k t = walsh2 (2 ^ (topBit1 k - 1)) t * walsh2 (topRem k) t := by
  have hk_eq : 1 * 2 ^ (topBit1 k - 1) + topRem k = k := by
    rw [one_mul]; exact topRem_add_pow hk
  have h := QMC.walsh_mul_top_digit (b := 2) (κ := 1) (d := topBit1 k - 1) (k' := topRem k)
    (by norm_num) (topRem_lt hk) t
  rw [hk_eq, one_mul, walsh_two_eq_ofReal, walsh_two_eq_ofReal, walsh_two_eq_ofReal,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_inj.mp h

private lemma walsh2_pow2_cell_left (d c : ℕ) {t : ℝ}
    (ht0 : (c : ℝ) / (2 : ℝ) ^ d ≤ t)
    (ht1 : t < ((c : ℝ) + 1 / 2) / (2 : ℝ) ^ d) :
    walsh2 (2 ^ d) t = 1 := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [div_le_iff₀ h2d] at ht0
  rw [lt_div_iff₀ h2d] at ht1
  have hc0 : (((c * 2 + 0 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)) ≤ t := by
    rw [div_le_iff₀ (by positivity)]; push_cast; rw [pow_succ]; linarith
  have hc1 : t < (((c * 2 + 0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)) := by
    rw [lt_div_iff₀ (by positivity)]; push_cast; rw [pow_succ]; linarith
  have h := QMC.walsh_single_digit_cell (b := 2) (κ := 1) (d := d) (c := c) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) hc0 hc1
  rw [one_mul, mul_zero, pow_zero, walsh_two_eq_ofReal] at h
  exact Complex.ofReal_inj.mp (by simpa using h)

private lemma walsh2_pow2_cell_right (d c : ℕ) {t : ℝ}
    (ht0 : ((c : ℝ) + 1 / 2) / (2 : ℝ) ^ d ≤ t)
    (ht1 : t < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :
    walsh2 (2 ^ d) t = -1 := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [div_le_iff₀ h2d] at ht0
  rw [lt_div_iff₀ h2d] at ht1
  have hc0 : (((c * 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)) ≤ t := by
    rw [div_le_iff₀ (by positivity)]; push_cast; rw [pow_succ]; linarith
  have hc1 : t < (((c * 2 + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)) := by
    rw [lt_div_iff₀ (by positivity)]; push_cast; push_cast at ht1; rw [pow_succ]; linarith
  have h := QMC.walsh_single_digit_cell (b := 2) (κ := 1) (d := d) (c := c) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) hc0 hc1
  rw [one_mul, mul_one, pow_one, walshRoot_two, walsh_two_eq_ofReal] at h
  exact Complex.ofReal_inj.mp (by simpa using h)

lemma ae_ne_real (b : ℝ) : ∀ᵐ t : ℝ, t ≠ b := ae_iff.mpr (by simp)

private lemma intervalIntegral_congr_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {c : ℝ}
    (hc : ∀ t, a ≤ t → t < b → f t = c) :
    ∫ t in a..b, f t = c * (b - a) := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc a b → f t = c := by
    filter_upwards [ae_ne_real b] with t htb htmem
    rw [Set.uIoc_of_le hab] at htmem
    exact hc t htmem.1.le (lt_of_le_of_ne htmem.2 htb)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

private lemma dyadic_cell_endpoints {d c : ℕ} (hc : c < 2 ^ d) :
    let M : ℝ := (2 : ℝ) ^ d
    let a : ℝ := (c : ℝ) / M
    let m : ℝ := ((c : ℝ) + 1 / 2) / M
    let b : ℝ := ((c + 1 : ℕ) : ℝ) / M
    0 < M ∧ 0 ≤ a ∧ b ≤ 1 ∧ a ≤ m ∧ m ≤ b ∧
      a ∈ Set.Icc (0 : ℝ) 1 ∧ m ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 := by
  intro M a m b
  have hM : 0 < M := by positivity
  have ha0 : (0 : ℝ) ≤ a := div_nonneg (Nat.cast_nonneg c) hM.le
  have hb1 : b ≤ 1 := by rw [div_le_one hM]; dsimp [M]; exact_mod_cast Nat.succ_le_of_lt hc
  have ham : a ≤ m := div_le_div_of_nonneg_right (by linarith) hM.le
  have hmb : m ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hM.le
  exact ⟨hM, ha0, hb1, ham, hmb, ⟨ha0, ham.trans (hmb.trans hb1)⟩,
    ⟨ha0.trans ham, hmb.trans hb1⟩, ⟨ha0.trans (ham.trans hmb), hb1⟩⟩

private lemma intervalIntegral_walsh2_cell_zero {k : ℕ} (hk : 1 ≤ k) {c : ℕ}
    (hc : c < 2 ^ (topBit1 k - 1)) :
    ∫ t in ((c : ℝ) / (2 : ℝ) ^ (topBit1 k - 1))..
        (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (topBit1 k - 1)), walsh2 k t = 0 := by
  set d := topBit1 k - 1
  set M : ℝ := (2 : ℝ) ^ d
  set a : ℝ := (c : ℝ) / M
  set m : ℝ := ((c : ℝ) + 1 / 2) / M
  set b : ℝ := ((c + 1 : ℕ) : ℝ) / M
  obtain ⟨hM, _, _, ham, hmb, ha_mem, hm_mem, hb_mem⟩ := dyadic_cell_endpoints hc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_walsh2_of_mem ha_mem hm_mem)
    (intervalIntegrable_walsh2_of_mem hm_mem hb_mem)]
  have hL : ∫ t in a..m, walsh2 k t = walsh2 (topRem k) a * (m - a) :=
    intervalIntegral_congr_Ico ham fun t ht0 ht1 ↦ by
      rw [walsh2_topBit_split hk, walsh2_pow2_cell_left d c ht0 ht1, one_mul]
      exact walsh2_const_on_cell (topRem_lt hk)
        ⟨ht0, ht1.trans (div_lt_div_of_pos_right (by push_cast; linarith) hM)⟩
        ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
  have hR : ∫ t in m..b, walsh2 k t = -walsh2 (topRem k) a * (b - m) :=
    intervalIntegral_congr_Ico hmb fun t ht0 ht1 ↦ by
      rw [walsh2_topBit_split hk, walsh2_pow2_cell_right d c ht0 ht1]
      have hkc := walsh2_const_on_cell (topRem_lt hk)
        ⟨ham.trans ht0, ht1⟩ ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
      rw [hkc]; ring
  rw [hL, hR]; dsimp [a, m, b]; push_cast; ring

lemma walshAntideriv_cell_start {k : ℕ} (hk : 1 ≤ k) (c : ℕ)
    (hc : c ≤ 2 ^ (topBit1 k - 1)) :
    walshAntideriv k ((c : ℝ) / (2 : ℝ) ^ (topBit1 k - 1)) = 0 := by
  induction c with
  | zero => simp [walshAntideriv]
  | succ c ih =>
    have hc' : c < 2 ^ (topBit1 k - 1) := hc
    have hM : (0 : ℝ) < (2 : ℝ) ^ (topBit1 k - 1) := by positivity
    have hmem (n : ℕ) (hn : n ≤ 2 ^ (topBit1 k - 1)) :
        ((n : ℝ) / (2 : ℝ) ^ (topBit1 k - 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg n) hM.le,
        (div_le_one hM).2 (by exact_mod_cast hn)⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_walsh2_of_mem (k := k) ⟨le_rfl, zero_le_one⟩ (hmem c hc'.le))
      (intervalIntegrable_walsh2_of_mem (k := k) (hmem c hc'.le) (hmem (c + 1) hc))
    change walshAntideriv k ((c : ℝ) / _) + ∫ t in ((c : ℝ) / _).._, walsh2 k t =
      walshAntideriv k (((c + 1 : ℕ) : ℝ) / _) at hadd
    rw [← hadd, ih hc'.le, zero_add]
    exact intervalIntegral_walsh2_cell_zero hk hc'

lemma walshAntideriv_cell {k : ℕ} (hk : 1 ≤ k) {c : ℕ} (hc : c < 2 ^ (topBit1 k - 1))
    {x : ℝ} (hx0 : (c : ℝ) / (2 : ℝ) ^ (topBit1 k - 1) ≤ x)
    (hx1 : x ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (topBit1 k - 1)) :
    walshAntideriv k x =
      walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ (topBit1 k - 1)) *
        (1 / (2 : ℝ) ^ (topBit1 k - 1)) * tentFun ((2 : ℝ) ^ (topBit1 k - 1) * x - c) := by
  set d := topBit1 k - 1
  set M : ℝ := (2 : ℝ) ^ d
  set a : ℝ := (c : ℝ) / M
  set m : ℝ := ((c : ℝ) + 1 / 2) / M
  set b : ℝ := ((c + 1 : ℕ) : ℝ) / M
  obtain ⟨hM, ha0, hb1, ham, _, ha_mem, hm_mem, _⟩ := dyadic_cell_endpoints hc
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hx0, hx1.trans hb1⟩
  have hstart : walshAntideriv k x = ∫ t in a..x, walsh2 k t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_walsh2_of_mem (k := k) ⟨le_rfl, zero_le_one⟩ ha_mem)
      (intervalIntegrable_walsh2_of_mem (k := k) ha_mem hx_mem)
    change walshAntideriv k a + ∫ t in a..x, walsh2 k t = walshAntideriv k x at hadd
    have hc_le : c ≤ 2 ^ (topBit1 k - 1) := le_of_lt hc
    rw [← hadd, walshAntideriv_cell_start hk c hc_le, zero_add]
  rw [hstart]
  by_cases hxm : M * x - c ≤ 1 / 2
  · have hxm' : x ≤ m := by rw [le_div_iff₀ hM]; linarith
    have hL : ∫ t in a..x, walsh2 k t = walsh2 (topRem k) a * (x - a) :=
      intervalIntegral_congr_Ico hx0 fun t ht0 ht1 ↦ by
        have htm : t < m := ht1.trans_le hxm'
        rw [walsh2_topBit_split hk, walsh2_pow2_cell_left d c ht0 htm, one_mul]
        exact walsh2_const_on_cell (topRem_lt hk)
          ⟨ht0, htm.trans (div_lt_div_of_pos_right (by push_cast; linarith) hM)⟩
          ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
    rw [hL, tentFun, min_eq_left (by linarith)]
    dsimp [a, M]; field_simp
  · have hmx : m ≤ x := by push Not at hxm; rw [div_le_iff₀ hM]; linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_walsh2_of_mem (k := k) ha_mem hm_mem)
      (intervalIntegrable_walsh2_of_mem (k := k) hm_mem hx_mem)
    rw [← hadd]
    have hL : ∫ t in a..m, walsh2 k t = walsh2 (topRem k) a * (m - a) :=
      intervalIntegral_congr_Ico ham fun t ht0 ht1 ↦ by
        rw [walsh2_topBit_split hk, walsh2_pow2_cell_left d c ht0 ht1, one_mul]
        exact walsh2_const_on_cell (topRem_lt hk)
          ⟨ht0, ht1.trans (div_lt_div_of_pos_right (by push_cast; linarith) hM)⟩
          ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
    have hR : ∫ t in m..x, walsh2 k t = -walsh2 (topRem k) a * (x - m) :=
      intervalIntegral_congr_Ico hmx fun t ht0 ht1 ↦ by
        have htb : t < b := ht1.trans_le hx1
        rw [walsh2_topBit_split hk, walsh2_pow2_cell_right d c ht0 htb]
        have hkc := walsh2_const_on_cell (topRem_lt hk)
          ⟨ham.trans ht0, htb⟩ ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
        rw [hkc]; ring
    rw [hL, hR, tentFun, min_eq_right (by linarith)]
    dsimp [a, m, M]; field_simp; ring

lemma integral_adjacent_cells (d : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x =
      ∑ c ∈ Finset.range (2 ^ d),
        ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d), f x := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ d)
    (a := fun i ↦ (i : ℝ) / (2 : ℝ) ^ d) (f := f) (μ := volume) fun i hi ↦ by
      refine hf.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;> rw [Set.uIcc_of_le zero_le_one]
      · refine ⟨div_nonneg (Nat.cast_nonneg i) (by positivity), ?_⟩
        rw [div_le_one (by positivity)]; exact_mod_cast hi.le
      · refine ⟨div_nonneg (Nat.cast_nonneg (i + 1)) (by positivity), ?_⟩
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hi
  simpa using hsum.symm

lemma sum_walsh2_mul_eq_integral (d m₁ m₂ : ℕ) (hm₁ : m₁ < 2 ^ d) (hm₂ : m₂ < 2 ^ d) :
    (1 / (2 : ℝ) ^ d) * ∑ c ∈ Finset.range (2 ^ d),
        walsh2 m₁ ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 m₂ ((c : ℝ) / (2 : ℝ) ^ d) =
      if m₁ = m₂ then 1 else 0 := by
  have hi : IntervalIntegrable (fun x ↦ walsh2 m₁ x * walsh2 m₂ x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact IntegrableOn.of_bound (by simp)
      ((aestronglyMeasurable_walsh2_Icc m₁).mul (aestronglyMeasurable_walsh2_Icc m₂)) 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, walsh2_abs_eq_one, walsh2_abs_eq_one, mul_one])
  rw [← walsh2_orthonormal m₁ m₂, integral_adjacent_cells d hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hM : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hle : (c : ℝ) / (2 : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
    gcongr; exact_mod_cast Nat.le_succ c
  have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) →
      walsh2 m₁ x * walsh2 m₂ x =
        walsh2 m₁ ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 m₂ ((c : ℝ) / (2 : ℝ) ^ d) := by
    filter_upwards [ae_ne_real (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d)] with x hxb hx
    rw [Set.uIoc_of_le hle] at hx
    have hmem : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
      ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩
    have hc0 : (c : ℝ) / (2 : ℝ) ^ d ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
      ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
    rw [walsh2_const_on_cell hm₁ hmem hc0, walsh2_const_on_cell hm₂ hmem hc0]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  push_cast; field_simp; ring

private lemma intervalIntegrable_tent_poly (d c : ℕ) (α β a0 b0 : ℝ) :
    IntervalIntegrable
      (fun x ↦ (α * ((2 : ℝ) ^ d * x - c) + β) * tentFun ((2 : ℝ) ^ d * x - c))
      volume a0 b0 := by
  have hcont : Continuous
      (fun x ↦ (α * ((2 : ℝ) ^ d * x - c) + β) * tentFun ((2 : ℝ) ^ d * x - c)) := by
    unfold tentFun; fun_prop
  exact hcont.intervalIntegrable a0 b0

private lemma hasDerivAt_mul_sub (M C x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ M * t - C) M x := by
  convert ((hasDerivAt_id x).const_mul M).sub_const C using 1 <;> simp

private lemma tentFun_eq_left_half {M : ℝ} (hM : 0 < M) (c : ℕ) {x : ℝ}
    (hx : x ∈ Set.uIcc ((c : ℝ) / M) (((c : ℝ) + 1 / 2) / M)) :
    tentFun (M * x - c) = M * x - c := by
  rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by linarith) hM.le)] at hx
  have hu : M * x - c ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hx.2 hM.le
    change M * x ≤ M * (((c : ℝ) + 1 / 2) / M) at this
    field_simp at this; linarith
  rw [tentFun, min_eq_left (by linarith)]

private lemma tentFun_eq_right_half {M : ℝ} (hM : 0 < M) (c : ℕ) {x : ℝ}
    (hx : x ∈ Set.uIcc (((c : ℝ) + 1 / 2) / M) (((c + 1 : ℕ) : ℝ) / M)) :
    tentFun (M * x - c) = 1 - (M * x - c) := by
  rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) hM.le)] at hx
  have hu : 1 / 2 ≤ M * x - c := by
    have := mul_le_mul_of_nonneg_left hx.1 hM.le
    change M * (((c : ℝ) + 1 / 2) / M) ≤ M * x at this
    field_simp at this; linarith
  rw [tentFun, min_eq_right (by linarith)]

lemma integral_tent_poly_cell (d c : ℕ) (α β : ℝ) :
    ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d),
      (α * ((2 : ℝ) ^ d * x - c) + β) * tentFun ((2 : ℝ) ^ d * x - c) =
      (α / 8 + β / 4) / (2 : ℝ) ^ d := by
  set M : ℝ := (2 : ℝ) ^ d
  set a : ℝ := (c : ℝ) / M
  set m : ℝ := ((c : ℝ) + 1 / 2) / M
  set b : ℝ := ((c + 1 : ℕ) : ℝ) / M
  have hM : 0 < M := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tent_poly d c α β a m)
    (intervalIntegrable_tent_poly d c α β m b)]
  have hL_eq : Set.EqOn
      (fun x ↦ (α * (M * x - c) + β) * tentFun (M * x - c))
      (fun x ↦ α * (M * x - c) ^ 2 + β * (M * x - c)) (Set.uIcc a m) := fun x hx ↦ by
    dsimp only; rw [tentFun_eq_left_half hM c hx]; ring
  have hR_eq : Set.EqOn
      (fun x ↦ (α * (M * x - c) + β) * tentFun (M * x - c))
      (fun x ↦ (α * (M * x - c) + β) * (1 - (M * x - c))) (Set.uIcc m b) := fun x hx ↦ by
    dsimp only; rw [tentFun_eq_right_half hM c hx]
  have hdL : ∀ x ∈ Set.uIcc a m,
      HasDerivAt (fun x ↦ ((α / 3) * (M * x - c) ^ 3 + (β / 2) * (M * x - c) ^ 2) / M)
        (α * (M * x - c) ^ 2 + β * (M * x - c)) x := fun x _ ↦ by
    have hu := hasDerivAt_mul_sub M (c : ℝ) x
    have hd := (((hu.pow 3).const_mul (α / 3)).add ((hu.pow 2).const_mul (β / 2))).div_const M
    convert hd using 1; field_simp; ring
  have hdR : ∀ x ∈ Set.uIcc m b,
      HasDerivAt (fun x ↦ (-(α / 3) * (M * x - c) ^ 3 +
          ((α - β) / 2) * (M * x - c) ^ 2 + β * (M * x - c)) / M)
        ((α * (M * x - c) + β) * (1 - (M * x - c))) x := fun x _ ↦ by
    have hu := hasDerivAt_mul_sub M (c : ℝ) x
    have hd := ((((hu.pow 3).const_mul (-(α / 3))).add
      ((hu.pow 2).const_mul ((α - β) / 2))).add (hu.const_mul β)).div_const M
    convert hd using 1; field_simp; ring
  rw [intervalIntegral.integral_congr hL_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      (Continuous.intervalIntegrable (by fun_prop) a m),
    intervalIntegral.integral_congr hR_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      (Continuous.intervalIntegrable (by fun_prop) m b)]
  have hMa : M * a - c = 0 := by dsimp [a]; field_simp; ring
  have hMm : M * m - c = 1 / 2 := by dsimp [m]; field_simp; ring
  have hMb : M * b - c = 1 := by dsimp [b]; field_simp; push_cast; ring
  simp only [hMa, hMm, hMb]; ring

lemma integral_tent_sq_cell (d c : ℕ) :
    ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d),
      (tentFun ((2 : ℝ) ^ d * x - c)) ^ 2 = 1 / (12 * (2 : ℝ) ^ d) := by
  set M : ℝ := (2 : ℝ) ^ d
  set a : ℝ := (c : ℝ) / M
  set m : ℝ := ((c : ℝ) + 1 / 2) / M
  set b : ℝ := ((c + 1 : ℕ) : ℝ) / M
  have hM : 0 < M := by positivity
  have hcont : Continuous (fun x ↦ (tentFun (M * x - c)) ^ 2) := by unfold tentFun; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m b)]
  have hL_eq : Set.EqOn (fun x ↦ (tentFun (M * x - c)) ^ 2)
      (fun x ↦ (M * x - c) ^ 2) (Set.uIcc a m) := fun x hx ↦ by
    dsimp only; rw [tentFun_eq_left_half hM c hx]
  have hR_eq : Set.EqOn (fun x ↦ (tentFun (M * x - c)) ^ 2)
      (fun x ↦ (1 - (M * x - c)) ^ 2) (Set.uIcc m b) := fun x hx ↦ by
    dsimp only; rw [tentFun_eq_right_half hM c hx]
  have hdL : ∀ x ∈ Set.uIcc a m,
      HasDerivAt (fun x ↦ ((M * x - c) ^ 3 / 3) / M) ((M * x - c) ^ 2) x := fun x _ ↦ by
    have hu := hasDerivAt_mul_sub M (c : ℝ) x
    convert ((hu.pow 3).div_const 3).div_const M using 1; field_simp; ring
  have hdR : ∀ x ∈ Set.uIcc m b,
      HasDerivAt (fun x ↦ (-((1 - (M * x - c)) ^ 3 / 3)) / M) ((1 - (M * x - c)) ^ 2) x :=
    fun x _ ↦ by
      have hu : HasDerivAt (fun t : ℝ ↦ 1 - (M * t - (c : ℝ))) (-M) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_mul_sub M (c : ℝ) x) using 1
        simp
      convert (((hu.pow 3).div_const 3).neg).div_const M using 1; field_simp; ring
  rw [intervalIntegral.integral_congr hL_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      (Continuous.intervalIntegrable (by fun_prop) a m),
    intervalIntegral.integral_congr hR_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      (Continuous.intervalIntegrable (by fun_prop) m b)]
  have hMa : M * a - c = 0 := by dsimp [a]; field_simp; ring
  have hMm : M * m - c = 1 / 2 := by dsimp [m]; field_simp; ring
  have hMb : M * b - c = 1 := by dsimp [b]; field_simp; push_cast; ring
  simp only [hMa, hMm, hMb]; ring

private lemma integral_walsh_mul_tent_cell {d c : ℕ} (hc : c < 2 ^ d) :
    ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d),
      walsh2 (2 ^ d) x * tentFun ((2 : ℝ) ^ d * x - c) = 0 := by
  set M : ℝ := (2 : ℝ) ^ d
  set a : ℝ := (c : ℝ) / M
  set m : ℝ := ((c : ℝ) + 1 / 2) / M
  set b : ℝ := ((c + 1 : ℕ) : ℝ) / M
  obtain ⟨hM, _, _, ham, hmb, ha_mem, hm_mem, hb_mem⟩ := dyadic_cell_endpoints hc
  have hM' : M ≠ 0 := by positivity
  have hcont : Continuous (fun x ↦ tentFun (M * x - c)) := by unfold tentFun; fun_prop
  have hi (x0 x1 : ℝ) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun x ↦ walsh2 (2 ^ d) x * tentFun (M * x - c)) volume x0 x1 :=
    (intervalIntegrable_walsh2_of_mem hx0 hx1).mul_continuousOn hcont.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi a m ha_mem hm_mem) (hi m b hm_mem hb_mem)]
  have hL_ae : ∀ᵐ x : ℝ, x ∈ Set.uIoc a m →
      walsh2 (2 ^ d) x * tentFun (M * x - c) = M * x - c := by
    filter_upwards [ae_ne_real m] with x hxm hx
    rw [Set.uIoc_of_le ham] at hx
    have hxm' : x < m := lt_of_le_of_ne hx.2 hxm
    have hu : x ∈ Set.uIcc a m := Set.uIcc_of_le ham ▸ ⟨hx.1.le, hx.2⟩
    rw [walsh2_pow2_cell_left d c hx.1.le hxm', one_mul, tentFun_eq_left_half hM c hu]
  have hR_ae : ∀ᵐ x : ℝ, x ∈ Set.uIoc m b →
      walsh2 (2 ^ d) x * tentFun (M * x - c) = -(1 - (M * x - c)) := by
    filter_upwards [ae_ne_real b] with x hxb hx
    rw [Set.uIoc_of_le hmb] at hx
    have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
    have hu : x ∈ Set.uIcc m b := Set.uIcc_of_le hmb ▸ ⟨hx.1.le, hx.2⟩
    rw [walsh2_pow2_cell_right d c hx.1.le hxb', tentFun_eq_right_half hM c hu]; ring
  have hdL : ∀ x ∈ Set.uIcc a m,
      HasDerivAt (fun x ↦ ((M * x - c) ^ 2 / 2) / M) (M * x - c) x := fun x _ ↦ by
    have hu := hasDerivAt_mul_sub M (c : ℝ) x
    convert ((hu.pow 2).div_const 2).div_const M using 1; field_simp [hM']; ring
  have hdR : ∀ x ∈ Set.uIcc m b,
      HasDerivAt (fun x ↦ ((1 - (M * x - c)) ^ 2 / 2) / M) (-(1 - (M * x - c))) x := fun x _ ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ 1 - (M * t - (c : ℝ))) (-M) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_mul_sub M (c : ℝ) x) using 1
      simp
    convert ((hu.pow 2).div_const 2).div_const M using 1; field_simp [hM']; ring
  rw [intervalIntegral.integral_congr_ae hL_ae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      (Continuous.intervalIntegrable (by fun_prop) a m),
    intervalIntegral.integral_congr_ae hR_ae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      (Continuous.intervalIntegrable (by fun_prop) m b)]
  have hMa : M * a - c = 0 := by dsimp [a]; field_simp [hM']; ring
  have hMm : M * m - c = 1 / 2 := by dsimp [m]; field_simp [hM']; ring
  have hMb : M * b - c = 1 := by dsimp [b]; field_simp [hM']; push_cast; ring
  simp only [hMa, hMm, hMb]; ring

lemma continuousOn_walshAntideriv_Icc (k : ℕ) :
    ContinuousOn (walshAntideriv k) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq, walshAntideriv, walshAntideriv,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_walsh2_of_mem ⟨le_rfl, zero_le_one⟩ hy)
      (intervalIntegrable_walsh2_of_mem ⟨le_rfl, zero_le_one⟩ hx),
    ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := 1)
    (f := walsh2 k) fun t _ ↦ by rw [Real.norm_eq_abs, walsh2_abs_eq_one]
  rw [one_mul, ← Real.dist_eq] at hbd
  exact hbd.trans_lt hxy

lemma intervalIntegrable_walsh2_mul_walshAntideriv (m l : ℕ) :
    IntervalIntegrable (fun x ↦ walsh2 m x * walshAntideriv l x) volume 0 1 :=
  (intervalIntegrable_walsh2 m).mul_continuousOn
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ continuousOn_walshAntideriv_Icc l)

lemma integral_walshAntideriv_eq {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, walshAntideriv k x =
      if topRem k = 0 then 1 / (2 : ℝ) ^ (topBit1 k + 1) else 0 := by
  set d := topBit1 k - 1
  have hi : IntervalIntegrable (walshAntideriv k) volume 0 1 :=
    (continuousOn_walshAntideriv_Icc k).intervalIntegrable_of_Icc zero_le_one
  rw [integral_adjacent_cells d hi]
  have hcell : ∀ c ∈ Finset.range (2 ^ d),
      ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d), walshAntideriv k x =
        walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 0 ((c : ℝ) / (2 : ℝ) ^ d) *
          (1 / (4 * ((2 : ℝ) ^ d) ^ 2)) := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hcongr : Set.EqOn (walshAntideriv k)
        (fun x ↦ walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) * (1 / (2 : ℝ) ^ d) *
          tentFun ((2 : ℝ) ^ d * x - c))
        (Set.uIcc ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d)) := fun x hx ↦ by
      have hle : (c : ℝ) / (2 : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
        gcongr; exact_mod_cast Nat.le_succ c
      rw [Set.uIcc_of_le hle] at hx
      exact walshAntideriv_cell hk hc hx.1 hx.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have ht := integral_tent_poly_cell d c 0 1
    simp only [zero_mul, zero_add, one_mul] at ht
    rw [ht, walsh2_zero]; ring
  rw [Finset.sum_congr rfl hcell, ← Finset.sum_mul]
  have hs := sum_walsh2_mul_eq_integral d (topRem k) 0 (topRem_lt hk) (pow_pos (by norm_num) d)
  have hpow : (4 : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ (topBit1 k + 1) := by
    have hd1 : topBit1 k + 1 = d + 2 := by have := topBit1_pos hk; omega
    rw [hd1, pow_add]; norm_num; ring
  calc (∑ c ∈ Finset.range (2 ^ d),
          walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 0 ((c : ℝ) / (2 : ℝ) ^ d)) *
          (1 / (4 * ((2 : ℝ) ^ d) ^ 2))
      = ((1 / (2 : ℝ) ^ d) * ∑ c ∈ Finset.range (2 ^ d),
          walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 0 ((c : ℝ) / (2 : ℝ) ^ d)) *
          (1 / (4 * (2 : ℝ) ^ d)) := by field_simp
    _ = (if topRem k = 0 then 1 else 0) * (1 / (2 : ℝ) ^ (topBit1 k + 1)) := by rw [hs, hpow]
    _ = if topRem k = 0 then 1 / (2 : ℝ) ^ (topBit1 k + 1) else 0 := by split_ifs <;> ring

lemma integral_walsh2_mul_walshAntideriv (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∫ x in (0 : ℝ)..1, walsh2 m x * walshAntideriv l x =
      if m = 0 then
        if topRem l = 0 then 1 / (2 : ℝ) ^ (topBit1 l + 1) else 0
      else if topBit1 m < topBit1 l then
        if m = topRem l then 1 / (2 : ℝ) ^ (topBit1 l + 1) else 0
      else if topBit1 m = topBit1 l then 0
      else
        if l = topRem m then -(1 / (2 : ℝ) ^ (topBit1 m + 1)) else 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simpa [walsh2_zero] using integral_walshAntideriv_eq hl
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  rcases lt_trichotomy (topBit1 m) (topBit1 l) with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    set d := topBit1 l - 1
    have hmd : m < 2 ^ d :=
      (lt_pow_topBit1 m).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [integral_adjacent_cells d (intervalIntegrable_walsh2_mul_walshAntideriv m l)]
    have hcell : ∀ c ∈ Finset.range (2 ^ d),
        ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d),
          walsh2 m x * walshAntideriv l x =
          walsh2 m ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d) *
            (1 / (4 * ((2 : ℝ) ^ d) ^ 2)) := by
      intro c hc
      rw [Finset.mem_range] at hc
      have hM : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hle : (c : ℝ) / (2 : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
        gcongr; exact_mod_cast Nat.le_succ c
      have hae : ∀ᵐ x : ℝ,
          x ∈ Set.uIoc ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) →
          walsh2 m x * walshAntideriv l x =
            (walsh2 m ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d) *
              (1 / (2 : ℝ) ^ d)) * tentFun ((2 : ℝ) ^ d * x - c) := by
        filter_upwards [ae_ne_real (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d)] with x hxb hx
        rw [Set.uIoc_of_le hle] at hx
        have hmem : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
          ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩
        have hc0 : (c : ℝ) / (2 : ℝ) ^ d ∈
            Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
          ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
        rw [walsh2_const_on_cell hmd hmem hc0, walshAntideriv_cell hl hc hx.1.le hx.2]; ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
      have ht := integral_tent_poly_cell d c 0 1
      simp only [zero_mul, zero_add, one_mul] at ht
      rw [ht]; ring
    rw [Finset.sum_congr rfl hcell, ← Finset.sum_mul]
    have hs := sum_walsh2_mul_eq_integral d m (topRem l) hmd (topRem_lt hl)
    have hpow : (4 : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ (topBit1 l + 1) := by
      have hd1 : topBit1 l + 1 = d + 2 := by have := topBit1_pos hl; omega
      rw [hd1, pow_add]; norm_num; ring
    calc (∑ c ∈ Finset.range (2 ^ d),
            walsh2 m ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d)) *
            (1 / (4 * ((2 : ℝ) ^ d) ^ 2))
        = ((1 / (2 : ℝ) ^ d) * ∑ c ∈ Finset.range (2 ^ d),
            walsh2 m ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d)) *
            (1 / (4 * (2 : ℝ) ^ d)) := by field_simp
      _ = (if m = topRem l then 1 else 0) * (1 / (2 : ℝ) ^ (topBit1 l + 1)) := by rw [hs, hpow]
      _ = if m = topRem l then 1 / (2 : ℝ) ^ (topBit1 l + 1) else 0 := by split_ifs <;> ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    set d := topBit1 l - 1
    have hd_eq : topBit1 m - 1 = d := by omega
    rw [integral_adjacent_cells d (intervalIntegrable_walsh2_mul_walshAntideriv m l)]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_range] at hc
    have hM : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hle : (c : ℝ) / (2 : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
      gcongr; exact_mod_cast Nat.le_succ c
    have hae : ∀ᵐ x : ℝ,
        x ∈ Set.uIoc ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) →
        walsh2 m x * walshAntideriv l x =
          (walsh2 (topRem m) ((c : ℝ) / (2 : ℝ) ^ d) *
            walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d) * (1 / (2 : ℝ) ^ d)) *
            (walsh2 (2 ^ d) x * tentFun ((2 : ℝ) ^ d * x - c)) := by
      filter_upwards [ae_ne_real (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d)] with x hxb hx
      rw [Set.uIoc_of_le hle] at hx
      have hmem : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
        ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩
      have hc0 : (c : ℝ) / (2 : ℝ) ^ d ∈
          Set.Ico ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) :=
        ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hM⟩
      have hmr : topRem m < 2 ^ d := hd_eq ▸ topRem_lt hm1
      rw [walsh2_topBit_split hm1, hd_eq, walsh2_const_on_cell hmr hmem hc0,
        walshAntideriv_cell hl hc hx.1.le hx.2]; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      integral_walsh_mul_tent_cell hc, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hswap := setIntegral_Icc_walsh2_mul_antideriv (u := walsh2 l)
      (aestronglyMeasurable_walsh2_Icc l) ⟨1, fun x _ ↦ by rw [walsh2_abs_eq_one]⟩ hm1
    have hL : ∫ y in Set.Icc (0 : ℝ) 1, walsh2 m y * ∫ x in Set.Icc 0 y, walsh2 l x =
        ∫ x in (0 : ℝ)..1, walsh2 m x * walshAntideriv l x := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      rw [walshAntideriv, intervalIntegral.integral_of_le hy.1,
        ← integral_Icc_eq_integral_Ioc]
    have hR : ∫ x in Set.Icc (0 : ℝ) 1, walsh2 l x * walshAntideriv m x =
        ∫ x in (0 : ℝ)..1, walsh2 l x * walshAntideriv m x := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [hL, hR] at hswap
    have hrec := integral_walsh2_mul_walshAntideriv l hm1
    have hl0 : l ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)] at hrec
    rw [hswap, hrec]
    split_ifs <;> ring

end Papers.arxiv_2212_05747
