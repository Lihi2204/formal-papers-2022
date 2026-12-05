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

public import Papers.arxiv_2203_01989.ErrataCounterexamples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case-2 Refutation of Weighted Theorem 2 (`the05`)

This module completes the Case-2 counterexample showing that the weighted generalization
Theorem 2 (, `main.tex:1938–1951`) of `arXiv:2203.01989` is false as stated
whenever `β₁, β₂ > 0`. Using the `1D` singular profile `f₀ ∈ H_{1; 2, 2}^{(t, t)}` from
`ErrataCounterexamples` with `p = 1`, `β₁ = 2`, `β₂ = 2`, `ω(t) = t`, `v(t) = t^(1/4)`, and
`r = q = 2`:

* Every approximation error `evenApproxErr f₀ m 2 n 2` remains in `H_{1; 2, 2}^{(v, v)}`
  (so `weightedHolderNorm` uses a finite, non-totalized `sSup`),
* By 1D Fejér kernel reduction, `|doubleFourierDelayedMean f₀ m (2m) n (2n) (x, y)| ≤ 224 √m`,
* Testing the fixed shift `(π, 1)` near `x = π` yields
  `‖evenApproxErr f₀ m 2 m 2‖_{1; 2, 2}^{(v, v)} ≥ c * m^(-1/2)`, contradicting Theorem 2's
  claimed `O(m^(-3/4))` rate.

## Main declarations

* `the05_counterexample_witness`: explicit existential witness proving membership of `f₀` and all
  approximation errors `evenApproxErr f₀ m 2 n 2` together with the `m^(-1/2)` lower bound and
  failure of the `O((π/m)^(3/4) + (π/n)^(3/4))` estimate.
* `not_the05_weighted_pos`, `not_the05_weighted`: literal refutations of weighted Theorem 2
  under all standing hypotheses.
* `the05_counterexample_nonvacuous`: non-vacuity of the standing hypotheses of Theorem 2 on `f₀`.

## Source correspondence

Corresponds to Section 5 (Theorem 2, , `main.tex:1938–1951`) of
`arXiv:2203.01989`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem 2 is refuted for positive
weights `β₁, β₂ > 0` due to the non-translation-invariance of `weightedLpNorm2D`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Regularity of `evenApproxErr f₀` in `H_{1; 2, 2}^{(v₀, v₀)}` -/

private def ω₀ : ModulusOfContinuity :=
  ModulusOfContinuity.pow 1 zero_lt_one le_rfl

private def v₀ : ModulusOfContinuity :=
  ModulusOfContinuity.pow (1 / 4 : ℝ) (by norm_num) (by norm_num)

private lemma monotoneOn_ω₀_div_v₀ :
    MonotoneOn (fun t ↦ ω₀ t / v₀ t) (Ioc 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  dsimp only
  have hr : ∀ {t : ℝ}, 0 < t → ω₀ t / v₀ t = t ^ (3 / 4 : ℝ) := fun {t} ht ↦ by
    simp only [ω₀, v₀, ModulusOfContinuity.pow_apply]
    rw [← Real.rpow_sub ht]; norm_num
  rw [hr ha.1, hr hb.1]
  exact Real.rpow_le_rpow ha.1.le hab (by norm_num)

private def IsLip2D (g : T2 → ℝ) : Prop :=
  ∃ L ≥ 0, ∀ (z : T2) (t₁ t₂ : ℝ), |shiftDiff2D t₁ t₂ g z| ≤ L * (|t₁| + |t₂|)

private lemma isLip2D_smul (c : ℝ) {g : T2 → ℝ} (hg : IsLip2D g) :
    IsLip2D (fun z ↦ c * g z) := by
  obtain ⟨L, hL0, hL⟩ := hg
  refine ⟨|c| * L, mul_nonneg (abs_nonneg _) hL0, fun z t₁ t₂ ↦ ?_⟩
  rw [shiftDiff2D_apply, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [shiftDiff2D_apply] using hL z t₁ t₂) (abs_nonneg _)

private lemma isLip2D_add {g₁ g₂ : T2 → ℝ} (h₁ : IsLip2D g₁) (h₂ : IsLip2D g₂) :
    IsLip2D (g₁ + g₂) := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂0, hL₂⟩ := h₂
  refine ⟨L₁ + L₂, add_nonneg hL₁0 hL₂0, fun z t₁ t₂ ↦ ?_⟩
  have heq : shiftDiff2D t₁ t₂ (g₁ + g₂) z =
      shiftDiff2D t₁ t₂ g₁ z + shiftDiff2D t₁ t₂ g₂ z := by
    simp [shiftDiff2D_apply]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith [hL₁ z t₁ t₂, hL₂ z t₁ t₂])

private lemma isLip2D_sub {g₁ g₂ : T2 → ℝ} (h₁ : IsLip2D g₁) (h₂ : IsLip2D g₂) :
    IsLip2D (g₁ - g₂) := by
  have heq : g₁ - g₂ = g₁ + (fun z ↦ (-1 : ℝ) * g₂ z) := by ext z; simp [sub_eq_add_neg]
  rw [heq]; exact isLip2D_add h₁ (isLip2D_smul (-1) h₂)

private lemma trig_prod_lip (u v : ℝ → ℝ)
    (hu1 : ∀ a, |u a| ≤ 1) (hv1 : ∀ a, |v a| ≤ 1)
    (huL : ∀ a b, |u a - u b| ≤ |a - b|) (hvL : ∀ a b, |v a - v b| ≤ |a - b|)
    (k l : ℕ) (x y t₁ t₂ : ℝ) :
    |u (k * (x + t₁)) * v (l * (y + t₂)) - u (k * x) * v (l * y)| ≤
      ((k : ℝ) + l) * (|t₁| + |t₂|) := by
  have h1 : |u (k * (x + t₁)) - u (k * x)| ≤ (k : ℝ) * |t₁| := by
    simpa [show (k : ℝ) * (x + t₁) - k * x = k * t₁ by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using huL (k * (x + t₁)) (k * x)
  have h2 : |v (l * (y + t₂)) - v (l * y)| ≤ (l : ℝ) * |t₂| := by
    simpa [show (l : ℝ) * (y + t₂) - l * y = l * t₂ by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)] using hvL (l * (y + t₂)) (l * y)
  have hsp : u (k * (x + t₁)) * v (l * (y + t₂)) - u (k * x) * v (l * y) =
      (u (k * (x + t₁)) - u (k * x)) * v (l * (y + t₂)) +
        u (k * x) * (v (l * (y + t₂)) - v (l * y)) := by ring
  rw [hsp]
  have hmul : |u (k * (x + t₁)) - u (k * x)| * |v (l * (y + t₂))| +
      |u (k * x)| * |v (l * (y + t₂)) - v (l * y)| ≤
      ((k : ℝ) * |t₁|) * 1 + 1 * ((l : ℝ) * |t₂|) :=
    add_le_add (mul_le_mul h1 (hv1 _) (abs_nonneg _) (by positivity))
      (mul_le_mul (hu1 _) h2 (abs_nonneg _) zero_le_one)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg t₁, abs_nonneg t₂, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]

private lemma isLip2D_doubleFourierPartialSum (f : T2 → ℝ) (m n : ℕ) :
    IsLip2D (doubleFourierPartialSum f m n) := by
  let c (k l : ℕ) : ℝ := |fourierLambda k l| * (|fourierCoeffA f k l| + |fourierCoeffB f k l| +
    |fourierCoeffC f k l| + |fourierCoeffD f k l|) * ((k : ℝ) + l)
  refine ⟨∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), c k l,
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ by dsimp [c]; positivity,
    fun z t₁ t₂ ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
  rw [shiftDiff2D_apply, ← mkT2_add, doubleFourierPartialSum_mkT2, doubleFourierPartialSum_mkT2,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  have hA := trig_prod_lip Real.cos Real.cos Real.abs_cos_le_one Real.abs_cos_le_one
    Real.abs_cos_sub_cos_le Real.abs_cos_sub_cos_le k l x y t₁ t₂
  have hB := trig_prod_lip Real.sin Real.cos Real.abs_sin_le_one Real.abs_cos_le_one
    Real.abs_sin_sub_sin_le Real.abs_cos_sub_cos_le k l x y t₁ t₂
  have hC := trig_prod_lip Real.cos Real.sin Real.abs_cos_le_one Real.abs_sin_le_one
    Real.abs_cos_sub_cos_le Real.abs_sin_sub_sin_le k l x y t₁ t₂
  have hD := trig_prod_lip Real.sin Real.sin Real.abs_sin_le_one Real.abs_sin_le_one
    Real.abs_sin_sub_sin_le Real.abs_sin_sub_sin_le k l x y t₁ t₂
  have hsub : ∀ A B C D a₁ b₁ c₁ d₁ a₀ b₀ c₀ d₀ : ℝ,
      (A * a₁ + B * b₁ + C * c₁ + D * d₁) - (A * a₀ + B * b₀ + C * c₀ + D * d₀) =
        A * (a₁ - a₀) + B * (b₁ - b₀) + C * (c₁ - c₀) + D * (d₁ - d₀) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  simp_rw [mul_assoc]
  rw [hsub]
  have h4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl)) le_rfl)
  have htri : |fourierCoeffA f k l * (Real.cos (k * (x + t₁)) * Real.cos (l * (y + t₂)) -
          Real.cos (k * x) * Real.cos (l * y)) +
        fourierCoeffB f k l * (Real.sin (k * (x + t₁)) * Real.cos (l * (y + t₂)) -
          Real.sin (k * x) * Real.cos (l * y)) +
        fourierCoeffC f k l * (Real.cos (k * (x + t₁)) * Real.sin (l * (y + t₂)) -
          Real.cos (k * x) * Real.sin (l * y)) +
        fourierCoeffD f k l * (Real.sin (k * (x + t₁)) * Real.sin (l * (y + t₂)) -
          Real.sin (k * x) * Real.sin (l * y))| ≤
      (|fourierCoeffA f k l| + |fourierCoeffB f k l| +
        |fourierCoeffC f k l| + |fourierCoeffD f k l|) * (((k : ℝ) + l) * (|t₁| + |t₂|)) := by
    refine (h4 _ _ _ _).trans ?_
    simp only [abs_mul]
    nlinarith [abs_nonneg (fourierCoeffA f k l), abs_nonneg (fourierCoeffB f k l),
      abs_nonneg (fourierCoeffC f k l), abs_nonneg (fourierCoeffD f k l)]
  exact (mul_le_mul_of_nonneg_left htri (abs_nonneg _)).trans_eq (by dsimp [c]; ring)

private lemma isLip2D_doubleFourierCesaroMean (f : T2 → ℝ) (m n : ℤ) :
    IsLip2D (doubleFourierCesaroMean f m n) := by
  by_cases hmn : 0 ≤ m ∧ 0 ≤ n
  · choose L hL0 hL using fun k l : ℕ ↦ isLip2D_doubleFourierPartialSum f k l
    let c : ℝ := 1 / (((m.toNat + 1 : ℕ) : ℝ) * ((n.toNat + 1 : ℕ) : ℝ))
    refine ⟨c * ∑ k ∈ Finset.range (m.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1), L k l,
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hL0 k l), fun z t₁ t₂ ↦ ?_⟩
    have hev : ∀ w, doubleFourierCesaroMean f m n w = c * ∑ k ∈ Finset.range (m.toNat + 1),
        ∑ l ∈ Finset.range (n.toNat + 1), doubleFourierPartialSum f k l w := fun w ↦ by
      simp [doubleFourierCesaroMean_def, seqCesaroMean_def, hmn, c]
    rw [shiftDiff2D_apply, hev, hev, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      ← Finset.sum_sub_distrib, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      simpa [shiftDiff2D_apply] using hL k l z t₁ t₂)
  · exact ⟨0, le_rfl, fun z t₁ t₂ ↦ by
      simp [shiftDiff2D_apply, doubleFourierCesaroMean_def, seqCesaroMean_def, hmn]⟩

private lemma isLip2D_doubleFourierDelayedMean (f : T2 → ℝ) (m k n l : ℕ) :
    IsLip2D (doubleFourierDelayedMean f m k n l) := by
  have heq : doubleFourierDelayedMean f m k n l =
      (fun z ↦ (1 + (m : ℝ) / k) * (1 + (n : ℝ) / l) *
        doubleFourierCesaroMean f (m + k - 1) (n + l - 1) z) -
      (fun z ↦ (1 + (m : ℝ) / k) * ((n : ℝ) / l) *
        doubleFourierCesaroMean f (m + k - 1) (n - 1) z) -
      (fun z ↦ ((m : ℝ) / k) * (1 + (n : ℝ) / l) *
        doubleFourierCesaroMean f (m - 1) (n + l - 1) z) +
      (fun z ↦ (((m : ℝ) * n) / ((k : ℝ) * l)) *
        doubleFourierCesaroMean f (m - 1) (n - 1) z) := by
    ext z; simp [doubleFourierDelayedMean_def, seqDelayedMean_def, doubleFourierCesaroMean_def]
  rw [heq]
  exact isLip2D_add (isLip2D_sub (isLip2D_sub
    (isLip2D_smul _ (isLip2D_doubleFourierCesaroMean f _ _))
    (isLip2D_smul _ (isLip2D_doubleFourierCesaroMean f _ _)))
    (isLip2D_smul _ (isLip2D_doubleFourierCesaroMean f _ _)))
    (isLip2D_smul _ (isLip2D_doubleFourierCesaroMean f _ _))

private lemma periodic_shift_abs_le (t : ℝ) :
    ∃ s : ℝ, (s : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) ∧
      |s| ≤ Real.pi ^ (3 / 4 : ℝ) * v₀ |t| := by
  let s : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t : AddCircle (2 * Real.pi))).1
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hs_mem : s ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [hpi] using
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t : AddCircle (2 * Real.pi))).2
  refine ⟨s, AddCircle.coe_equivIoc, ?_⟩
  rcases le_or_gt Real.pi |t| with hpi_le | ht_lt
  · have hpi_eq : Real.pi = Real.pi ^ (3 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    calc
      |s| ≤ Real.pi := abs_le.mpr ⟨hs_mem.1.le, hs_mem.2⟩
      _ = Real.pi ^ (3 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ) := hpi_eq
      _ ≤ Real.pi ^ (3 / 4 : ℝ) * v₀ |t| := by simp only [v₀, ModulusOfContinuity.pow_apply]; gcongr
  · have hmem : t ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      rw [hpi]; exact ⟨(abs_lt.mp ht_lt).1, (abs_lt.mp ht_lt).2.le⟩
    have hst : s = t := congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
    rw [hst]
    rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
    · simp [← h0, v₀]
    · have ht_eq : |t| = |t| ^ (3 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      simp only [v₀, ModulusOfContinuity.pow_apply]; nth_rw 1 [ht_eq]; gcongr

private lemma memLp_weight2D_mul_of_integrable {g : T2 → ℝ} (hg : Integrable g haarT2) :
    MemLp (fun z ↦ weight2D 2 2 z * g z) 1 haarT2 :=
  (memLp_one_iff_integrable.mpr hg).mono
    (continuous_weight2D_two.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (weight2D_nonneg 2 2 z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (weight2D_le_one (by norm_num) (by norm_num) z))

private lemma integrable_shiftDiff2D_of_integrable {g : T2 → ℝ} (hg : Integrable g haarT2)
    (s₁ s₂ : ℝ) : Integrable (shiftDiff2D s₁ s₂ g) haarT2 := by
  have heq : shiftDiff2D s₁ s₂ g = shift2D s₁ s₂ g - g := by
    ext z; simp [shiftDiff2D_apply, shift2D_apply]
  rw [heq, shift2D_def]
  exact (((measurePreserving_add_right haarT2 (mkT2 s₁ s₂)).integrable_comp_emb
    (MeasurableEquiv.addRight (mkT2 s₁ s₂)).measurableEmbedding).mpr hg).sub hg

private lemma integrable_evenApproxErr_f₀ (m n : ℕ) :
    Integrable (evenApproxErr f₀ m 2 n 2) haarT2 := by
  let D := doubleFourierDelayedMean f₀ m (2 * m) n (2 * n)
  have hDc : Continuous D := continuous_doubleFourierDelayedMean f₀ m (2 * m) n (2 * n)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  have hDi : Integrable D haarT2 := (integrable_const M).mono' hDc.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simpa using hM z (mem_univ z))
  have hev : evenApproxErr f₀ m 2 n 2 = D - f₀ := funext (evenApproxErr_def f₀ m 2 n 2)
  exact hev ▸ hDi.sub integrable_f₀

private lemma memWeightedGeneralizedHolder_evenApproxErr_f₀ (m n : ℕ) :
    MemWeightedGeneralizedHolder (evenApproxErr f₀ m 2 n 2) 1 v₀ v₀ 2 2 := by
  let D := doubleFourierDelayedMean f₀ m (2 * m) n (2 * n)
  have hDc : Continuous D := continuous_doubleFourierDelayedMean f₀ m (2 * m) n (2 * n)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  have hDi : Integrable D haarT2 := (integrable_const M).mono' hDc.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simpa using hM z (mem_univ z))
  have hev : evenApproxErr f₀ m 2 n 2 = D - f₀ := funext (evenApproxErr_def f₀ m 2 n 2)
  obtain ⟨L, hL0, hL⟩ := isLip2D_doubleFourierDelayedMean f₀ m (2 * m) n (2 * n)
  let C := (L + (1 / 2 : ℝ) * (1 + ∫ z, f₀ z ∂haarT2)) * Real.pi ^ (3 / 4 : ℝ)
  rw [memWeightedGeneralizedHolder_def]
  refine ⟨integrable_evenApproxErr_f₀ m n,
    memLp_weight2D_mul_of_integrable (integrable_evenApproxErr_f₀ m n), C, fun r hr ↦ ?_⟩
  rw [weightedHolderQuotientSet_def] at hr
  rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  have hden : 0 < v₀ |t₁| + v₀ |t₂| :=
    add_pos (v₀.pos_of_pos (abs_pos.mpr ht₁)) (v₀.pos_of_pos (abs_pos.mpr ht₂))
  rw [div_le_iff₀ hden]
  obtain ⟨s₁, hs₁_coe, hs₁_le⟩ := periodic_shift_abs_le t₁
  obtain ⟨s₂, hs₂_coe, hs₂_le⟩ := periodic_shift_abs_le t₂
  have hwD := memLp_weight2D_mul_of_integrable (integrable_shiftDiff2D_of_integrable hDi s₁ s₂)
  have hwf₀ :=
    memLp_weight2D_mul_of_integrable (integrable_shiftDiff2D_of_integrable integrable_f₀ s₁ s₂)
  have hdiff_eq : shiftDiff2D t₁ t₂ (evenApproxErr f₀ m 2 n 2) =
      shiftDiff2D s₁ s₂ D - shiftDiff2D s₁ s₂ f₀ := by
    ext z; simp only [shiftDiff2D_apply, mkT2_def, hs₁_coe, hs₂_coe, Pi.sub_apply, hev]; ring
  have hD_le : weightedLpNorm2D (shiftDiff2D s₁ s₂ D) 1 2 2 ≤ L * (|s₁| + |s₂|) := by
    rw [weightedLpNorm2D_def, lpNorm2D_one_eq_integral_abs (memLp_one_iff_integrable.mp hwD)]
    calc
      ∫ z, |weight2D 2 2 z * shiftDiff2D s₁ s₂ D z| ∂haarT2
        ≤ ∫ _, L * (|s₁| + |s₂|) ∂haarT2 :=
          integral_mono (memLp_one_iff_integrable.mp hwD).abs (integrable_const _) fun z ↦ by
            rw [abs_mul, abs_of_nonneg (weight2D_nonneg 2 2 z)]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (weight2D_le_one (by norm_num) (by norm_num) z)).trans (hL z s₁ s₂)
      _ = L * (|s₁| + |s₂|) := by simp
  have htri : weightedLpNorm2D (shiftDiff2D t₁ t₂ (evenApproxErr f₀ m 2 n 2)) 1 2 2 ≤
      weightedLpNorm2D (shiftDiff2D s₁ s₂ D) 1 2 2 +
        weightedLpNorm2D (shiftDiff2D s₁ s₂ f₀) 1 2 2 := by
    rw [hdiff_eq, weightedLpNorm2D_def, weightedLpNorm2D_def, weightedLpNorm2D_def]
    have hsub : (fun z ↦ weight2D 2 2 z * (shiftDiff2D s₁ s₂ D - shiftDiff2D s₁ s₂ f₀) z) =
        (fun z ↦ weight2D 2 2 z * shiftDiff2D s₁ s₂ D z) -
          fun z ↦ weight2D 2 2 z * shiftDiff2D s₁ s₂ f₀ z := by ext z; simp; ring
    exact hsub ▸ lpNorm2D_sub_le le_rfl hwD hwf₀
  have hf_le := weightedLpNorm2D_shiftDiff2D_f₀_le s₁ s₂
  have hc_nn : 0 ≤ 1 + ∫ z, f₀ z ∂haarT2 := by
    linarith [integral_nonneg (μ := haarT2) (f := f₀) f₀_nonneg]
  have hsum_le : weightedLpNorm2D (shiftDiff2D t₁ t₂ (evenApproxErr f₀ m 2 n 2)) 1 2 2 ≤
      (L + (1 / 2 : ℝ) * (1 + ∫ z, f₀ z ∂haarT2)) * (|s₁| + |s₂|) := by nlinarith [abs_nonneg s₂]
  exact hsum_le.trans (by
    calc
      (L + (1 / 2 : ℝ) * (1 + ∫ z, f₀ z ∂haarT2)) * (|s₁| + |s₂|) ≤
          (L + (1 / 2 : ℝ) * (1 + ∫ z, f₀ z ∂haarT2)) *
            (Real.pi ^ (3 / 4 : ℝ) * (v₀ |t₁| + v₀ |t₂|)) := by gcongr; linarith
      _ = C * (v₀ |t₁| + v₀ |t₂|) := by dsimp [C]; ring)

/-! ### 2. 1D Fourier Reduction and Fejér Integral Representation -/

private lemma integral_cos_nat_mul_eq_zero {k : ℕ} (hk : 0 < k) :
    ∫ v in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * v) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hd : ∀ v ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / k) (Real.cos ((k : ℝ) * v)) v := fun v _ ↦ by
    have h1 := ((Real.hasDerivAt_sin ((k : ℝ) * v)).comp v
      ((hasDerivAt_id v).const_mul (k : ℝ))).div_const (k : ℝ)
    convert h1 using 1
    · rfl
    · rw [mul_one, mul_div_cancel_right₀ _ hk0]
  have hi : IntervalIntegrable (fun v ↦ Real.cos ((k : ℝ) * v)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi]

private lemma integral_sin_nat_mul_eq_zero (l : ℕ) :
    ∫ v in (-Real.pi)..Real.pi, Real.sin ((l : ℝ) * v) = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    have hd : ∀ v ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t ↦ -(Real.cos ((l : ℝ) * t) / l)) (Real.sin ((l : ℝ) * v)) v :=
      fun v _ ↦ by
        have h1 := (((Real.hasDerivAt_cos ((l : ℝ) * v)).comp v
          ((hasDerivAt_id v).const_mul (l : ℝ))).div_const (l : ℝ)).neg
        convert h1 using 1
        · rfl
        · rw [neg_mul, neg_div, neg_neg, mul_one, mul_div_cancel_right₀ _ hl0]
    have hi : IntervalIntegrable (fun v ↦ Real.sin ((l : ℝ) * v)) volume (-Real.pi) Real.pi :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp [mul_neg, Real.cos_neg]

private lemma fourierCoeff_f₀_eq_zero (k l : ℕ) :
    (0 < l → fourierCoeffA f₀ k l = 0 ∧ fourierCoeffB f₀ k l = 0) ∧
      (fourierCoeffC f₀ k l = 0 ∧ fourierCoeffD f₀ k l = 0) := by
  have hint : ∀ (h1 h2 : ℝ → ℝ), (∫ v in (-Real.pi)..Real.pi, h2 v) = 0 →
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f₀ (mkT2 u v) * h1 u * h2 v = 0 := fun h1 h2 hz ↦ by
    have heq : ∀ u : ℝ, (∫ v in (-Real.pi)..Real.pi, f₀ (mkT2 u v) * h1 u * h2 v) = 0 :=
      fun u ↦ by simp_rw [f₀_mkT2, intervalIntegral.integral_const_mul, hz, mul_zero]
    simp_rw [heq, intervalIntegral.integral_zero, mul_zero]
  refine ⟨fun hl ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fourierCoeffA_def]; exact hint _ _ (integral_cos_nat_mul_eq_zero hl)
  · rw [fourierCoeffB_def]; exact hint _ _ (integral_cos_nat_mul_eq_zero hl)
  · rw [fourierCoeffC_def]; exact hint _ _ (integral_sin_nat_mul_eq_zero l)
  · rw [fourierCoeffD_def]; exact hint _ _ (integral_sin_nat_mul_eq_zero l)

private lemma doubleFourierPartialSum_f₀_eq (k l : ℕ) (x y : ℝ) :
    doubleFourierPartialSum f₀ k l (mkT2 x y) = doubleFourierPartialSum f₀ k 0 (mkT2 x 0) := by
  rw [doubleFourierPartialSum_mkT2, doubleFourierPartialSum_mkT2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zero_add, Finset.range_one, Finset.sum_singleton]
  refine (Finset.sum_eq_single (M := ℝ) 0 ?_
    (fun h0 ↦ absurd (Finset.mem_range.mpr l.succ_pos) h0)).trans ?_
  · intro j _ hj
    obtain ⟨hAB, hCD⟩ := fourierCoeff_f₀_eq_zero i j
    obtain ⟨hA, hB⟩ := hAB (Nat.pos_of_ne_zero hj)
    simp [hA, hB, hCD.1, hCD.2]
  · simp [(fourierCoeff_f₀_eq_zero i 0).2.1, (fourierCoeff_f₀_eq_zero i 0).2.2]

private lemma doubleFourierCesaroMean_f₀_eq {M N : ℤ} (hM : 0 ≤ M) (hN : 0 ≤ N) (x y : ℝ) :
    doubleFourierCesaroMean f₀ M N (mkT2 x y) = doubleFourierCesaroMean f₀ M 0 (mkT2 x 0) := by
  rw [doubleFourierCesaroMean_def, doubleFourierCesaroMean_def,
    seqCesaroMean_def, seqCesaroMean_def]
  simp only [hM, hN, le_refl, and_self, ↓reduceIte, Int.toNat_zero, zero_add, Nat.cast_one,
    mul_one, Finset.range_one, Finset.sum_singleton]
  have hsum : ∀ k, (∑ l ∈ Finset.range (N.toNat + 1),
      doubleFourierPartialSum f₀ k l (mkT2 x y)) =
      ((N.toNat + 1 : ℕ) : ℝ) * doubleFourierPartialSum f₀ k 0 (mkT2 x 0) := fun k ↦ by
    simp_rw [doubleFourierPartialSum_f₀_eq k _ x y, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  simp_rw [hsum, ← Finset.mul_sum]
  have hM0 : ((M.toNat + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hN0 : ((N.toNat + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hM0, hN0]

private lemma doubleFourierDelayedMean_f₀_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x y) =
      (3 / 2 : ℝ) * doubleFourierCesaroMean f₀ (3 * m - 1 : ℕ) 0 (mkT2 x 0) -
        (1 / 2 : ℝ) * doubleFourierCesaroMean f₀ (m - 1 : ℕ) 0 (mkT2 x 0) := by
  rw [doubleFourierDelayedMean_def, seqDelayedMean_second_type _ hm hn]
  have h3m : ((3 * m : ℕ) : ℤ) - 1 = ((3 * m - 1 : ℕ) : ℤ) := by omega
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have h3n : ((3 * n : ℕ) : ℤ) - 1 = ((3 * n - 1 : ℕ) : ℤ) := by omega
  have hn1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  simp only [← doubleFourierCesaroMean_def]
  rw [h3m, hm1, h3n, hn1,
    doubleFourierCesaroMean_f₀_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _) x y,
    doubleFourierCesaroMean_f₀_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _) x y,
    doubleFourierCesaroMean_f₀_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _) x y,
    doubleFourierCesaroMean_f₀_eq (Int.natCast_nonneg _) (Int.natCast_nonneg _) x y]
  ring

private def fejer1DKernel (M : ℕ) (t : ℝ) : ℝ :=
  (1 - Real.cos (((M + 1 : ℕ) : ℝ) * t)) /
    (4 * Real.pi * ((M + 1 : ℕ) : ℝ) * Real.sin (t / 2) ^ 2)

private lemma one_sub_cos_eq_two_sin_sq_half' (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h; linarith

private lemma doubleFejerKernel_zero_eq (M : ℕ) (t₁ : ℝ) {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo 0 Real.pi) :
    doubleFejerKernel M 0 t₁ t₂ = (Real.pi / 2) * fejer1DKernel M t₁ := by
  have hsin : Real.sin (t₂ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₂.1]) (by linarith [ht₂.2, Real.pi_pos])).ne'
  rw [doubleFejerKernel_def, fejer1DKernel, Nat.cast_one, mul_one, one_mul,
    one_sub_cos_eq_two_sin_sq_half' t₂]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hsin, hpi, hM]; ring

private lemma ae_Ioo_Ioc_pi :
    ∀ᵐ t₂ ∂volume.restrict (Ioc 0 Real.pi), t₂ ∈ Ioo 0 Real.pi := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ h ↦ h

private lemma doubleFourierCesaroMean_f₀_eq_integral (M : ℕ) (x : ℝ) :
    doubleFourierCesaroMean f₀ M 0 (mkT2 x 0) =
      ∫ t in (0)..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t := by
  change doubleFourierCesaroMean f₀ (M : ℤ) ((0 : ℕ) : ℤ) (mkT2 x 0) = _
  rw [doubleFourierCesaroMean_eq_integral integrable_f₀ M 0 (mkT2 x 0)]
  have hinner : ∀ t₁ : ℝ, (∫ t₂ in (0)..Real.pi,
      hSymm f₀ (mkT2 x 0) t₁ t₂ * doubleFejerKernel M 0 t₁ t₂) =
      Real.pi ^ 2 * ((g₀ (x + t₁) + g₀ (x - t₁)) * fejer1DKernel M t₁) := fun t₁ ↦ by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hae : (fun t₂ ↦ hSymm f₀ (mkT2 x 0) t₁ t₂ * doubleFejerKernel M 0 t₁ t₂)
        =ᵐ[volume.restrict (Ioc 0 Real.pi)]
        fun _ ↦ Real.pi * ((g₀ (x + t₁) + g₀ (x - t₁)) * fejer1DKernel M t₁) := by
      filter_upwards [ae_Ioo_Ioc_pi] with t₂ ht₂
      have hs : hSymm f₀ (mkT2 x 0) t₁ t₂ = 2 * (g₀ (x + t₁) + g₀ (x - t₁)) := by
        simp only [hSymm_def, ← mkT2_add, zero_add, f₀_mkT2, ← sub_eq_add_neg]; ring
      rw [hs, doubleFejerKernel_zero_eq M t₁ ht₂]; ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-! ### 3. Fejér Kernel Upper Bounds on `doubleFourierDelayedMean f₀` -/

private lemma nat_le_two_pow (N : ℕ) : (N : ℝ) ≤ (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

private lemma geom_half_sum_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma fejer1DKernel_nonneg (M : ℕ) (t : ℝ) : 0 ≤ fejer1DKernel M t := by
  unfold fejer1DKernel
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by positivity))
      (sq_nonneg _))

private lemma fejer1DKernel_denom_ge (M : ℕ) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    4 * Real.pi * ((M + 1 : ℕ) : ℝ) * (t / Real.pi) ^ 2 ≤
      4 * Real.pi * ((M + 1 : ℕ) : ℝ) * Real.sin (t / 2) ^ 2 := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := sin_ge_two_div_pi_mul (t := t / 2) (by linarith) (by linarith)
    calc
      t / Real.pi = (2 / Real.pi) * (t / 2) := by ring
      _ ≤ Real.sin (t / 2) := h
  have htp : 0 < t / Real.pi := div_pos ht0 Real.pi_pos
  have hsq : (t / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
    pow_le_pow_left₀ htp.le hsin 2
  have hc : 0 ≤ 4 * Real.pi * ((M + 1 : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left hsq hc

private lemma fejer1DKernel_le_small (M : ℕ) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    fejer1DKernel M t ≤ (Real.pi / 8) * ((M + 1 : ℕ) : ℝ) := by
  have hden_ge := fejer1DKernel_denom_ge M ht0 htpi
  have hden_pos : 0 < 4 * Real.pi * ((M + 1 : ℕ) : ℝ) * (t / Real.pi) ^ 2 := by positivity
  have hnum_le : 1 - Real.cos (((M + 1 : ℕ) : ℝ) * t) ≤
      (((M + 1 : ℕ) : ℝ) * t) ^ 2 / 2 := by
    rw [one_sub_cos_eq_two_sin_sq_half']
    have hs : Real.sin (((M + 1 : ℕ) : ℝ) * t / 2) ^ 2 ≤
        (((M + 1 : ℕ) : ℝ) * t / 2) ^ 2 := by
      have ha : |Real.sin (((M + 1 : ℕ) : ℝ) * t / 2)| ≤
          |((M + 1 : ℕ) : ℝ) * t / 2| := Real.abs_sin_le_abs
      have hsq : |Real.sin (((M + 1 : ℕ) : ℝ) * t / 2)| ^ 2 ≤
          |((M + 1 : ℕ) : ℝ) * t / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
      simpa only [sq_abs] using hsq
    linarith
  unfold fejer1DKernel
  have hq := div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht0' : t ≠ 0 := ht0.ne'
  have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact hq.trans_eq (by field_simp [hpi, ht0', hM]; ring)

private lemma fejer1DKernel_le_inv_sq (M : ℕ) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    fejer1DKernel M t ≤ Real.pi / (2 * ((M + 1 : ℕ) : ℝ) * t ^ 2) := by
  have hden_ge := fejer1DKernel_denom_ge M ht0 htpi
  have hden_pos : 0 < 4 * Real.pi * ((M + 1 : ℕ) : ℝ) * (t / Real.pi) ^ 2 := by positivity
  have hnum_le : 1 - Real.cos (((M + 1 : ℕ) : ℝ) * t) ≤ 2 := by
    linarith [Real.neg_one_le_cos (((M + 1 : ℕ) : ℝ) * t)]
  unfold fejer1DKernel
  have hq := div_le_div₀ zero_le_two hnum_le hden_pos hden_ge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht0' : t ≠ 0 := ht0.ne'
  have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact hq.trans_eq (by field_simp [hpi, ht0', hM]; ring)

private lemma measurable_fejer1DKernel (M : ℕ) : Measurable (fejer1DKernel M) := by
  unfold fejer1DKernel
  fun_prop

private lemma intervalIntegrable_g₀_add_sub (x a b : ℝ) :
    IntervalIntegrable (fun t ↦ g₀ (x + t) + g₀ (x - t)) volume a b := by
  have hadd : IntervalIntegrable (fun t ↦ g₀ (x + t)) volume a b := by
    simpa only [add_sub_cancel_left] using (g₀_intervalIntegrable (x + a) (x + b)).comp_add_left x
  have hsub0 : IntervalIntegrable (fun t ↦ g₀ (-x + t)) volume a b := by
    simpa only [add_sub_cancel_left] using
      (g₀_intervalIntegrable (-x + a) (-x + b)).comp_add_left (-x)
  have hsub : IntervalIntegrable (fun t ↦ g₀ (x - t)) volume a b :=
    hsub0.congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [← g₀_neg (x - t)]; congr 1; ring)
  exact hadd.add hsub

private lemma intervalIntegrable_g₀_mul_fejer1DKernel_pi (M : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t ↦ (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t)
      volume 0 Real.pi := by
  let K : ℝ := (Real.pi / 8) * ((M + 1 : ℕ) : ℝ)
  have hdom : IntervalIntegrable (fun t ↦ K * (g₀ (x + t) + g₀ (x - t))) volume 0 Real.pi :=
    (intervalIntegrable_g₀_add_sub x 0 Real.pi).const_mul K
  have hI_dom : IntegrableOn (fun t ↦ K * (g₀ (x + t) + g₀ (x - t))) (Ioc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hdom
  have hI_base : IntegrableOn (fun t ↦ g₀ (x + t) + g₀ (x - t)) (Ioc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (intervalIntegrable_g₀_add_sub x 0 Real.pi)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t)
      (volume.restrict (Ioc 0 Real.pi)) :=
    hI_base.aestronglyMeasurable.mul (measurable_fejer1DKernel M).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine hI_dom.mono' hmeas ?_
  filter_upwards [ae_Ioo_Ioc_pi] with t ht
  have hg_nn : 0 ≤ g₀ (x + t) + g₀ (x - t) := add_nonneg (g₀_nonneg _) (g₀_nonneg _)
  have hf_nn : 0 ≤ fejer1DKernel M t := fejer1DKernel_nonneg M t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn hf_nn)]
  calc
    (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤ (g₀ (x + t) + g₀ (x - t)) * K :=
      mul_le_mul_of_nonneg_left (fejer1DKernel_le_small M ht.1 ht.2) hg_nn
    _ = K * (g₀ (x + t) + g₀ (x - t)) := mul_comm _ _

private lemma intervalIntegrable_g₀_mul_fejer1DKernel (M : ℕ) (x : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun t ↦ (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t) volume a b :=
  (intervalIntegrable_g₀_mul_fejer1DKernel_pi M x).mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc ha hb)

private lemma integral_g₀_add_sub_le (x : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    ∫ t in (0)..s, (g₀ (x + t) + g₀ (x - t)) ≤ 16 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by
  have hi1 : IntervalIntegrable (fun t ↦ g₀ (x + t)) volume 0 s := by
    simpa only [add_sub_cancel_left] using (g₀_intervalIntegrable (x + 0) (x + s)).comp_add_left x
  have hi2 : IntervalIntegrable (fun t ↦ g₀ (x - t)) volume 0 s := by
    have h : IntervalIntegrable (fun t ↦ g₀ (-x + t)) volume 0 s := by
      simpa only [add_sub_cancel_left] using
        (g₀_intervalIntegrable (-x + 0) (-x + s)).comp_add_left (-x)
    exact h.congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [← g₀_neg (x - t)]; congr 1; ring)
  rw [intervalIntegral.integral_add hi1 hi2]
  linarith [g₀_intervalIntegral_add_le x hs0 hspi, g₀_intervalIntegral_sub_le x hs0 hspi]

private lemma abs_doubleFourierCesaroMean_f₀_le (M : ℕ) (x : ℝ) :
    |doubleFourierCesaroMean f₀ M 0 (mkT2 x 0)| ≤ 64 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  rw [doubleFourierCesaroMean_f₀_eq_integral M x]
  have hF_nn : ∀ t : ℝ, 0 ≤ (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t := fun t ↦
    mul_nonneg (add_nonneg (g₀_nonneg _) (g₀_nonneg _)) (fejer1DKernel_nonneg M t)
  have hint_nn : 0 ≤ ∫ t in (0)..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ ↦ hF_nn t
  rw [abs_of_nonneg hint_nn]
  let h : ℝ := Real.pi / ((M + 1 : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hM_ge : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hh_pos : 0 < h := div_pos Real.pi_pos hM_pos
  have hh_le_pi : h ≤ Real.pi := div_le_self Real.pi_pos.le hM_ge
  have hsp : ∫ t in (0)..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t =
      (∫ t in (0)..h, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t) +
      (∫ t in h..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_g₀_mul_fejer1DKernel M x le_rfl hh_pos.le hh_le_pi)
      (intervalIntegrable_g₀_mul_fejer1DKernel M x hh_pos.le hh_le_pi le_rfl)
  have hhead : ∫ t in (0)..h, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
      32 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    let K : ℝ := (Real.pi / 8) * ((M + 1 : ℕ) : ℝ)
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hmono : ∫ t in (0)..h, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
        ∫ t in (0)..h, K * (g₀ (x + t) + g₀ (x - t)) := by
      rw [intervalIntegral.integral_of_le hh_pos.le, intervalIntegral.integral_of_le hh_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
          (intervalIntegrable_g₀_mul_fejer1DKernel M x le_rfl hh_pos.le hh_le_pi) |>.mono_set
          Ioo_subset_Ioc_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
          ((intervalIntegrable_g₀_add_sub x 0 h).const_mul K) |>.mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo fun t ht ↦ ?_
      have hg_nn : 0 ≤ g₀ (x + t) + g₀ (x - t) := add_nonneg (g₀_nonneg _) (g₀_nonneg _)
      calc
        (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤ (g₀ (x + t) + g₀ (x - t)) * K :=
          mul_le_mul_of_nonneg_left (fejer1DKernel_le_small M ht.1 (ht.2.trans_le hh_le_pi)) hg_nn
        _ = K * (g₀ (x + t) + g₀ (x - t)) := mul_comm _ _
    have hpow_h : h ^ (1 / 2 : ℝ) = Real.sqrt Real.pi * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [h]
      rw [Real.div_rpow Real.pi_pos.le hM_pos.le, Real.rpow_neg hM_pos.le, div_eq_mul_inv,
        Real.sqrt_eq_rpow]
    have hcalc : K * (16 * Real.sqrt Real.pi * h ^ (1 / 2 : ℝ)) =
        2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hpow_h]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hM_split : ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
          ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one ((M + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hM_pos]; norm_num
      dsimp only [K]
      calc
        Real.pi / 8 * ((M + 1 : ℕ) : ℝ) *
            (16 * Real.sqrt Real.pi * (Real.sqrt Real.pi * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
          = 2 * Real.pi * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
              (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsq, hM_split]; ring
    have hpi_sq : 2 * Real.pi ^ 2 ≤ 32 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    calc
      ∫ t in (0)..h, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
          ∫ t in (0)..h, K * (g₀ (x + t) + g₀ (x - t)) := hmono
      _ = K * ∫ t in (0)..h, (g₀ (x + t) + g₀ (x - t)) := intervalIntegral.integral_const_mul _ _
      _ ≤ K * (16 * Real.sqrt Real.pi * h ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_g₀_add_sub_le x hh_pos.le hh_le_pi) hK_nn
      _ = 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hcalc
      _ ≤ 32 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr
  let a : ℕ → ℝ := fun k ↦ min ((2 : ℝ) ^ k * h) Real.pi
  have ha0 : a 0 = h := by simp [a, min_eq_left hh_le_pi]
  have ha_end : a (M + 1) = Real.pi := by
    have hle : Real.pi ≤ (2 : ℝ) ^ (M + 1) * h := by
      have hpow : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := nat_le_two_pow (M + 1)
      calc
        Real.pi = ((M + 1 : ℕ) : ℝ) * h := by dsimp [h]; field_simp [hM_pos.ne']
        _ ≤ (2 : ℝ) ^ (M + 1) * h := mul_le_mul_of_nonneg_right hpow hh_pos.le
    simp [a, min_eq_right hle]
  have ha_bounds : ∀ k : ℕ, 0 ≤ a k ∧ a k ≤ Real.pi := fun k ↦
    ⟨le_min (mul_nonneg (pow_nonneg zero_le_two k) hh_pos.le) Real.pi_pos.le, min_le_right _ _⟩
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    refine min_le_min (mul_le_mul_of_nonneg_right ?_ hh_pos.le) le_rfl
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have hsum_eq : ∫ t in h..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t =
      ∑ k ∈ Finset.range (M + 1),
        ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t := by
    rw [← ha0, ← ha_end]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      intervalIntegrable_g₀_mul_fejer1DKernel M x (ha_bounds k).1 (ha_mono k) (ha_bounds (k + 1)).2
  have hterm_le : ∀ k : ℕ,
      ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
        8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hrhs_nn : 0 ≤ 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      positivity
    rcases eq_or_lt_of_le (ha_mono k) with heq | hlt
    · rw [heq, intervalIntegral.integral_same]; exact hrhs_nn
    · have hak_lt_pi : a k < Real.pi := hlt.trans_le (ha_bounds (k + 1)).2
      have hak_eq : a k = (2 : ℝ) ^ k * h := min_eq_left (by
        by_contra hnot
        push Not at hnot
        have : a k = Real.pi := min_eq_right hnot.le
        linarith)
      have hak_pos : 0 < a k := by rw [hak_eq]; positivity
      let Kk : ℝ := Real.pi / (2 * ((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * h) ^ 2)
      have hKk_nn : 0 ≤ Kk := by dsimp [Kk]; positivity
      have hmono_k : ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
          ∫ t in (a k)..(a (k + 1)), Kk * (g₀ (x + t) + g₀ (x - t)) := by
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
            (intervalIntegrable_g₀_mul_fejer1DKernel M x (ha_bounds k).1 hlt.le
              (ha_bounds (k + 1)).2) |>.mono_set Ioo_subset_Ioc_self)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
            ((intervalIntegrable_g₀_add_sub x (a k) (a (k + 1))).const_mul Kk) |>.mono_set
            Ioo_subset_Ioc_self)
          measurableSet_Ioo fun t ht ↦ ?_
        have hg_nn : 0 ≤ g₀ (x + t) + g₀ (x - t) := add_nonneg (g₀_nonneg _) (g₀_nonneg _)
        have ht0 : 0 < t := hak_pos.trans ht.1
        have htpi : t < Real.pi := ht.2.trans_le (ha_bounds (k + 1)).2
        have hker : fejer1DKernel M t ≤ Kk := by
          refine (fejer1DKernel_le_inv_sq M ht0 htpi).trans ?_
          have ht_ge : (2 : ℝ) ^ k * h ≤ t := hak_eq ▸ ht.1.le
          have hsq : ((2 : ℝ) ^ k * h) ^ 2 ≤ t ^ 2 :=
            pow_le_pow_left₀ (by positivity) ht_ge 2
          dsimp only [Kk]
          gcongr
        calc
          (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤ (g₀ (x + t) + g₀ (x - t)) * Kk :=
            mul_le_mul_of_nonneg_left hker hg_nn
          _ = Kk * (g₀ (x + t) + g₀ (x - t)) := mul_comm _ _
      have hint_sub_le : ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) ≤
          16 * Real.sqrt Real.pi * ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ) := by
        have hsp_0 : ∫ t in (0)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) =
            (∫ t in (0)..(a k), (g₀ (x + t) + g₀ (x - t))) +
            (∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t))) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_g₀_add_sub x 0 (a k))
            (intervalIntegrable_g₀_add_sub x (a k) (a (k + 1)))).symm
        have hhead_nn : 0 ≤ ∫ t in (0)..(a k), (g₀ (x + t) + g₀ (x - t)) :=
          intervalIntegral.integral_nonneg (ha_bounds k).1 fun t _ ↦
            add_nonneg (g₀_nonneg _) (g₀_nonneg _)
        have h0_le := integral_g₀_add_sub_le x (ha_bounds (k + 1)).1 (ha_bounds (k + 1)).2
        have ha_k1_le : a (k + 1) ≤ (2 : ℝ) ^ (k + 1) * h := min_le_left _ _
        have hrpow_le : (a (k + 1)) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (ha_bounds (k + 1)).1 ha_k1_le (by norm_num)
        calc
          ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t))
            ≤ ∫ t in (0)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) := by linarith
          _ ≤ 16 * Real.sqrt Real.pi * (a (k + 1)) ^ (1 / 2 : ℝ) := h0_le
          _ ≤ 16 * Real.sqrt Real.pi * ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ) := by gcongr
      have hKk_eval : Kk * (16 * Real.sqrt Real.pi * ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ)) =
          8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 4) ^ k := by
        have h2k : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = Real.sqrt 2 ^ k := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) _,
            Real.rpow_mul zero_le_two, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        have hpow_h : h ^ (1 / 2 : ℝ) =
            Real.sqrt Real.pi * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [h]
          rw [Real.div_rpow Real.pi_pos.le hM_pos.le, Real.rpow_neg hM_pos.le, div_eq_mul_inv,
            Real.sqrt_eq_rpow]
        have hpow_rhs : ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ) =
            Real.sqrt 2 * Real.sqrt 2 ^ k * Real.sqrt Real.pi *
              ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hh_pos.le, pow_succ', Real.mul_rpow zero_le_two
            (by positivity), h2k, ← Real.sqrt_eq_rpow, hpow_h]
          ring
        have hKk_simp : Kk = ((M + 1 : ℕ) : ℝ) / (2 * Real.pi * (4 : ℝ) ^ k) := by
          dsimp only [Kk, h]
          have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [mul_pow, h4k]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, hM_pos.ne']
        rw [hKk_simp, hpow_rhs]
        have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        have hM_split : ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
            ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one ((M + 1 : ℕ) : ℝ)]
          rw [← Real.rpow_add hM_pos]; norm_num
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc
          ((M + 1 : ℕ) : ℝ) / (2 * Real.pi * (4 : ℝ) ^ k) *
              (16 * Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt 2 ^ k * Real.sqrt Real.pi *
                ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
            = 8 * Real.sqrt 2 * (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.pi) *
                (Real.sqrt 2 ^ k / (4 : ℝ) ^ k) := by ring
          _ = 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 4) ^ k := by
            rw [hsq_pi, div_self hpi, mul_one, hM_split, ← div_pow]
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hratio_le : (Real.sqrt 2 / 4) ^ k ≤ (1 / 2 : ℝ) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        linarith
      calc
        ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
            ∫ t in (a k)..(a (k + 1)), Kk * (g₀ (x + t) + g₀ (x - t)) := hmono_k
        _ = Kk * ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Kk * (16 * Real.sqrt Real.pi * ((2 : ℝ) ^ (k + 1) * h) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_sub_le hKk_nn
        _ = 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 4) ^ k := hKk_eval
        _ ≤ 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          gcongr
  have htail : ∫ t in h..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t ≤
      32 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      ∫ t in h..Real.pi, (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t
        = ∑ k ∈ Finset.range (M + 1),
            ∫ t in (a k)..(a (k + 1)), (g₀ (x + t) + g₀ (x - t)) * fejer1DKernel M t := hsum_eq
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ 8 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * 2 := by
          gcongr; exact geom_half_sum_le (M + 1)
      _ = 16 * Real.sqrt 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ 16 * 2 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = 32 * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by ring
  linarith

private lemma abs_doubleFourierDelayedMean_f₀_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x y)| ≤
      224 * (m : ℝ) ^ (1 / 2 : ℝ) := by
  rw [doubleFourierDelayedMean_f₀_eq hm hn x y]
  have h1 := abs_doubleFourierCesaroMean_f₀_le (3 * m - 1) x
  have h2 := abs_doubleFourierCesaroMean_f₀_le (m - 1) x
  have h3m : ((3 * m - 1 + 1 : ℕ) : ℝ) = 3 * (m : ℝ) := by
    have : 3 * m - 1 + 1 = 3 * m := by omega
    rw [this]; push_cast; ring
  have hm1 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
    have : m - 1 + 1 = m := by omega
    rw [this]
  rw [h3m] at h1
  rw [hm1] at h2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m_le : (3 * (m : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hm0]
    have h4 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; norm_num
    gcongr
  have htri : |(3 / 2 : ℝ) * doubleFourierCesaroMean f₀ (3 * m - 1 : ℕ) 0 (mkT2 x 0) -
      (1 / 2 : ℝ) * doubleFourierCesaroMean f₀ (m - 1 : ℕ) 0 (mkT2 x 0)| ≤
      (3 / 2 : ℝ) * |doubleFourierCesaroMean f₀ (3 * m - 1 : ℕ) 0 (mkT2 x 0)| +
      (1 / 2 : ℝ) * |doubleFourierCesaroMean f₀ (m - 1 : ℕ) 0 (mkT2 x 0)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-! ### 4. Lower Bound on `weightedHolderNorm (evenApproxErr f₀ m 2 m 2) 1 v₀ v₀ 2 2` -/

private lemma shiftDiff2D_pi_one_evenApproxErr_f₀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 n 2) (mkT2 x y) =
      (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) -
          g₀ (x + Real.pi)) -
        (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x) := by
  simp only [shiftDiff2D_apply, ← mkT2_add, evenApproxErr_def, f₀_mkT2]
  rw [doubleFourierDelayedMean_f₀_eq hm hn (x + Real.pi) (y + 1),
    ← doubleFourierDelayedMean_f₀_eq hm hn (x + Real.pi) 0,
    doubleFourierDelayedMean_f₀_eq hm hn x y,
    ← doubleFourierDelayedMean_f₀_eq hm hn x 0]

private lemma weightedLpNorm2D_shiftDiff_pi_one_ge {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (1 / (16384 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      weightedLpNorm2D (shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 n 2)) 1 2 2 := by
  let φ : ℝ → ℝ := fun x ↦
    (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) - g₀ (x + Real.pi)) -
      (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x)
  have hφ : ∀ x y : ℝ, shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 n 2) (mkT2 x y) = φ x :=
    fun x y ↦ shiftDiff2D_pi_one_evenApproxErr_f₀ hm hn x y
  have hint : Integrable
      (fun z ↦ weight2D 2 2 z * shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 n 2) z) haarT2 :=
    (memLp_weight2D_mul_of_integrable
      (integrable_shiftDiff2D_of_integrable (integrable_evenApproxErr_f₀ m n) Real.pi 1)).integrable
      le_rfl
  rw [weightedLpNorm2D_one_two_of_x_only hφ hint]
  have hII := intervalIntegrable_abs_sin_sq_mul_of_x_only hφ hint
  let δ : ℝ := (1 / 1024 ^ 2 : ℝ) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one hm_pos]
    calc
      (1 / 1024 ^ 2 : ℝ) < 1 := by norm_num
      _ ≤ m := hm_ge
  have hpi_ge : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith
  have h_left : -Real.pi ≤ Real.pi - δ := by linarith [Real.pi_pos]
  have h_right : Real.pi - δ ≤ Real.pi := by linarith
  have hII_left := hII.mono_set (by
    rw [uIcc_of_le h_left, uIcc_of_le (by linarith [Real.pi_pos])]
    exact Icc_subset_Icc le_rfl h_right)
  have hII_right := hII.mono_set (by
    rw [uIcc_of_le h_right, uIcc_of_le (by linarith [Real.pi_pos])]
    exact Icc_subset_Icc h_left le_rfl)
  have hsplit : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x| =
      (∫ x in (-Real.pi)..(Real.pi - δ), |Real.sin (x / 2)| ^ 2 * |φ x|) +
      (∫ x in (Real.pi - δ)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x|) :=
    (intervalIntegral.integral_add_adjacent_intervals hII_left hII_right).symm
  have hleft_nn : 0 ≤ ∫ x in (-Real.pi)..(Real.pi - δ), |Real.sin (x / 2)| ^ 2 * |φ x| :=
    intervalIntegral.integral_nonneg h_left fun _ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
  let K : ℝ := 448 * (m : ℝ) ^ (1 / 2 : ℝ) + 2
  let ψ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (Real.sqrt 2 * (Real.pi - x) ^ (-(1 / 2 : ℝ)) - K)
  have hII_rpow : IntervalIntegrable (fun x ↦ (Real.pi - x) ^ (-(1 / 2 : ℝ))) volume
      (Real.pi - δ) Real.pi := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (r := -(1 / 2 : ℝ))
      (by norm_num)).comp_sub_left Real.pi
    simpa only [sub_zero] using h.symm
  have hII_ψ : IntervalIntegrable ψ volume (Real.pi - δ) Real.pi :=
    ((hII_rpow.const_mul (Real.sqrt 2)).sub intervalIntegrable_const).const_mul (1 / 4 : ℝ)
  have hpt : ∀ x ∈ Ioo (Real.pi - δ) Real.pi, ψ x ≤ |Real.sin (x / 2)| ^ 2 * |φ x| := by
    intro x hx
    have hx_gt : Real.pi - δ < x := hx.1
    have hx_lt : x < Real.pi := hx.2
    have hhalf_ge : Real.pi / 4 ≤ x / 2 := by linarith
    have hhalf_le : x / 2 ≤ Real.pi / 2 := by linarith
    have hsin_ge : 1 / 2 ≤ Real.sin (x / 2) := by
      have h := sin_ge_two_div_pi_mul (by linarith [Real.pi_pos]) hhalf_le
      calc
        (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4) := by field_simp [Real.pi_ne_zero]; norm_num
        _ ≤ (2 / Real.pi) * (x / 2) := by gcongr
        _ ≤ Real.sin (x / 2) := h
    have hsin_sq_ge : (1 / 4 : ℝ) ≤ |Real.sin (x / 2)| ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ |Real.sin (x / 2)| := hsin_ge.trans (le_abs_self _)
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 2
      linarith
    have hgx_le : g₀ x ≤ 2 := by
      have hne : Real.sin (x / 2) ≠ 0 := by linarith
      have h1 : (1 / 2 : ℝ) ≤ |Real.sin (x / 2)| := hsin_ge.trans (le_abs_self _)
      rw [g₀_def]
      simp only [hne, ↓reduceIte]
      have hpow : |Real.sin (x / 2)| ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
      have hval : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
          Real.sqrt_eq_rpow, one_div]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    have hg_pi_ge : Real.sqrt 2 * (Real.pi - x) ^ (-(1 / 2 : ℝ)) ≤ g₀ (x + Real.pi) := by
      let u : ℝ := (Real.pi - x) / 2
      have hu0 : 0 < u := by dsimp [u]; linarith
      have hupi : u < Real.pi := by dsimp [u]; linarith
      have hsin_eq : Real.sin ((x + Real.pi) / 2) = Real.sin u := by
        rw [show (x + Real.pi) / 2 = x / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
          ← Real.sin_pi_div_two_sub, show Real.pi / 2 - x / 2 = u by dsimp [u]; ring]
      have hsin_pos : 0 < Real.sin ((x + Real.pi) / 2) := by
        rw [hsin_eq]; exact Real.sin_pos_of_pos_of_lt_pi hu0 hupi
      have hsin_le : |Real.sin ((x + Real.pi) / 2)| ≤ (Real.pi - x) / 2 := by
        rw [hsin_eq, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hupi)]
        have h := Real.abs_sin_le_abs (x := u)
        rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hupi), abs_of_pos hu0] at h
        exact h
      rw [g₀_def]
      simp only [hsin_pos.ne', ↓reduceIte]
      have hpow : ((Real.pi - x) / 2) ^ (-(1 / 2 : ℝ)) ≤
          |Real.sin ((x + Real.pi) / 2)| ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hsin_pos.ne') hsin_le (by norm_num)
      have hsplit2 : ((Real.pi - x) / 2) ^ (-(1 / 2 : ℝ)) =
          Real.sqrt 2 * (Real.pi - x) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, neg_neg, Real.sqrt_eq_rpow, mul_comm]
      linarith
    have hP1 : |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0)| ≤
        224 * (m : ℝ) ^ (1 / 2 : ℝ) :=
      abs_doubleFourierDelayedMean_f₀_le hm hn (x + Real.pi) 0
    have hP2 : |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0)| ≤
        224 * (m : ℝ) ^ (1 / 2 : ℝ) :=
      abs_doubleFourierDelayedMean_f₀_le hm hn x 0
    have hφ_low : Real.sqrt 2 * (Real.pi - x) ^ (-(1 / 2 : ℝ)) - K ≤ |φ x| := by
      have htri1 : g₀ (x + Real.pi) ≤
          |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) -
            g₀ (x + Real.pi)| +
          |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0)| := by
        have h := abs_sub
          (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0))
          (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) -
            g₀ (x + Real.pi))
        rw [sub_sub_cancel, abs_of_nonneg (g₀_nonneg _)] at h
        linarith
      have htri2 : |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) -
            g₀ (x + Real.pi)| ≤
          |φ x| + |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x| := by
        dsimp only [φ]
        have h := abs_add_le
          ((doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 (x + Real.pi) 0) -
              g₀ (x + Real.pi)) -
            (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x))
          (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x)
        simpa only [sub_add_cancel] using h
      have htri3 : |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0) - g₀ x| ≤
          |doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0)| + g₀ x := by
        simpa only [abs_of_nonneg (g₀_nonneg x)] using
          abs_sub (doubleFourierDelayedMean f₀ m (2 * m) n (2 * n) (mkT2 x 0)) (g₀ x)
      dsimp only [K]
      linarith
    rcases le_total 0 (Real.sqrt 2 * (Real.pi - x) ^ (-(1 / 2 : ℝ)) - K) with hpos | hneg
    · dsimp only [ψ]
      exact mul_le_mul hsin_sq_ge hφ_low hpos (sq_nonneg _)
    · have hψ_nonpos : ψ x ≤ 0 := by dsimp [ψ]; linarith
      exact hψ_nonpos.trans (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hint_mono : ∫ x in (Real.pi - δ)..Real.pi, ψ x ≤
      ∫ x in (Real.pi - δ)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x| := by
    rw [intervalIntegral.integral_of_le h_right, intervalIntegral.integral_of_le h_right,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h_right).mp hII_ψ |>.mono_set
        Ioo_subset_Ioc_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h_right).mp hII_right |>.mono_set
        Ioo_subset_Ioc_self)
      measurableSet_Ioo hpt
  have hrpow_eval : ∫ x in (Real.pi - δ)..Real.pi, (Real.pi - x) ^ (-(1 / 2 : ℝ)) =
      2 * δ ^ (1 / 2 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(1 / 2 : ℝ))) Real.pi
      (a := Real.pi - δ) (b := Real.pi)
    rw [hcomp, show Real.pi - Real.pi = 0 by ring, show Real.pi - (Real.pi - δ) = δ by ring,
      integral_rpow (Or.inl (by norm_num))]
    have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num), sub_zero]
    ring
  have hψ_eval : ∫ x in (Real.pi - δ)..Real.pi, ψ x =
      (1 / 4 : ℝ) * (Real.sqrt 2 * (2 * δ ^ (1 / 2 : ℝ)) - K * δ) := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hII_rpow.const_mul (Real.sqrt 2)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hrpow_eval, intervalIntegral.integral_const,
      smul_eq_mul, show Real.pi - (Real.pi - δ) = δ by ring, mul_comm δ K]
  have hm_neg_half : δ ^ (1 / 2 : ℝ) = (1 / 1024 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [δ]
    rw [Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    have hc : (1 / 1024 ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 1024 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 1024 ^ 2 : ℝ) = (1 / 1024 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hc]
  have hm_sqrt_le : 1 ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hm_ge (by norm_num)
  have hm_inv_eq : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]
    norm_num
  have hKδ_le : K * δ ≤ (450 / 1024 ^ 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [K, δ]
    have hK_le : 448 * (m : ℝ) ^ (1 / 2 : ℝ) + 2 ≤ 450 * (m : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h1 : (448 * (m : ℝ) ^ (1 / 2 : ℝ) + 2) * ((1 / 1024 ^ 2 : ℝ) / m) ≤
        (450 * (m : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 1024 ^ 2 : ℝ) / m) := by gcongr
    have h2 : (450 * (m : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 1024 ^ 2 : ℝ) / m) =
        (450 / 1024 ^ 2 : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹) := by ring
    rw [h2, hm_inv_eq] at h1
    exact h1
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt' zero_lt_one]; norm_num
  have hψ_ge : (1 / 4096 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x in (Real.pi - δ)..Real.pi, ψ x := by
    rw [hψ_eval, hm_neg_half]
    have hmnh_nn : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hm_pos.le _
    have hlead : (2 / 1024 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        Real.sqrt 2 * (2 * ((1 / 1024 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      have := mul_le_mul_of_nonneg_right hsqrt2_ge
        (by positivity : 0 ≤ 2 * ((1 / 1024 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))))
      linarith
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc
    (1 / (16384 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) =
        (1 / (4 * Real.pi)) * ((1 / 4096 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
      field_simp [hpi_pos.ne']; norm_num
    _ ≤ (1 / (4 * Real.pi)) * ∫ x in (Real.pi - δ)..Real.pi, ψ x := by gcongr
    _ ≤ (1 / (4 * Real.pi)) * ∫ x in (Real.pi - δ)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x| := by
      gcongr
    _ ≤ (1 / (4 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x| := by
      rw [hsplit]
      gcongr
      linarith

private lemma weightedHolderNorm_evenApproxErr_f₀_ge {m : ℕ} (hm : 0 < m) :
    (1 / (49152 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      weightedHolderNorm (evenApproxErr f₀ m 2 m 2) 1 v₀ v₀ 2 2 := by
  have hmem := memWeightedGeneralizedHolder_evenApproxErr_f₀ m m
  rw [memWeightedGeneralizedHolder_def] at hmem
  have hden_pos : 0 < v₀ |Real.pi| + v₀ |1| :=
    add_pos (v₀.pos_of_pos (abs_pos.mpr Real.pi_ne_zero))
      (v₀.pos_of_pos (abs_pos.mpr one_ne_zero))
  have hden_le : v₀ |Real.pi| + v₀ |1| ≤ 3 := by
    simp only [v₀, ModulusOfContinuity.pow_apply, abs_of_pos Real.pi_pos, abs_one, Real.one_rpow]
    have hpi_le : Real.pi ^ (1 / 4 : ℝ) ≤ 2 := by
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul zero_le_two]
        norm_num
      have hpi_lt : Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
      exact (Real.rpow_le_rpow Real.pi_pos.le hpi_lt (by norm_num)).trans_eq h16
    linarith
  have hquot_le : weightedLpNorm2D (shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 m 2)) 1 2 2 /
        (v₀ |Real.pi| + v₀ |1|) ≤
      weightedHolderSeminorm (evenApproxErr f₀ m 2 m 2) 1 v₀ v₀ 2 2 := by
    rw [weightedHolderSeminorm_def]
    refine le_csSup hmem.2.2 ?_
    rw [weightedHolderQuotientSet_def]
    exact ⟨Real.pi, 1, Real.pi_ne_zero, one_ne_zero, rfl⟩
  have hlow := weightedLpNorm2D_shiftDiff_pi_one_ge hm hm
  have hpi_pos := Real.pi_pos
  have hm_nn : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hdiv : (1 / (49152 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      weightedLpNorm2D (shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 m 2)) 1 2 2 /
        (v₀ |Real.pi| + v₀ |1|) := by
    calc
      (1 / (49152 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) =
          ((1 / (16384 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) / 3 := by
        field_simp [hpi_pos.ne']; norm_num
      _ ≤ ((1 / (16384 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) / (v₀ |Real.pi| + v₀ |1|) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ weightedLpNorm2D (shiftDiff2D Real.pi 1 (evenApproxErr f₀ m 2 m 2)) 1 2 2 /
            (v₀ |Real.pi| + v₀ |1|) :=
        div_le_div_of_nonneg_right hlow hden_pos.le
  rw [weightedHolderNorm_def]
  linarith [weightedLpNorm2D_nonneg (evenApproxErr f₀ m 2 m 2) 1 2 2]

/-! ### 5. Case-2 Refutations and Joint Non-Vacuity for Weighted Theorem 2 (`the05`) -/

/-- Counterexample witness for weighted Theorem 2: `f₀` belongs to
`H_{1; 2, 2}^{(ω₀, ω₀)}` with `ω₀(t) = t`, `v₀(t) = t^(1/4)`, every approximation error
`evenApproxErr f₀ m 2 n 2` remains in `H_{1; 2, 2}^{(v₀, v₀)}` (finite `sSup`), yet the
claimed `O((π/m)^(3/4) + (π/n)^(3/4))` rate fails at `β₁ = β₂ = 2, r = q = 2`. -/
theorem the05_counterexample_witness :
    ∃ (f : T2 → ℝ) (ω v : ModulusOfContinuity),
      (∃ z₁ z₂ : T2, f z₁ ≠ f z₂) ∧
      (∀ t : ℝ, 0 < t → ω t / v t = t ^ (3 / 4 : ℝ)) ∧
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) ∧
      MemWeightedGeneralizedHolder f 1 ω ω 2 2 ∧
      (∀ m n : ℕ, 0 < m → 0 < n →
        MemWeightedGeneralizedHolder (evenApproxErr f m 2 n 2) 1 v v 2 2) ∧
      (∃ c > 0, ∀ m : ℕ, 0 < m →
        c * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          weightedHolderNorm (evenApproxErr f m 2 m 2) 1 v v 2 2) ∧
      ¬ (∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        weightedHolderNorm (evenApproxErr f m 2 n 2) 1 v v 2 2 ≤
          C * ((2 : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) +
               (2 : ℝ) * (ω (Real.pi / n) / v (Real.pi / n)))) := by
  have hnonconst : ∃ z₁ z₂ : T2, f₀ z₁ ≠ f₀ z₂ := by
    refine ⟨mkT2 0 0, mkT2 Real.pi 0, ?_⟩
    rw [f₀_mkT2, f₀_mkT2, g₀_zero, g₀_pi]
    norm_num
  have hratio : ∀ t : ℝ, 0 < t → ω₀ t / v₀ t = t ^ (3 / 4 : ℝ) := fun t ht ↦ by
    simp only [ω₀, v₀, ModulusOfContinuity.pow_apply, ← Real.rpow_sub ht]; norm_num
  refine ⟨f₀, ω₀, v₀, hnonconst, hratio, monotoneOn_ω₀_div_v₀,
    memWeightedGeneralizedHolder_f₀,
    fun m n _ _ ↦ memWeightedGeneralizedHolder_evenApproxErr_f₀ m n,
    ⟨1 / (49152 * Real.pi), by positivity, fun m hm ↦ weightedHolderNorm_evenApproxErr_f₀_ge hm⟩,
    ?_⟩
  rintro ⟨C, hC, hbound⟩
  let K : ℝ := 196608 * C * Real.pi ^ 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let m : ℕ := Nat.ceil (K ^ 4) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_gt : K ^ 4 < (m : ℝ) := by
    have hc : K ^ 4 ≤ (Nat.ceil (K ^ 4) : ℝ) := Nat.le_ceil _
    have hsucc : (m : ℝ) = (Nat.ceil (K ^ 4) : ℝ) + 1 := by
      dsimp only [m]; push_cast; ring
    linarith
  have hm_quarter_gt : K < (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hm_gt (by norm_num : (0 : ℝ) < 1 / 4)
    have hpow : (K ^ 4) ^ (1 / 4 : ℝ) = K := by
      rw [← Real.rpow_natCast K 4, ← Real.rpow_mul hK_pos.le]; norm_num
    linarith
  have hlow := weightedHolderNorm_evenApproxErr_f₀_ge hm_pos
  have hup := hbound m m hm_pos hm_pos
  have hpi_m : 0 < Real.pi / m := div_pos Real.pi_pos hm_cast_pos
  have hr_eq : ω₀ (Real.pi / m) / v₀ (Real.pi / m) =
      Real.pi ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [hratio _ hpi_m, Real.div_rpow Real.pi_pos.le hm_cast_pos.le,
      Real.rpow_neg hm_cast_pos.le, div_eq_mul_inv]
  rw [hr_eq] at hup
  have hcomb : (1 / (49152 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      4 * C * Real.pi ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
  have hm34_pos : 0 < (m : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hm_cast_pos _
  have hmul := mul_le_mul_of_nonneg_right hcomb hm34_pos.le
  have hleft_eq : (1 / (49152 * Real.pi)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ) =
      (1 / (49152 * Real.pi)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hm_cast_pos]; norm_num
  have hright_eq : 4 * C * Real.pi ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) *
      (m : ℝ) ^ (3 / 4 : ℝ) = 4 * C * Real.pi ^ (3 / 4 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hm_cast_pos]; norm_num
  rw [hleft_eq, hright_eq] at hmul
  have hpi_ge_one : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpi_rpow : Real.pi ^ (3 / 4 : ℝ) ≤ Real.pi :=
    (Real.rpow_le_rpow_of_exponent_le hpi_ge_one (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hm_quarter_le : (m : ℝ) ^ (1 / 4 : ℝ) ≤ K := by
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 49152 * Real.pi)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp1 : (49152 * Real.pi) * ((1 / (49152 * Real.pi)) * (m : ℝ) ^ (1 / 4 : ℝ)) =
        (m : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hpi_ne]
    have hsimp2 : (49152 * Real.pi) * (4 * C * Real.pi ^ (3 / 4 : ℝ)) ≤ K := by
      calc
        (49152 * Real.pi) * (4 * C * Real.pi ^ (3 / 4 : ℝ))
          ≤ (49152 * Real.pi) * (4 * C * Real.pi) := by gcongr
        _ = K := by dsimp [K]; ring
    linarith
  linarith

/-- Literal refutation of weighted Theorem 2 (, `main.tex:1938–1951`) restricted
to strictly positive weights `0 < β₁`, `0 < β₂`. -/
theorem not_the05_weighted_pos :
    ¬ (∀ (f : T2 → ℝ) (p : ℝ≥0∞) (ω v : ModulusOfContinuity) (β₁ β₂ : ℝ) (r q : ℕ),
      1 ≤ p → 0 < β₁ → 0 < β₂ → 0 < r → Even r → 0 < q → Even q →
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) →
      MemWeightedGeneralizedHolder f p ω ω β₁ β₂ →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        weightedHolderNorm (evenApproxErr f m r n q) p v v β₁ β₂ ≤
          C * ((r : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) +
               (q : ℝ) * (ω (Real.pi / n) / v (Real.pi / n)))) := by
  intro hAll
  obtain ⟨f, ω, v, _, _, hmono, hf, _, _, hfail⟩ := the05_counterexample_witness
  exact hfail (hAll f 1 ω v 2 2 2 2 le_rfl (by norm_num) (by norm_num)
    two_pos ⟨1, rfl⟩ two_pos ⟨1, rfl⟩ hmono hf)

/-- Literal refutation of weighted Theorem 2 (, `main.tex:1938–1951`) as stated
for `β₁, β₂ ≥ 0`. -/
theorem not_the05_weighted :
    ¬ (∀ (f : T2 → ℝ) (p : ℝ≥0∞) (ω v : ModulusOfContinuity) (β₁ β₂ : ℝ) (r q : ℕ),
      1 ≤ p → 0 ≤ β₁ → 0 ≤ β₂ → 0 < r → Even r → 0 < q → Even q →
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) →
      MemWeightedGeneralizedHolder f p ω ω β₁ β₂ →
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        weightedHolderNorm (evenApproxErr f m r n q) p v v β₁ β₂ ≤
          C * ((r : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) +
               (q : ℝ) * (ω (Real.pi / n) / v (Real.pi / n)))) := by
  intro hAll
  exact not_the05_weighted_pos fun f p ω v β₁ β₂ r q hp hβ₁ hβ₂ hr hrE hq hqE hmono hf ↦
    hAll f p ω v β₁ β₂ r q hp hβ₁.le hβ₂.le hr hrE hq hqE hmono hf

/-- Joint non-vacuity witness on `f₀` directly matching the standing hypotheses of the Case-2
counterexample in `not_the05_weighted` (`p = 1`, `β₁ = 2`, `β₂ = 2`, `r = q = 2`). -/
theorem the05_counterexample_nonvacuous :
    ∃ (f : T2 → ℝ) (p : ℝ≥0∞) (ω v : ModulusOfContinuity) (β₁ β₂ : ℝ) (r q : ℕ),
      (∃ z₁ z₂ : T2, f z₁ ≠ f z₂) ∧
      1 ≤ p ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < r ∧ Even r ∧ 0 < q ∧ Even q ∧
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) ∧
      MemWeightedGeneralizedHolder f p ω ω β₁ β₂ := by
  obtain ⟨f, ω, v, hnonconst, _, hmono, hf, _, _, _⟩ := the05_counterexample_witness
  exact ⟨f, 1, ω, v, 2, 2, 2, 2, hnonconst, le_rfl, by norm_num, by norm_num,
    two_pos, ⟨1, rfl⟩, two_pos, ⟨1, rfl⟩, hmono, hf⟩

end Papers.arxiv_2203_01989
