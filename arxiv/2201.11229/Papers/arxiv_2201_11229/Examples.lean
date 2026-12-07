/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229v1, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Initial Data Examples and Parameter Regimes for a Time-Fractional Schrödinger Equation

This module formalizes the initial-data integrability and sign condition together with the
three concrete initial-value problem examples from Section 3 of Alotaibi, Jleli, Ragusa, and
Samet (`arXiv:2201.11229`):

1. Real radial algebraic-decay data $f(x) = |x|^{-(N-1)}(1 + |x|^2)^{-1}$ in dimensions $N \ge 5$
   with $\alpha = 1/2$, $\gamma = -1/4$, $\lambda = 1$, and $1 < p < 1 + 1/N$.
2. Purely imaginary radial Gaussian-weighted data $f(x) = i |x|^{2-N} \exp(-|x|^2)$ in dimensions
   $N \ge 1$ with $\alpha = 1/2$, $\gamma = 1/N$, $\lambda = -1$, and
   $1 + 1/N < p < 1 + 2/N + 4/N^2$.
3. Real radial exponential data $f(x) = \exp(-|x|)$ in dimensions $N \ge 3$ with $\alpha = 1/2$,
   $\gamma = 1/(N-2)$, $\lambda = 1$, and $1 + 1/(N-2) < p < 1 + 2/(N-2)$.

Integrability and strict positivity of the resulting spatial integrals are established via a
dyadic annular decomposition on $\mathbb{R}^N$ using the Lebesgue measure of closed balls.

## Main declarations

* `Papers.arxiv_2201_11229.InitialSignCondition`: the $L^1(\mathbb{R}^N, \mathbb{C})$ and
  phase-rotated sign hypothesis on the initial datum $f$.
* `Papers.arxiv_2201_11229.example1Initial`, `initialSignCondition_example1Initial`,
  `example1_params_valid`: initial datum, sign condition, and exponent inequalities for the
  first regime ($N \ge 5$).
* `Papers.arxiv_2201_11229.example2Initial`, `initialSignCondition_example2Initial`,
  `example2_params_valid`: initial datum, sign condition, and exponent inequalities for the
  second regime ($N \ge 1$).
* `Papers.arxiv_2201_11229.example3Initial`, `initialSignCondition_example3Initial`,
  `example3_params_valid`: initial datum, sign condition, and exponent inequalities for the
  third regime ($N \ge 3$).

## Source correspondence

* Equation `(3.5)`: `InitialSignCondition`.
* Example 3.1: `example1Initial`, `initialSignCondition_example1Initial`,
  `example1_params_valid`.
* Example 3.2: `example2Initial`, `initialSignCondition_example2Initial`,
  `example2_params_valid`.
* Example 3.3: `example3Initial`, `initialSignCondition_example3Initial`,
  `example3_params_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_11229

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

/-! ### Initial-data integrability and sign condition -/

/-- The initial-data hypothesis on $f : \mathbb{R}^N \to \mathbb{C}$: $f$ is Bochner integrable,
with $\Re\lambda \int_{\mathbb{R}^N} (\cos(\pi\alpha/2)\Re f - \sin(\pi\alpha/2)\Im f)\,dx > 0$
or $\Im\lambda \int_{\mathbb{R}^N} (\sin(\pi\alpha/2)\Re f + \cos(\pi\alpha/2)\Im f)\,dx > 0$. -/
@[expose] def InitialSignCondition {N : ℕ} (α : ℝ) (lam : ℂ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  MeasureTheory.Integrable f ∧
    (lam.re * ∫ x, (Real.cos (Real.pi * α / 2) * (f x).re -
        Real.sin (Real.pi * α / 2) * (f x).im) > 0 ∨
      lam.im * ∫ x, (Real.sin (Real.pi * α / 2) * (f x).re +
        Real.cos (Real.pi * α / 2) * (f x).im) > 0)

/-- Unfolding lemma for `InitialSignCondition`. -/
theorem initialSignCondition_def {N : ℕ} (α : ℝ) (lam : ℂ) (f : EuclideanSpace ℝ (Fin N) → ℂ) :
    InitialSignCondition α lam f ↔
      MeasureTheory.Integrable f ∧
        (lam.re * ∫ x, (Real.cos (Real.pi * α / 2) * (f x).re -
            Real.sin (Real.pi * α / 2) * (f x).im) > 0 ∨
          lam.im * ∫ x, (Real.sin (Real.pi * α / 2) * (f x).re +
            Real.cos (Real.pi * α / 2) * (f x).im) > 0) :=
  Iff.rfl

/-- Sufficient condition for `InitialSignCondition (1 / 2) 1` on real-valued initial data. -/
theorem initialSignCondition_of_real_half {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_int : MeasureTheory.Integrable g) (hg_pos : 0 < ∫ x, g x) :
    InitialSignCondition (1 / 2) 1 (fun x => (g x : ℂ)) := by
  refine ⟨hg_int.ofReal, Or.inl ?_⟩
  have hpi : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  have hcos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hsimp :
      (∫ x, (Real.cos (Real.pi * (1 / 2 : ℝ) / 2) * ((g x : ℂ)).re -
        Real.sin (Real.pi * (1 / 2 : ℝ) / 2) * ((g x : ℂ)).im)) =
      Real.cos (Real.pi / 4) * ∫ x, g x := by
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hpi, integral_const_mul]
  rw [Complex.one_re, one_mul, hsimp]
  exact mul_pos hcos hg_pos

/-- Sufficient condition for `InitialSignCondition (1 / 2) (-1)` on purely imaginary data. -/
theorem initialSignCondition_of_imag_half {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_int : MeasureTheory.Integrable g) (hg_pos : 0 < ∫ x, g x) :
    InitialSignCondition (1 / 2) (-1) (fun x => Complex.I * (g x : ℂ)) := by
  refine ⟨hg_int.ofReal.const_mul Complex.I, Or.inl ?_⟩
  have hpi : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  have hsin : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hre : ∀ x, (Complex.I * (g x : ℂ)).re = 0 := fun x => by simp
  have him : ∀ x, (Complex.I * (g x : ℂ)).im = g x := fun x => by simp
  have hsimp :
      (∫ x, (Real.cos (Real.pi * (1 / 2 : ℝ) / 2) * (Complex.I * (g x : ℂ)).re -
        Real.sin (Real.pi * (1 / 2 : ℝ) / 2) * (Complex.I * (g x : ℂ)).im)) =
      -(Real.sin (Real.pi / 4) * ∫ x, g x) := by
    simp only [hre, him, mul_zero, zero_sub, hpi, integral_neg, integral_const_mul]
  rw [Complex.neg_re, Complex.one_re, hsimp]
  nlinarith [mul_pos hsin hg_pos]

/-! ### Dyadic annular decomposition on $\mathbb{R}^N$ -/

/-- Outer dyadic annulus $\{x \in \mathbb{R}^N : 2^k < \|x\| \le 2^{k+1}\}$. -/
private def outerAnnulus (N k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall 0 ((2 : ℝ) ^ (k + 1)) \ Metric.closedBall 0 ((2 : ℝ) ^ k)

/-- Inner dyadic annulus $\{x \in \mathbb{R}^N : 2^{-(k+1)} < \|x\| \le 2^{-k}\}$. -/
private def innerAnnulus (N k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall 0 (((2 : ℝ)⁻¹) ^ k) \ Metric.closedBall 0 (((2 : ℝ)⁻¹) ^ (k + 1))

private lemma measurableSet_outerAnnulus (N k : ℕ) : MeasurableSet (outerAnnulus N k) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

private lemma measurableSet_innerAnnulus (N k : ℕ) : MeasurableSet (innerAnnulus N k) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

private lemma mem_outerAnnulus_iff {N k : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ outerAnnulus N k ↔ (2 : ℝ) ^ k < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (k + 1) := by
  simp [outerAnnulus, not_le, and_comm]

private lemma mem_innerAnnulus_iff {N k : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ innerAnnulus N k ↔ ((2 : ℝ)⁻¹) ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ ((2 : ℝ)⁻¹) ^ k := by
  simp [innerAnnulus, not_le, and_comm]

private lemma volume_outerAnnulus_le (N k : ℕ) :
    volume (outerAnnulus N k) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ N) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  calc
    volume (outerAnnulus N k)
      ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (k + 1))) :=
        measure_mono Set.sdiff_subset
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
        Measure.addHaar_closedBall volume 0 (by positivity)
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ N) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        rw [finrank_euclideanSpace_fin]

private lemma volume_innerAnnulus_le (N k : ℕ) :
    volume (innerAnnulus N k) ≤
      ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ N) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  calc
    volume (innerAnnulus N k)
      ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (((2 : ℝ)⁻¹) ^ k)) :=
        measure_mono Set.sdiff_subset
    _ = ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
        Measure.addHaar_closedBall volume 0 (by positivity)
    _ = ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ N) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        rw [finrank_euclideanSpace_fin]

private lemma exists_outerAnnulus_of_one_lt_norm {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : 1 < ‖x‖) : ∃ k : ℕ, x ∈ outerAnnulus N k := by
  have hex : ∃ m : ℕ, ‖x‖ ≤ (2 : ℝ) ^ m :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop ‖x‖)).exists
  obtain ⟨m, hm⟩ := hex
  induction m with
  | zero =>
    rw [pow_zero] at hm
    linarith
  | succ k ih =>
    by_cases hk : (2 : ℝ) ^ k < ‖x‖
    · exact ⟨k, mem_outerAnnulus_iff.mpr ⟨hk, hm⟩⟩
    · push Not at hk
      exact ih hk

private lemma exists_innerAnnulus_of_norm_le_one {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1) : ∃ k : ℕ, x ∈ innerAnnulus N k := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlt1 : ((2 : ℝ)⁻¹) < 1 := by norm_num
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
  have hex : ∃ m : ℕ, ((2 : ℝ)⁻¹) ^ (m + 1) < ‖x‖ := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1).eventually
      (eventually_lt_nhds hnorm)
    obtain ⟨m, hm⟩ := ht.exists
    refine ⟨m, lt_of_le_of_lt ?_ hm⟩
    exact pow_le_pow_of_le_one hnonneg hlt1.le (Nat.le_succ m)
  obtain ⟨m, hm⟩ := hex
  induction m with
  | zero =>
    refine ⟨0, mem_innerAnnulus_iff.mpr ⟨hm, ?_⟩⟩
    simpa using hx1
  | succ k ih =>
    by_cases hk : ‖x‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1)
    · exact ⟨k + 1, mem_innerAnnulus_iff.mpr ⟨hm, hk⟩⟩
    · push Not at hk
      exact ih hk

private lemma compl_singleton_zero_subset_dyadic (N : ℕ) :
    ({(0 : EuclideanSpace ℝ (Fin N))}ᶜ) ⊆
      (⋃ k : ℕ, outerAnnulus N k) ∪ (⋃ k : ℕ, innerAnnulus N k) := by
  intro x hx
  rw [mem_compl_iff, mem_singleton_iff] at hx
  by_cases h1 : 1 < ‖x‖
  · obtain ⟨k, hk⟩ := exists_outerAnnulus_of_one_lt_norm h1
    exact Or.inl (mem_iUnion.mpr ⟨k, hk⟩)
  · push Not at h1
    obtain ⟨k, hk⟩ := exists_innerAnnulus_of_norm_le_one hx h1
    exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)

private lemma nontrivial_euclideanSpace_fin {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma integrable_of_dyadic_annuli {N : ℕ} (hN : 1 ≤ N) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {C_out ρ_out C_in ρ_in : ℝ}
    (hC_out : 0 ≤ C_out) (hρ_out0 : 0 ≤ ρ_out) (hρ_out1 : ρ_out < 1)
    (hC_in : 0 ≤ C_in) (hρ_in0 : 0 ≤ ρ_in) (hρ_in1 : ρ_in < 1)
    (h_out : ∀ k : ℕ, ∀ x ∈ outerAnnulus N k,
      g x * ((2 : ℝ) ^ (k + 1)) ^ N ≤ C_out * ρ_out ^ k)
    (h_in : ∀ k : ℕ, ∀ x ∈ innerAnnulus N k,
      g x * (((2 : ℝ)⁻¹) ^ k) ^ N ≤ C_in * ρ_in ^ k) :
    MeasureTheory.Integrable g := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fin hN
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hen : (∫⁻ x, ‖g x‖ₑ) = ∫⁻ x, ENNReal.ofReal (g x) :=
    lintegral_eNorm_of_nonneg hg_nonneg
  rw [hen]
  have hzero : volume ({(0 : EuclideanSpace ℝ (Fin N))} : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
    measure_singleton (0 : EuclideanSpace ℝ (Fin N))
  have hae_set : (univ : Set (EuclideanSpace ℝ (Fin N))) =ᵐ[volume]
      ({(0 : EuclideanSpace ℝ (Fin N))}ᶜ) := by
    rw [ae_eq_set]
    simp [hzero]
  have h_ae_eq : (∫⁻ x, ENNReal.ofReal (g x)) =
      ∫⁻ x in ({(0 : EuclideanSpace ℝ (Fin N))}ᶜ), ENNReal.ofReal (g x) := by
    rw [← setLIntegral_univ]
    exact setLIntegral_congr hae_set
  rw [h_ae_eq]
  set ω := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω : ω < ⊤ := measure_ball_lt_top
  have h_out_term : ∀ k : ℕ,
      (∫⁻ x in outerAnnulus N k, ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (C_out * ρ_out ^ k) * ω := by
    intro k
    have hpos : 0 < ((2 : ℝ) ^ (k + 1)) ^ N := by positivity
    have hle : ∀ x ∈ outerAnnulus N k,
        ENNReal.ofReal (g x) ≤ ENNReal.ofReal (C_out * ρ_out ^ k / ((2 : ℝ) ^ (k + 1)) ^ N) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hpos]
      exact h_out k x hx
    calc
      (∫⁻ x in outerAnnulus N k, ENNReal.ofReal (g x))
        ≤ ∫⁻ _ in outerAnnulus N k,
            ENNReal.ofReal (C_out * ρ_out ^ k / ((2 : ℝ) ^ (k + 1)) ^ N) :=
          setLIntegral_mono' (measurableSet_outerAnnulus N k) hle
      _ = ENNReal.ofReal (C_out * ρ_out ^ k / ((2 : ℝ) ^ (k + 1)) ^ N) *
            volume (outerAnnulus N k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C_out * ρ_out ^ k / ((2 : ℝ) ^ (k + 1)) ^ N) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ N) * ω) := by
          gcongr
          exact volume_outerAnnulus_le N k
      _ = (ENNReal.ofReal (C_out * ρ_out ^ k / ((2 : ℝ) ^ (k + 1)) ^ N) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ N)) * ω := by
          rw [mul_assoc]
      _ = ENNReal.ofReal (C_out * ρ_out ^ k) * ω := by
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC_out (pow_nonneg hρ_out0 k)) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
  have h_in_term : ∀ k : ℕ,
      (∫⁻ x in innerAnnulus N k, ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (C_in * ρ_in ^ k) * ω := by
    intro k
    have hpos : 0 < (((2 : ℝ)⁻¹) ^ k) ^ N := by positivity
    have hle : ∀ x ∈ innerAnnulus N k,
        ENNReal.ofReal (g x) ≤ ENNReal.ofReal (C_in * ρ_in ^ k / (((2 : ℝ)⁻¹) ^ k) ^ N) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hpos]
      exact h_in k x hx
    calc
      (∫⁻ x in innerAnnulus N k, ENNReal.ofReal (g x))
        ≤ ∫⁻ _ in innerAnnulus N k,
            ENNReal.ofReal (C_in * ρ_in ^ k / (((2 : ℝ)⁻¹) ^ k) ^ N) :=
          setLIntegral_mono' (measurableSet_innerAnnulus N k) hle
      _ = ENNReal.ofReal (C_in * ρ_in ^ k / (((2 : ℝ)⁻¹) ^ k) ^ N) *
            volume (innerAnnulus N k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C_in * ρ_in ^ k / (((2 : ℝ)⁻¹) ^ k) ^ N) *
            (ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ N) * ω) := by
          gcongr
          exact volume_innerAnnulus_le N k
      _ = (ENNReal.ofReal (C_in * ρ_in ^ k / (((2 : ℝ)⁻¹) ^ k) ^ N) *
            ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ k) ^ N)) * ω := by
          rw [mul_assoc]
      _ = ENNReal.ofReal (C_in * ρ_in ^ k) * ω := by
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC_in (pow_nonneg hρ_in0 k)) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
  have h_sum_out : (∑' k : ℕ, ∫⁻ x in outerAnnulus N k, ENNReal.ofReal (g x)) < ⊤ := by
    calc
      (∑' k : ℕ, ∫⁻ x in outerAnnulus N k, ENNReal.ofReal (g x))
        ≤ ∑' k : ℕ, (ENNReal.ofReal (C_out * ρ_out ^ k) * ω) :=
          tsum_le_tsum h_out_term
      _ = (∑' k : ℕ, ENNReal.ofReal (C_out * ρ_out ^ k)) * ω :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k : ℕ, C_out * ρ_out ^ k) * ω := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg hC_out (pow_nonneg hρ_out0 k))
            ((summable_geometric_of_lt_one hρ_out0 hρ_out1).mul_left C_out)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  have h_sum_in : (∑' k : ℕ, ∫⁻ x in innerAnnulus N k, ENNReal.ofReal (g x)) < ⊤ := by
    calc
      (∑' k : ℕ, ∫⁻ x in innerAnnulus N k, ENNReal.ofReal (g x))
        ≤ ∑' k : ℕ, (ENNReal.ofReal (C_in * ρ_in ^ k) * ω) :=
          tsum_le_tsum h_in_term
      _ = (∑' k : ℕ, ENNReal.ofReal (C_in * ρ_in ^ k)) * ω :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k : ℕ, C_in * ρ_in ^ k) * ω := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg hC_in (pow_nonneg hρ_in0 k))
            ((summable_geometric_of_lt_one hρ_in0 hρ_in1).mul_left C_in)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  calc
    (∫⁻ x in ({(0 : EuclideanSpace ℝ (Fin N))}ᶜ), ENNReal.ofReal (g x))
      ≤ ∫⁻ x in ((⋃ k : ℕ, outerAnnulus N k) ∪ (⋃ k : ℕ, innerAnnulus N k)),
          ENNReal.ofReal (g x) :=
        lintegral_mono_set (compl_singleton_zero_subset_dyadic N)
    _ ≤ (∫⁻ x in (⋃ k : ℕ, outerAnnulus N k), ENNReal.ofReal (g x)) +
          (∫⁻ x in (⋃ k : ℕ, innerAnnulus N k), ENNReal.ofReal (g x)) :=
        lintegral_union_le _ _ _
    _ ≤ (∑' k : ℕ, ∫⁻ x in outerAnnulus N k, ENNReal.ofReal (g x)) +
          (∑' k : ℕ, ∫⁻ x in innerAnnulus N k, ENNReal.ofReal (g x)) :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h_sum_out, h_sum_in⟩

/-- Strict positivity of the total integral of a nonnegative integrable function bounded below
by a positive constant on the unit-to-two open annulus $\{x \in \mathbb{R}^N : 1 < \|x\| < 2\}$. -/
private lemma integral_pos_of_annulus_bound {N : ℕ} (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_int : MeasureTheory.Integrable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {c : ℝ} (hc : 0 < c)
    (h_lower : ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → ‖x‖ < 2 → c ≤ g x) :
    0 < ∫ x, g x := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_fin hN
  let U : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 2 \ Metric.closedBall 0 1
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_nonempty : U.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin N))
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((3 / 2 : ℝ) / ‖v‖) • v, ?_⟩
    have hnorm_u : ‖((3 / 2 : ℝ) / ‖v‖) • v‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hvn),
        div_mul_cancel₀ _ hvn.ne']
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hnorm_u]
    constructor <;> norm_num
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_nonempty
  have hU_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
  have hU_real_pos : 0 < volume.real U := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
  have h_set_int : c * volume.real U ≤ ∫ x in U, g x := by
    calc
      c * volume.real U = ∫ _ in U, c := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in U, g x := by
        refine setIntegral_mono_on (integrableOn_const (hs := hU_lt_top.ne))
          hg_int.integrableOn hU_meas (fun x hx => ?_)
        rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
        exact h_lower x hx.2 hx.1
  calc
    0 < c * volume.real U := mul_pos hc hU_real_pos
    _ ≤ ∫ x in U, g x := h_set_int
    _ ≤ ∫ x, g x := setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)

/-- Polynomial decay bound $\exp(-u) \le m^m u^{-m}$ for $u > 0$ and $m \ge 1$. -/
private lemma exp_neg_le_pow_div {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-u) ≤ (m : ℝ) ^ m * (u ^ m)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (u / (m : ℝ))]
  have h2 : (u / (m : ℝ)) ^ m ≤ Real.exp u := by
    calc
      (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (u / (m : ℝ))) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp u := by
        rw [mul_div_cancel₀ _ hm_pos.ne']
  rw [Real.exp_neg]
  have h3 : (u / (m : ℝ)) ^ m = u ^ m * ((m : ℝ) ^ m)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
  have hpos_lhs : 0 < u ^ m * ((m : ℝ) ^ m)⁻¹ := by positivity
  calc
    (Real.exp u)⁻¹ ≤ (u ^ m * ((m : ℝ) ^ m)⁻¹)⁻¹ :=
      inv_anti₀ hpos_lhs (h3 ▸ h2)
    _ = (m : ℝ) ^ m * (u ^ m)⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]

/-! ### First initial-value regime ($N \ge 5$) -/

/-- Radial algebraic-decay initial datum $f(x) = |x|^{-(N-1)}(1 + |x|^2)^{-1}$ on $\mathbb{R}^N$. -/
@[expose] def example1Initial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2))⁻¹ : ℝ)

/-- Real magnitude function underlying `example1Initial`. -/
private def example1Radial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2))⁻¹

private lemma outer_algebra_ex1 (N k : ℕ) :
    (((2 : ℝ) ^ k) ^ (N + 1))⁻¹ * ((2 : ℝ) ^ (k + 1)) ^ N = (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k := by
  have h1 : ((2 : ℝ) ^ k) ^ (N + 1) = ((2 : ℝ) ^ k) ^ N * (2 : ℝ) ^ k := by
    rw [pow_succ]
  have h2 : ((2 : ℝ) ^ (k + 1)) ^ N = (2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ N := by
    rw [pow_succ', mul_pow]
  rw [h1, h2, mul_inv, inv_pow]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ N := by positivity
  field_simp

private lemma inner_algebra_ex1 {N : ℕ} (hN : 5 ≤ N) (k : ℕ) :
    ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1))⁻¹ * (((2 : ℝ)⁻¹) ^ k) ^ N =
      (2 : ℝ) ^ (N - 1) * ((2 : ℝ)⁻¹) ^ k := by
  have h1 : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1) =
      (((2 : ℝ) ^ k) ^ (N - 1) * (2 : ℝ) ^ (N - 1))⁻¹ := by
    rw [pow_succ, mul_pow, inv_pow, inv_pow, inv_pow, mul_inv]
  have h2 : (((2 : ℝ)⁻¹) ^ k) ^ N =
      (((2 : ℝ) ^ k) ^ (N - 1) * (2 : ℝ) ^ k)⁻¹ := by
    have hN1 : N = (N - 1) + 1 := by omega
    calc
      (((2 : ℝ)⁻¹) ^ k) ^ N = (((2 : ℝ)⁻¹) ^ k) ^ ((N - 1) + 1) := by rw [← hN1]
      _ = (((2 : ℝ)⁻¹) ^ k) ^ (N - 1) * ((2 : ℝ)⁻¹) ^ k := by rw [pow_succ]
      _ = (((2 : ℝ) ^ k) ^ (N - 1) * (2 : ℝ) ^ k)⁻¹ := by
        rw [inv_pow, inv_pow, mul_inv]
  rw [h1, h2, inv_inv, mul_inv, inv_pow]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ (N - 1) := by positivity
  field_simp

private lemma integrable_example1Radial {N : ℕ} (hN : 5 ≤ N) :
    MeasureTheory.Integrable (example1Radial N) := by
  refine integrable_of_dyadic_annuli (by omega) (by unfold example1Radial; fun_prop)
    (fun x => inv_nonneg.mpr (mul_nonneg (pow_nonneg (norm_nonneg x) _) (by positivity)))
    (C_out := (2 : ℝ) ^ N) (ρ_out := (2 : ℝ)⁻¹)
    (by positivity) (by positivity) (by norm_num)
    (C_in := (2 : ℝ) ^ (N - 1)) (ρ_in := (2 : ℝ)⁻¹)
    (by positivity) (by positivity) (by norm_num) ?_ ?_
  · intro k x hx
    obtain ⟨hk_lo, _⟩ := mem_outerAnnulus_iff.mp hx
    have hpow_ge : ((2 : ℝ) ^ k) ^ (N + 1) ≤ ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) := by
      calc
        ((2 : ℝ) ^ k) ^ (N + 1) = ((2 : ℝ) ^ k) ^ (N - 1) * ((2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ ‖x‖ ^ (N - 1) * ‖x‖ ^ 2 := by gcongr
        _ ≤ ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) := by
          gcongr
          linarith
    have hden_pos : 0 < ((2 : ℝ) ^ k) ^ (N + 1) := by positivity
    calc
      example1Radial N x * ((2 : ℝ) ^ (k + 1)) ^ N
        ≤ (((2 : ℝ) ^ k) ^ (N + 1))⁻¹ * ((2 : ℝ) ^ (k + 1)) ^ N := by
          dsimp only [example1Radial]
          gcongr
      _ = (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k := outer_algebra_ex1 N k
  · intro k x hx
    obtain ⟨hk_lo, _⟩ := mem_innerAnnulus_iff.mp hx
    have hpow_ge : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1) ≤ ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) := by
      calc
        (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1) ≤ ‖x‖ ^ (N - 1) * 1 := by
          rw [mul_one]
          exact pow_le_pow_left₀ (by positivity) hk_lo.le (N - 1)
        _ ≤ ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) := by
          gcongr
          linarith [sq_nonneg ‖x‖]
    have hden_pos : 0 < (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1) := by positivity
    calc
      example1Radial N x * (((2 : ℝ)⁻¹) ^ k) ^ N
        ≤ ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ (N - 1))⁻¹ * (((2 : ℝ)⁻¹) ^ k) ^ N := by
          dsimp only [example1Radial]
          gcongr
      _ = (2 : ℝ) ^ (N - 1) * ((2 : ℝ)⁻¹) ^ k := inner_algebra_ex1 hN k

/-- Verification of the initial-data integrability and sign condition for `example1Initial`. -/
theorem initialSignCondition_example1Initial {N : ℕ} (hN : 5 ≤ N) :
    InitialSignCondition (1 / 2) 1 (example1Initial N) := by
  have hg_int := integrable_example1Radial hN
  refine initialSignCondition_of_real_half hg_int ?_
  refine integral_pos_of_annulus_bound (by omega) hg_int
    (fun x => inv_nonneg.mpr (mul_nonneg (pow_nonneg (norm_nonneg x) _) (by positivity)))
    (c := ((2 : ℝ) ^ (N - 1) * 5)⁻¹) (by positivity) (fun x hx1 hx2 => ?_)
  have hden_le : ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) ≤ (2 : ℝ) ^ (N - 1) * 5 := by
    have h1 : ‖x‖ ^ (N - 1) ≤ (2 : ℝ) ^ (N - 1) :=
      pow_le_pow_left₀ (norm_nonneg x) hx2.le (N - 1)
    have h2 : 1 + ‖x‖ ^ 2 ≤ 5 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hden_pos : 0 < ‖x‖ ^ (N - 1) * (1 + ‖x‖ ^ 2) := by
    have : 0 < ‖x‖ := lt_trans zero_lt_one hx1
    positivity
  exact inv_anti₀ hden_pos hden_le

/-- Verification of the exponent inequalities for the first regime ($N \ge 5$). -/
theorem example1_params_valid {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 1 + 1 / (N : ℝ)) :
    (-1 / 4 : ℝ) > -(1 / 2 : ℝ) ∧ (-1 / 4 : ℝ) * ((N : ℝ) * (1 / 2) - 2) < 2 * (1 / 2 : ℝ) ∧
      max (1 : ℝ) (1 + (-1 / 4 : ℝ)) < p ∧
      p < 1 + 2 * ((1 / 2 : ℝ) + (-1 / 4 : ℝ)) / ((N : ℝ) * (1 / 2)) := by
  have hN_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨by norm_num, by linarith, ?_, ?_⟩
  · have hmax : max (1 : ℝ) (1 + (-1 / 4 : ℝ)) = 1 := by norm_num
    rwa [hmax]
  · have hrhs : 1 + 2 * ((1 / 2 : ℝ) + (-1 / 4 : ℝ)) / ((N : ℝ) * (1 / 2)) = 1 + 1 / (N : ℝ) := by
      field_simp
      ring
    rwa [hrhs]

/-! ### Second initial-value regime ($N \ge 1$) -/

/-- Purely imaginary Gaussian-weighted initial datum $f(x) = i |x|^{2-N} \exp(-|x|^2)$. -/
@[expose] def example2Initial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  Complex.I * ((‖x‖ ^ ((2 : ℝ) - (N : ℝ)) * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)

/-- Real magnitude function underlying `example2Initial`. -/
private def example2Radial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖x‖ ^ ((2 : ℝ) - (N : ℝ)) * Real.exp (-‖x‖ ^ 2)

private lemma rpow_two_sub_nat_eq {r : ℝ} (hr : 0 < r) (N : ℕ) :
    r ^ ((2 : ℝ) - (N : ℝ)) = r ^ 2 * (r ^ N)⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_two, Real.rpow_neg hr.le, Real.rpow_natCast]

private lemma outer_algebra_ex2 (N k : ℕ) :
    4 * (4 : ℝ) ^ k * 1 * (((N + 3 : ℕ) : ℝ) ^ (N + 3) * (((4 : ℝ) ^ (N + 3))⁻¹) ^ k) *
      ((2 : ℝ) ^ (k + 1)) ^ N ≤
        4 * (2 : ℝ) ^ N * ((N + 3 : ℕ) : ℝ) ^ (N + 3) * ((16 : ℝ)⁻¹) ^ k := by
  have h2N_le_4N : ((2 : ℝ) ^ k) ^ N ≤ ((4 : ℝ) ^ k) ^ N :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k) N
  have h2k1 : ((2 : ℝ) ^ (k + 1)) ^ N = (2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ N := by
    rw [pow_succ', mul_pow]
  have h4N3 : (((4 : ℝ) ^ (N + 3))⁻¹) ^ k = (((4 : ℝ) ^ k) ^ N * (4 : ℝ) ^ k * (16 : ℝ) ^ k)⁻¹ := by
    rw [inv_pow]
    congr 1
    have hpow4 : (4 : ℝ) ^ (N + 3) = (4 : ℝ) ^ N * 4 * 16 := by
      rw [pow_add]
      norm_num
      ring
    rw [hpow4, mul_pow, mul_pow]
    have hcomm : ((4 : ℝ) ^ N) ^ k = ((4 : ℝ) ^ k) ^ N := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have h16 : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      have : (16 : ℝ) = 4 * 4 := by norm_num
      rw [this, mul_pow]
    rw [hcomm, h16]
  calc
    4 * (4 : ℝ) ^ k * 1 * (((N + 3 : ℕ) : ℝ) ^ (N + 3) * (((4 : ℝ) ^ (N + 3))⁻¹) ^ k) *
        ((2 : ℝ) ^ (k + 1)) ^ N
      ≤ 4 * (4 : ℝ) ^ k * 1 * (((N + 3 : ℕ) : ℝ) ^ (N + 3) * (((4 : ℝ) ^ (N + 3))⁻¹) ^ k) *
          ((2 : ℝ) ^ N * ((4 : ℝ) ^ k) ^ N) := by
        rw [h2k1]
        gcongr
    _ = 4 * (2 : ℝ) ^ N * ((N + 3 : ℕ) : ℝ) ^ (N + 3) * ((16 : ℝ)⁻¹) ^ k := by
        rw [h4N3, inv_pow]
        have hp1 : (0 : ℝ) < ((4 : ℝ) ^ k) ^ N := by positivity
        have hp2 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hp3 : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
        field_simp

private lemma inner_algebra_ex2 (N k : ℕ) :
    ((4 : ℝ)⁻¹) ^ k * ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ N)⁻¹ * 1 * (((2 : ℝ)⁻¹) ^ k) ^ N =
      (2 : ℝ) ^ N * ((4 : ℝ)⁻¹) ^ k := by
  have h1 : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ N = (((2 : ℝ) ^ k) ^ N * (2 : ℝ) ^ N)⁻¹ := by
    rw [pow_succ, mul_pow, inv_pow, inv_pow, inv_pow, mul_inv]
  have h2 : (((2 : ℝ)⁻¹) ^ k) ^ N = (((2 : ℝ) ^ k) ^ N)⁻¹ := by
    rw [inv_pow, inv_pow]
  rw [h1, h2, inv_inv]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ N := by positivity
  field_simp

private lemma integrable_example2Radial {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.Integrable (example2Radial N) := by
  refine integrable_of_dyadic_annuli hN (by unfold example2Radial; fun_prop)
    (fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.exp_nonneg _))
    (C_out := 4 * (2 : ℝ) ^ N * ((N + 3 : ℕ) : ℝ) ^ (N + 3))
    (ρ_out := (16 : ℝ)⁻¹)
    (by positivity) (by positivity) (by norm_num)
    (C_in := (2 : ℝ) ^ N) (ρ_in := (4 : ℝ)⁻¹)
    (by positivity) (by positivity) (by norm_num) ?_ ?_
  · intro k x hx
    obtain ⟨hk_lo, hk_hi⟩ := mem_outerAnnulus_iff.mp hx
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hk_lo
    have h1_le : (1 : ℝ) ≤ ‖x‖ := le_trans (one_le_pow₀ (by norm_num)) hk_lo.le
    have hN_ge1 : (1 : ℝ) ≤ ‖x‖ ^ N := one_le_pow₀ h1_le
    have hexp := exp_neg_le_pow_div (u := ‖x‖ ^ 2) (by positivity) (m := N + 3) (by omega)
    have h4k_lt : (4 : ℝ) ^ k < ‖x‖ ^ 2 := by
      calc
        (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        _ < ‖x‖ ^ 2 := by gcongr
    have hsq_le : ‖x‖ ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
      have h2k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h2k1_sq : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 := by
        rw [pow_succ]
        ring
      calc
        ‖x‖ ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by gcongr
        _ = 4 * ((2 : ℝ) ^ k) ^ 2 := h2k1_sq
        _ = 4 * (4 : ℝ) ^ k := by rw [h2k]
    have hpow_le : ((4 : ℝ) ^ (N + 3)) ^ k ≤ (‖x‖ ^ 2) ^ (N + 3) := by
      calc
        ((4 : ℝ) ^ (N + 3)) ^ k = ((4 : ℝ) ^ k) ^ (N + 3) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (‖x‖ ^ 2) ^ (N + 3) := pow_le_pow_left₀ (by positivity) h4k_lt.le _
    have hexp_bound : Real.exp (-‖x‖ ^ 2) ≤
        ((N + 3 : ℕ) : ℝ) ^ (N + 3) * (((4 : ℝ) ^ (N + 3))⁻¹) ^ k := by
      refine hexp.trans ?_
      rw [inv_pow]
      have hpos : 0 < ((4 : ℝ) ^ (N + 3)) ^ k := by positivity
      gcongr
    dsimp only [example2Radial]
    rw [rpow_two_sub_nat_eq hx_pos N]
    have hinv_le : (‖x‖ ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge1
    calc
      ‖x‖ ^ 2 * (‖x‖ ^ N)⁻¹ * Real.exp (-‖x‖ ^ 2) * ((2 : ℝ) ^ (k + 1)) ^ N
        ≤ (4 * (4 : ℝ) ^ k) * 1 *
            (((N + 3 : ℕ) : ℝ) ^ (N + 3) * (((4 : ℝ) ^ (N + 3))⁻¹) ^ k) *
            ((2 : ℝ) ^ (k + 1)) ^ N := by
          gcongr
      _ ≤ 4 * (2 : ℝ) ^ N * ((N + 3 : ℕ) : ℝ) ^ (N + 3) * ((16 : ℝ)⁻¹) ^ k :=
          outer_algebra_ex2 N k
  · intro k x hx
    obtain ⟨hk_lo, hk_hi⟩ := mem_innerAnnulus_iff.mp hx
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hk_lo
    have hsq_le : ‖x‖ ^ 2 ≤ ((4 : ℝ)⁻¹) ^ k := by
      calc
        ‖x‖ ^ 2 ≤ (((2 : ℝ)⁻¹) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hk_hi 2
        _ = ((4 : ℝ)⁻¹) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
    have hpow_ge : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ N ≤ ‖x‖ ^ N :=
      pow_le_pow_left₀ (by positivity) hk_lo.le N
    have hexp_le : Real.exp (-‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
    dsimp only [example2Radial]
    rw [rpow_two_sub_nat_eq hx_pos N]
    have hden_pos : 0 < (((2 : ℝ)⁻¹) ^ (k + 1)) ^ N := by positivity
    calc
      ‖x‖ ^ 2 * (‖x‖ ^ N)⁻¹ * Real.exp (-‖x‖ ^ 2) * (((2 : ℝ)⁻¹) ^ k) ^ N
        ≤ ((4 : ℝ)⁻¹) ^ k * ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ N)⁻¹ * 1 * (((2 : ℝ)⁻¹) ^ k) ^ N := by
          gcongr
      _ = (2 : ℝ) ^ N * ((4 : ℝ)⁻¹) ^ k := inner_algebra_ex2 N k

/-- Verification of the initial-data integrability and sign condition for `example2Initial`. -/
theorem initialSignCondition_example2Initial {N : ℕ} (hN : 1 ≤ N) :
    InitialSignCondition (1 / 2) (-1) (example2Initial N) := by
  have hg_int := integrable_example2Radial hN
  refine initialSignCondition_of_imag_half hg_int ?_
  refine integral_pos_of_annulus_bound hN hg_int
    (fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.exp_nonneg _))
    (c := ((2 : ℝ) ^ N)⁻¹ * Real.exp (-4)) (by positivity) (fun x hx1 hx2 => ?_)
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
  rw [rpow_two_sub_nat_eq hx_pos N]
  have h1 : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ (‖x‖ ^ N)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg x) hx2.le N)
  have h3 : Real.exp (-4) ≤ Real.exp (-‖x‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    ((2 : ℝ) ^ N)⁻¹ * Real.exp (-4)
      = 1 * ((2 : ℝ) ^ N)⁻¹ * Real.exp (-4) := by ring
    _ ≤ ‖x‖ ^ 2 * (‖x‖ ^ N)⁻¹ * Real.exp (-‖x‖ ^ 2) := by gcongr

/-- Verification of the exponent inequalities for the second regime ($N \ge 1$). -/
theorem example2_params_valid {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp1 : 1 + 1 / (N : ℝ) < p)
    (hp2 : p < 1 + 2 / (N : ℝ) + 4 / (N : ℝ) ^ 2) :
    (0 : ℝ) < 1 / (N : ℝ) ∧ (1 / (N : ℝ)) * ((N : ℝ) * (1 / 2) - 2) < 2 * (1 / 2 : ℝ) ∧
      1 + (1 / (N : ℝ)) < p ∧
      p < max (1 + 2 * ((1 / 2 : ℝ) + 1 / (N : ℝ)) / ((N : ℝ) * (1 / 2)))
        (1 + (1 / (N : ℝ)) / (1 / 2 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by positivity, ?_, hp1, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    linarith
  · have hrhs :
        1 + 2 * ((1 / 2 : ℝ) + 1 / (N : ℝ)) / ((N : ℝ) * (1 / 2)) =
          1 + 2 / (N : ℝ) + 4 / (N : ℝ) ^ 2 := by
      field_simp
      ring
    exact lt_max_of_lt_left (hrhs ▸ hp2)

/-! ### Third initial-value regime ($N \ge 3$) -/

/-- Radial exponential initial datum $f(x) = \exp(-|x|)$ on $\mathbb{R}^N$. -/
@[expose] def example3Initial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (Real.exp (-‖x‖) : ℂ)

/-- Real magnitude function underlying `example3Initial`. -/
private def example3Radial (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-‖x‖)

private lemma outer_algebra_ex3 (N k : ℕ) :
    (((N + 1 : ℕ) : ℝ) ^ (N + 1) * (((2 : ℝ) ^ (N + 1))⁻¹) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ N =
      (2 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) ^ (N + 1) * ((2 : ℝ)⁻¹) ^ k := by
  have h1 : (((2 : ℝ) ^ (N + 1))⁻¹) ^ k = (((2 : ℝ) ^ k) ^ N * (2 : ℝ) ^ k)⁻¹ := by
    rw [inv_pow]
    congr 1
    rw [pow_succ, mul_pow]
    have hcomm : ((2 : ℝ) ^ N) ^ k = ((2 : ℝ) ^ k) ^ N := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hcomm]
  have h2 : ((2 : ℝ) ^ (k + 1)) ^ N = (2 : ℝ) ^ N * ((2 : ℝ) ^ k) ^ N := by
    rw [pow_succ', mul_pow]
  rw [h1, h2, inv_pow]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ N := by positivity
  field_simp

private lemma integrable_example3Radial {N : ℕ} (hN : 3 ≤ N) :
    MeasureTheory.Integrable (example3Radial N) := by
  refine integrable_of_dyadic_annuli (by omega) (by unfold example3Radial; fun_prop)
    (fun x => Real.exp_nonneg _)
    (C_out := (2 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) ^ (N + 1))
    (ρ_out := (2 : ℝ)⁻¹)
    (by positivity) (by positivity) (by norm_num)
    (C_in := 1) (ρ_in := ((2 : ℝ)⁻¹) ^ N)
    zero_le_one (by positivity)
    (pow_lt_one₀ (by positivity) (by norm_num) (by omega)) ?_ ?_
  · intro k x hx
    obtain ⟨hk_lo, _⟩ := mem_outerAnnulus_iff.mp hx
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hk_lo
    have hexp := exp_neg_le_pow_div (u := ‖x‖) hx_pos (m := N + 1) (by omega)
    have hpow_le : ((2 : ℝ) ^ (N + 1)) ^ k ≤ ‖x‖ ^ (N + 1) := by
      calc
        ((2 : ℝ) ^ (N + 1)) ^ k = ((2 : ℝ) ^ k) ^ (N + 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ‖x‖ ^ (N + 1) := pow_le_pow_left₀ (by positivity) hk_lo.le _
    have hexp_bound : Real.exp (-‖x‖) ≤
        ((N + 1 : ℕ) : ℝ) ^ (N + 1) * (((2 : ℝ) ^ (N + 1))⁻¹) ^ k := by
      refine hexp.trans ?_
      rw [inv_pow]
      have hpos : 0 < ((2 : ℝ) ^ (N + 1)) ^ k := by positivity
      gcongr
    dsimp only [example3Radial]
    calc
      Real.exp (-‖x‖) * ((2 : ℝ) ^ (k + 1)) ^ N
        ≤ (((N + 1 : ℕ) : ℝ) ^ (N + 1) * (((2 : ℝ) ^ (N + 1))⁻¹) ^ k) *
            ((2 : ℝ) ^ (k + 1)) ^ N := by
          gcongr
      _ = (2 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) ^ (N + 1) * ((2 : ℝ)⁻¹) ^ k :=
          outer_algebra_ex3 N k
  · intro k x _
    have hexp_le : Real.exp (-‖x‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg x])
    dsimp only [example3Radial]
    calc
      Real.exp (-‖x‖) * (((2 : ℝ)⁻¹) ^ k) ^ N
        ≤ 1 * (((2 : ℝ)⁻¹) ^ k) ^ N := by gcongr
      _ = 1 * (((2 : ℝ)⁻¹) ^ N) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k N]

/-- Verification of the initial-data integrability and sign condition for `example3Initial`. -/
theorem initialSignCondition_example3Initial {N : ℕ} (hN : 3 ≤ N) :
    InitialSignCondition (1 / 2) 1 (example3Initial N) := by
  have hg_int := integrable_example3Radial hN
  refine initialSignCondition_of_real_half hg_int ?_
  refine integral_pos_of_annulus_bound (by omega) hg_int
    (fun x => Real.exp_nonneg _)
    (c := Real.exp (-2)) (Real.exp_pos _) (fun x _ hx2 => ?_)
  exact Real.exp_le_exp.mpr (by linarith)

/-- Verification of the exponent inequalities for the third regime ($N \ge 3$). -/
theorem example3_params_valid {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp1 : 1 + 1 / ((N : ℝ) - 2) < p)
    (hp2 : p < 1 + 2 / ((N : ℝ) - 2)) :
    (0 : ℝ) < 1 / ((N : ℝ) - 2) ∧ (1 / ((N : ℝ) - 2)) * ((N : ℝ) * (1 / 2) - 2) < 2 * (1 / 2 : ℝ) ∧
      1 + (1 / ((N : ℝ) - 2)) < p ∧
      p < max (1 + 2 * ((1 / 2 : ℝ) + 1 / ((N : ℝ) - 2)) / ((N : ℝ) * (1 / 2)))
        (1 + (1 / ((N : ℝ) - 2)) / (1 / 2 : ℝ)) := by
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  refine ⟨by positivity, ?_, hp1, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hNm2_pos]
    linarith
  · have hrhs : 1 + (1 / ((N : ℝ) - 2)) / (1 / 2 : ℝ) = 1 + 2 / ((N : ℝ) - 2) := by
      ring
    exact lt_max_of_lt_right (hrhs ▸ hp2)

end

end Papers.arxiv_2201_11229
