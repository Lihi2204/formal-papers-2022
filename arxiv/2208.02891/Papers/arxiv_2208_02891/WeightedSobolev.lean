module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Weighted Sobolev/Wiener API, ANOVA Truncation Bounds, and Numerical Test Functions

This module formalizes the periodic weighted Sobolev and Wiener space preliminaries, the Potts
Lemma 3.9 adaptation and ANOVA truncation error bounds from Section 6, and the synthetic test
functions and empirical MSE from Section 7 (Examples 2 and 3) of `arXiv:2208.02891` under
standard Lean axioms:

1. Torus `L²` norm `torusL2NormSq` / `torusL2Norm` (with Parseval identity against
   `∫ x, ‖f x‖ ^ 2`), complex Jacobi-weighted `L²` norm `weightedL2NormSqComplex` /
   `weightedL2NormComplex`, inverse Sobolev weight summability, and absolute Fourier coefficient
   summability + pointwise Fourier series convergence in `H^{s + d/2}(𝕋^d)` and
   `𝒜^s(𝕋^d)`.
2. Summability, continuity, Fourier coefficient characterization, and Sobolev/`L²` contraction for
   periodic ANOVA terms `torusAnovaTermFun` and truncations `torusAnovaTruncFun`, followed by
   the `L²(𝕋^d)` truncation bound, the `L^∞` Sobolev truncation bound (via Cauchy–Schwarz), the
   weighted Jacobi `L²` truncation bound `weightedL2NormComplex_sub_torusAnovaTruncFun_le`
   (valid for all `α ≥ -1/2`, including `-1/2 ≤ α < 0` where `w_α` is unbounded), and both
   repaired Wiener `L^∞` truncation bounds (`norm_sub_torusAnovaTruncFun_le`).
3. Section 7 test functions `testFct1`, `testFct2` and empirical MSE `empiricalMSE`, together
   with uniform bounds and additive coordinate decomposition for `testFct1`.

## Main declarations

* `Papers.arxiv_2208_02891.torusL2NormSq`, `torusL2Norm`, `weightedL2NormSqComplex`,
  `weightedL2NormComplex`, `summable_inv_sobolevWeight_sq`,
  `summable_norm_torusFourierCoeff_of_memWeightedSobolev`,
  `summable_norm_torusFourierCoeff_of_memWeightedWiener`,
  `hasSum_torusFourier_of_memWeightedWiener`: periodic `L²`, Sobolev, and Wiener API.
* `Papers.arxiv_2208_02891.summable_torusAnovaTermFun`, `continuous_torusAnovaTermFun`,
  `continuous_torusAnovaTruncFun`, `torusFourierCoeff_torusAnovaTermFun`,
  `torusFourierCoeff_torusAnovaTruncFun`, `memWeightedSobolev_torusAnovaTermFun`,
  `sobolevNorm_torusAnovaTermFun_le`, `torusL2Norm_torusAnovaTermFun_le`,
  `torusL2Norm_sub_torusAnovaTruncFun_le`,
  `norm_sub_torusAnovaTruncFun_of_memWeightedSobolev_le`,
  `weightedL2NormComplex_sub_torusAnovaTruncFun_le`, `norm_sub_torusAnovaTruncFun_le`:
  ANOVA Fourier characterization and Sobolev/Wiener truncation bounds.
* `Papers.arxiv_2208_02891.testFct1`, `abs_testFct1_le`, `testFct1_eq_sum_coord`,
  `testFct2`, `testFct2_pos`, `testFct2_le_three`, `empiricalMSE`: Section 7 Examples 2–3.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex`:
  `\label{Eq5.1}`, `\label{weighted_Sobolev}` (lines 1064–1093),
  Potts Lemma 3.9 and truncation bounds (lines 1217–1218, 1323–1324, 1365–1366, 1386–1387),
  `\label{testfct1}` (line 1479), `MSE` (line 1486), `\label{testfct2}` (line 1513).
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace ComplexConjugate
open MeasureTheory

noncomputable section

/-! ### 1. Periodic `L²`, Jacobi Complex `L²`, and Sobolev/Wiener Summability API -/

/-- Squared `L²(𝕋^d)` Parseval norm `∑' p : Fin d → ℤ, ‖torusFourierCoeff f p‖ ^ 2`. -/
def torusL2NormSq (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  ∑' p : Fin d → ℤ, ‖torusFourierCoeff f p‖ ^ 2

/-- Unfolding equation for `torusL2NormSq`. -/
theorem torusL2NormSq_def (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    torusL2NormSq d f = ∑' p : Fin d → ℤ, ‖torusFourierCoeff f p‖ ^ 2 := by
  unfold torusL2NormSq; rfl

/-- Nonnegativity of `torusL2NormSq`. -/
theorem torusL2NormSq_nonneg (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ torusL2NormSq d f := by
  rw [torusL2NormSq_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Parseval's identity for a continuous function on `UnitAddTorus (Fin d)`. -/
theorem hasSum_norm_sq_torusFourierCoeff {d : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) :
    HasSum (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf⟩
  let μ : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
  have : IsFiniteMeasure μ := by
    dsimp [μ]; infer_instance
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) (ContinuousMap.toLp 2 μ ℂ fc)
  have hae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ fc
  have hint : (∫ t : UnitAddTorus (Fin d), ‖(ContinuousMap.toLp 2 μ ℂ fc) t‖ ^ 2 ∂μ) =
      ∫ x, ‖f x‖ ^ 2 := by
    rw [integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])]
    dsimp [μ, fc]
    rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hs' : HasSum
      (fun p : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 μ ℂ fc)) p‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2) := by
    rw [← hint]; exact hs
  have hm : ∀ p : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 μ ℂ fc)) p =
        UnitAddTorus.mFourierCoeff (⇑fc) p :=
    fun p ↦ UnitAddTorus.mFourierCoeff_toLp fc p
  exact hs'.congr_fun fun p ↦ by rw [hm p, torusFourierCoeff_def]; rfl

/-- Summability of squared Fourier coefficient norms for a continuous function on `𝕋^d`. -/
theorem summable_norm_sq_torusFourierCoeff {d : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖ ^ 2) :=
  (hasSum_norm_sq_torusFourierCoeff hf).summable

/-- Parseval identity `torusL2NormSq d f = ∫ x, ‖f x‖ ^ 2` for continuous `f`. -/
theorem torusL2NormSq_eq_integral {d : ℕ} {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f) :
    torusL2NormSq d f = ∫ x, ‖f x‖ ^ 2 := by
  rw [torusL2NormSq_def]; exact (hasSum_norm_sq_torusFourierCoeff hf).tsum_eq

/-- `L²(𝕋^d)` norm `‖f‖_{L^2(𝕋^d)} = √(∑' p, |a_p(f)|^2)`. -/
def torusL2Norm (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  Real.sqrt (torusL2NormSq d f)

/-- Unfolding equation for `torusL2Norm`. -/
theorem torusL2Norm_def (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    torusL2Norm d f = Real.sqrt (torusL2NormSq d f) := by
  unfold torusL2Norm; rfl

/-- Nonnegativity of `torusL2Norm`. -/
theorem torusL2Norm_nonneg (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) : 0 ≤ torusL2Norm d f := by
  rw [torusL2Norm_def]; exact Real.sqrt_nonneg _

/-- Squaring `torusL2Norm` recovers `torusL2NormSq`. -/
theorem torusL2Norm_sq (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    torusL2Norm d f ^ 2 = torusL2NormSq d f := by
  rw [torusL2Norm_def]; exact Real.sq_sqrt (torusL2NormSq_nonneg d f)

/-- Nonnegativity of `sobolevNormSq`. -/
theorem sobolevNormSq_nonneg (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ sobolevNormSq d s f := by
  rw [sobolevNormSq_def]; exact tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `sobolevNorm`. -/
theorem sobolevNorm_nonneg (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ sobolevNorm d s f := by
  rw [sobolevNorm_def]; exact Real.sqrt_nonneg _

/-- Squaring `sobolevNorm` recovers `sobolevNormSq`. -/
theorem sobolevNorm_sq (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    sobolevNorm d s f ^ 2 = sobolevNormSq d s f := by
  rw [sobolevNorm_def]; exact Real.sq_sqrt (sobolevNormSq_nonneg d s f)

/-- Nonnegativity of `wienerWeightNorm`. -/
theorem wienerWeightNorm_nonneg (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ wienerWeightNorm d s f := by
  rw [wienerWeightNorm_def]
  exact tsum_nonneg fun p ↦ mul_nonneg (sobolevWeight_pos d s p).le (norm_nonneg _)

/-- For `s ≥ 0` and `f ∈ H^s(I^d)`, `torusL2NormSq d f ≤ sobolevNormSq d s f`. -/
theorem torusL2NormSq_le_sobolevNormSq {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemWeightedSobolev d s f) :
    torusL2NormSq d f ≤ sobolevNormSq d s f := by
  rw [torusL2NormSq_def, sobolevNormSq_def]
  rw [memWeightedSobolev_iff] at hf
  have hle : ∀ p : Fin d → ℤ,
      ‖torusFourierCoeff f p‖ ^ 2 ≤ sobolevWeight d s p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2 := by
    intro p
    have h1 := one_le_sobolevWeight d hs p
    have hw : (1 : ℝ) ≤ sobolevWeight d s p ^ 2 := by nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖torusFourierCoeff f p‖)
  exact (hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle).tsum_le_tsum hle hf

/-- For `s ≥ 0` and `f ∈ H^s(I^d)`, `torusL2Norm d f ≤ sobolevNorm d s f`. -/
theorem torusL2Norm_le_sobolevNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemWeightedSobolev d s f) :
    torusL2Norm d f ≤ sobolevNorm d s f := by
  rw [torusL2Norm_def, sobolevNorm_def]
  exact Real.sqrt_le_sqrt (torusL2NormSq_le_sobolevNormSq hs hf)

/-- Squared weighted `L²` norm `∫ x, ‖f x‖ ^ 2 ∂(prodJacobiMeasure d α)` for complex functions
on `[-1, 1]^d`. -/
def weightedL2NormSqComplex (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂(prodJacobiMeasure d α)

/-- Unfolding equation for `weightedL2NormSqComplex`. -/
theorem weightedL2NormSqComplex_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) :
    weightedL2NormSqComplex d α f = ∫ x, ‖f x‖ ^ 2 ∂(prodJacobiMeasure d α) := by
  unfold weightedL2NormSqComplex; rfl

/-- Nonnegativity of `weightedL2NormSqComplex`. -/
theorem weightedL2NormSqComplex_nonneg (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) :
    0 ≤ weightedL2NormSqComplex d α f := by
  rw [weightedL2NormSqComplex_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Compatibility of `weightedL2NormSqComplex` with real-valued `weightedL2NormSq`. -/
theorem weightedL2NormSqComplex_ofReal (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    weightedL2NormSqComplex d α (fun x ↦ (f x : ℂ)) = weightedL2NormSq d α f := by
  rw [weightedL2NormSqComplex_def, weightedL2NormSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Weighted `L²` norm `√(∫ x, ‖f x‖ ^ 2 ∂(prodJacobiMeasure d α))` for complex functions on
`[-1, 1]^d`. -/
def weightedL2NormComplex (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) : ℝ :=
  Real.sqrt (weightedL2NormSqComplex d α f)

/-- Unfolding equation for `weightedL2NormComplex`. -/
theorem weightedL2NormComplex_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) :
    weightedL2NormComplex d α f = Real.sqrt (weightedL2NormSqComplex d α f) := by
  unfold weightedL2NormComplex; rfl

/-- Nonnegativity of `weightedL2NormComplex`. -/
theorem weightedL2NormComplex_nonneg (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) :
    0 ≤ weightedL2NormComplex d α f := by
  rw [weightedL2NormComplex_def]; exact Real.sqrt_nonneg _

/-- Compatibility of `weightedL2NormComplex` with real-valued `weightedL2Norm`. -/
theorem weightedL2NormComplex_ofReal (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    weightedL2NormComplex d α (fun x ↦ (f x : ℂ)) = weightedL2Norm d α f := by
  rw [weightedL2NormComplex_def, weightedL2Norm_def, weightedL2NormSqComplex_ofReal]

/-- `L^∞`-to-weighted-`L²` bound on the finite measure `prodJacobiMeasure d α` for `-1 < α`. -/
theorem weightedL2NormComplex_le_of_bound {d : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℂ} (_hf_meas : AEStronglyMeasurable f (prodJacobiMeasure d α))
    {B : ℝ} (hB_nn : 0 ≤ B) (hf_bd : ∀ x : Fin d → ℝ, ‖f x‖ ≤ B) :
    weightedL2NormComplex d α f ≤ Real.sqrt ((hAlpha α 0) ^ d) * B := by
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  have hh0 : 0 < hAlpha α 0 := hAlpha_pos hα 0
  have hmass : (prodJacobiMeasure d α).real Set.univ = (hAlpha α 0) ^ d := by
    have h1 := integral_prodJacobiProbMeasure d hα (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have hpow : (hAlpha α 0) ^ d ≠ 0 := pow_ne_zero d hh0.ne'
    have h1' := congrArg ((hAlpha α 0) ^ d * ·) h1
    simpa only [mul_one, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul] using h1'.symm
  have hsq_le : weightedL2NormSqComplex d α f ≤ (hAlpha α 0) ^ d * B ^ 2 := by
    rw [weightedL2NormSqComplex_def, ← hmass, ← smul_eq_mul, ← integral_const (B ^ 2)]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall fun x ↦
        pow_le_pow_left₀ (norm_nonneg _) (hf_bd x) 2)
  rw [weightedL2NormComplex_def]
  calc
    Real.sqrt (weightedL2NormSqComplex d α f)
        ≤ Real.sqrt ((hAlpha α 0) ^ d * B ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt ((hAlpha α 0) ^ d) * B := by
        rw [Real.sqrt_mul (pow_nonneg hh0.le d), Real.sqrt_sq hB_nn]

private lemma summable_pi_prod_fin_int :
    ∀ {d : ℕ} (g : Fin d → ℤ → ℝ), (∀ j n, 0 ≤ g j n) → (∀ j, Summable (g j)) →
      Summable (fun p : Fin d → ℤ ↦ ∏ j : Fin d, g j (p j)) ∧
        ∑' p : Fin d → ℤ, ∏ j : Fin d, g j (p j) = ∏ j : Fin d, ∑' n : ℤ, g j n
  | 0, _, _, _ => ⟨Summable.of_finite, by simp⟩
  | n + 1, g, hg_nn, hg_sum => by
      obtain ⟨ih_sum, ih_eq⟩ := summable_pi_prod_fin_int (fun i : Fin n ↦ g i.succ)
        (fun i z ↦ hg_nn i.succ z) (fun i ↦ hg_sum i.succ)
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      have hpair : Summable (fun q : ℤ × (Fin n → ℤ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i)) :=
        (hg_sum 0).mul_of_nonneg ih_sum (hg_nn 0)
          (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ _)
      have hcomp : ((fun p : Fin (n + 1) → ℤ ↦ ∏ j, g j (p j)) ∘ ⇑e) =
          fun q : ℤ × (Fin n → ℤ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i) := by
        ext q; rw [Function.comp_apply, Fin.prod_univ_succ]; simp [e, Fin.consEquiv_apply]
      have hsum_pi : Summable (fun p : Fin (n + 1) → ℤ ↦ ∏ j, g j (p j)) := by
        rw [← e.summable_iff, hcomp]; exact hpair
      refine ⟨hsum_pi, ?_⟩
      rw [← e.tsum_eq, show (fun q ↦ ∏ j, g j (e q j)) = _ from hcomp,
        ← (hg_sum 0).tsum_mul_tsum ih_sum hpair, ih_eq, Fin.prod_univ_succ]

/-- Summability of `(sobolevWeight d (a / 2) p)⁻¹ ^ 2` over `p : Fin d → ℤ` for `1 < a`. -/
theorem summable_inv_sobolevWeight_sq {d : ℕ} {a : ℝ} (ha : 1 < a) :
    Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d (a / 2) p)⁻¹ ^ 2) := by
  have h1d : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-a)) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  refine (summable_pi_prod_fin_int (fun (_ : Fin d) (n : ℤ) ↦ (1 + |(n : ℝ)|) ^ (-a))
    (fun _ _ ↦ by positivity) (fun _ ↦ h1d)).1.congr fun p ↦ ?_
  rw [sobolevWeight_def, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hb : 0 < 1 + |(p j : ℝ)| := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]
  congr 1; ring

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i ↦ a i ^ 2)) (hb2 : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) :=
    ((ha2.add hb2).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i))
      fun i ↦ by nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hmul : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
      (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hnn : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (hb_nn i)
  exact ((Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hmul)).trans_eq
    (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)

/-- Sobolev embedding into the Wiener algebra: for `1 ≤ d`, `0 < s`, and `f ∈ H^{s + d/2}`,
the Fourier coefficients of `f` are absolutely summable. -/
theorem summable_norm_torusFourierCoeff_of_memWeightedSobolev {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemWeightedSobolev d (s + (d : ℝ) / 2) f) :
    Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖) := by
  have ha : 1 < 2 * s + (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hw_inv : Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d (s + (d : ℝ) / 2) p)⁻¹ ^ 2) := by
    have h := summable_inv_sobolevWeight_sq (d := d) ha
    rwa [show (2 * s + (d : ℝ)) / 2 = s + (d : ℝ) / 2 by ring] at h
  rw [memWeightedSobolev_iff] at hf
  have hprod := (tsum_mul_le_sqrt_mul_sqrt
    (fun p ↦ inv_nonneg.mpr (sobolevWeight_pos d (s + (d : ℝ) / 2) p).le)
    (fun p ↦ mul_nonneg (sobolevWeight_pos d (s + (d : ℝ) / 2) p).le (norm_nonneg _))
    hw_inv (hf.congr fun p ↦ by ring)).1
  refine hprod.congr fun p ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ (sobolevWeight_pos d (s + (d : ℝ) / 2) p).ne', one_mul]

/-- Summability of `torusFourierCoeff f` for `f ∈ H^{s + d/2}`. -/
theorem summable_torusFourierCoeff_of_memWeightedSobolev {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemWeightedSobolev d (s + (d : ℝ) / 2) f) : Summable (torusFourierCoeff f) :=
  (summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf).of_norm

/-- Pointwise Fourier series convergence for continuous `f ∈ H^{s + d/2}`. -/
theorem hasSum_torusFourier_of_memWeightedSobolev {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf : MemWeightedSobolev d (s + (d : ℝ) / 2) f) (x : UnitAddTorus (Fin d)) :
    HasSum (fun p : Fin d → ℤ ↦ torusFourierCoeff f p * UnitAddTorus.mFourier p x) (f x) := by
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf_cont⟩
  have hsum : Summable (UnitAddTorus.mFourierCoeff ⇑fc) :=
    (summable_torusFourierCoeff_of_memWeightedSobolev hd hs hf).congr fun p ↦
      torusFourierCoeff_def f p
  refine (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := fc) hsum x).congr_fun
    fun p ↦ ?_
  rw [torusFourierCoeff_def, smul_eq_mul]; rfl

/-- For `0 ≤ s` and `f ∈ 𝒜^s(I^d)`, the Fourier coefficients are absolutely summable. -/
theorem summable_norm_torusFourierCoeff_of_memWeightedWiener {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemWeightedWiener d s f) :
    Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖) := by
  rw [memWeightedWiener_iff] at hf
  refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_le_sobolevWeight d hs p) (norm_nonneg _)

/-- Summability of `torusFourierCoeff f` for `f ∈ 𝒜^s(I^d)` with `0 ≤ s`. -/
theorem summable_torusFourierCoeff_of_memWeightedWiener {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemWeightedWiener d s f) :
    Summable (torusFourierCoeff f) :=
  (summable_norm_torusFourierCoeff_of_memWeightedWiener hs hf).of_norm

/-- Pointwise Fourier series convergence for continuous `f ∈ 𝒜^s(I^d)` with `0 ≤ s`. -/
theorem hasSum_torusFourier_of_memWeightedWiener {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf : MemWeightedWiener d s f) (x : UnitAddTorus (Fin d)) :
    HasSum (fun p : Fin d → ℤ ↦ torusFourierCoeff f p * UnitAddTorus.mFourier p x) (f x) := by
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf_cont⟩
  have hsum : Summable (UnitAddTorus.mFourierCoeff ⇑fc) :=
    (summable_torusFourierCoeff_of_memWeightedWiener hs hf).congr fun p ↦
      torusFourierCoeff_def f p
  refine (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := fc) hsum x).congr_fun
    fun p ↦ ?_
  rw [torusFourierCoeff_def, smul_eq_mul]; rfl

/-! ### 2. Periodic ANOVA Terms, Fourier Coefficients, and Truncation Bounds -/

private lemma norm_mFourier_apply_le_one {d : ℕ} (p : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier p x‖ ≤ 1 :=
  ((UnitAddTorus.mFourier p).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm

/-- Pointwise summability of the Fourier series defining `torusAnovaTermFun d u f x`. -/
theorem summable_torusAnovaTermFun {d : ℕ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (x : UnitAddTorus (Fin d)) :
    Summable (fun p : {p : Fin d → ℤ // Function.coeffSupp p = u} ↦
      torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x) := by
  refine .of_norm_bounded (hsum.subtype fun p ↦ Function.coeffSupp p = u) fun p ↦ ?_
  rw [Function.comp_apply, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one p.1 x)

/-- Continuity of the periodic ANOVA term `torusAnovaTermFun d u f`. -/
theorem continuous_torusAnovaTermFun {d : ℕ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) :
    Continuous (torusAnovaTermFun d u f) := by
  have hcmap :
      Summable (fun p : {p : Fin d → ℤ // Function.coeffSupp p = u} ↦
        torusFourierCoeff f p.1 • UnitAddTorus.mFourier p.1) := by
    refine .of_norm_bounded (hsum.subtype fun p ↦ Function.coeffSupp p = u) fun p ↦ ?_
    rw [Function.comp_apply, norm_smul, UnitAddTorus.mFourier_norm, mul_one]
  let g : C(UnitAddTorus (Fin d), ℂ) :=
    ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
      torusFourierCoeff f p.1 • UnitAddTorus.mFourier p.1
  have hfun : torusAnovaTermFun d u f = ⇑g := by
    ext x; rw [torusAnovaTermFun_def]
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul] using ((ContinuousMap.evalCLM ℂ (M := ℂ) x).map_tsum hcmap).symm
  rw [hfun]; exact g.continuous

/-- Continuity of the periodic truncated ANOVA sum `torusAnovaTruncFun d m f`. -/
theorem continuous_torusAnovaTruncFun {d m : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) :
    Continuous (torusAnovaTruncFun d m f) := by
  have hfun : torusAnovaTruncFun d m f =
      fun x ↦ ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
        torusAnovaTermFun d u f x :=
    funext (torusAnovaTruncFun_def d m f)
  rw [hfun]
  exact continuous_finsetSum _ fun u _ ↦ continuous_torusAnovaTermFun u hsum

private lemma tsum_eq_sum_fibers_coeffSupp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : (Fin d → ℤ) → E} (hg : Summable (fun p ↦ ‖g p‖)) :
    ∑' p : Fin d → ℤ, g p =
      ∑ u : Finset (Fin d), ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u}, g p.1 := by
  classical
  let e := Equiv.sigmaFiberEquiv (Function.coeffSupp : (Fin d → ℤ) → Finset (Fin d))
  have hgs : Summable g := hg.of_norm
  have hsig : Summable (fun q ↦ g (e q)) := e.summable_iff.mpr hgs
  rw [← e.tsum_eq, hsig.tsum_sigma' fun u ↦ hgs.subtype fun p ↦ Function.coeffSupp p = u,
    tsum_fintype]
  exact Finset.sum_congr rfl fun u _ ↦ tsum_congr fun p ↦ by simp [e]

private lemma tsum_subtype_gt_eq_sum_fibers {d m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : (Fin d → ℤ) → E} (hg : Summable (fun p ↦ ‖g p‖)) :
    ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, g p.1 =
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ m < u.card),
        ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u}, g p.1 := by
  classical
  let g' : (Fin d → ℤ) → E := fun p ↦ if m < (Function.coeffSupp p).card then g p else 0
  have hg' : Summable (fun p ↦ ‖g' p‖) :=
    hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by dsimp [g']; split_ifs <;> simp
  have hlhs :
      (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, g p.1) = ∑' p, g' p := by
    change (∑' p : {p : Fin d → ℤ | m < (Function.coeffSupp p).card}, g p.1) = _
    rw [tsum_subtype {p : Fin d → ℤ | m < (Function.coeffSupp p).card} g]
    exact tsum_congr fun p ↦ by simp [g', Set.indicator_apply]
  rw [hlhs, tsum_eq_sum_fibers_coeffSupp hg',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Finset (Fin d) ↦ m < u.card)]
  have hzero :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ ¬ m < u.card),
        ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u}, g' p.1 = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hfun : (fun p : {p : Fin d → ℤ // Function.coeffSupp p = u} ↦ g' p.1) = fun _ ↦ 0 := by
      ext p; dsimp [g']; exact ite_eq_right_iff.mpr fun h ↦ absurd (by rwa [p.2] at h) hu
    rw [hfun, tsum_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ tsum_congr fun p ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  dsimp [g']; exact ite_eq_left_iff.mpr fun h ↦ absurd hu (by rw [p.2] at h; exact h)

private lemma tsum_subtype_le_univ {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) (P : ι → Prop) : (∑' i : {i // P i}, f i.1) ≤ ∑' i : ι, f i := by
  classical
  change (∑' i : {i | P i}, f i.1) ≤ _
  rw [tsum_subtype {i | P i} f]
  exact (hf.indicator {i | P i}).tsum_le_tsum
    (fun i ↦ by by_cases hi : i ∈ {i | P i} <;> simp [hi, hf0 i]) hf

/-- Pointwise ANOVA decomposition `∑ u, torusAnovaTermFun d u f x = f x` for continuous `f`
with absolutely summable Fourier coefficients. -/
theorem sum_torusAnovaTermFun_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (x : UnitAddTorus (Fin d)) :
    ∑ u : Finset (Fin d), torusAnovaTermFun d u f x = f x := by
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf_cont⟩
  have hsum' : Summable (UnitAddTorus.mFourierCoeff ⇑fc) :=
    hsum.of_norm.congr fun p ↦ torusFourierCoeff_def f p
  have hfourier :
      HasSum (fun p : Fin d → ℤ ↦ torusFourierCoeff f p * UnitAddTorus.mFourier p x) (f x) :=
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := fc) hsum' x).congr_fun
      fun p ↦ by rw [torusFourierCoeff_def, smul_eq_mul]; rfl
  have hg :
      Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p * UnitAddTorus.mFourier p x‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one p x)
  rw [← hfourier.tsum_eq, tsum_eq_sum_fibers_coeffSupp hg]
  exact Finset.sum_congr rfl fun u _ ↦ torusAnovaTermFun_def d u f x

/-- When `d ≤ m`, the truncated ANOVA expansion `torusAnovaTruncFun d m f` equals `f`. -/
theorem torusAnovaTruncFun_eq_self_of_le {d m : ℕ} (hdm : d ≤ m)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (x : UnitAddTorus (Fin d)) :
    torusAnovaTruncFun d m f x = f x := by
  rw [torusAnovaTruncFun_def]
  have hfilt : Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m) = Finset.univ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Finset.card_le_univ u).trans (by simpa [Fintype.card_fin] using hdm)
  rw [hfilt]; exact sum_torusAnovaTermFun_eq hf_cont hsum x

/-- Tail representation of `f x - torusAnovaTruncFun d m f x` over multi-indices with
`(Function.coeffSupp p).card > m`. -/
theorem sub_torusAnovaTruncFun_eq_tsum {d m : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (x : UnitAddTorus (Fin d)) :
    f x - torusAnovaTruncFun d m f x =
      ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin d)))
    (fun u ↦ u.card ≤ m) (fun u ↦ torusAnovaTermFun d u f x)
  rw [sum_torusAnovaTermFun_eq hf_cont hsum x, ← torusAnovaTruncFun_def] at hpart
  have hsplit : f x - torusAnovaTruncFun d m f x =
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ m < u.card),
        torusAnovaTermFun d u f x := by
    have hnot : Finset.univ.filter (fun u : Finset (Fin d) ↦ ¬ u.card ≤ m) =
        Finset.univ.filter (fun u : Finset (Fin d) ↦ m < u.card) := by ext u; simp [not_le]
    rw [← hnot]; exact sub_eq_of_eq_add' hpart.symm
  have hg_norm :
      Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p * UnitAddTorus.mFourier p x‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one p x)
  rw [hsplit, tsum_subtype_gt_eq_sum_fibers hg_norm]
  exact Finset.sum_congr rfl fun u _ ↦ torusAnovaTermFun_def d u f x

private lemma torusFourierCoeff_mFourier {d : ℕ} (q p : Fin d → ℤ) :
    torusFourierCoeff (UnitAddTorus.mFourier q) p = if q = p then (1 : ℂ) else 0 := by
  have horth :
      ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 p,
        UnitAddTorus.mFourierLp (d := Fin d) 2 q⟫_ℂ = if p = q then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) p q
  rw [ContinuousMap.inner_toLp] at horth
  have horth' : (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier q z *
      starRingEnd ℂ (UnitAddTorus.mFourier p z)) = if p = q then (1 : ℂ) else 0 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact horth
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have heq : (∫ z : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-p) z • UnitAddTorus.mFourier q z) =
      ∫ z : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier q z * starRingEnd ℂ (UnitAddTorus.mFourier p z) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm])
  rw [heq, horth']
  simp only [eq_comm]

/-- Fourier coefficient formula for a periodic ANOVA term `torusAnovaTermFun d u f`. -/
theorem torusFourierCoeff_torusAnovaTermFun {d : ℕ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) (p : Fin d → ℤ) :
    torusFourierCoeff (torusAnovaTermFun d u f) p =
      if Function.coeffSupp p = u then torusFourierCoeff f p else 0 := by
  classical
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let F : {q : Fin d → ℤ // Function.coeffSupp q = u} → UnitAddTorus (Fin d) → ℂ :=
    fun q z ↦ UnitAddTorus.mFourier (-p) z * (torusFourierCoeff f q.1 * UnitAddTorus.mFourier q.1 z)
  have hint_eq :
      (fun z ↦ UnitAddTorus.mFourier (-p) z • torusAnovaTermFun d u f z) = fun z ↦ ∑' q, F q z := by
    ext z
    rw [torusAnovaTermFun_def, smul_eq_mul, ← (summable_torusAnovaTermFun u hsum z).tsum_mul_left]
  have hF_bd : ∀ q z, ‖F q z‖ ≤ ‖torusFourierCoeff f q.1‖ := fun q z ↦ by
    dsimp [F]; rw [norm_mul, norm_mul]
    calc ‖UnitAddTorus.mFourier (-p) z‖ *
          (‖torusFourierCoeff f q.1‖ * ‖UnitAddTorus.mFourier q.1 z‖)
        ≤ 1 * (‖torusFourierCoeff f q.1‖ * 1) :=
          mul_le_mul (norm_mFourier_apply_le_one (-p) z)
            (mul_le_mul_of_nonneg_left (norm_mFourier_apply_le_one q.1 z) (norm_nonneg _))
            (by positivity) zero_le_one
      _ = ‖torusFourierCoeff f q.1‖ := by ring
  have hF_int : ∀ q, Integrable (F q) volume := fun q ↦
    Integrable.of_bound (by dsimp [F]; fun_prop : Continuous (F q)).aestronglyMeasurable
      ‖torusFourierCoeff f q.1‖ (Filter.Eventually.of_forall (hF_bd q))
  have hF_sum : Summable (fun q ↦ ∫ z, ‖F q z‖) := by
    refine (hsum.subtype fun q ↦ Function.coeffSupp q = u).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
    calc ∫ z, ‖F q z‖ ≤ ∫ _ : UnitAddTorus (Fin d), ‖torusFourierCoeff f q.1‖ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall (hF_bd q))
      _ = ‖torusFourierCoeff f q.1‖ := by simp [probReal_univ]
  rw [hint_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ q : {q : Fin d → ℤ // Function.coeffSupp q = u},
      (∫ z, F q z) = if q.1 = p then torusFourierCoeff f p else 0 := fun q ↦ by
    have hrew : F q = fun z ↦
        torusFourierCoeff f q.1 * (UnitAddTorus.mFourier (-p) z • UnitAddTorus.mFourier q.1 z) := by
      ext z; dsimp [F]; ring
    rw [hrew, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← torusFourierCoeff_def, torusFourierCoeff_mFourier q.1 p]
    split_ifs with h <;> simp [h]
  simp_rw [hterm]
  split_ifs with hpu
  · rw [tsum_eq_single ⟨p, hpu⟩]
    · simp
    · intro q hq; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hq
  · have hzero : (fun q : {q : Fin d → ℤ // Function.coeffSupp q = u} ↦
        if q.1 = p then torusFourierCoeff f p else 0) = fun _ ↦ 0 := by
      ext q; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ q.2) hpu
    rw [hzero, tsum_zero]

/-- Fourier coefficient formula for the truncated periodic ANOVA sum `torusAnovaTruncFun`. -/
theorem torusFourierCoeff_torusAnovaTruncFun {d m : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) (p : Fin d → ℤ) :
    torusFourierCoeff (torusAnovaTruncFun d m f) p =
      if (Function.coeffSupp p).card ≤ m then torusFourierCoeff f p else 0 := by
  classical
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint_eq :
      (fun z ↦ UnitAddTorus.mFourier (-p) z • torusAnovaTruncFun d m f z) =
        fun z ↦ ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
          UnitAddTorus.mFourier (-p) z • torusAnovaTermFun d u f z := by
    ext z; rw [torusAnovaTruncFun_def, smul_eq_mul, Finset.mul_sum]; rfl
  have hint_u : ∀ u : Finset (Fin d),
      Integrable (fun z ↦ UnitAddTorus.mFourier (-p) z • torusAnovaTermFun d u f z) volume :=
    fun u ↦ ((UnitAddTorus.mFourier (-p)).continuous.smul
      (continuous_torusAnovaTermFun u hsum)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hint_eq, MeasureTheory.integral_finsetSum _ fun u _ ↦ hint_u u]
  have hterm : ∀ u : Finset (Fin d),
      (∫ z, UnitAddTorus.mFourier (-p) z • torusAnovaTermFun d u f z) =
        if Function.coeffSupp p = u then torusFourierCoeff f p else 0 := fun u ↦ by
    rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← torusFourierCoeff_def,
      torusFourierCoeff_torusAnovaTermFun u hsum p]
  simp_rw [hterm]
  split_ifs with hcard
  · rw [Finset.sum_eq_single (Function.coeffSupp p)]
    · simp
    · intro u _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact absurd hcard hnot
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu) hcard

/-- Fourier coefficients of the ANOVA truncation remainder `f - torusAnovaTruncFun d m f`. -/
theorem torusFourierCoeff_sub_torusAnovaTruncFun {d m : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf_int : Integrable f volume)
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) (p : Fin d → ℤ) :
    torusFourierCoeff (fun x ↦ f x - torusAnovaTruncFun d m f x) p =
      if m < (Function.coeffSupp p).card then torusFourierCoeff f p else 0 := by
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hf_mul : Integrable (fun z ↦ UnitAddTorus.mFourier (-p) z • f z) volume := by
    simpa only [smul_eq_mul] using hf_int.bdd_mul
      (UnitAddTorus.mFourier (-p)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ norm_mFourier_apply_le_one (-p) z)
  have htr_mul :
      Integrable (fun z ↦ UnitAddTorus.mFourier (-p) z • torusAnovaTruncFun d m f z) volume :=
    ((UnitAddTorus.mFourier (-p)).continuous.smul
      (continuous_torusAnovaTruncFun hsum)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsub : (fun z ↦ UnitAddTorus.mFourier (-p) z • (f z - torusAnovaTruncFun d m f z)) =
      fun z ↦ UnitAddTorus.mFourier (-p) z • f z -
        UnitAddTorus.mFourier (-p) z • torusAnovaTruncFun d m f z := funext fun z ↦ smul_sub _ _ _
  rw [hsub, integral_sub hf_mul htr_mul,
    ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← torusFourierCoeff_def,
    ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← torusFourierCoeff_def,
    torusFourierCoeff_torusAnovaTruncFun hsum p]
  by_cases hcard : m < (Function.coeffSupp p).card
  · simp [hcard]
  · simp [hcard, Nat.not_lt.mp hcard]

/-- Membership in `H^s(I^d)` is preserved by ANOVA projections `torusAnovaTermFun d u`
(Potts Lemma 3.9). -/
theorem memWeightedSobolev_torusAnovaTermFun {d : ℕ} {s : ℝ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d s f) : MemWeightedSobolev d s (torusAnovaTermFun d u f) := by
  rw [memWeightedSobolev_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun p ↦ ?_
  rw [torusFourierCoeff_torusAnovaTermFun u hsum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Weighted Sobolev norm contraction `‖f_u‖_{H^s} ≤ ‖f‖_{H^s}` (Potts Lemma 3.9). -/
theorem sobolevNorm_torusAnovaTermFun_le {d : ℕ} {s : ℝ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (hf : MemWeightedSobolev d s f) :
    sobolevNorm d s (torusAnovaTermFun d u f) ≤ sobolevNorm d s f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [sobolevNormSq_def, sobolevNormSq_def]
  have hf_term := (memWeightedSobolev_iff d s _).mp (memWeightedSobolev_torusAnovaTermFun u hsum hf)
  refine hf_term.tsum_le_tsum (fun p ↦ ?_) ((memWeightedSobolev_iff d s _).mp hf)
  rw [torusFourierCoeff_torusAnovaTermFun u hsum p]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- `L²(𝕋^d)` norm contraction `‖f_u‖_{L^2} ≤ ‖f‖_{L^2}` (Potts Lemma 3.9). -/
theorem torusL2Norm_torusAnovaTermFun_le {d : ℕ} (u : Finset (Fin d))
    {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖)) :
    torusL2Norm d (torusAnovaTermFun d u f) ≤ torusL2Norm d f := by
  have hsq_full : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖ ^ 2) := by
    refine hsum.of_norm_bounded_eventually ?_
    filter_upwards [hsum.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
      with p hp
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hp
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_right (norm_nonneg _) hp.le
  have hsq_term :
      Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff (torusAnovaTermFun d u f) p‖ ^ 2) := by
    refine hsq_full.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun p ↦ ?_
    rw [torusFourierCoeff_torusAnovaTermFun u hsum p]; split_ifs <;> simp
  rw [torusL2Norm_def, torusL2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [torusL2NormSq_def, torusL2NormSq_def]
  refine hsq_term.tsum_le_tsum (fun p ↦ ?_) hsq_full
  rw [torusFourierCoeff_torusAnovaTermFun u hsum p]; split_ifs <;> simp

private lemma one_le_neg_two_rpow_mul_sobolevWeight {d m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {p : Fin d → ℤ} (hm : m < (Function.coeffSupp p).card) :
    1 ≤ (2 : ℝ) ^ (-r * ((m : ℝ) + 1)) * sobolevWeight d r p := by
  have hcard : (m : ℝ) + 1 ≤ ((Function.coeffSupp p).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hm
  have h1 : (2 : ℝ) ^ (r * ((m : ℝ) + 1)) ≤ (2 : ℝ) ^ (r * ((Function.coeffSupp p).card : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hcard hr)
  have h2 : (2 : ℝ) ^ (r * ((Function.coeffSupp p).card : ℝ)) =
      ∏ _j ∈ Function.coeffSupp p, (2 : ℝ) ^ r := by
    rw [Finset.prod_const, ← Real.rpow_natCast ((2 : ℝ) ^ r), ← Real.rpow_mul (by norm_num),
      mul_comm]
  have h3 : (∏ _j ∈ Function.coeffSupp p, (2 : ℝ) ^ r) ≤
      ∏ j ∈ Function.coeffSupp p, (1 + |(p j : ℝ)|) ^ r := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    rw [Function.mem_coeffSupp_iff] at hj
    have hge1 : (1 : ℝ) ≤ |(p j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact Real.rpow_le_rpow (by norm_num) (by linarith) hr
  have h4 : (∏ j ∈ Function.coeffSupp p, (1 + |(p j : ℝ)|) ^ r) ≤ sobolevWeight d r p := by
    rw [sobolevWeight_def, ← Finset.prod_mul_prod_compl (Function.coeffSupp p)]
    have hcomp : ∏ j ∈ (Function.coeffSupp p)ᶜ, (1 + |(p j : ℝ)|) ^ r = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp only [Finset.mem_compl, Function.mem_coeffSupp_iff, not_not] at hj; simp [hj]
    rw [hcomp, mul_one]
  have hw := h1.trans (h2 ▸ (h3.trans h4))
  have h2pos : (0 : ℝ) < 2 ^ (r * ((m : ℝ) + 1)) := by positivity
  rw [show -r * ((m : ℝ) + 1) = -(r * ((m : ℝ) + 1)) by ring, Real.rpow_neg zero_le_two]
  exact (inv_mul_cancel₀ h2pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr h2pos.le))

private lemma torusFourierCoeff_eq_zero_of_not_integrable {d : ℕ}
    {f : UnitAddTorus (Fin d) → ℂ} (hf : ¬ Integrable f volume) (p : Fin d → ℤ) :
    torusFourierCoeff f p = 0 := by
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_undef fun hint ↦ hf ?_
  have hmul := hint.bdd_mul (UnitAddTorus.mFourier p).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ norm_mFourier_apply_le_one p z)
  have hid : (fun z ↦ UnitAddTorus.mFourier p z * (UnitAddTorus.mFourier (-p) z • f z)) = f := by
    ext z; rw [smul_eq_mul, ← mul_assoc, ← UnitAddTorus.mFourier_add, add_neg_cancel,
      UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul]
  rwa [hid] at hmul

/-- `L²(𝕋^d)` ANOVA truncation error bound in `H^{s + d/2}` (Potts Lemma 3.9, line 1324). -/
theorem torusL2Norm_sub_torusAnovaTruncFun_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (m : ℕ) {f : UnitAddTorus (Fin d) → ℂ} (hf : MemWeightedSobolev d (s + (d : ℝ) / 2) f) :
    torusL2Norm d (fun x ↦ f x - torusAnovaTruncFun d m f x) ≤
      2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f := by
  by_cases hf_int : Integrable f volume
  · have hsum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf
    have hf_sob := (memWeightedSobolev_iff d (s + (d : ℝ) / 2) f).mp hf
    let c : ℝ := 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1))
    have hbound : ∀ p : Fin d → ℤ,
        ‖torusFourierCoeff (fun x ↦ f x - torusAnovaTruncFun d m f x) p‖ ^ 2 ≤
          c ^ 2 * (sobolevWeight d (s + (d : ℝ) / 2) p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2) := by
      intro p; rw [torusFourierCoeff_sub_torusAnovaTruncFun hf_int hsum p]
      split_ifs with hm
      · have hcinv := one_le_neg_two_rpow_mul_sobolevWeight (by positivity : 0 ≤ s + (d : ℝ) / 2) hm
        have hcsq : 1 ≤ (c * sobolevWeight d (s + (d : ℝ) / 2) p) ^ 2 := by nlinarith
        calc ‖torusFourierCoeff f p‖ ^ 2 = 1 * ‖torusFourierCoeff f p‖ ^ 2 := (one_mul _).symm
          _ ≤ (c * sobolevWeight d (s + (d : ℝ) / 2) p) ^ 2 * ‖torusFourierCoeff f p‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
          _ = c ^ 2 *
                (sobolevWeight d (s + (d : ℝ) / 2) p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2) := by ring
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    have hdom := hf_sob.mul_left (c ^ 2)
    have htsum : torusL2NormSq d (fun x ↦ f x - torusAnovaTruncFun d m f x) ≤
        c ^ 2 * sobolevNormSq d (s + (d : ℝ) / 2) f := by
      rw [torusL2NormSq_def, sobolevNormSq_def, ← tsum_mul_left]
      exact (hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound).tsum_le_tsum hbound hdom
    rw [torusL2Norm_def, sobolevNorm_def]
    calc Real.sqrt (torusL2NormSq d _)
        ≤ Real.sqrt (c ^ 2 * sobolevNormSq d (s + (d : ℝ) / 2) f) := Real.sqrt_le_sqrt htsum
      _ = c * Real.sqrt (sobolevNormSq d (s + (d : ℝ) / 2) f) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp [c]; positivity)]
  · have hzero := torusFourierCoeff_eq_zero_of_not_integrable hf_int
    have htrunc : ∀ x : UnitAddTorus (Fin d), torusAnovaTruncFun d m f x = 0 := fun x ↦ by
      rw [torusAnovaTruncFun_def]
      exact Finset.sum_eq_zero fun u _ ↦ by rw [torusAnovaTermFun_def]; simp [hzero]
    have hlhs : torusL2Norm d (fun x ↦ f x - torusAnovaTruncFun d m f x) = 0 := by
      rw [show (fun x ↦ f x - torusAnovaTruncFun d m f x) = f from
            funext fun x ↦ by simp [htrunc x],
        torusL2Norm_def, torusL2NormSq_def]; simp [hzero]
    rw [hlhs]; exact mul_nonneg (by positivity) (sobolevNorm_nonneg _ _ _)

private lemma tsum_inv_sobolevWeight_sq_fiber_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (u : Finset (Fin d)) :
    (∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2) ≤
      (2 ^ (2 * s + 1) * ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-(2 * s + 1))) ^ u.card *
        2 ^ (-(2 * s + (d : ℝ)) * (u.card : ℝ)) := by
  classical
  let a : ℝ := 2 * s + (d : ℝ)
  have ha_ge : 2 * s + 1 ≤ a := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  have hsum1 : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-(2 * s + 1))) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  have hsum_a : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-a)) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  let g : Fin d → ℤ → ℝ := fun j n ↦ if (j ∈ u ↔ n ≠ 0) then (1 + |(n : ℝ)|) ^ (-a) else 0
  have hg_nn : ∀ j n, 0 ≤ g j n := fun j n ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_sum : ∀ j, Summable (g j) := fun j ↦
    hsum_a.of_nonneg_of_le (hg_nn j) fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity]
  have hprod_eq :
      (fun p : Fin d → ℤ ↦ ∏ j : Fin d, g j (p j)) = fun p : Fin d → ℤ ↦
        if Function.coeffSupp p = u then (sobolevWeight d (s + (d : ℝ) / 2) p)⁻¹ ^ 2 else 0 := by
    ext p
    by_cases hp : Function.coeffSupp p = u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have hterm : ∀ j : Fin d, g j (p j) = ((1 + |(p j : ℝ)|) ^ (s + (d : ℝ) / 2))⁻¹ ^ 2 := by
        intro j
        have hiff : j ∈ u ↔ p j ≠ 0 := by rw [← hp, Function.mem_coeffSupp_iff]
        dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hiff h]
        have hb : 0 < 1 + |(p j : ℝ)| := by positivity
        symm; rw [inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]
        congr 1; dsimp [a]; ring
      rw [Finset.prod_congr rfl fun j _ ↦ hterm j, sobolevWeight_def]
      simp [Finset.prod_pow, Finset.prod_inv_distrib]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      have hnot : ∃ j : Fin d, ¬ (j ∈ u ↔ p j ≠ 0) := by
        by_contra hall; push Not at hall
        exact hp (Finset.ext fun j ↦ (Function.mem_coeffSupp_iff p j).trans (hall j).symm)
      obtain ⟨j₀, hj₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by dsimp [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)
  have hpi := summable_pi_prod_fin_int g hg_nn hg_sum
  have hfib_eq :
      (∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2) = ∑' p : Fin d → ℤ, ∏ j, g j (p j) := by
    change (∑' p : {p : Fin d → ℤ | Function.coeffSupp p = u}, _) = _
    rw [hprod_eq, tsum_subtype {p : Fin d → ℤ | Function.coeffSupp p = u}
      (fun p : Fin d → ℤ ↦ (sobolevWeight d (s + (d : ℝ) / 2) p)⁻¹ ^ 2)]
    exact tsum_congr fun p ↦ by simp [Set.indicator_apply]
  rw [hfib_eq, hpi.2]
  let B : ℝ := 2 ^ (2 * s + 1) * ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-(2 * s + 1))
  have hj_bound : ∀ j : Fin d, ∑' n : ℤ, g j n ≤ if j ∈ u then B * 2 ^ (-a) else 1 := by
    intro j
    by_cases hj : j ∈ u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have hterm : ∀ n : ℤ,
          g j n ≤ 2 ^ (-a) * (2 ^ (2 * s + 1) * (1 + |(n : ℝ)|) ^ (-(2 * s + 1))) := by
        intro n; dsimp [g]; split_ifs with hiff
        · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs (hiff.mp hj)
          have hpos : 0 < 1 + |(n : ℝ)| := by positivity
          have hrpow : ((1 + |(n : ℝ)|) / 2) ^ (-a) ≤
              ((1 + |(n : ℝ)|) / 2) ^ (-(2 * s + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have h1 : (1 + |(n : ℝ)|) ^ (-a) = 2 ^ (-a) * ((1 + |(n : ℝ)|) / 2) ^ (-a) := by
            rw [Real.div_rpow hpos.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_mul_inv,
              inv_inv, mul_comm _ (2 ^ a), ← Real.rpow_neg zero_le_two, ← mul_assoc,
              ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          have h2 : ((1 + |(n : ℝ)|) / 2) ^ (-(2 * s + 1)) =
              2 ^ (2 * s + 1) * (1 + |(n : ℝ)|) ^ (-(2 * s + 1)) := by
            rw [Real.div_rpow hpos.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_mul_inv,
              inv_inv, mul_comm]
          rw [h1, ← h2]; exact mul_le_mul_of_nonneg_left hrpow (by positivity)
        · positivity
      refine ((hg_sum j).tsum_le_tsum hterm ((hsum1.mul_left _).mul_left _)).trans_eq ?_
      rw [tsum_mul_left, tsum_mul_left]; dsimp [B]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      have h0 : (fun n : ℤ ↦ g j n) = fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0 := by
        ext n; dsimp [g]
        by_cases hn : n = 0
        · simp [hn, hj, Real.one_rpow]
        · simp [hn, hj]
      rw [h0, tsum_ite_eq]
  have hprod_le : (∏ j : Fin d, ∑' n : ℤ, g j n) ≤
      ∏ j : Fin d, (if j ∈ u then B * 2 ^ (-a) else (1 : ℝ)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ tsum_nonneg (hg_nn j)) fun j _ ↦ hj_bound j
  refine hprod_le.trans_eq ?_
  rw [← Finset.prod_mul_prod_compl u]
  have hu_prod : ∏ j ∈ u, (if j ∈ u then B * 2 ^ (-a) else (1 : ℝ)) = (B * 2 ^ (-a)) ^ u.card := by
    rw [Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      Finset.prod_const]
  have hc_prod : ∏ j ∈ uᶜ, (if j ∈ u then B * 2 ^ (-a) else (1 : ℝ)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hj)
  rw [hu_prod, hc_prod, mul_one, mul_pow, ← Real.rpow_natCast (2 ^ (-a)) u.card,
    ← Real.rpow_mul zero_le_two]

private lemma norm_tsum_tail_le {d m : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hsum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    (x : UnitAddTorus (Fin d)) :
    ‖∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x‖ ≤
      ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, ‖torusFourierCoeff f p.1‖ := by
  have hsub : Summable (fun p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card} ↦
      torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x) :=
    .of_norm_bounded (hsum.subtype _) fun p ↦ by
      rw [Function.comp_apply, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one p.1 x)
  refine (norm_tsum_le_tsum_norm hsub.norm).trans
    (hsub.norm.tsum_le_tsum (fun p ↦ ?_) (hsum.subtype _))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one p.1 x)

/-- `L^∞` Sobolev ANOVA truncation error bound. -/
theorem norm_sub_torusAnovaTruncFun_of_memWeightedSobolev_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (m : ℕ) (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
      MemWeightedSobolev d (s + (d : ℝ) / 2) f → ∀ x : UnitAddTorus (Fin d),
        ‖f x - torusAnovaTruncFun d m f x‖ ≤
          C * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f := by
  classical
  let B : ℝ := 2 ^ (2 * s + 1) * ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-(2 * s + 1))
  have hsum1 : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-(2 * s + 1))) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  have hB_ge1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow one_le_two (by linarith))
    (by simpa using hsum1.le_tsum (0 : ℤ) fun _ _ ↦ by positivity)
  let C : ℝ := Real.sqrt ((2 * B) ^ d)
  refine ⟨C, Real.sqrt_pos.mpr (pow_pos (by linarith) d), fun m f hf_cont hf_sob x ↦ ?_⟩
  have hsum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  rw [sub_torusAnovaTruncFun_eq_tsum hf_cont hsum x]
  have ha : 1 < 2 * s + (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hw_full : Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d (s + (d : ℝ) / 2) p)⁻¹ ^ 2) := by
    have h := summable_inv_sobolevWeight_sq (d := d) ha
    rwa [show (2 * s + (d : ℝ)) / 2 = s + (d : ℝ) / 2 by ring] at h
  have hf_full := (memWeightedSobolev_iff d (s + (d : ℝ) / 2) f).mp hf_sob
  have hf_sub :
      Summable (fun p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card} ↦
        (sobolevWeight d (s + (d : ℝ) / 2) p.1 * ‖torusFourierCoeff f p.1‖) ^ 2) :=
    (hf_full.subtype _).congr fun p ↦ by dsimp only [Function.comp_def]; ring
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card} ↦
      inv_nonneg.mpr (sobolevWeight_pos d (s + (d : ℝ) / 2) p.1).le)
    (fun p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card} ↦
      mul_nonneg (sobolevWeight_pos d (s + (d : ℝ) / 2) p.1).le (norm_nonneg _))
    (hw_full.subtype _) hf_sub
  have hcs_eq :
      (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ *
          (sobolevWeight d (s + (d : ℝ) / 2) p.1 * ‖torusFourierCoeff f p.1‖)) =
        ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, ‖torusFourierCoeff f p.1‖ :=
    tsum_congr fun p ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (sobolevWeight_pos d (s + (d : ℝ) / 2) p.1).ne', one_mul]
  have hsob_sub_le :
      Real.sqrt (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1 * ‖torusFourierCoeff f p.1‖) ^ 2) ≤
        sobolevNorm d (s + (d : ℝ) / 2) f := by
    rw [sobolevNorm_def, sobolevNormSq_def]
    refine Real.sqrt_le_sqrt ?_
    rw [show (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1 * ‖torusFourierCoeff f p.1‖) ^ 2) =
        ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
          sobolevWeight d (s + (d : ℝ) / 2) p.1 ^ 2 * ‖torusFourierCoeff f p.1‖ ^ 2 from
      tsum_congr fun _ ↦ by ring]
    exact tsum_subtype_le_univ hf_full (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
  let U := Finset.univ.filter (fun u : Finset (Fin d) ↦ m < u.card)
  have hw_part := tsum_subtype_gt_eq_sum_fibers (m := m)
    (hw_full.congr fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hU_term : ∀ u ∈ U,
      (∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2) ≤
        B ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1)) := fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hu
    have hu_le_d : u.card ≤ d := by simpa [Fintype.card_fin] using Finset.card_le_univ u
    have hm1_le : (m : ℝ) + 1 ≤ (u.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hu
    have hexp : -(2 * s + (d : ℝ)) * (u.card : ℝ) ≤ -(2 * s + (d : ℝ)) * ((m : ℝ) + 1) := by
      have : 0 ≤ 2 * s + (d : ℝ) := by positivity
      nlinarith
    exact (tsum_inv_sobolevWeight_sq_fiber_le hd hs u).trans (mul_le_mul
      (pow_le_pow_right₀ hB_ge1 hu_le_d) (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
      (by positivity) (by positivity))
  have hU_card : (U.card : ℝ) ≤ (2 : ℝ) ^ d := by
    have hc := Finset.card_le_univ U; rw [Fintype.card_finset, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hw_tail_le :
      (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2) ≤
        (2 * B) ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1)) := by
    rw [hw_part]
    calc ∑ u ∈ U, ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
          (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2
        ≤ (U.card : ℝ) * (B ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hU_term
      _ ≤ (2 : ℝ) ^ d * (B ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1))) := by gcongr
      _ = (2 * B) ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1)) := by rw [← mul_assoc, ← mul_pow]
  have hsqrt_tail :
      Real.sqrt (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        (sobolevWeight d (s + (d : ℝ) / 2) p.1)⁻¹ ^ 2) ≤
        C * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by
    calc Real.sqrt _ ≤ Real.sqrt ((2 * B) ^ d * 2 ^ (-(2 * s + (d : ℝ)) * ((m : ℝ) + 1))) :=
          Real.sqrt_le_sqrt hw_tail_le
      _ = C * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by
          rw [Real.sqrt_mul (pow_nonneg (by linarith) d)]
          simp only [C]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
          congr 1; ring
  calc ‖∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
        torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x‖
      ≤ ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, ‖torusFourierCoeff f p.1‖ :=
        norm_tsum_tail_le hsum x
    _ ≤ Real.sqrt _ * Real.sqrt _ := hcs_eq ▸ hcs.2
    _ ≤ (C * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1))) * sobolevNorm d (s + (d : ℝ) / 2) f :=
        mul_le_mul hsqrt_tail hsob_sub_le (Real.sqrt_nonneg _) (by positivity)

/-- Weighted Jacobi `L²` ANOVA truncation bound valid for all `α ≥ -1/2`, proved via the
`L^∞` Sobolev truncation bound and integration over the finite measure `prodJacobiMeasure d α`. -/
theorem weightedL2NormComplex_sub_torusAnovaTruncFun_le {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (m : ℕ), m ≤ d → ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
      MemWeightedSobolev d (s + (d : ℝ) / 2) f →
        weightedL2NormComplex d α
            (fun x ↦ f (torusEmbed d x) - torusAnovaTruncFun d m f (torusEmbed d x)) ≤
          C * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_sub_torusAnovaTruncFun_of_memWeightedSobolev_le hd hs
  have hh0_pos : 0 < hAlpha α 0 := hAlpha_pos (by linarith) 0
  let C : ℝ := Real.sqrt ((hAlpha α 0) ^ d) * C₂
  refine ⟨C, mul_pos (Real.sqrt_pos.mpr (pow_pos hh0_pos d)) hC₂_pos, fun m _ f hf_cont hf_sob ↦ ?_⟩
  have hsum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  have hcont_embed : Continuous (torusEmbed d) := by
    rw [show torusEmbed d = fun x i ↦ (x i : UnitAddCircle) from
      funext fun x ↦ funext (torusEmbed_apply d x)]
    fun_prop
  have hcont_diff :
      Continuous (fun x ↦ f (torusEmbed d x) - torusAnovaTruncFun d m f (torusEmbed d x)) :=
    (hf_cont.comp hcont_embed).sub ((continuous_torusAnovaTruncFun hsum).comp hcont_embed)
  let B : ℝ := C₂ * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC₂_pos.le (by positivity)) (sobolevNorm_nonneg _ _ _)
  have hle := weightedL2NormComplex_le_of_bound (by linarith : -1 < α)
    hcont_diff.aestronglyMeasurable hB_nn fun x ↦ hC₂ m f hf_cont hf_sob (torusEmbed d x)
  refine hle.trans_eq ?_; dsimp [C, B]; ring

/-- Repaired Wiener `L^∞` ANOVA truncation bound:
`‖f x - torusAnovaTruncFun d m f x‖ ≤ 2 ^ (-s * (m + 1)) * wienerWeightNorm d s f`. -/
theorem norm_sub_torusAnovaTruncFun_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) (hf : MemWeightedWiener d s f)
    (x : UnitAddTorus (Fin d)) :
    ‖f x - torusAnovaTruncFun d m f x‖ ≤ 2 ^ (-s * ((m : ℝ) + 1)) * wienerWeightNorm d s f := by
  have hsum := summable_norm_torusFourierCoeff_of_memWeightedWiener hs hf
  rw [sub_torusAnovaTruncFun_eq_tsum hf_cont hsum x]
  have hf_w := (memWeightedWiener_iff d s f).mp hf
  let c : ℝ := 2 ^ (-s * ((m : ℝ) + 1))
  have hdom : Summable (fun p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card} ↦
      c * (sobolevWeight d s p.1 * ‖torusFourierCoeff f p.1‖)) := (hf_w.subtype _).mul_left c
  have hterm_le : ∀ p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
      ‖torusFourierCoeff f p.1‖ ≤ c * (sobolevWeight d s p.1 * ‖torusFourierCoeff f p.1‖) := by
    intro p
    have hc1 := one_le_neg_two_rpow_mul_sobolevWeight hs p.2
    calc ‖torusFourierCoeff f p.1‖ = 1 * ‖torusFourierCoeff f p.1‖ := (one_mul _).symm
      _ ≤ (c * sobolevWeight d s p.1) * ‖torusFourierCoeff f p.1‖ :=
          mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ = c * (sobolevWeight d s p.1 * ‖torusFourierCoeff f p.1‖) := by ring
  have htsum_sub :
      (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card}, ‖torusFourierCoeff f p.1‖) ≤
        c * ∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
          sobolevWeight d s p.1 * ‖torusFourierCoeff f p.1‖ := by
    rw [← tsum_mul_left]; exact (hsum.subtype _).tsum_le_tsum hterm_le hdom
  have htsum_full :
      (∑' p : {p : Fin d → ℤ // m < (Function.coeffSupp p).card},
          sobolevWeight d s p.1 * ‖torusFourierCoeff f p.1‖) ≤ wienerWeightNorm d s f := by
    rw [wienerWeightNorm_def]
    exact tsum_subtype_le_univ hf_w
      (fun p ↦ mul_nonneg (sobolevWeight_pos d s p).le (norm_nonneg _)) _
  exact (norm_tsum_tail_le hsum x).trans
    (htsum_sub.trans (mul_le_mul_of_nonneg_left htsum_full (by dsimp [c]; positivity)))

/-- Repaired Wiener `L^∞` ANOVA truncation bound matching the paper's `2 ^ (-(s + d/2)(m + 1))`
factor for `m ≤ d`, compensated by `2 ^ (d * (d + 1) / 2)`. -/
theorem norm_sub_torusAnovaTruncFun_le_of_le {d m : ℕ} (hm : m ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) (hf : MemWeightedWiener d s f)
    (x : UnitAddTorus (Fin d)) :
    ‖f x - torusAnovaTruncFun d m f x‖ ≤
      2 ^ ((d : ℝ) * ((d : ℝ) + 1) / 2) *
        2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f := by
  have h1 := norm_sub_torusAnovaTruncFun_le hs m hf_cont hf x
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast hm
  have hexp : -s * ((m : ℝ) + 1) ≤
      (d : ℝ) * ((d : ℝ) + 1) / 2 + -(s + (d : ℝ) / 2) * ((m : ℝ) + 1) := by
    have hnn : 0 ≤ ((d : ℝ) / 2) * ((d : ℝ) - m) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h2pow : (2 : ℝ) ^ (-s * ((m : ℝ) + 1)) ≤
      2 ^ ((d : ℝ) * ((d : ℝ) + 1) / 2) * 2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by
    rw [← Real.rpow_add two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  exact h1.trans (mul_le_mul_of_nonneg_right h2pow (wienerWeightNorm_nonneg d s f))

/-! ### 3. Section 7 Examples 2 and 3: Test Functions and Empirical MSE -/

/-- Section 7 Example 2 additive 4-dimensional test regression function. -/
def testFct1 (x : Fin 4 → ℝ) : ℝ :=
  x 0 + (2 * x 1 - 1) ^ 2 +
    Real.sin (2 * Real.pi * x 2) / (2 - Real.sin (2 * Real.pi * x 2)) +
    (0.1 * Real.sin (2 * Real.pi * x 3) + 0.2 * Real.cos (2 * Real.pi * x 3) +
      0.3 * Real.sin (2 * Real.pi * x 3) ^ 2 + 0.4 * Real.cos (2 * Real.pi * x 3) ^ 3 +
      0.5 * Real.sin (2 * Real.pi * x 3) ^ 3)

/-- Unfolding equation for `testFct1`. -/
theorem testFct1_def (x : Fin 4 → ℝ) :
    testFct1 x =
      x 0 + (2 * x 1 - 1) ^ 2 +
        Real.sin (2 * Real.pi * x 2) / (2 - Real.sin (2 * Real.pi * x 2)) +
        (0.1 * Real.sin (2 * Real.pi * x 3) + 0.2 * Real.cos (2 * Real.pi * x 3) +
          0.3 * Real.sin (2 * Real.pi * x 3) ^ 2 + 0.4 * Real.cos (2 * Real.pi * x 3) ^ 3 +
          0.5 * Real.sin (2 * Real.pi * x 3) ^ 3) := by
  unfold testFct1; rfl

/-- Continuity of `testFct1` on `ℝ^4`. -/
theorem continuous_testFct1 : Continuous testFct1 := by
  rw [show testFct1 = _ from funext testFct1_def]
  refine (((Continuous.add (continuous_apply 0) (by fun_prop)).add ?_).add (by fun_prop))
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  linarith [(abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * x 2))).2]

/-- Uniform boundedness `|testFct1 x| ≤ 12.5` on `[-1, 1]^4`. -/
theorem abs_testFct1_le {x : Fin 4 → ℝ} (hx : ∀ i : Fin 4, x i ∈ Set.Icc (-1 : ℝ) 1) :
    |testFct1 x| ≤ 12.5 := by
  rw [testFct1_def]
  have h0 : |x 0| ≤ 1 := abs_le.mpr (hx 0)
  have h1 : |(2 * x 1 - 1) ^ 2| ≤ 9 := by
    have hlo : -3 ≤ 2 * x 1 - 1 := by linarith [(hx 1).1]
    have hhi : 2 * x 1 - 1 ≤ 1 := by linarith [(hx 1).2]
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have h2 : |Real.sin (2 * Real.pi * x 2) / (2 - Real.sin (2 * Real.pi * x 2))| ≤ 1 := by
    have hsin : |Real.sin (2 * Real.pi * x 2)| ≤ 1 := Real.abs_sin_le_one _
    have hden : 1 ≤ 2 - Real.sin (2 * Real.pi * x 2) := by linarith [(abs_le.mp hsin).2]
    have hpos : 0 < 2 - Real.sin (2 * Real.pi * x 2) := by linarith
    rw [abs_div, abs_of_pos hpos]
    exact div_le_one_of_le₀ (hsin.trans hden) hpos.le
  set a := Real.sin (2 * Real.pi * x 3); set b := Real.cos (2 * Real.pi * x 3)
  have ha : |a| ≤ 1 := Real.abs_sin_le_one _; have hb : |b| ≤ 1 := Real.abs_cos_le_one _
  have h5 : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| :=
    fun x₁ x₂ x₃ x₄ x₅ ↦ by
      linarith [abs_add_le (x₁ + x₂ + x₃ + x₄) x₅, abs_add_le (x₁ + x₂ + x₃) x₄,
        abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  have h3 : |0.1 * a + 0.2 * b + 0.3 * a ^ 2 + 0.4 * b ^ 3 + 0.5 * a ^ 3| ≤ 1.5 := by
    have ha2 : |a ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha
    have hb3 : |b ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb
    have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha
    calc |0.1 * a + 0.2 * b + 0.3 * a ^ 2 + 0.4 * b ^ 3 + 0.5 * a ^ 3|
        ≤ |0.1 * a| + |0.2 * b| + |0.3 * a ^ 2| + |0.4 * b ^ 3| + |0.5 * a ^ 3| := h5 _ _ _ _ _
      _ = 0.1 * |a| + 0.2 * |b| + 0.3 * |a ^ 2| + 0.4 * |b ^ 3| + 0.5 * |a ^ 3| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.1),
            abs_of_pos (by norm_num : (0 : ℝ) < 0.2), abs_of_pos (by norm_num : (0 : ℝ) < 0.3),
            abs_of_pos (by norm_num : (0 : ℝ) < 0.4), abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]
      _ ≤ 0.1 * 1 + 0.2 * 1 + 0.3 * 1 + 0.4 * 1 + 0.5 * 1 := by gcongr
      _ = 1.5 := by norm_num
  linarith [abs_add_le (x 0 + (2 * x 1 - 1) ^ 2 +
      Real.sin (2 * Real.pi * x 2) / (2 - Real.sin (2 * Real.pi * x 2)))
      (0.1 * a + 0.2 * b + 0.3 * a ^ 2 + 0.4 * b ^ 3 + 0.5 * a ^ 3),
    abs_add_le (x 0 + (2 * x 1 - 1) ^ 2)
      (Real.sin (2 * Real.pi * x 2) / (2 - Real.sin (2 * Real.pi * x 2))),
    abs_add_le (x 0) ((2 * x 1 - 1) ^ 2)]

/-- Additive ANOVA decomposition of `testFct1` into continuous univariate coordinate functions
(justifying `m = 1` in Section 7 Example 2). -/
theorem testFct1_eq_sum_coord :
    ∃ g : Fin 4 → ℝ → ℝ, (∀ i : Fin 4, Continuous (g i)) ∧
      ∀ x : Fin 4 → ℝ, testFct1 x = ∑ i : Fin 4, g i (x i) := by
  let g : Fin 4 → ℝ → ℝ
    | 0 => fun t ↦ t
    | 1 => fun t ↦ (2 * t - 1) ^ 2
    | 2 => fun t ↦ Real.sin (2 * Real.pi * t) / (2 - Real.sin (2 * Real.pi * t))
    | 3 => fun t ↦
        0.1 * Real.sin (2 * Real.pi * t) + 0.2 * Real.cos (2 * Real.pi * t) +
          0.3 * Real.sin (2 * Real.pi * t) ^ 2 + 0.4 * Real.cos (2 * Real.pi * t) ^ 3 +
          0.5 * Real.sin (2 * Real.pi * t) ^ 3
  refine ⟨g, fun i ↦ ?_, fun x ↦ by simp [Fin.sum_univ_four, g, testFct1_def]⟩
  fin_cases i
  · exact continuous_id
  · fun_prop
  · refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
    linarith [(abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * t))).2]
  · fun_prop

/-- Section 7 Example 3 4-dimensional Kriging test regression function. -/
def testFct2 (x : Fin 4 → ℝ) : ℝ :=
  1 + Real.exp (-2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2)) +
    Real.exp (-2 * (x 0 ^ 2 + (x 1 - 1) ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2))

/-- Unfolding equation for `testFct2`. -/
theorem testFct2_def (x : Fin 4 → ℝ) :
    testFct2 x =
      1 + Real.exp (-2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2)) +
        Real.exp (-2 * (x 0 ^ 2 + (x 1 - 1) ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2)) := by
  unfold testFct2; rfl

/-- Continuity of `testFct2` on `ℝ^4`. -/
theorem continuous_testFct2 : Continuous testFct2 := by
  rw [show testFct2 = _ from funext testFct2_def]; fun_prop

/-- Lower bound `1 ≤ testFct2 x` on `ℝ^4`. -/
theorem one_le_testFct2 (x : Fin 4 → ℝ) : 1 ≤ testFct2 x := by
  rw [testFct2_def]
  linarith [Real.exp_pos (-2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2)),
    Real.exp_pos (-2 * (x 0 ^ 2 + (x 1 - 1) ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2))]

/-- Positivity `0 < testFct2 x` on `ℝ^4`. -/
theorem testFct2_pos (x : Fin 4 → ℝ) : 0 < testFct2 x :=
  lt_of_lt_of_le zero_lt_one (one_le_testFct2 x)

/-- Upper bound `testFct2 x ≤ 3` on `ℝ^4`. -/
theorem testFct2_le_three (x : Fin 4 → ℝ) : testFct2 x ≤ 3 := by
  rw [testFct2_def]
  have h1 : -2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : -2 * (x 0 ^ 2 + (x 1 - 1) ^ 2) - 0.5 * (x 2 ^ 2 + x 3 ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  linarith [Real.exp_le_one_iff.mpr h1, Real.exp_le_one_iff.mpr h2]

/-- Uniform `L^∞` bound `|testFct2 x| ≤ 3` on `ℝ^4`. -/
theorem abs_testFct2_le_three (x : Fin 4 → ℝ) : |testFct2 x| ≤ 3 :=
  (abs_of_pos (testFct2_pos x)).symm ▸ testFct2_le_three x

/-- Empirical mean squared error `n⁻¹ ∑ i, (fHat (X i) - f (X i)) ^ 2` from Section 7. -/
def empiricalMSE {d n : ℕ} (f fHat : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (fHat (X i) - f (X i)) ^ 2

/-- Unfolding equation for `empiricalMSE`. -/
theorem empiricalMSE_def {d n : ℕ} (f fHat : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) :
    empiricalMSE f fHat X = (n : ℝ)⁻¹ * ∑ i : Fin n, (fHat (X i) - f (X i)) ^ 2 := by
  unfold empiricalMSE; rfl

/-- Nonnegativity of `empiricalMSE`. -/
theorem empiricalMSE_nonneg {d n : ℕ} (f fHat : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) :
    0 ≤ empiricalMSE f fHat X := by
  rw [empiricalMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end

end Papers.arxiv_2208_02891
