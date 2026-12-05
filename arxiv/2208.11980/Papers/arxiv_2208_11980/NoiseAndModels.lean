module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# White Gaussian Noise Fields, Frobenius Bounds, Autocovariance, and Spectra

Foundational probabilistic and matrix-analytic definitions and moment identities for Lucia Falconi,
Augusto Ferrante, and Mattia Zorzi, *Mean-square consistency of the $f$-truncated
$\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`):

1. **Matrix Frobenius helper lemmas** (`frobenius_norm_conjTranspose`, `frobenius_norm_transpose`,
   `frobenius_norm_map_ofReal`, `frobenius_norm_sq_eq_trace_mul_transpose`,
   `frobenius_norm_sq_eq_re_trace_mul_conjTranspose`, `frobenius_norm_mul_le`,
   `frobenius_norm_matrix_le_card_mul_entry_bound`).
2. **Real and circular complex Gaussian white noise fields** (`IsRealWhiteNoiseL4`,
   `IsStdGaussianWhiteNoiseField`, `stdGaussianFieldMeasure`,
   `IsCircularSecondOrderWhiteNoiseField`, `IsCircularWhiteNoiseL4`,
   `IsCircularGaussianWhiteNoiseField`, `circularGaussianFieldMeasure`), with second- and
   fourth-moment Isserlis--Wick identities.
3. **BIBO stability, finite-energy impulse responses, autocovariance, and spectra**
   (`IsBIBOStable`, `IsFiniteEnergy`, `realCovLag`, `complexCovLag`, `realSpectrum`,
   `complexSpectrum`) along with $\ell^1$, $\ell^2$, and Fourier series summability lemmas.

## Main declarations

- `Papers.«arxiv-2208.11980».frobenius_norm_conjTranspose`,
  `Papers.«arxiv-2208.11980».frobenius_norm_transpose`,
  `Papers.«arxiv-2208.11980».frobenius_norm_map_ofReal`,
  `Papers.«arxiv-2208.11980».frobenius_norm_mul_le`,
  `Papers.«arxiv-2208.11980».frobenius_norm_sq_eq_trace_mul_transpose`,
  `Papers.«arxiv-2208.11980».frobenius_norm_sq_eq_re_trace_mul_conjTranspose`,
  `Papers.«arxiv-2208.11980».frobenius_norm_matrix_le_card_mul_entry_bound`.
- `Papers.«arxiv-2208.11980».IsRealWhiteNoiseL4`,
  `Papers.«arxiv-2208.11980».IsStdGaussianWhiteNoiseField`,
  `Papers.«arxiv-2208.11980».IsStdGaussianWhiteNoiseField.integral_mul_four`,
  `Papers.«arxiv-2208.11980».stdGaussianFieldMeasure`,
  `Papers.«arxiv-2208.11980».instIsProbabilityMeasureStdGaussianFieldMeasure`,
  `Papers.«arxiv-2208.11980».isStdGaussianWhiteNoiseField_eval`.
- `Papers.«arxiv-2208.11980».IsCircularSecondOrderWhiteNoiseField`,
  `Papers.«arxiv-2208.11980».IsCircularWhiteNoiseL4`,
  `Papers.«arxiv-2208.11980».IsCircularGaussianWhiteNoiseField`,
  `Papers.«arxiv-2208.11980».IsCircularGaussianWhiteNoiseField.integral_mul_conj_mul_conj_mul`,
  `Papers.«arxiv-2208.11980».circularGaussianFieldMeasure`,
  `Papers.«arxiv-2208.11980».instIsProbabilityMeasureCircularGaussianFieldMeasure`,
  `Papers.«arxiv-2208.11980».isCircularGaussianWhiteNoiseField_eval`.
- `Papers.«arxiv-2208.11980».IsBIBOStable`, `Papers.«arxiv-2208.11980».IsFiniteEnergy`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.isFiniteEnergy`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_entry`,
  `Papers.«arxiv-2208.11980».IsFiniteEnergy.summable_entry_sq`,
  `Papers.«arxiv-2208.11980».realCovLag`, `Papers.«arxiv-2208.11980».complexCovLag`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_realCovLag`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_realCovLag_sq`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_complexCovLag`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_complexCovLag_sq`,
  `Papers.«arxiv-2208.11980».realSpectrum`, `Papers.«arxiv-2208.11980».complexSpectrum`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_realSpectrum_term`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.summable_complexSpectrum_term`.

## Source correspondence

- `arXiv:2208.11980` (`consistency.tex`):
  - Section `\label{sec:multidim}`, `\eqref{eq:BIBO}`–`\eqref{eq:spectrum}` (`IsBIBOStable`,
    `realCovLag`, `realSpectrum`, `IsBIBOStable.summable_realSpectrum_term`).
  - Proof of Theorem 2 (`\label{th:cons_unbias}`, `\eqref{eq:ell1}`, lines 508–569):
    `IsStdGaussianWhiteNoiseField.integral_mul_four`, `IsBIBOStable.summable_realCovLag`,
    `IsBIBOStable.summable_realCovLag_sq`.
  - Remark 4 (`\eqref{eq:l2sys}`, lines 595–612): `IsFiniteEnergy`, `IsBIBOStable.isFiniteEnergy`,
    `IsFiniteEnergy.summable_entry_sq`, `IsFiniteEnergy.summable_realCovLag_term`.
  - Theorem 4 and Footnote 2 (lines 669–688): `IsCircularSecondOrderWhiteNoiseField`,
    `IsCircularGaussianWhiteNoiseField`, `complexCovLag`, `complexSpectrum`,
    `IsCircularGaussianWhiteNoiseField.integral_mul_conj_mul_conj_mul`,
    `IsBIBOStable.summable_complexCovLag`, `IsBIBOStable.summable_complexCovLag_sq`,
    `IsBIBOStable.summable_complexSpectrum_term`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2208_11980

/-! ### 1. Matrix Frobenius Norm Identities and Submultiplicativity -/

section FrobeniusHelpers

private lemma frobenius_norm_sq {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- Complex conjugate transpose preserves the matrix Frobenius norm. -/
@[grind =]
theorem frobenius_norm_conjTranspose {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) : ‖Aᴴ‖ = ‖A‖ := Matrix.frobenius_norm_conjTranspose A

/-- Matrix transpose preserves the matrix Frobenius norm. -/
@[grind =]
theorem frobenius_norm_transpose {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix m n 𝕜) : ‖Aᵀ‖ = ‖A‖ := Matrix.frobenius_norm_transpose A

/-- Mapping `Complex.ofReal` entrywise preserves the Frobenius norm of a real matrix. -/
@[grind =]
theorem frobenius_norm_map_ofReal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by simp [Matrix.frobenius_norm_def]

/-- Squared Frobenius norm of a real matrix expressed as `(A * Aᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

/-- Squared Frobenius norm of a complex matrix expressed as `((A * Aᴴ).trace).re`. -/
theorem frobenius_norm_sq_eq_re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ((A * Aᴴ).trace).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

/-- Submultiplicativity of the matrix Frobenius norm over any normed ring. -/
theorem frobenius_norm_mul_le {m k n 𝕜 : Type*} [Fintype m] [Fintype k] [Fintype n]
    [NormedRing 𝕜] (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
  have hcoord (i : m) (j : n) :
      ‖(A * B) i j‖ ^ 2 ≤ (∑ r : k, ‖A i r‖ ^ 2) * (∑ r : k, ‖B r j‖ ^ 2) := by
    have hsum : ‖(A * B) i j‖ ≤ ∑ r : k, ‖A i r‖ * ‖B r j‖ := by
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ norm_mul_le (A i r) (B r j))
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖A i r‖) (fun r ↦ ‖B r j‖))
  calc ∑ i : m, ∑ j : n, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : m, ∑ j : n, (∑ r : k, ‖A i r‖ ^ 2) * (∑ r : k, ‖B r j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord i j
    _ = (∑ i : m, ∑ r : k, ‖A i r‖ ^ 2) * (∑ j : n, ∑ r : k, ‖B r j‖ ^ 2) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ i : m, ∑ r : k, ‖A i r‖ ^ 2) * (∑ r : k, ∑ j : n, ‖B r j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Uniform entrywise bound `‖A q z‖ ≤ C` on an `m × m` matrix implies `‖A‖ ≤ m * C` in the
Frobenius norm. -/
theorem frobenius_norm_matrix_le_card_mul_entry_bound {m : ℕ} {𝕜 : Type*}
    [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ q z, ‖A q z‖ ≤ C) : ‖A‖ ≤ (m : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg m) hC)).mp ?_
  rw [mul_pow, frobenius_norm_sq]
  refine (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun z _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hA q z) 2).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FrobeniusHelpers

section WickHelpers

private lemma integral_single_mul_three_eq_zero {Ω ι 𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] {P : Measure Ω} {X : ι → Ω → 𝕜}
    (hX_ind : ProbabilityTheory.iIndepFun X P) (hX4 : ∀ q, MemLp (X q) 4 P)
    {a b c d' : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (fa fb fc fd : 𝕜 →L[ℝ] 𝕜) (hzero : ∫ ω, fa (X a ω) ∂P = 0) :
    ∫ ω, fa (X a ω) * (fb (X b ω) * fc (X c ω) * fd (X d' ω)) ∂P = 0 := by
  classical
  let S : Finset ι := {a}
  let T : Finset ι := {b, c, d'}
  have hm : ∀ q, AEMeasurable (X q) P := fun q ↦ (hX4 q).aestronglyMeasurable.aemeasurable
  have hind := (hX_ind.indepFun_finset₀ S T (by simp [S, T, hab, hac, had]) hm).comp
    (fa.continuous.measurable.comp (measurable_pi_apply (⟨a, by simp [S]⟩ : S)))
    ((fb.continuous.measurable.comp (measurable_pi_apply (⟨b, by simp [T]⟩ : T))).mul
      (fc.continuous.measurable.comp (measurable_pi_apply (⟨c, by simp [T]⟩ : T))) |>.mul
      (fd.continuous.measurable.comp (measurable_pi_apply (⟨d', by simp [T]⟩ : T))))
  have hcomp := hind.integral_fun_mul_eq_mul_integral (fa.comp_memLp' (hX4 a)).aestronglyMeasurable
    (((fb.comp_memLp' (hX4 b)).aestronglyMeasurable.mul
      (fc.comp_memLp' (hX4 c)).aestronglyMeasurable).mul
      (fd.comp_memLp' (hX4 d')).aestronglyMeasurable)
  change ∫ ω, fa (X a ω) * (fb (X b ω) * fc (X c ω) * fd (X d' ω)) ∂P =
    (∫ ω, fa (X a ω) ∂P) * ∫ ω, fb (X b ω) * fc (X c ω) * fd (X d' ω) ∂P at hcomp
  rw [hcomp, hzero, zero_mul]

private lemma integral_pair_mul_pair_eq {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {X : ι → Ω → 𝕜}
    (hX_ind : ProbabilityTheory.iIndepFun X P) (hX4 : ∀ q, MemLp (X q) 4 P)
    {a b : ι} (hab : a ≠ b) (f1 f2 f3 f4 : 𝕜 →L[ℝ] 𝕜) :
    ∫ ω, (f1 (X a ω) * f2 (X a ω)) * (f3 (X b ω) * f4 (X b ω)) ∂P =
      (∫ ω, f1 (X a ω) * f2 (X a ω) ∂P) * (∫ ω, f3 (X b ω) * f4 (X b ω) ∂P) := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hind := (hX_ind.indepFun hab).comp
    (f1.continuous.measurable.mul f2.continuous.measurable)
    (f3.continuous.measurable.mul f4.continuous.measurable)
  have h12 : MemLp (fun ω ↦ f1 (X a ω) * f2 (X a ω)) 2 P :=
    (f1.comp_memLp' (hX4 a)).fun_mul (f2.comp_memLp' (hX4 a))
  have h34 : MemLp (fun ω ↦ f3 (X b ω) * f4 (X b ω)) 2 P :=
    (f3.comp_memLp' (hX4 b)).fun_mul (f4.comp_memLp' (hX4 b))
  simpa [Function.comp_def] using
    hind.integral_fun_mul_eq_mul_integral h12.aestronglyMeasurable h34.aestronglyMeasurable

private lemma integral_wick_four_rclike {Ω ι 𝕜 : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [RCLike 𝕜] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → 𝕜} {c2 : 𝕜}
    (hX_ind : ProbabilityTheory.iIndepFun X P) (hX4 : ∀ q, MemLp (X q) 4 P)
    (hX0 : ∀ q, ∫ ω, X q ω ∂P = 0) (hX2 : ∀ q, ∫ ω, X q ω * conj (X q ω) ∂P = 1)
    (hXsq : ∀ q, ∫ ω, X q ω * X q ω ∂P = c2)
    (hX4_eq : ∀ q, ∫ ω, ‖X q ω‖ ^ 4 ∂P = 2 + ‖c2‖ ^ 2) (q1 q2 q3 q4 : ι) :
    ∫ ω, X q1 ω * conj (X q2 ω) * conj (X q3 ω) * X q4 ω ∂P =
      (if q1 = q2 then 1 else 0) * (if q3 = q4 then 1 else 0) +
      (if q1 = q3 then 1 else 0) * (if q2 = q4 then 1 else 0) +
      (if q1 = q4 then c2 else 0) * (if q2 = q3 then conj c2 else 0) := by
  let idL : 𝕜 →L[ℝ] 𝕜 := ContinuousLinearMap.id ℝ 𝕜
  let cL : 𝕜 →L[ℝ] 𝕜 := RCLike.conjCLE.toContinuousLinearMap
  have hc0 (q : ι) : ∫ ω, cL (X q ω) ∂P = 0 := by
    change ∫ ω, conj (X q ω) ∂P = 0; rw [integral_conj, hX0 q, map_zero]
  have hpair_eq (a c d' : ι) : ∫ ω, X a ω * conj (X a ω) * conj (X c ω) * X d' ω ∂P =
      if c = d' then (if a = c then ((2 + ‖c2‖ ^ 2 : ℝ) : 𝕜) else 1) else 0 := by
    by_cases hcd : c = d'
    · subst hcd
      by_cases hac : a = c
      · subst hac
        have hpt : (fun ω ↦ X a ω * conj (X a ω) * conj (X a ω) * X a ω) =
            fun ω ↦ (RCLike.ofRealCLM (K := 𝕜)) (‖X a ω‖ ^ 4) := by
          ext ω
          rw [show X a ω * conj (X a ω) * conj (X a ω) * X a ω =
              (X a ω * conj (X a ω)) * (X a ω * conj (X a ω)) by ring, RCLike.mul_conj]
          simp [RCLike.ofRealCLM_apply]; ring
        rw [hpt, (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (hX4 a).integrable_norm_pow',
          hX4_eq a]
        simp [RCLike.ofRealCLM_apply]
      · have hp := integral_pair_mul_pair_eq hX_ind hX4 hac idL cL idL cL
        change ∫ ω, (X a ω * conj (X a ω)) * (X c ω * conj (X c ω)) ∂P =
          (∫ ω, X a ω * conj (X a ω) ∂P) * (∫ ω, X c ω * conj (X c ω) ∂P) at hp
        rw [show (fun ω ↦ X a ω * conj (X a ω) * conj (X c ω) * X c ω) =
            fun ω ↦ (X a ω * conj (X a ω)) * (X c ω * conj (X c ω)) by ext; ring,
          hp, hX2 a, hX2 c]
        simp [hac]
    · by_cases hac : a = c
      · subst hac
        have hs := integral_single_mul_three_eq_zero hX_ind hX4
          (Ne.symm hcd) (Ne.symm hcd) (Ne.symm hcd) idL idL cL cL (hX0 d')
        change ∫ ω, X d' ω * (X a ω * conj (X a ω) * conj (X a ω)) ∂P = 0 at hs
        rw [show (fun ω ↦ X a ω * conj (X a ω) * conj (X a ω) * X d' ω) =
            fun ω ↦ X d' ω * (X a ω * conj (X a ω) * conj (X a ω)) by ext; ring, hs]
        simp [hcd]
      · have hs := integral_single_mul_three_eq_zero hX_ind hX4
          (Ne.symm hac) (Ne.symm hac) hcd cL idL cL idL (hc0 c)
        change ∫ ω, conj (X c ω) * (X a ω * conj (X a ω) * X d' ω) ∂P = 0 at hs
        rw [show (fun ω ↦ X a ω * conj (X a ω) * conj (X c ω) * X d' ω) =
            fun ω ↦ conj (X c ω) * (X a ω * conj (X a ω) * X d' ω) by ext; ring, hs]
        simp [hcd]
  by_cases h12 : q1 = q2
  · rw [← h12, hpair_eq q1 q3 q4]
    by_cases h34 : q3 = q4
    · rw [← h34]
      by_cases h13 : q1 = q3
      · simp only [← h13, ↓reduceIte, mul_one, RCLike.mul_conj, RCLike.ofReal_add,
          RCLike.ofReal_ofNat, RCLike.ofReal_pow]; ring
      · simp [h13]
    · by_cases h13 : q1 = q3
      · rw [← h13] at h34 ⊢; simp [h34]
      · simp [h34, h13]
  · by_cases h13 : q1 = q3
    · rw [← h13, show (fun ω ↦ X q1 ω * conj (X q2 ω) * conj (X q1 ω) * X q4 ω) =
          fun ω ↦ X q1 ω * conj (X q1 ω) * conj (X q2 ω) * X q4 ω by ext; ring, hpair_eq q1 q2 q4]
      by_cases h24 : q2 = q4
      · rw [← h24]; simp [h12, Ne.symm h12]
      · simp [h12, Ne.symm h12, h24]
    · by_cases h14 : q1 = q4
      · rw [← h14]
        by_cases h23 : q2 = q3
        · rw [← h23]
          have hp := integral_pair_mul_pair_eq hX_ind hX4 h12 idL idL cL cL
          change ∫ ω, (X q1 ω * X q1 ω) * (conj (X q2 ω) * conj (X q2 ω)) ∂P =
            (∫ ω, X q1 ω * X q1 ω ∂P) * (∫ ω, conj (X q2 ω) * conj (X q2 ω) ∂P) at hp
          have hc2_conj : ∫ ω, conj (X q2 ω) * conj (X q2 ω) ∂P = conj c2 := by
            rw [show (fun ω ↦ conj (X q2 ω) * conj (X q2 ω)) =
              fun ω ↦ conj (X q2 ω * X q2 ω) by ext; simp, integral_conj, hXsq q2]
          rw [show (fun ω ↦ X q1 ω * conj (X q2 ω) * conj (X q2 ω) * X q1 ω) =
              fun ω ↦ (X q1 ω * X q1 ω) * (conj (X q2 ω) * conj (X q2 ω)) by ext; ring,
            hp, hXsq q1, hc2_conj]
          simp [h12]
        · have hs := integral_single_mul_three_eq_zero hX_ind hX4
            (Ne.symm h12) h23 (Ne.symm h12) cL idL cL idL (hc0 q2)
          change ∫ ω, conj (X q2 ω) * (X q1 ω * conj (X q3 ω) * X q1 ω) ∂P = 0 at hs
          rw [show (fun ω ↦ X q1 ω * conj (X q2 ω) * conj (X q3 ω) * X q1 ω) =
              fun ω ↦ conj (X q2 ω) * (X q1 ω * conj (X q3 ω) * X q1 ω) by ext; ring, hs]
          simp [h12, h13, h23]
      · have hs := integral_single_mul_three_eq_zero hX_ind hX4 h12 h13 h14 idL cL cL idL (hX0 q1)
        change ∫ ω, X q1 ω * (conj (X q2 ω) * conj (X q3 ω) * X q4 ω) ∂P = 0 at hs
        rw [show (fun ω ↦ X q1 ω * conj (X q2 ω) * conj (X q3 ω) * X q4 ω) =
            fun ω ↦ X q1 ω * (conj (X q2 ω) * conj (X q3 ω) * X q4 ω) by ext; ring, hs]
        simp [h12, h13, h14]

private lemma hasLaw_integral_zero_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) : ∫ ω, X ω ∂P = 0 := by
  simpa using hX.integral_eq
private lemma hasLaw_integral_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) : ∫ ω, (X ω) ^ 2 ∂P = v := by
  simpa [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal] using
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable
private lemma hasLaw_integral_pow_four_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, (X ω) ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v; simp only [sub_zero] at h4
  simpa [Function.comp_def, h4] using
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 4) (continuous_pow 4).measurable.aestronglyMeasurable

end WickHelpers

/-! ### 2. Real White Noise Fields and Product Realizations -/
section RealWhiteNoise
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real fourth-moment white noise field `e : (Fin d → ℤ) → Ω → Fin p → ℝ` with mutually
independent coordinates, zero mean, unit variance, and fourth moment bounded by `M4`. -/
def IsRealWhiteNoiseL4 (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (M4 : ℝ) : Prop :=
  iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
    (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
    (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 4 ∂P ≤ M4)
theorem isRealWhiteNoiseL4_def (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (M4 : ℝ) :
    IsRealWhiteNoiseL4 P e M4 =
      (iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 4 ∂P ≤ M4)) := rfl
@[simp, grind =]
theorem isRealWhiteNoiseL4_iff {P : Measure Ω} {d p : ℕ}
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ} :
    IsRealWhiteNoiseL4 P e M4 ↔
      iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 4 ∂P ≤ M4) := Iff.rfl

namespace IsRealWhiteNoiseL4
variable {P : Measure Ω} {d p : ℕ} {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ}

/-- Joint independence of all space-time-channel coordinates of `e`. -/
theorem iIndepFun (he : IsRealWhiteNoiseL4 P e M4) :
    ProbabilityTheory.iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P := he.1
/-- Every coordinate `e t · i` belongs to `L⁴(P)`. -/
theorem memLp_four (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (i : Fin p) :
    MemLp (fun ω ↦ e t ω i) 4 P := he.2.1 t i
/-- On a probability space, every coordinate `e t · i` belongs to `L²(P)`. -/
theorem memLp_two [IsProbabilityMeasure P] (he : IsRealWhiteNoiseL4 P e M4)
    (t : Fin d → ℤ) (i : Fin p) :
    MemLp (fun ω ↦ e t ω i) 2 P := (he.memLp_four t i).mono_exponent (by norm_num)
/-- Zero-mean property `𝔼[e_i(t)] = 0` of each coordinate. -/
theorem integral_eq_zero (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, e t ω i ∂P = 0 := he.2.2.1 t i
/-- Unit second moment `𝔼[e_i(t)²] = 1` of each coordinate. -/
theorem integral_sq_eq_one (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, (e t ω i) ^ 2 ∂P = 1 := he.2.2.2.1 t i
/-- Uniform fourth-moment bound `𝔼[e_i(t)⁴] ≤ M4` of each coordinate. -/
theorem integral_pow_four_le (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, (e t ω i) ^ 4 ∂P ≤ M4 := he.2.2.2.2 t i

/-- Pairwise second-moment identity `𝔼[e_i(t) e_j(s)] = δ_{t,s} δ_{i,j}`. -/
theorem integral_mul_two (he : IsRealWhiteNoiseL4 P e M4) (t s : Fin d → ℤ) (i j : Fin p) :
    ∫ ω, e t ω i * e s ω j ∂P = if t = s ∧ i = j then 1 else 0 := by
  by_cases hti : (t, i) = (s, j)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hti
    simp only [and_self, ↓reduceIte, ← sq]; exact he.integral_sq_eq_one t i
  · have hnot : ¬ (t = s ∧ i = j) := fun ⟨h1, h2⟩ ↦ hti (Prod.ext h1 h2)
    simp only [hnot, ↓reduceIte]
    rw [(he.iIndepFun.indepFun hti).integral_fun_mul_eq_mul_integral
      (he.memLp_four t i).aestronglyMeasurable (he.memLp_four s j).aestronglyMeasurable,
      he.integral_eq_zero t i, zero_mul]

end IsRealWhiteNoiseL4

/-- Standard normalized real white Gaussian noise field `e : (Fin d → ℤ) → Ω → Fin p → ℝ`:
all space-time-channel entries `(t, i)` are mutually independent `𝒩(0, 1)` random variables. -/
def IsStdGaussianWhiteNoiseField (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) : Prop :=
  iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
    ∀ t i, HasLaw (fun ω ↦ e t ω i) (gaussianReal 0 1) P
theorem isStdGaussianWhiteNoiseField_def (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) :
    IsStdGaussianWhiteNoiseField P e =
      (iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        ∀ t i, HasLaw (fun ω ↦ e t ω i) (gaussianReal 0 1) P) := rfl
@[simp, grind =]
theorem isStdGaussianWhiteNoiseField_iff {P : Measure Ω} {d p : ℕ}
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} :
    IsStdGaussianWhiteNoiseField P e ↔
      iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        ∀ t i, HasLaw (fun ω ↦ e t ω i) (gaussianReal 0 1) P := Iff.rfl

namespace IsStdGaussianWhiteNoiseField
variable {P : Measure Ω} {d p : ℕ} {e : (Fin d → ℤ) → Ω → Fin p → ℝ}

/-- Joint independence of all space-time-channel coordinates of a standard Gaussian field. -/
theorem iIndepFun (he : IsStdGaussianWhiteNoiseField P e) :
    ProbabilityTheory.iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P := he.1
/-- Marginal standard normal law `𝒩(0, 1)` of each coordinate `e t · i`. -/
theorem hasLaw (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    HasLaw (fun ω ↦ e t ω i) (gaussianReal 0 1) P := he.2 t i
/-- Every coordinate of a standard Gaussian white noise field belongs to `L⁴(P)`. -/
theorem memLp_four (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    MemLp (fun ω ↦ e t ω i) 4 P :=
  (he.hasLaw t i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
/-- Every coordinate of a standard Gaussian white noise field has mean zero. -/
theorem integral_eq_zero (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, e t ω i ∂P = 0 := hasLaw_integral_zero_gaussianReal (he.hasLaw t i)
/-- Every coordinate of a standard Gaussian white noise field has unit second moment. -/
theorem integral_sq_eq_one (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, (e t ω i) ^ 2 ∂P = 1 := by simpa using hasLaw_integral_sq_gaussianReal (he.hasLaw t i)
/-- Every coordinate of a standard Gaussian white noise field has fourth moment equal to `3`. -/
theorem integral_pow_four_eq_three (he : IsStdGaussianWhiteNoiseField P e)
    (t : Fin d → ℤ) (i : Fin p) : ∫ ω, (e t ω i) ^ 4 ∂P = 3 := by
  simpa using hasLaw_integral_pow_four_gaussianReal (he.hasLaw t i)
/-- Every standard Gaussian white noise field satisfies `IsRealWhiteNoiseL4` with `M4 = 3`. -/
theorem isRealWhiteNoiseL4 (he : IsStdGaussianWhiteNoiseField P e) : IsRealWhiteNoiseL4 P e 3 :=
  ⟨he.iIndepFun, he.memLp_four, he.integral_eq_zero, he.integral_sq_eq_one,
    fun t i ↦ (he.integral_pow_four_eq_three t i).le⟩

/-- Exact real Gaussian four-point Isserlis--Wick expectation identity expressing the fourth mixed
moment of `e` as the sum of the three pairwise Kronecker contractions. -/
theorem integral_mul_four [IsProbabilityMeasure P] (he : IsStdGaussianWhiteNoiseField P e)
    (s t u v : Fin d → ℤ) (i j h l : Fin p) :
    ∫ ω, e s ω i * e t ω j * e u ω h * e v ω l ∂P =
      (if s = t ∧ i = j then 1 else 0) * (if u = v ∧ h = l then 1 else 0) +
      (if s = u ∧ i = h then 1 else 0) * (if t = v ∧ j = l then 1 else 0) +
      (if s = v ∧ i = l then 1 else 0) * (if t = u ∧ j = h then 1 else 0) := by
  classical
  have hsq (q : (Fin d → ℤ) × Fin p) : ∫ ω, e q.1 ω q.2 * e q.1 ω q.2 ∂P = (1 : ℝ) := by
    simpa only [← sq] using he.integral_sq_eq_one q.1 q.2
  have h4 (q : (Fin d → ℤ) × Fin p) : ∫ ω, ‖e q.1 ω q.2‖ ^ 4 ∂P = 2 + ‖(1 : ℝ)‖ ^ 2 := by
    have habs (r : ℝ) : ‖r‖ ^ 4 = r ^ 4 := by
      rw [Real.norm_eq_abs, show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simpa only [habs, norm_one, one_pow, show (2 : ℝ) + 1 = 3 by norm_num] using
      he.integral_pow_four_eq_three q.1 q.2
  have hw := integral_wick_four_rclike (c2 := (1 : ℝ)) he.iIndepFun
    (fun q ↦ he.memLp_four q.1 q.2) (fun q ↦ he.integral_eq_zero q.1 q.2)
    (fun q ↦ by simpa only [conj_trivial] using hsq q) hsq h4 (s, i) (t, j) (u, h) (v, l)
  simpa only [conj_trivial, Prod.mk.injEq] using hw

end IsStdGaussianWhiteNoiseField

/-- Canonical product probability measure on `(Fin d → ℤ) × Fin p → ℝ` realizing a
`p`-dimensional standard real white Gaussian noise field on `ℤ^d`. -/
noncomputable def stdGaussianFieldMeasure (d p : ℕ) : Measure ((Fin d → ℤ) × Fin p → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1
theorem stdGaussianFieldMeasure_def (d p : ℕ) :
    stdGaussianFieldMeasure d p = Measure.infinitePi fun _ ↦ gaussianReal 0 1 := rfl

/-- The canonical standard real Gaussian white noise measure is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianFieldMeasure (d p : ℕ) :
    IsProbabilityMeasure (stdGaussianFieldMeasure d p) := by
  rw [stdGaussianFieldMeasure_def]; infer_instance

/-- The coordinate evaluation field `fun t ω i ↦ ω (t, i)` under `stdGaussianFieldMeasure d p`
satisfies `IsStdGaussianWhiteNoiseField`. -/
theorem isStdGaussianWhiteNoiseField_eval (d p : ℕ) :
    IsStdGaussianWhiteNoiseField (stdGaussianFieldMeasure d p)
      (fun (t : Fin d → ℤ) (ω : (Fin d → ℤ) × Fin p → ℝ) (i : Fin p) ↦ ω (t, i)) :=
  ⟨TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : (Fin d → ℤ) × Fin p ↦ gaussianReal 0 1),
    fun t i ↦ ⟨(measurable_pi_apply (t, i)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : (Fin d → ℤ) × Fin p ↦ gaussianReal 0 1) (t, i)⟩⟩

end RealWhiteNoise

/-! ### 3. Circular Complex White Noise Fields and Product Realizations -/
section CircularWhiteNoise
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Second-order circular complex white noise field with square-integrable zero-mean entries,
unit Hermitian covariance `𝔼[e_i(t) conj(e_j(s))] = δ_{t,s} δ_{i,j}`, and vanishing
pseudo-covariance `𝔼[e_i(t) e_j(s)] = 0`. -/
def IsCircularSecondOrderWhiteNoiseField (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) : Prop :=
  (∀ t i, MemLp (fun ω ↦ e t ω i) 2 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
    (∀ t s i j, ∫ ω, e t ω i * conj (e s ω j) ∂P = if t = s ∧ i = j then 1 else 0) ∧
    (∀ t s i j, ∫ ω, e t ω i * e s ω j ∂P = 0)
theorem isCircularSecondOrderWhiteNoiseField_def (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) :
    IsCircularSecondOrderWhiteNoiseField P e =
      ((∀ t i, MemLp (fun ω ↦ e t ω i) 2 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t s i j, ∫ ω, e t ω i * conj (e s ω j) ∂P = if t = s ∧ i = j then 1 else 0) ∧
        (∀ t s i j, ∫ ω, e t ω i * e s ω j ∂P = 0)) := rfl
@[simp, grind =]
theorem isCircularSecondOrderWhiteNoiseField_iff {P : Measure Ω} {d p : ℕ}
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} :
    IsCircularSecondOrderWhiteNoiseField P e ↔
      (∀ t i, MemLp (fun ω ↦ e t ω i) 2 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t s i j, ∫ ω, e t ω i * conj (e s ω j) ∂P = if t = s ∧ i = j then 1 else 0) ∧
        (∀ t s i j, ∫ ω, e t ω i * e s ω j ∂P = 0) := Iff.rfl

/-- Circular complex fourth-moment white noise field `e : (Fin d → ℤ) → Ω → Fin p → ℂ` with
mutually independent coordinates across `(t, i)`. -/
def IsCircularWhiteNoiseL4 (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) (M4 : ℝ) : Prop :=
  iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
    (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
    (∀ t i, ∫ ω, ‖e t ω i‖ ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 0) ∧
    (∀ t i, ∫ ω, ‖e t ω i‖ ^ 4 ∂P ≤ M4)
theorem isCircularWhiteNoiseL4_def (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) (M4 : ℝ) :
    IsCircularWhiteNoiseL4 P e M4 =
      (iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t i, ∫ ω, ‖e t ω i‖ ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 0) ∧
        (∀ t i, ∫ ω, ‖e t ω i‖ ^ 4 ∂P ≤ M4)) := rfl
@[simp, grind =]
theorem isCircularWhiteNoiseL4_iff {P : Measure Ω} {d p : ℕ}
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ} :
    IsCircularWhiteNoiseL4 P e M4 ↔
      iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        (∀ t i, MemLp (fun ω ↦ e t ω i) 4 P) ∧ (∀ t i, ∫ ω, e t ω i ∂P = 0) ∧
        (∀ t i, ∫ ω, ‖e t ω i‖ ^ 2 ∂P = 1) ∧ (∀ t i, ∫ ω, (e t ω i) ^ 2 ∂P = 0) ∧
        (∀ t i, ∫ ω, ‖e t ω i‖ ^ 4 ∂P ≤ M4) := Iff.rfl

/-- Standard circular complex Gaussian white noise field (`e_i(t) ~ 𝒞𝒩(0, 1)`, i.e. independent
`𝒩(0, 1/2)` real and imaginary parts across all space-time-channel indices `(t, i)`). -/
def IsCircularGaussianWhiteNoiseField (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) : Prop :=
  iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
    ∀ t i, HasLaw (fun ω ↦ ((e t ω i).re, (e t ω i).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P
theorem isCircularGaussianWhiteNoiseField_def (P : Measure Ω) {d p : ℕ}
    (e : (Fin d → ℤ) → Ω → Fin p → ℂ) :
    IsCircularGaussianWhiteNoiseField P e =
      (iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        ∀ t i, HasLaw (fun ω ↦ ((e t ω i).re, (e t ω i).im))
          ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P) := rfl
@[simp, grind =]
theorem isCircularGaussianWhiteNoiseField_iff {P : Measure Ω} {d p : ℕ}
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} :
    IsCircularGaussianWhiteNoiseField P e ↔
      iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P ∧
        ∀ t i, HasLaw (fun ω ↦ ((e t ω i).re, (e t ω i).im))
          ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P := Iff.rfl

namespace IsCircularGaussianWhiteNoiseField
variable {P : Measure Ω} {d p : ℕ} {e : (Fin d → ℤ) → Ω → Fin p → ℂ}

/-- Joint independence of all space-time-channel coordinates of a circular Gaussian field. -/
theorem iIndepFun (he : IsCircularGaussianWhiteNoiseField P e) :
    ProbabilityTheory.iIndepFun (fun (s : (Fin d → ℤ) × Fin p) ω ↦ e s.1 ω s.2) P := he.1
/-- Product Gaussian law `𝒩(0, 1/2) ⊗ 𝒩(0, 1/2)` of the real and imaginary parts of `e t · i`. -/
theorem hasLaw_pair (he : IsCircularGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    HasLaw (fun ω ↦ ((e t ω i).re, (e t ω i).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P := he.2 t i

private lemma hasLaw_re (he : IsCircularGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    HasLaw (fun ω ↦ (e t ω i).re) (gaussianReal 0 (1 / 2)) P :=
  (measurePreserving_fst (μ := gaussianReal 0 (1 / 2))
    (ν := gaussianReal 0 (1 / 2))).fun_comp_hasLaw (he.hasLaw_pair t i)
private lemma hasLaw_im (he : IsCircularGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    HasLaw (fun ω ↦ (e t ω i).im) (gaussianReal 0 (1 / 2)) P :=
  (measurePreserving_snd (μ := gaussianReal 0 (1 / 2))
    (ν := gaussianReal 0 (1 / 2))).fun_comp_hasLaw (he.hasLaw_pair t i)

/-- Every coordinate of a circular Gaussian white noise field belongs to `L⁴(P)`. -/
theorem memLp_four (he : IsCircularGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    MemLp (fun ω ↦ e t ω i) 4 P := by
  have hre := Complex.ofRealCLM.comp_memLp'
    ((he.hasLaw_re t i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top))
  have him := (Complex.ofRealCLM.comp_memLp'
    ((he.hasLaw_im t i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top))).mul_const Complex.I
  have hsum : MemLp (fun ω ↦ ((e t ω i).re : ℂ) + ((e t ω i).im : ℂ) * Complex.I) 4 P :=
    hre.add him
  exact (memLp_congr_ae (ae_of_all _ fun ω ↦ (Complex.re_add_im (e t ω i)).symm)).mpr hsum
/-- On a probability space, every coordinate of a circular Gaussian field belongs to `L²(P)`. -/
theorem memLp_two [IsProbabilityMeasure P] (he : IsCircularGaussianWhiteNoiseField P e)
    (t : Fin d → ℤ) (i : Fin p) :
    MemLp (fun ω ↦ e t ω i) 2 P := (he.memLp_four t i).mono_exponent (by norm_num)

/-- On a probability space, every coordinate of a circular Gaussian field has mean zero. -/
theorem integral_eq_zero [IsProbabilityMeasure P]
    (he : IsCircularGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (i : Fin p) :
    ∫ ω, e t ω i ∂P = 0 := by
  have hint := (he.memLp_four t i).integrable (by norm_num)
  exact Complex.ext
    (by simpa [Complex.reCLM_apply, hasLaw_integral_zero_gaussianReal (he.hasLaw_re t i)] using
      (Complex.reCLM.integral_comp_comm hint).symm)
    (by simpa [Complex.imCLM_apply, hasLaw_integral_zero_gaussianReal (he.hasLaw_im t i)] using
      (Complex.imCLM.integral_comp_comm hint).symm)

/-- Vanishing non-conjugate second moment `𝔼[e_i(t)²] = 0` of each coordinate. -/
theorem integral_sq_eq_zero (he : IsCircularGaussianWhiteNoiseField P e)
    (t : Fin d → ℤ) (i : Fin p) : ∫ ω, (e t ω i) ^ 2 ∂P = 0 := by
  have : IsProbabilityMeasure P := (he.hasLaw_re t i).isProbabilityMeasure
  have hint : Integrable (fun ω ↦ (e t ω i) ^ 2) P := by
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hsq : MemLp (fun ω ↦ (e t ω i) ^ 2) 2 P := by
      simpa only [sq] using (he.memLp_four t i).fun_mul (he.memLp_four t i)
    exact hsq.integrable (by norm_num)
  have mRe2 := (he.hasLaw_re t i).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have mIm2 := (he.hasLaw_im t i).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hre : ∫ ω, ((e t ω i) ^ 2).re ∂P = 0 := by
    rw [show (fun ω ↦ ((e t ω i) ^ 2).re) = fun ω ↦ (e t ω i).re ^ 2 - (e t ω i).im ^ 2 by
        ext ω; simp [sq],
      integral_sub mRe2.integrable_sq mIm2.integrable_sq,
      hasLaw_integral_sq_gaussianReal (he.hasLaw_re t i),
      hasLaw_integral_sq_gaussianReal (he.hasLaw_im t i), sub_self]
  have him : ∫ ω, ((e t ω i) ^ 2).im ∂P = 0 := by
    have hind := ((indepFun_iff_hasLaw_prodMk_prod (he.hasLaw_re t i) (he.hasLaw_im t i)).mpr
      (he.hasLaw_pair t i)).integral_fun_mul_eq_mul_integral
      mRe2.aestronglyMeasurable mIm2.aestronglyMeasurable
    rw [show (fun ω ↦ ((e t ω i) ^ 2).im) = fun ω ↦ 2 * ((e t ω i).re * (e t ω i).im) by
        ext ω; simp [sq]; ring,
      integral_const_mul, hind, hasLaw_integral_zero_gaussianReal (he.hasLaw_re t i), zero_mul,
      mul_zero]
  exact Complex.ext
    (by simpa [Complex.reCLM_apply, hre] using (Complex.reCLM.integral_comp_comm hint).symm)
    (by simpa [Complex.imCLM_apply, him] using (Complex.imCLM.integral_comp_comm hint).symm)

/-- Unit second absolute moment `𝔼[‖e_i(t)‖²] = 1` of each coordinate. -/
theorem integral_norm_sq_eq_one (he : IsCircularGaussianWhiteNoiseField P e)
    (t : Fin d → ℤ) (i : Fin p) : ∫ ω, ‖e t ω i‖ ^ 2 ∂P = 1 := by
  have hre2 := ((he.hasLaw_re t i).memLp (memLp_id_gaussianReal' 2
    ENNReal.ofNat_ne_top)).integrable_sq
  have him2 := ((he.hasLaw_im t i).memLp (memLp_id_gaussianReal' 2
    ENNReal.ofNat_ne_top)).integrable_sq
  rw [show (fun ω ↦ ‖e t ω i‖ ^ 2) = fun ω ↦ (e t ω i).re ^ 2 + (e t ω i).im ^ 2 by
      ext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring,
    integral_add hre2 him2, hasLaw_integral_sq_gaussianReal (he.hasLaw_re t i),
    hasLaw_integral_sq_gaussianReal (he.hasLaw_im t i)]; norm_num

/-- Fourth absolute moment `𝔼[‖e_i(t)‖⁴] = 2` of each circular Gaussian coordinate. -/
theorem integral_norm_pow_four_eq_two (he : IsCircularGaussianWhiteNoiseField P e)
    (t : Fin d → ℤ) (i : Fin p) : ∫ ω, ‖e t ω i‖ ^ 4 ∂P = 2 := by
  have : IsProbabilityMeasure P := (he.hasLaw_re t i).isProbabilityMeasure
  have hre4 := (he.hasLaw_re t i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
  have him4 := (he.hasLaw_im t i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
  have habs4 (r : ℝ) : ‖r‖ ^ 4 = r ^ 4 := by
    rw [Real.norm_eq_abs, show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hA : Integrable (fun ω ↦ (e t ω i).re ^ 4) P := by
    simpa only [habs4] using hre4.integrable_norm_pow'
  have hC : Integrable (fun ω ↦ (e t ω i).im ^ 4) P := by
    simpa only [habs4] using him4.integrable_norm_pow'
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hre_sq : MemLp (fun ω ↦ (e t ω i).re ^ 2) 2 P := by simpa only [sq] using hre4.fun_mul hre4
  have him_sq : MemLp (fun ω ↦ (e t ω i).im ^ 2) 2 P := by simpa only [sq] using him4.fun_mul him4
  have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hB : Integrable (fun ω ↦ 2 * ((e t ω i).re ^ 2 * (e t ω i).im ^ 2)) P :=
    ((hre_sq.fun_mul him_sq : MemLp _ 1 P).integrable le_rfl).const_mul 2
  have hAB : Integrable (fun ω ↦ (e t ω i).re ^ 4 + 2 * ((e t ω i).re ^ 2 * (e t ω i).im ^ 2)) P :=
    hA.add hB
  have hind := (((indepFun_iff_hasLaw_prodMk_prod (he.hasLaw_re t i) (he.hasLaw_im t i)).mpr
    (he.hasLaw_pair t i)).comp (φ := fun r : ℝ ↦ r ^ 2) (ψ := fun r : ℝ ↦ r ^ 2)
    (by fun_prop) (by fun_prop)).integral_fun_mul_eq_mul_integral
    hre_sq.aestronglyMeasurable him_sq.aestronglyMeasurable
  dsimp only [Function.comp_def] at hind
  rw [show (fun ω ↦ ‖e t ω i‖ ^ 4) = fun ω ↦
      ((e t ω i).re ^ 4 + 2 * ((e t ω i).re ^ 2 * (e t ω i).im ^ 2)) + (e t ω i).im ^ 4 by
      ext ω; rw [show ‖e t ω i‖ ^ 4 = (‖e t ω i‖ ^ 2) ^ 2 by ring, Complex.sq_norm,
        Complex.normSq_apply]; ring,
    integral_add hAB hC, integral_add hA hB, integral_const_mul, hind,
    hasLaw_integral_pow_four_gaussianReal (he.hasLaw_re t i),
    hasLaw_integral_pow_four_gaussianReal (he.hasLaw_im t i),
    hasLaw_integral_sq_gaussianReal (he.hasLaw_re t i),
    hasLaw_integral_sq_gaussianReal (he.hasLaw_im t i)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; norm_num

/-- Every circular complex Gaussian white noise field satisfies `IsCircularWhiteNoiseL4` with
`M4 = 2`. -/
theorem isCircularWhiteNoiseL4 [IsProbabilityMeasure P]
    (he : IsCircularGaussianWhiteNoiseField P e) : IsCircularWhiteNoiseL4 P e 2 :=
  ⟨he.iIndepFun, he.memLp_four, he.integral_eq_zero, he.integral_norm_sq_eq_one,
    he.integral_sq_eq_zero, fun t i ↦ (he.integral_norm_pow_four_eq_two t i).le⟩

/-- Pairwise second-moment identity `𝔼[e_i(t) conj(e_j(s))] = δ_{t,s} δ_{i,j}` for circular
complex Gaussian white noise. -/
theorem integral_mul_conj [IsProbabilityMeasure P] (he : IsCircularGaussianWhiteNoiseField P e)
    (t s : Fin d → ℤ) (i j : Fin p) :
    ∫ ω, e t ω i * conj (e s ω j) ∂P = if t = s ∧ i = j then 1 else 0 := by
  by_cases hti : (t, i) = (s, j)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hti
    simp only [and_self, ↓reduceIte]
    have hpt : ∀ ω, e t ω i * conj (e t ω i) = Complex.ofRealCLM (‖e t ω i‖ ^ 2) := fun ω ↦ by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]; rfl
    have hint : Integrable (fun ω ↦ ‖e t ω i‖ ^ 2) P := (he.memLp_two t i).integrable_norm_pow'
    rw [integral_congr_ae (ae_of_all _ hpt), Complex.ofRealCLM.integral_comp_comm hint,
      Complex.ofRealCLM_apply, he.integral_norm_sq_eq_one t i, Complex.ofReal_one]
  · have hnot : ¬ (t = s ∧ i = j) := fun ⟨h1, h2⟩ ↦ hti (Prod.ext h1 h2)
    simp only [hnot, ↓reduceIte]
    have hind := (he.iIndepFun.indepFun hti).comp (φ := id) (ψ := conj)
      measurable_id continuous_star.measurable
    have hmul := hind.integral_fun_mul_eq_mul_integral (he.memLp_four t i).aestronglyMeasurable
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (he.memLp_four s j)).aestronglyMeasurable
    change ∫ ω, e t ω i * conj (e s ω j) ∂P =
      (∫ ω, e t ω i ∂P) * (∫ ω, conj (e s ω j) ∂P) at hmul
    rw [hmul, he.integral_eq_zero t i, zero_mul]

/-- Pairwise non-conjugate second-moment vanishing `𝔼[e_i(t) e_j(s)] = 0`. -/
theorem integral_mul_eq_zero [IsProbabilityMeasure P]
    (he : IsCircularGaussianWhiteNoiseField P e) (t s : Fin d → ℤ) (i j : Fin p) :
    ∫ ω, e t ω i * e s ω j ∂P = 0 := by
  by_cases hti : (t, i) = (s, j)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hti
    simpa only [sq] using he.integral_sq_eq_zero t i
  · rw [(he.iIndepFun.indepFun hti).integral_fun_mul_eq_mul_integral
      (he.memLp_four t i).aestronglyMeasurable (he.memLp_four s j).aestronglyMeasurable,
      he.integral_eq_zero t i, zero_mul]

/-- Every circular complex Gaussian white noise field on a probability space satisfies
`IsCircularSecondOrderWhiteNoiseField`. -/
theorem isCircularSecondOrderWhiteNoiseField [IsProbabilityMeasure P]
    (he : IsCircularGaussianWhiteNoiseField P e) : IsCircularSecondOrderWhiteNoiseField P e :=
  ⟨he.memLp_two, he.integral_eq_zero, he.integral_mul_conj, he.integral_mul_eq_zero⟩

/-- Exact circular complex Gaussian four-point Isserlis--Wick expectation identity:
`𝔼[e_{q1} conj(e_{q2}) conj(e_{q3}) e_{q4}] = δ_{q1,q2} δ_{q3,q4} + δ_{q1,q3} δ_{q2,q4}`. -/
theorem integral_mul_conj_mul_conj_mul [IsProbabilityMeasure P]
    (he : IsCircularGaussianWhiteNoiseField P e) (q1 q2 q3 q4 : (Fin d → ℤ) × Fin p) :
    ∫ ω, e q1.1 ω q1.2 * conj (e q2.1 ω q2.2) *
        conj (e q3.1 ω q3.2) * e q4.1 ω q4.2 ∂P =
      (if q1 = q2 then 1 else 0) * (if q3 = q4 then 1 else 0) +
      (if q1 = q3 then 1 else 0) * (if q2 = q4 then 1 else 0) := by
  classical
  have hw := integral_wick_four_rclike (c2 := (0 : ℂ)) he.iIndepFun
    (fun q ↦ he.memLp_four q.1 q.2) (fun q ↦ he.integral_eq_zero q.1 q.2)
    (fun q ↦ by simpa using he.integral_mul_conj q.1 q.1 q.2 q.2)
    (fun q ↦ he.integral_mul_eq_zero q.1 q.1 q.2 q.2)
    (fun q ↦ by simpa using he.integral_norm_pow_four_eq_two q.1 q.2) q1 q2 q3 q4
  simpa only [ite_self, zero_mul, add_zero] using hw

end IsCircularGaussianWhiteNoiseField

/-- Canonical product probability measure on `(Fin d → ℤ) × Fin p → ℝ × ℝ` realizing a
`p`-dimensional circular complex white Gaussian noise field on `ℤ^d`. -/
noncomputable def circularGaussianFieldMeasure (d p : ℕ) :
    Measure ((Fin d → ℤ) × Fin p → ℝ × ℝ) :=
  Measure.infinitePi fun _ ↦ (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))
theorem circularGaussianFieldMeasure_def (d p : ℕ) :
    circularGaussianFieldMeasure d p =
      Measure.infinitePi fun _ ↦ (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := rfl

/-- The canonical circular complex Gaussian white noise measure is a probability measure. -/
instance instIsProbabilityMeasureCircularGaussianFieldMeasure (d p : ℕ) :
    IsProbabilityMeasure (circularGaussianFieldMeasure d p) := by
  rw [circularGaussianFieldMeasure_def]; infer_instance

/-- The coordinate evaluation field `fun t ω i ↦ (ω (t, i)).1 + (ω (t, i)).2 * I` under
`circularGaussianFieldMeasure d p` satisfies `IsCircularGaussianWhiteNoiseField`. -/
theorem isCircularGaussianWhiteNoiseField_eval (d p : ℕ) :
    IsCircularGaussianWhiteNoiseField (circularGaussianFieldMeasure d p)
      (fun (t : Fin d → ℤ) (ω : (Fin d → ℤ) × Fin p → ℝ × ℝ) (i : Fin p) ↦
        (ω (t, i)).1 + (ω (t, i)).2 * Complex.I) := by
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))
  let φ : ℝ × ℝ → ℂ := fun z ↦ (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  have hφ : Measurable φ := by fun_prop
  refine ⟨(TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : (Fin d → ℤ) × Fin p ↦ ν)).comp (fun _ ↦ φ) (fun _ ↦ hφ), fun t i ↦ ?_⟩
  have heval : (fun ω : (Fin d → ℤ) × Fin p → ℝ × ℝ ↦
      (((ω (t, i)).1 + (ω (t, i)).2 * Complex.I).re,
        ((ω (t, i)).1 + (ω (t, i)).2 * Complex.I).im)) = fun ω ↦ ω (t, i) := by ext ω <;> simp
  rw [heval]
  exact ⟨(measurable_pi_apply (t, i)).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : (Fin d → ℤ) × Fin p ↦ ν) (t, i)⟩

end CircularWhiteNoise

/-! ### 4. Filter Stability, Autocovariance Sequences, and Spectral Densities -/

section ModelsAndSpectra
variable {d m p : ℕ}

/-- Bounded-input bounded-output (`ℓ¹`) stability of a matrix-valued impulse response `M` on
`ℤ^d`, requiring `∑_{σ ∈ ℤ^d} ‖M(σ)‖ < ∞` in the Frobenius norm. -/
def IsBIBOStable {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜) : Prop := Summable fun σ : Fin d → ℤ ↦ ‖M σ‖
theorem isBIBOStable_def {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜) :
    IsBIBOStable M = Summable (fun σ : Fin d → ℤ ↦ ‖M σ‖) := rfl
@[simp, grind =]
theorem isBIBOStable_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} :
    IsBIBOStable M ↔ Summable fun σ : Fin d → ℤ ↦ ‖M σ‖ := Iff.rfl

/-- Finite-energy (`ℓ²`) condition on a matrix-valued impulse response `M` on `ℤ^d`, requiring
`∑_{σ ∈ ℤ^d} ‖M(σ)‖^2 < ∞` in the Frobenius norm. -/
def IsFiniteEnergy {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜) : Prop := Summable fun σ : Fin d → ℤ ↦ ‖M σ‖ ^ 2
theorem isFiniteEnergy_def {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜) :
    IsFiniteEnergy M = Summable (fun σ : Fin d → ℤ ↦ ‖M σ‖ ^ 2) := rfl
@[simp, grind =]
theorem isFiniteEnergy_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} :
    IsFiniteEnergy M ↔ Summable fun σ : Fin d → ℤ ↦ ‖M σ‖ ^ 2 := Iff.rfl

private lemma summable_sq_of_summable_norm {ι α : Type*} [SeminormedAddCommGroup α]
    {f : ι → α} (hf : Summable fun i ↦ ‖f i‖) : Summable fun i ↦ ‖f i‖ ^ 2 := by
  have hev : ∀ᶠ i in cofinite, ‖f i‖ < 1 := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      hf.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually hf ?_
  filter_upwards [hev] with i hi
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_of_le_one_left (norm_nonneg _) hi.le

/-- Every BIBO-stable (`ℓ¹`) impulse response has finite energy (`ℓ²`). -/
theorem IsBIBOStable.isFiniteEnergy {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsBIBOStable M) : IsFiniteEnergy M :=
  summable_sq_of_summable_norm (isBIBOStable_iff.mp hM)

/-- Entrywise `ℓ¹` summability for a BIBO-stable filter. -/
theorem IsBIBOStable.summable_entry {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsBIBOStable M) (q : Fin m) (i : Fin p) :
    Summable fun σ : Fin d → ℤ ↦ ‖M σ q i‖ :=
  (isBIBOStable_iff.mp hM).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun σ ↦ Matrix.norm_apply_le_frobenius_norm (M σ) q i

/-- Entrywise `ℓ²` summability for a finite-energy filter. -/
theorem IsFiniteEnergy.summable_entry_sq {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsFiniteEnergy M) (q : Fin m) (i : Fin p) :
    Summable fun σ : Fin d → ℤ ↦ ‖M σ q i‖ ^ 2 :=
  (isFiniteEnergy_iff.mp hM).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun σ ↦ pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm (M σ) q i) 2

private lemma IsFiniteEnergy.summable_norm_mul_shift {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsFiniteEnergy M) (k : Fin d → ℤ) :
    Summable fun σ : Fin d → ℤ ↦ ‖M (σ + k)‖ * ‖M σ‖ :=
  ((((isFiniteEnergy_iff.mp hM).comp_injective (add_left_injective k)).add
    (isFiniteEnergy_iff.mp hM)).div_const 2).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun σ ↦ by dsimp only [Function.comp_def]; nlinarith [sq_nonneg (‖M (σ + k)‖ - ‖M σ‖)]

private lemma summable_covLag_term_rclike {𝕜 : Type*} [RCLike 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsFiniteEnergy M)
    (k : Fin d → ℤ) (q z : Fin m) : Summable fun σ : Fin d → ℤ ↦ (M (σ + k) * (M σ)ᴴ) q z :=
  Summable.of_norm_bounded (hM.summable_norm_mul_shift k) fun _ ↦
    (Matrix.norm_apply_le_frobenius_norm _ q z).trans
      ((frobenius_norm_mul_le _ _).trans_eq (by rw [frobenius_norm_conjTranspose]))

private lemma covLag_neg_entry_rclike {𝕜 : Type*} [RCLike 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsFiniteEnergy M)
    (k : Fin d → ℤ) (q z : Fin m) :
    (∑' σ : Fin d → ℤ, (M (σ + -k) * (M σ)ᴴ) q z) =
      conj (∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) z q) := by
  have hsum := (RCLike.hasSum_conj' 𝕜).mpr (summable_covLag_term_rclike hM k z q).hasSum
  refine (((Equiv.addRight k).hasSum_iff).mp (hsum.congr_fun fun σ ↦ ?_)).tsum_eq
  change (M (σ + k + -k) * (M (σ + k))ᴴ) q z = conj ((M (σ + k) * (M σ)ᴴ) z q)
  rw [add_neg_cancel_right]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    starRingEnd_self_apply, mul_comm]

private lemma summable_covLag_rclike {𝕜 : Type*} [RCLike 𝕜]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) 𝕜} (hM : IsBIBOStable M) :
    Summable fun k : Fin d → ℤ ↦
      ‖Matrix.of fun q z : Fin m ↦ ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) q z‖ := by
  have h1 : Summable fun σ : Fin d → ℤ ↦ ‖M σ‖ := isBIBOStable_iff.mp hM
  have hp := h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p' ↦ (p'.2 + p'.1, p'.2), invFun := fun p' ↦ (p'.1 - p'.2, p'.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (add_sub_cancel_left b a) rfl
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (add_sub_cancel b a) rfl }
  have hconv : Summable fun k : Fin d → ℤ ↦ ∑' σ : Fin d → ℤ, ‖M (σ + k)‖ * ‖M σ‖ :=
    ((e.summable_iff.mpr hp).congr fun _ ↦ rfl).prod
  refine (hconv.mul_left (m : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  refine frobenius_norm_matrix_le_card_mul_entry_bound _
    (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun q z ↦ ?_
  have hterm := (summable_covLag_term_rclike hM.isFiniteEnergy k q z).norm
  refine (norm_tsum_le_tsum_norm hterm).trans
    (hterm.tsum_le_tsum (fun σ ↦ ?_) (hM.isFiniteEnergy.summable_norm_mul_shift k))
  exact (Matrix.norm_apply_le_frobenius_norm _ q z).trans
    ((frobenius_norm_mul_le _ _).trans_eq (by rw [frobenius_norm_conjTranspose]))

/-- True autocovariance matrix `R_k = ∑_{σ ∈ ℤ^d} M(σ + k) M(σ)ᵀ` at lag `k` associated with a
real impulse response `M`. -/
noncomputable def realCovLag (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (k : Fin d → ℤ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun q z ↦ ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᵀ) q z
theorem realCovLag_def (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (k : Fin d → ℤ) :
    realCovLag M k = Matrix.of fun q z ↦ ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᵀ) q z := rfl
@[simp, grind =]
theorem realCovLag_apply (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (k : Fin d → ℤ) (q z : Fin m) :
    realCovLag M k q z = ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᵀ) q z := rfl

/-- Summability of each entrywise autocovariance series under `IsFiniteEnergy M`. -/
theorem IsFiniteEnergy.summable_realCovLag_term {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsFiniteEnergy M) (k : Fin d → ℤ) (q z : Fin m) :
    Summable fun σ : Fin d → ℤ ↦ (M (σ + k) * (M σ)ᵀ) q z := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    summable_covLag_term_rclike hM k q z

/-- Transpose symmetry `R_{-k} = R_kᵀ` of the real autocovariance sequence for finite-energy
filters. -/
theorem IsFiniteEnergy.realCovLag_neg {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsFiniteEnergy M) (k : Fin d → ℤ) : realCovLag M (-k) = (realCovLag M k)ᵀ := by
  ext q z
  simpa only [realCovLag_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_eq_transpose_of_trivial, conj_trivial] using
    covLag_neg_entry_rclike hM k q z

/-- Absolute (`ℓ¹`) Frobenius-norm summability `∑_{k ∈ ℤ^d} ‖R_k‖ < ∞` of the real autocovariance
sequence under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_realCovLag {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable M) : Summable fun k : Fin d → ℤ ↦ ‖realCovLag M k‖ := by
  simpa only [realCovLag_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    summable_covLag_rclike hM

/-- Square (`ℓ²`) Frobenius-norm summability `∑_{k ∈ ℤ^d} ‖R_k‖^2 < ∞` of the real autocovariance
sequence under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_realCovLag_sq {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable M) : Summable fun k : Fin d → ℤ ↦ ‖realCovLag M k‖ ^ 2 :=
  summable_sq_of_summable_norm hM.summable_realCovLag

/-- True autocovariance matrix `R_k = ∑_{σ ∈ ℤ^d} M(σ + k) M(σ)ᴴ` at lag `k` associated with a
complex impulse response `M`. -/
noncomputable def complexCovLag (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (k : Fin d → ℤ) :
    Matrix (Fin m) (Fin m) ℂ := Matrix.of fun q z ↦ ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) q z
theorem complexCovLag_def (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (k : Fin d → ℤ) :
    complexCovLag M k = Matrix.of fun q z ↦ ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) q z := rfl
@[simp, grind =]
theorem complexCovLag_apply (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    (k : Fin d → ℤ) (q z : Fin m) :
    complexCovLag M k q z = ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) q z := rfl

/-- Summability of each entrywise complex autocovariance series under `IsFiniteEnergy M`. -/
theorem IsFiniteEnergy.summable_complexCovLag_term {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ}
    (hM : IsFiniteEnergy M) (k : Fin d → ℤ) (q z : Fin m) :
    Summable fun σ : Fin d → ℤ ↦ (M (σ + k) * (M σ)ᴴ) q z := summable_covLag_term_rclike hM k q z

/-- Hermitian conjugate symmetry `R_{-k} = R_kᴴ` of the complex autocovariance sequence for
finite-energy filters. -/
theorem IsFiniteEnergy.complexCovLag_neg {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ}
    (hM : IsFiniteEnergy M) (k : Fin d → ℤ) : complexCovLag M (-k) = (complexCovLag M k)ᴴ := by
  ext q z
  simpa only [complexCovLag_apply, Matrix.conjTranspose_apply, Complex.star_def] using
    covLag_neg_entry_rclike hM k q z

/-- Absolute (`ℓ¹`) Frobenius-norm summability `∑_{k ∈ ℤ^d} ‖R_k‖ < ∞` of the complex
autocovariance sequence under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_complexCovLag {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ}
    (hM : IsBIBOStable M) : Summable fun k : Fin d → ℤ ↦ ‖complexCovLag M k‖ :=
  summable_covLag_rclike hM

/-- Square (`ℓ²`) Frobenius-norm summability `∑_{k ∈ ℤ^d} ‖R_k‖^2 < ∞` of the complex
autocovariance sequence under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_complexCovLag_sq {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ}
    (hM : IsBIBOStable M) : Summable fun k : Fin d → ℤ ↦ ‖complexCovLag M k‖ ^ 2 :=
  summable_sq_of_summable_norm hM.summable_complexCovLag

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

/-- Spectral density matrix `∑_{k ∈ ℤ^d} e^{-i ⟨k, θ⟩} R_k` of a real impulse response `M` at
frequency `θ : Fin d → ℝ`. -/
noncomputable def realSpectrum (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (θ : Fin d → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑' k : Fin d → ℤ,
    Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
      (realCovLag M k).map Complex.ofReal
theorem realSpectrum_def (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (θ : Fin d → ℝ) :
    realSpectrum M θ = ∑' k : Fin d → ℤ,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        (realCovLag M k).map Complex.ofReal := rfl

/-- Frobenius-norm summability of the Fourier series terms of `realSpectrum M θ` for any
frequency `θ : Fin d → ℝ` under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_realSpectrum_term {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable M) (θ : Fin d → ℝ) :
    Summable fun k : Fin d → ℤ ↦
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        (realCovLag M k).map Complex.ofReal := by
  refine Summable.of_norm_bounded hM.summable_realCovLag fun k ↦ ?_
  rw [norm_smul, norm_exp_neg_I_mul_ofReal, one_mul, frobenius_norm_map_ofReal]

/-- Spectral density matrix `∑_{k ∈ ℤ^d} e^{-i ⟨k, θ⟩} R_k` of a complex impulse response `M` at
frequency `θ : Fin d → ℝ`. -/
noncomputable def complexSpectrum (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (θ : Fin d → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑' k : Fin d → ℤ,
    Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • complexCovLag M k
theorem complexSpectrum_def (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (θ : Fin d → ℝ) :
    complexSpectrum M θ = ∑' k : Fin d → ℤ,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        complexCovLag M k := rfl

/-- Frobenius-norm summability of the Fourier series terms of `complexSpectrum M θ` for any
frequency `θ : Fin d → ℝ` under `IsBIBOStable M`. -/
theorem IsBIBOStable.summable_complexSpectrum_term {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ}
    (hM : IsBIBOStable M) (θ : Fin d → ℝ) :
    Summable fun k : Fin d → ℤ ↦
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • complexCovLag M k := by
  refine Summable.of_norm_bounded hM.summable_complexCovLag fun k ↦ ?_
  rw [norm_smul, norm_exp_neg_I_mul_ofReal, one_mul]

end ModelsAndSpectra

end Papers.arxiv_2208_11980
