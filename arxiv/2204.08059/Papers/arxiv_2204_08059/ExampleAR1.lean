module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.QuadraticLDP

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2204_08059.PoissonTrigIntegrals
import Papers.arxiv_2204_08059.QuasiToeplitz

/-!
# Example 1.1: Quadratic Functional of a 1D Stable Autoregressive Gauss–Markov Chain

This module formalizes Example 1.1 (`main.tex`, lines 458–506) on
the large deviations of `W_N / N = (1 / N) ∑_{n=1}^N X_n^2` for a centered 1D autoregressive
Gauss–Markov chain `X_{n+1} = s X_n + G_n` with `|s| < 1` and initial variance `σ₀ > 0`, under
standard Lean axioms:
- 1D stability, positive-definiteness, symmetry, and quadratic-functional reduction for
  `S = s • 1`, `S₀ = σ₀ • 1`, `L = U = R = 2 • 1`, `V = 0` on `Fin 1 × Fin 1`;
- closed-form spectral symbol `F_λ(θ)`, Rayleigh infimum `f_λ`, asymptotic CGF `φ(λ)`,
  inverse-symbol Fourier coefficients `Φ_λ(n)`, auxiliary scalars `H_λ`, `K_λ`, and limit boundary
  blocks `L_λ`, `R_λ`;
- exact characterization of the effective domain `Λ = (-∞, λ_+)`, endpoint slopes `d_- = 0` and
  `d_+` (exhibiting steepness when `1 - |s| ≤ σ₀⁻¹` and breakdown when `σ₀⁻¹ < 1 - |s|`);
- closed-form rate function `I(w)` (with an affine stretch for `w ≥ d_+` in the non-steep regime)
  and the full large deviation principle `ar1_hasLDP`.

## Main declarations

- `Papers.arxiv_2204_08059.isStableDrift_smul_one_iff`,
  `Papers.arxiv_2204_08059.posDef_smul_one_iff`,
  `Papers.arxiv_2204_08059.isSymm_two_smul_one`,
  `Papers.arxiv_2204_08059.quadraticFunctional_ar1_eq`
- `Papers.arxiv_2204_08059.ar1Delta`, `Papers.arxiv_2204_08059.symbolMatrix_ar1`,
  `Papers.arxiv_2204_08059.symbolInf_ar1`, `Papers.arxiv_2204_08059.symbolInf_ar1_pos_iff`,
  `Papers.arxiv_2204_08059.asymptoticCGF_ar1`,
  `Papers.arxiv_2204_08059.invSymbolFourier_ar1`, `Papers.arxiv_2204_08059.techH_ar1`,
  `Papers.arxiv_2204_08059.techK_ar1`, `Papers.arxiv_2204_08059.boundaryLeft_ar1`,
  `Papers.arxiv_2204_08059.boundaryRight_ar1`,
  `Papers.arxiv_2204_08059.boundaryRight_ar1_pos`
- `Papers.arxiv_2204_08059.ar1UpperBound`,
  `Papers.arxiv_2204_08059.mem_effectiveDomainSet_ar1_iff`,
  `Papers.arxiv_2204_08059.lambdaMinus_ar1`, `Papers.arxiv_2204_08059.lambdaPlus_ar1`,
  `Papers.arxiv_2204_08059.ar1UpperBound_pos`
- `Papers.arxiv_2204_08059.deriv_asymptoticCGF_ar1`, `Papers.arxiv_2204_08059.slopeMinus_ar1`,
  `Papers.arxiv_2204_08059.slopePlus_ar1_steep`,
  `Papers.arxiv_2204_08059.slopePlus_ar1_nonsteep`,
  `Papers.arxiv_2204_08059.ar1RateJReal`, `Papers.arxiv_2204_08059.ar1RateJ`,
  `Papers.arxiv_2204_08059.ar1Rate`, `Papers.arxiv_2204_08059.rateFunction_ar1_nonpos`,
  `Papers.arxiv_2204_08059.rateFunction_ar1_eq_ar1RateJ_of_lt`,
  `Papers.arxiv_2204_08059.rateFunction_ar1_steep`,
  `Papers.arxiv_2204_08059.rateFunction_ar1_nonsteep`,
  `Papers.arxiv_2204_08059.rateFunction_ar1_eq_ar1Rate`,
  `Papers.arxiv_2204_08059.ar1_hasLDP`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`, Section 1.1, Example 1.1,
  lines 458–506): all declarations in this module formalize the formulas, domain analysis,
  steepness dichotomy, rate function, and LDP for the 1D autoregressive quadratic functional `W_N`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. 1D Matrix Carrier & Quadratic Functional Reduction -/

section OneDimReduction

private lemma toComplexMatrix_smul_one (c : ℝ) :
    toComplexMatrix (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [toComplexMatrix_apply]

private lemma spectrum_smul_one (a : ℂ) :
    spectrum ℂ (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = {a} := by
  ext μ
  rw [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul,
    Matrix.isUnit_iff_isUnit_det]
  have hdet : ((μ - a) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = μ - a := by
    rw [Matrix.det_fin_one]
    simp
  rw [hdet, isUnit_iff_ne_zero, not_not, sub_eq_zero]

private lemma spectralRadius_smul_one (a : ℂ) :
    spectralRadius ℂ (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (‖a‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, spectrum_smul_one]
  simp

/-- Stability `IsStableDrift (s • 1)` in dimension `d = 1` holds if and only if `|s| < 1`. -/
theorem isStableDrift_smul_one_iff (s : ℝ) :
    IsStableDrift (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ↔ |s| < 1 := by
  rw [isStableDrift_iff, toComplexMatrix_smul_one, spectralRadius_smul_one]
  have hcoe : ((‖(s : ℂ)‖₊ : ℝ≥0∞) < 1) ↔ |s| < 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one,
      coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  exact hcoe

/-- A 1×1 real scalar matrix `σ₀ • 1` is positive definite if and only if `0 < σ₀`. -/
theorem posDef_smul_one_iff (σ₀ : ℝ) :
    (σ₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ↔ 0 < σ₀ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hx : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 0
      norm_num at h1
    have h1 := hpos hx
    simpa [dotProduct, mulVec] using h1
  · intro hσ₀
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i; fin_cases i; exact h0
      have hdot : star x ⬝ᵥ ((σ₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x) =
          σ₀ * (x 0) ^ 2 := by
        simp [dotProduct, mulVec]
        ring
      rw [hdot]
      exact mul_pos hσ₀ (sq_pos_of_ne_zero hx0)

private lemma posDef_complex_ofReal_smul_one_iff (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef ↔ 0 < c := by
  have hmap : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofRealHom =
      (c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [← hmap, posDef_map_ofRealHom_iff, posDef_smul_one_iff]

/-- The 1×1 real matrix `2 • 1` is symmetric. -/
theorem isSymm_two_smul_one : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma inner_two_smul_one (y : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ y (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin y) =
      2 * (y.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  simp [dotProduct, mulVec]
  ring

private lemma inner_zero_fin_one (y z : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ y ((0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin z) = 0 := by
  simp

/-- For `N ≥ 2` and `L = U = R = 2 • 1`, `V = 0`, the quadratic functional simplifies to
`W_N = ∑_{k=0}^{N-1} X_k^2`. -/
theorem quadraticFunctional_ar1_eq {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    {N : ℕ} (hN : 2 ≤ N) (ω : Ω) :
    quadraticFunctional ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 X N ω =
      ∑ k : Fin N, (X k.1 ω).ofLp 0 ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [quadraticFunctional_apply]
  simp_rw [inner_two_smul_one, inner_zero_fin_one, Finset.sum_const_zero, add_zero]
  have hm2 : m + 2 - 2 = m := by omega
  have hm1 : m + 2 - 1 = m + 1 := by omega
  rw [hm2, hm1]
  have hLHS :
      (1 / 2 : ℝ) * (2 * (X 0 ω).ofLp 0 ^ 2) +
          (1 / 2 : ℝ) * ∑ k : Fin m, 2 * (X (k.1 + 1) ω).ofLp 0 ^ 2 +
          (1 / 2 : ℝ) * (2 * (X (m + 1) ω).ofLp 0 ^ 2) =
        (X 0 ω).ofLp 0 ^ 2 + (∑ k : Fin m, (X (k.1 + 1) ω).ofLp 0 ^ 2) +
          (X (m + 1) ω).ofLp 0 ^ 2 := by
    rw [← Finset.mul_sum]
    ring
  rw [hLHS, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  ring

end OneDimReduction

/-! ### 2. Symbol, Rayleigh Infimum, CGF, Fourier Coefficients, and Boundary Blocks -/

section SymbolAndBoundary

/-- Spectral discriminant `Δ(s, λ) := √((1 + s^2 - 2λ)^2 - 4s^2)` for the 1D AR(1) chain. -/
def ar1Delta (s lam : ℝ) : ℝ :=
  Real.sqrt ((1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2)

/-- Definitional expansion of `ar1Delta`. -/
theorem ar1Delta_def (s lam : ℝ) :
    ar1Delta s lam = Real.sqrt ((1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2) := by rfl

private lemma ar1_a_pos_and_abs_lt {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    0 < 1 + s ^ 2 - 2 * lam ∧ |2 * s| < 1 + s ^ 2 - 2 * lam := by
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  have hdiff : 0 < (1 - |s|) ^ 2 - 2 * lam := sub_pos.mpr hlam
  have h1 : 2 * |s| < 1 + s ^ 2 - 2 * lam := by nlinarith
  have h2 : |2 * s| = 2 * |s| := by rw [abs_mul, abs_of_pos two_pos]
  rw [← h2] at h1
  exact ⟨lt_of_le_of_lt (abs_nonneg _) h1, h1⟩

private lemma ar1Delta_sq_pos {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    0 < (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2 := by
  obtain ⟨ha, hb⟩ := ar1_a_pos_and_abs_lt hlam
  have hsq : (2 * s) ^ 2 < (1 + s ^ 2 - 2 * lam) ^ 2 := by
    rw [← sq_abs (2 * s)]
    exact sq_lt_sq' (by linarith [abs_nonneg (2 * s)]) hb
  linarith

/-- Positivity of `ar1Delta s lam` whenever `2 * lam < (1 - |s|)^2`. -/
theorem ar1Delta_pos {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    0 < ar1Delta s lam := by
  rw [ar1Delta_def]
  exact Real.sqrt_pos.mpr (ar1Delta_sq_pos hlam)

/-- Squaring identity `ar1Delta s lam ^ 2 = (1 + s^2 - 2λ)^2 - 4s^2` for `2λ < (1 - |s|)^2`. -/
theorem ar1Delta_sq {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    ar1Delta s lam ^ 2 = (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2 := by
  rw [ar1Delta_def]
  exact Real.sq_sqrt (ar1Delta_sq_pos hlam).le

private lemma add_ar1Delta_pos {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    0 < 1 + s ^ 2 - 2 * lam + ar1Delta s lam :=
  add_pos (ar1_a_pos_and_abs_lt hlam).1 (ar1Delta_pos hlam)

/-- Closed-form spectral symbol `F_λ(θ) = (1 + s^2 - 2λ - 2s cos θ) • 1` for the 1D AR(1) chain. -/
theorem symbolMatrix_ar1 (s lam θ : ℝ) :
    symbolMatrix (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam θ =
      (((1 + s ^ 2 - 2 * lam - 2 * s * Real.cos θ : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [symbolMatrix_def]
  have hS : toComplexMatrix (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (s : ℂ) • 1 :=
    toComplexMatrix_smul_one s
  have hU : toComplexMatrix ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (2 : ℂ) • 1 := by
    simpa using toComplexMatrix_smul_one 2
  have hV : toComplexMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; simp
  have hSh : ((s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = (s : ℂ) • 1 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  simp only [hS, hU, hV, hSh, conjTranspose_zero, smul_zero, add_zero]
  set ei : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set emi : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hei_mul : ei * emi = 1 := by
    dsimp [ei, emi]
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hei_add : ei + emi = 2 * (Real.cos θ : ℂ) := by
    dsimp [ei, emi]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring, ← Complex.two_cos,
      Complex.ofReal_cos]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one]
  calc (1 - ei * (s : ℂ)) * (1 - emi * (s : ℂ)) - (lam : ℂ) * 2
      = 1 - (ei + emi) * (s : ℂ) + (ei * emi) * (s : ℂ) ^ 2 - 2 * (lam : ℂ) := by ring
    _ = 1 + (s : ℂ) ^ 2 - 2 * (lam : ℂ) - 2 * (s : ℂ) * (Real.cos θ : ℂ) := by
      rw [hei_add, hei_mul]; ring
    _ = ((1 + s ^ 2 - 2 * lam - 2 * s * Real.cos θ : ℝ) : ℂ) := by push_cast; ring

private lemma rayleighMin_ofReal_smul_one (r : ℝ) :
    rayleighMin ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = r := by
  have him :
      ((fun z : EuclideanSpace ℂ (Fin 1) ↦
          (inner ℂ z (((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).toEuclideanLin z)).re /
            ‖z‖ ^ 2) '' {z : EuclideanSpace ℂ (Fin 1) | z ≠ 0}) = {r} := by
    have hval : ∀ z : EuclideanSpace ℂ (Fin 1), z ≠ 0 →
        (inner ℂ z (((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).toEuclideanLin z)).re /
          ‖z‖ ^ 2 = r := fun z hz ↦ by
      have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hnsq : ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      have hid : (inner ℂ z
          (((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).toEuclideanLin z)).re = r * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
        simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Pi.star_apply, RCLike.star_def]
        rw [show (starRingEnd ℂ) (z.ofLp 0) * ((r : ℂ) * z.ofLp 0) =
              (r : ℂ) * ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 0) by ring,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
          ← hnsq]
      rw [hid, mul_div_cancel_right₀ _ hnorm.ne']
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hval z hz
    · rintro rfl
      have hne : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) ≠ 0 := by
        intro h0
        have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 0 := by simp [h0]
        simp at h1
      exact ⟨EuclideanSpace.single 0 1, hne, hval _ hne⟩
  rw [rayleighMin_def, him, csInf_singleton]

/-- Closed-form Rayleigh infimum `f_λ = 1 + s^2 - 2λ - 2|s|` for the 1D AR(1) chain. -/
theorem symbolInf_ar1 (s lam : ℝ) :
    symbolInf (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam =
      1 + s ^ 2 - 2 * lam - 2 * |s| := by
  rw [symbolInf_def]
  simp_rw [symbolMatrix_ar1, rayleighMin_ofReal_smul_one]
  set m : ℝ := 1 + s ^ 2 - 2 * lam - 2 * |s|
  have hlb : ∀ θ : ℝ, m ≤ 1 + s ^ 2 - 2 * lam - 2 * s * Real.cos θ := fun θ ↦ by
    have hcos : s * Real.cos θ ≤ |s| := by
      calc s * Real.cos θ ≤ |s * Real.cos θ| := le_abs_self _
        _ = |s| * |Real.cos θ| := abs_mul s (Real.cos θ)
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg s)
        _ = |s| := mul_one _
    linarith
  have hbdd : BddBelow ((fun θ : ℝ ↦ 1 + s ^ 2 - 2 * lam - 2 * s * Real.cos θ) ''
      Set.Icc 0 (2 * Real.pi)) :=
    ⟨m, by rintro _ ⟨θ, _, rfl⟩; exact hlb θ⟩
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩⟩ ?_)
  · by_cases hs : 0 ≤ s
    · refine (csInf_le hbdd ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩).trans_eq ?_
      simp [m, abs_of_nonneg hs]
    · have hs_neg : s < 0 := not_le.mp hs
      refine (csInf_le hbdd ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, rfl⟩).trans_eq
        ?_
      simp [m, abs_of_neg hs_neg]
  · rintro _ ⟨θ, _, rfl⟩; exact hlb θ

/-- Positivity equivalence `f_λ > 0 ↔ 2λ < (1 - |s|)^2` for the 1D autoregressive chain. -/
theorem symbolInf_ar1_pos_iff (s lam : ℝ) :
    0 < symbolInf (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam ↔
      2 * lam < (1 - |s|) ^ 2 := by
  rw [symbolInf_ar1]
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  constructor <;> intro h <;> nlinarith

/-- Closed-form asymptotic CGF `φ(λ) = -(1/2) ln((1 + s^2 - 2λ + Δ(s, λ)) / 2)` for the 1D
autoregressive chain whenever `2λ < (1 - |s|)^2`. -/
theorem asymptoticCGF_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam =
      -(1 / 2 : ℝ) * Real.log ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / 2) := by
  obtain ⟨ha, hb⟩ := ar1_a_pos_and_abs_lt hlam
  have hdet : ∀ θ : ℝ,
      (symbolMatrix (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam θ).det.re =
        (1 + s ^ 2 - 2 * lam) - (2 * s) * Real.cos θ := fun θ ↦ by
    rw [symbolMatrix_ar1, Matrix.det_fin_one]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [asymptoticCGF_def]
  simp_rw [hdet]
  rw [integral_log_sub_mul_cos ha hb]
  have hdelta : Real.sqrt ((1 + s ^ 2 - 2 * lam) ^ 2 - (2 * s) ^ 2) = ar1Delta s lam := by
    rw [ar1Delta_def]; congr 2; ring
  rw [hdelta]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

private lemma inv_ofReal_smul_one {r : ℝ} (hr : r ≠ 0) :
    (((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹) =
      ((r⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp [hr]

/-- Closed-form inverse-symbol Fourier matrix `Φ_λ(n)` for the 1D autoregressive chain whenever
`2λ < (1 - |s|)^2`. -/
theorem invSymbolFourier_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) (n : ℤ) :
    invSymbolFourier (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam n =
      ((((ar1Delta s lam)⁻¹ *
          (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ n.natAbs : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  obtain ⟨ha, hb⟩ := ar1_a_pos_and_abs_lt hlam
  have hpos_θ : ∀ θ : ℝ, 0 < (1 + s ^ 2 - 2 * lam) - (2 * s) * Real.cos θ := fun θ ↦ by
    have hcos : (2 * s) * Real.cos θ ≤ |2 * s| := by
      calc (2 * s) * Real.cos θ ≤ |(2 * s) * Real.cos θ| := le_abs_self _
        _ = |2 * s| * |Real.cos θ| := abs_mul _ _
        _ ≤ |2 * s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
        _ = |2 * s| := mul_one _
    linarith
  have hinv_θ : ∀ θ : ℝ,
      (symbolMatrix (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam θ)⁻¹ 0 0 =
        ((((1 + s ^ 2 - 2 * lam) - (2 * s) * Real.cos θ)⁻¹ : ℝ) : ℂ) := fun θ ↦ by
    rw [symbolMatrix_ar1, show 1 + s ^ 2 - 2 * lam - 2 * s * Real.cos θ =
        (1 + s ^ 2 - 2 * lam) - (2 * s) * Real.cos θ by ring,
      inv_ofReal_smul_one (hpos_θ θ).ne']
    simp
  have hint :
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (symbolMatrix (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam θ)⁻¹ 0 0 *
              Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        (((ar1Delta s lam)⁻¹ *
          (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ n.natAbs : ℝ) : ℂ) := by
    simp_rw [hinv_θ]
    rw [integral_inv_sub_mul_cos_mul_cexp ha hb n]
    have hdelta : Real.sqrt ((1 + s ^ 2 - 2 * lam) ^ 2 - (2 * s) ^ 2) = ar1Delta s lam := by
      rw [ar1Delta_def]; congr 2; ring
    rw [hdelta]
    push_cast
    rfl
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simpa [invSymbolFourier_apply] using hint

/-- Closed-form auxiliary matrix `H_λ` for the 1D autoregressive chain whenever
`2λ < (1 - |s|)^2`. -/
theorem techH_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    techH (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam =
      ((((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [techH_def, smul_zero, add_zero, toComplexMatrix_smul_one,
    invSymbolFourier_ar1 hlam 1]
  have hΔ := ar1Delta_pos hlam
  have hsum := add_ar1Delta_pos hlam
  have hΔsq := ar1Delta_sq hlam
  have hscalar :
      1 + s * ((ar1Delta s lam)⁻¹ * (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ 1) =
        (1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) := by
    rw [pow_one]
    field_simp [hΔ.ne', hsum.ne']
    nlinarith [hΔsq]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [← hscalar]
  push_cast
  ring

/-- Closed-form auxiliary matrix `K_λ` for the 1D autoregressive chain whenever
`2λ < (1 - |s|)^2`. -/
theorem techK_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    techK (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam =
      ((((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [techK_def, smul_zero, add_zero, toComplexMatrix_smul_one,
    invSymbolFourier_ar1 hlam 1]
  have hΔ := ar1Delta_pos hlam
  have hsum := add_ar1Delta_pos hlam
  have hΔsq := ar1Delta_sq hlam
  have hscalar :
      1 + (ar1Delta s lam)⁻¹ * (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ 1 * s =
        (1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) := by
    rw [pow_one]
    field_simp [hΔ.ne', hsum.ne']
    nlinarith [hΔsq]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [← hscalar]
  push_cast
  ring

private lemma inv_real_smul_one (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, Matrix.inv_zero, _root_.inv_zero, zero_smul]
  · refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [hc]

/-- Closed-form left limit boundary matrix `L_λ` for the 1D autoregressive chain whenever
`2λ < (1 - |s|)^2`. -/
theorem boundaryLeft_ar1 {s σ₀ lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    boundaryLeft (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0
        lam =
      (((σ₀⁻¹ + (s ^ 2 - 1 - 2 * lam + ar1Delta s lam) / 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hΔ := ar1Delta_pos hlam
  have hsum := add_ar1Delta_pos hlam
  have hΔsq := ar1Delta_sq hlam
  have hH_ne : (1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) ≠ 0 :=
    div_ne_zero hsum.ne' (mul_ne_zero two_ne_zero hΔ.ne')
  rw [boundaryLeft_def, smul_zero, add_zero, toComplexMatrix_smul_one,
    invSymbolFourier_ar1 hlam 0, techH_ar1 hlam, inv_ofReal_smul_one hH_ne]
  have hscalar :
      s ^ 2 - 2 * lam -
          s * ((ar1Delta s lam)⁻¹ * (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ 0) *
            ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam))⁻¹ * s =
        (s ^ 2 - 1 - 2 * lam + ar1Delta s lam) / 2 := by
    rw [pow_zero, mul_one, inv_div]
    field_simp [hΔ.ne', hsum.ne']
    nlinarith [hΔsq]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.sub_apply, toComplexMatrix_apply, Matrix.add_apply, inv_real_smul_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal]
  have hstep :
      σ₀⁻¹ + (s ^ 2 - 2 * lam -
          s * ((ar1Delta s lam)⁻¹ * (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ 0) *
            ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam))⁻¹ * s) =
        σ₀⁻¹ + (s ^ 2 - 1 - 2 * lam + ar1Delta s lam) / 2 := by
    rw [hscalar]
  rw [← hstep]
  push_cast
  ring

/-- Closed-form right limit boundary matrix `R_λ` for the 1D autoregressive chain whenever
`2λ < (1 - |s|)^2`. -/
theorem boundaryRight_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    boundaryRight (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 lam =
      ((((1 - s ^ 2 - 2 * lam + ar1Delta s lam) / 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hΔ := ar1Delta_pos hlam
  have hsum := add_ar1Delta_pos hlam
  have hΔsq := ar1Delta_sq hlam
  have hK_ne : (1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam) ≠ 0 :=
    div_ne_zero hsum.ne' (mul_ne_zero two_ne_zero hΔ.ne')
  rw [boundaryRight_def, smul_zero, add_zero, toComplexMatrix_smul_one,
    invSymbolFourier_ar1 hlam 0, techK_ar1 hlam, inv_ofReal_smul_one hK_ne]
  have hscalar :
      1 - 2 * lam -
          s * ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / (2 * ar1Delta s lam))⁻¹ *
            ((ar1Delta s lam)⁻¹ * (2 * s / (1 + s ^ 2 - 2 * lam + ar1Delta s lam)) ^ 0) * s =
        (1 - s ^ 2 - 2 * lam + ar1Delta s lam) / 2 := by
    rw [pow_zero, mul_one, inv_div]
    field_simp [hΔ.ne', hsum.ne']
    nlinarith [hΔsq]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.sub_apply, toComplexMatrix_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← hscalar]
  push_cast
  ring

/-- Strict positivity `(1 - s^2 - 2λ + Δ(s, λ)) / 2 > 0` of the right limit boundary scalar
whenever `|s| < 1` and `2λ < (1 - |s|)^2`. -/
theorem boundaryRight_ar1_pos {s lam : ℝ} (hs : |s| < 1) (hlam : 2 * lam < (1 - |s|) ^ 2) :
    0 < (1 - s ^ 2 - 2 * lam + ar1Delta s lam) / 2 := by
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  have hle : (1 - |s|) ^ 2 ≤ 1 - s ^ 2 := by nlinarith [abs_nonneg s, abs_lt.mp hs]
  linarith [ar1Delta_pos hlam]

end SymbolAndBoundary

/-! ### 3. Effective Domain Characterization (–) -/

section EffectiveDomainAR1

/-- Upper endpoint `λ_+` of the effective domain for the 1D autoregressive chain: `(1 - |s|)^2 / 2`
when `1 - |s| ≤ σ₀⁻¹`, and `(σ₀⁻¹ - 1 + s^2) / (2 * (1 - σ₀))` when `σ₀⁻¹ < 1 - |s|`. -/
def ar1UpperBound (s σ₀ : ℝ) : ℝ :=
  if 1 - |s| ≤ σ₀⁻¹ then (1 - |s|) ^ 2 / 2 else (σ₀⁻¹ - 1 + s ^ 2) / (2 * (1 - σ₀))

/-- Definitional expansion of `ar1UpperBound`. -/
theorem ar1UpperBound_def (s σ₀ : ℝ) :
    ar1UpperBound s σ₀ =
      if 1 - |s| ≤ σ₀⁻¹ then (1 - |s|) ^ 2 / 2 else (σ₀⁻¹ - 1 + s ^ 2) / (2 * (1 - σ₀)) := by
  rfl

private lemma ar1UpperBound_nonsteep_eq {s σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hcase : σ₀⁻¹ < 1 - |s|) :
    ar1UpperBound s σ₀ = σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (2 * (1 - σ₀⁻¹)) := by
  rw [ar1UpperBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hcase))]
  have hα_lt : σ₀⁻¹ < 1 := lt_of_lt_of_le hcase (by linarith [abs_nonneg s])
  have h1_α : 1 - σ₀⁻¹ ≠ 0 := (sub_pos.mpr hα_lt).ne'
  have h1_σ : 1 - σ₀ ≠ 0 := by
    intro h0
    have : σ₀ = 1 := by linarith
    rw [this, inv_one] at hα_lt
    exact lt_irrefl _ hα_lt
  have hsub : 1 - σ₀⁻¹ = -(1 - σ₀) / σ₀ := by field_simp [hσ₀.ne']; ring
  rw [hsub]
  field_simp [hσ₀.ne', h1_σ]
  ring

private lemma ar1_discriminant_diff_sq (s σ₀ lam : ℝ) :
    ((1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2) - (2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹) ^ 2 =
      4 * (σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) - (1 - σ₀⁻¹) * (2 * lam)) := by
  ring

private lemma ar1_two_mul_upperBound_nonsteep_lt {s σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hcase : σ₀⁻¹ < 1 - |s|) :
    2 * ar1UpperBound s σ₀ < (1 - |s|) ^ 2 := by
  rw [ar1UpperBound_nonsteep_eq hσ₀ hcase]
  have hα_lt : σ₀⁻¹ < 1 := lt_of_lt_of_le hcase (by linarith [abs_nonneg s])
  have h1_α : 0 < 1 - σ₀⁻¹ := sub_pos.mpr hα_lt
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  have hgap : 0 < (1 - |s|) ^ 2 * (1 - σ₀⁻¹) - σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) := by
    have hid : (1 - |s|) ^ 2 * (1 - σ₀⁻¹) - σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) =
        (1 - |s| - σ₀⁻¹) ^ 2 := by nlinarith
    rw [hid]
    exact sq_pos_of_pos (sub_pos.mpr hcase)
  have hmul : 2 * (σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (2 * (1 - σ₀⁻¹))) =
      σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (1 - σ₀⁻¹) := by
    set r : ℝ := σ₀⁻¹
    field_simp [h1_α.ne']
  rw [hmul, div_lt_iff₀ h1_α]
  linarith

private lemma two_mul_ar1UpperBound_le {s σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    2 * ar1UpperBound s σ₀ ≤ (1 - |s|) ^ 2 := by
  by_cases hcase : 1 - |s| ≤ σ₀⁻¹
  · rw [ar1UpperBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)]; linarith
  · exact (ar1_two_mul_upperBound_nonsteep_lt hσ₀ (not_le.mp hcase)).le

/-- Strict positivity `0 < ar1UpperBound s σ₀` for `|s| < 1` and `0 < σ₀`. -/
theorem ar1UpperBound_pos {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    0 < ar1UpperBound s σ₀ := by
  by_cases hcase : 1 - |s| ≤ σ₀⁻¹
  · rw [ar1UpperBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hs)) two_pos
  · have hlt : σ₀⁻¹ < 1 - |s| := not_le.mp hcase
    rw [ar1UpperBound_nonsteep_eq hσ₀ hlt]
    have hα_pos : 0 < σ₀⁻¹ := inv_pos.mpr hσ₀
    have h1_α : 0 < 1 - σ₀⁻¹ := sub_pos.mpr (lt_of_lt_of_le hlt (by linarith [abs_nonneg s]))
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    have hnum : 0 < 1 - s ^ 2 - σ₀⁻¹ := by
      have h1_abs : 1 - |s| ≤ 1 - s ^ 2 := by nlinarith [abs_nonneg s, abs_lt.mp hs]
      linarith
    exact div_pos (mul_pos hα_pos hnum) (mul_pos two_pos h1_α)

/-- Exact membership characterization of the effective domain `Λ` for the 1D autoregressive chain:
`λ ∈ Λ ↔ λ < ar1UpperBound s σ₀`. -/
theorem mem_effectiveDomainSet_ar1_iff {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (lam : ℝ) :
    lam ∈ effectiveDomainSet (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 ↔
      lam < ar1UpperBound s σ₀ := by
  rw [mem_effectiveDomainSet_iff, symbolInf_ar1_pos_iff]
  constructor
  · rintro ⟨hlam, hL, _⟩
    rw [boundaryLeft_ar1 hlam, posDef_complex_ofReal_smul_one_iff] at hL
    have hL' : 2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹ < ar1Delta s lam := by linarith
    by_cases hcase : 1 - |s| ≤ σ₀⁻¹
    · rw [ar1UpperBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)]; linarith
    · have hlt : σ₀⁻¹ < 1 - |s| := not_le.mp hcase
      rw [ar1UpperBound_nonsteep_eq hσ₀ hlt]
      have hα_lt : σ₀⁻¹ < 1 := lt_of_lt_of_le hlt (by linarith [abs_nonneg s])
      have h1_α : 0 < 1 - σ₀⁻¹ := sub_pos.mpr hα_lt
      by_contra hnot
      have hge : σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (2 * (1 - σ₀⁻¹)) ≤ lam := not_lt.mp hnot
      have h2lam : σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (1 - σ₀⁻¹) ≤ 2 * lam := by
        have hdiv : σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (1 - σ₀⁻¹) =
            2 * (σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (2 * (1 - σ₀⁻¹))) := by
          set r : ℝ := σ₀⁻¹
          field_simp [h1_α.ne']
        linarith
      have hmul : σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) ≤ (1 - σ₀⁻¹) * (2 * lam) :=
        (div_le_iff₀' h1_α).mp h2lam
      have hL_pos : 0 < 2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹ := by
        have hnum : σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) + (1 - σ₀⁻¹) * (1 - s ^ 2 - 2 * σ₀⁻¹) =
            (1 - σ₀⁻¹) ^ 2 - s ^ 2 := by ring
        have hdiff_sq : s ^ 2 < (1 - σ₀⁻¹) ^ 2 := by
          have : |s| < 1 - σ₀⁻¹ := by linarith
          nlinarith [sq_abs s, abs_nonneg s]
        have hlin : (1 - σ₀⁻¹) * (2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹) ≥ (1 - σ₀⁻¹) ^ 2 - s ^ 2 := by
          linarith
        nlinarith
      have hsq_lt : (2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹) ^ 2 < ar1Delta s lam ^ 2 :=
        sq_lt_sq' (by linarith [ar1Delta_pos hlam]) hL'
      rw [ar1Delta_sq hlam] at hsq_lt
      have hdiff_id := ar1_discriminant_diff_sq s σ₀ lam
      linarith
  · intro hlam_lt
    have hlam : 2 * lam < (1 - |s|) ^ 2 :=
      lt_of_lt_of_le (by linarith : 2 * lam < 2 * ar1UpperBound s σ₀)
        (two_mul_ar1UpperBound_le hσ₀)
    refine ⟨hlam, ?_, ?_⟩
    · rw [boundaryLeft_ar1 hlam, posDef_complex_ofReal_smul_one_iff]
      have hΔ_pos := ar1Delta_pos hlam
      have hL_lt : 2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹ < ar1Delta s lam := by
        by_cases hcase : 1 - |s| ≤ σ₀⁻¹
        · have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
          have h1 : (1 - |s|) ^ 2 + 1 - s ^ 2 - 2 * σ₀⁻¹ ≤ 0 := by nlinarith
          linarith
        · have hlt : σ₀⁻¹ < 1 - |s| := not_le.mp hcase
          rw [ar1UpperBound_nonsteep_eq hσ₀ hlt] at hlam_lt
          have hα_lt : σ₀⁻¹ < 1 := lt_of_lt_of_le hlt (by linarith [abs_nonneg s])
          have h1_α : 0 < 1 - σ₀⁻¹ := sub_pos.mpr hα_lt
          have hmul : (1 - σ₀⁻¹) * (2 * lam) < σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) := by
            rw [← lt_div_iff₀' h1_α]
            have hdiv : 2 * (σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (2 * (1 - σ₀⁻¹))) =
                σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (1 - σ₀⁻¹) := by
              set r : ℝ := σ₀⁻¹
              field_simp [h1_α.ne']
            linarith
          have hsq_gt : (2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹) ^ 2 < ar1Delta s lam ^ 2 := by
            rw [ar1Delta_sq hlam]
            have hdiff_id := ar1_discriminant_diff_sq s σ₀ lam
            linarith
          rcases le_or_gt (2 * lam + 1 - s ^ 2 - 2 * σ₀⁻¹) 0 with hle0 | hgt0
          · exact hle0.trans_lt hΔ_pos
          · exact lt_of_pow_lt_pow_left₀ 2 hΔ_pos.le hsq_gt
      linarith
    · rw [boundaryRight_ar1 hlam, posDef_complex_ofReal_smul_one_iff]
      exact boundaryRight_ar1_pos hs hlam

/-- Lower endpoint `λ_- = -∞` (`⊥ : EReal`) for the 1D autoregressive chain. -/
theorem lambdaMinus_ar1 {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 = ⊥ := by
  rw [lambdaMinus_def]
  refine le_antisymm ?_ bot_le
  by_contra hnot
  have hgt : ⊥ < sInf (((↑) : ℝ → EReal) '' effectiveDomainSet
      (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0) :=
    bot_lt_iff_ne_bot.mpr (fun h ↦ hnot (h ▸ le_rfl))
  obtain ⟨M, _, hM⟩ := EReal.exists_between_coe_real hgt
  let t : ℝ := min (M - 1) (ar1UpperBound s σ₀ - 1)
  have ht_mem : t ∈ effectiveDomainSet (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
      ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 := by
    rw [mem_effectiveDomainSet_ar1_iff hs hσ₀]
    exact (min_le_right _ _).trans_lt (sub_one_lt _)
  have hle : sInf (((↑) : ℝ → EReal) '' effectiveDomainSet
      (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0) ≤ (t : EReal) :=
    sInf_le ⟨t, ht_mem, rfl⟩
  have hlt : (t : EReal) < (M : EReal) :=
    EReal.coe_lt_coe_iff.mpr ((min_le_left _ _).trans_lt (sub_one_lt _))
  exact absurd (hle.trans_lt hlt) (not_lt_of_ge hM.le)

/-- Upper endpoint `λ_+ = ar1UpperBound s σ₀` for the 1D autoregressive chain. -/
theorem lambdaPlus_ar1 {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 =
      ((ar1UpperBound s σ₀ : ℝ) : EReal) := by
  rw [lambdaPlus_def]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    rw [mem_effectiveDomainSet_ar1_iff hs hσ₀] at hlam
    exact EReal.coe_le_coe_iff.mpr hlam.le
  · by_contra hnot
    obtain ⟨t, ht_sup, ht_ub⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    have ht_mem : t ∈ effectiveDomainSet (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 := by
      rw [mem_effectiveDomainSet_ar1_iff hs hσ₀]
      exact EReal.coe_lt_coe_iff.mp ht_ub
    have hle : (t : EReal) ≤ sSup (((↑) : ℝ → EReal) '' effectiveDomainSet
        (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0) :=
      le_sSup ⟨t, ht_mem, rfl⟩
    exact absurd hle (not_le_of_gt ht_sup)

/-- Open effective domain characterization `(λ_-, λ_+) = (-∞, ar1UpperBound s σ₀)`. -/
theorem mem_openEffectiveDomain_ar1_iff {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (lam : ℝ) :
    lam ∈ openEffectiveDomain (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 ↔
      lam < ar1UpperBound s σ₀ := by
  rw [mem_openEffectiveDomain_iff, lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀]
  simp [EReal.bot_lt_coe, EReal.coe_lt_coe_iff]

end EffectiveDomainAR1

/-! ### 4. Derivative, Steepness Dichotomy, Rate Function, and LDP -/

section RateFunctionAndLDP

/-- Derivative `φ'(λ) = Δ(s, λ)⁻¹` of the asymptotic CGF on `2λ < (1 - |s|)^2`. -/
theorem deriv_asymptoticCGF_ar1 {s lam : ℝ} (hlam : 2 * lam < (1 - |s|) ^ 2) :
    deriv (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) lam =
      (ar1Delta s lam)⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ (1 + s ^ 2 - 2 * t) ^ 2 - 4 * s ^ 2
  let h : ℝ → ℝ := fun t ↦ (1 + s ^ 2 - 2 * t + Real.sqrt (g t)) / 2
  let φ₀ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (h t)
  have hopen : IsOpen {t : ℝ | 2 * t < (1 - |s|) ^ 2} :=
    isOpen_Iio.preimage (continuous_const.mul continuous_id)
  have hev : asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 =ᶠ[𝓝 lam] φ₀ := by
    filter_upwards [hopen.mem_nhds hlam] with t ht; exact asymptoticCGF_ar1 ht
  have ha_deriv : HasDerivAt (fun t : ℝ ↦ 1 + s ^ 2 - 2 * t) (-2) lam := by
    simpa using (hasDerivAt_const lam (1 + s ^ 2)).fun_sub ((hasDerivAt_id lam).const_mul 2)
  have hg_deriv : HasDerivAt g (2 * (1 + s ^ 2 - 2 * lam) * (-2)) lam := by
    simpa [g, mul_assoc] using (ha_deriv.pow 2).sub_const (4 * s ^ 2)
  have hh_deriv : HasDerivAt h
      ((-2 + (2 * (1 + s ^ 2 - 2 * lam) * (-2)) / (2 * Real.sqrt (g lam))) / 2) lam :=
    (ha_deriv.add (hg_deriv.sqrt (ar1Delta_sq_pos hlam).ne')).div_const 2
  have hΔ : Real.sqrt (g lam) = ar1Delta s lam := by rw [ar1Delta_def]
  have hΔ_pos := ar1Delta_pos hlam
  have hsum_pos := add_ar1Delta_pos hlam
  have hh_pos : 0 < h lam := by dsimp [h]; rw [hΔ]; linarith
  have hval : -(1 / 2 : ℝ) *
      (((-2 + (2 * (1 + s ^ 2 - 2 * lam) * (-2)) / (2 * Real.sqrt (g lam))) / 2) / h lam) =
      (ar1Delta s lam)⁻¹ := by
    dsimp [h]; rw [hΔ]; field_simp [hΔ_pos.ne', hsum_pos.ne']; ring
  exact ((hval ▸ ((hh_deriv.log hh_pos.ne').const_mul (-(1 / 2 : ℝ)))).congr_of_eventuallyEq
    hev).deriv

/-- Left endpoint slope `d_- = 0` (`slopeMinus = 0`) for the 1D autoregressive chain. -/
theorem slopeMinus_ar1 {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    slopeMinus
        (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) = 0 := by
  rw [slopeMinus_def, lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀]
  set infVal := sInf (((↑) : ℝ → EReal) '' (deriv (asymptoticCGF
    (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) ''
      {t : ℝ | (⊥ : EReal) < (t : EReal) ∧
        (t : EReal) < ((ar1UpperBound s σ₀ : ℝ) : EReal)}))
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra hnot
    obtain ⟨ε, h0ε, hε_lt⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    have hε_pos : 0 < ε := EReal.coe_pos.mp h0ε
    let lam : ℝ := min (-1) (-(ε⁻¹ + 2 * |s| + 1) / 2)
    have hlam_neg : lam < 0 := (min_le_left _ _).trans_lt (by norm_num)
    have hlam_mem : (⊥ : EReal) < (lam : EReal) ∧
        (lam : EReal) < ((ar1UpperBound s σ₀ : ℝ) : EReal) :=
      ⟨EReal.bot_lt_coe lam, EReal.coe_lt_coe_iff.mpr (hlam_neg.trans (ar1UpperBound_pos hs hσ₀))⟩
    have hlam_2 : 2 * lam < (1 - |s|) ^ 2 :=
      lt_of_lt_of_le (by linarith [hlam_neg.trans (ar1UpperBound_pos hs hσ₀)])
        (two_mul_ar1UpperBound_le hσ₀)
    have ha_ge : ε⁻¹ + 2 * |s| + 1 ≤ 1 + s ^ 2 - 2 * lam := by
      have hle : lam ≤ -(ε⁻¹ + 2 * |s| + 1) / 2 := min_le_right _ _
      nlinarith [sq_nonneg s]
    have hΔ_gt : ε⁻¹ < ar1Delta s lam := by
      have h1 : ε⁻¹ < 1 + s ^ 2 - 2 * lam - 2 * |s| := by linarith
      have h2 : ε⁻¹ < 1 + s ^ 2 - 2 * lam + 2 * |s| := by linarith [abs_nonneg s]
      have hsq : (ε⁻¹) ^ 2 < (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2 := by
        rw [show (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2 =
            (1 + s ^ 2 - 2 * lam - 2 * |s|) * (1 + s ^ 2 - 2 * lam + 2 * |s|) by
          nlinarith [sq_abs s]]
        nlinarith [inv_pos.mpr hε_pos]
      rw [← ar1Delta_sq hlam_2] at hsq
      exact lt_of_pow_lt_pow_left₀ 2 (ar1Delta_pos hlam_2).le hsq
    have hinv_lt : (ar1Delta s lam)⁻¹ < ε := (inv_lt_comm₀ (ar1Delta_pos hlam_2) hε_pos).mpr hΔ_gt
    have hle_sInf : infVal ≤ (((ar1Delta s lam)⁻¹ : ℝ) : EReal) :=
      sInf_le ⟨(ar1Delta s lam)⁻¹, ⟨lam, hlam_mem, deriv_asymptoticCGF_ar1 hlam_2⟩, rfl⟩
    exact absurd (hle_sInf.trans_lt (EReal.coe_lt_coe_iff.mpr hinv_lt)) (not_lt_of_ge hε_lt.le)
  · rintro _ ⟨v, ⟨lam, hlam, rfl⟩, rfl⟩
    have hlam' : lam < ar1UpperBound s σ₀ := EReal.coe_lt_coe_iff.mp hlam.2
    have hlam_2 : 2 * lam < (1 - |s|) ^ 2 :=
      lt_of_lt_of_le (by linarith) (two_mul_ar1UpperBound_le hσ₀)
    rw [deriv_asymptoticCGF_ar1 hlam_2, EReal.coe_nonneg]
    exact inv_nonneg.mpr (ar1Delta_pos hlam_2).le

/-- Steep regime (`1 - |s| ≤ σ₀⁻¹`): `d_+ = +∞` (`slopePlus = ⊤`). -/
theorem slopePlus_ar1_steep {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (hcase : 1 - |s| ≤ σ₀⁻¹) :
    slopePlus
        (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) = ⊤ := by
  rw [slopePlus_def, lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀,
    ar1UpperBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)]
  set supVal := sSup (((↑) : ℝ → EReal) '' (deriv (asymptoticCGF
    (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) ''
      {t : ℝ | (⊥ : EReal) < (t : EReal) ∧ (t : EReal) < (((1 - |s|) ^ 2 / 2 : ℝ) : EReal)}))
  refine eq_top_iff.mpr ?_
  by_contra hnot
  have hM_ex : ∃ M : ℝ, supVal < (M : EReal) := by
    cases hval : supVal using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => exact absurd (top_le_iff.mpr hval) hnot
    | coe a => exact ⟨a + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one a)⟩
  obtain ⟨M, hM⟩ := hM_ex
  let δ : ℝ := min (1 / 2 : ℝ) (1 / (8 * (|M| + 1) ^ 2 * (1 + 2 * |s|)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_ub : δ ≤ 1 / (8 * (|M| + 1) ^ 2 * (1 + 2 * |s|)) := min_le_right _ _
  let lam : ℝ := (1 - |s|) ^ 2 / 2 - δ
  have hlam_lt : lam < (1 - |s|) ^ 2 / 2 := sub_lt_self _ hδ_pos
  have hlam_2 : 2 * lam < (1 - |s|) ^ 2 := by linarith
  have hΔ_sq_lt : ar1Delta s lam ^ 2 < ((|M| + 1)⁻¹) ^ 2 := by
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    have ha_sub : 1 + s ^ 2 - 2 * lam - 2 * |s| = 2 * δ := by dsimp [lam]; nlinarith
    have ha_add : 1 + s ^ 2 - 2 * lam + 2 * |s| ≤ 2 * (1 + 2 * |s|) := by dsimp [lam]; nlinarith
    rw [ar1Delta_sq hlam_2, show (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2 =
        (1 + s ^ 2 - 2 * lam - 2 * |s|) * (1 + s ^ 2 - 2 * lam + 2 * |s|) by nlinarith, ha_sub]
    have hp1 : 2 * δ * (1 + s ^ 2 - 2 * lam + 2 * |s|) ≤ 4 * δ * (1 + 2 * |s|) := by
      nlinarith [mul_le_mul_of_nonneg_left ha_add (by positivity : 0 ≤ 2 * δ)]
    have hp2 : 4 * δ * (1 + 2 * |s|) ≤ 1 / (2 * (|M| + 1) ^ 2) := by
      have hp : 0 < 8 * (|M| + 1) ^ 2 * (1 + 2 * |s|) := by positivity
      calc 4 * δ * (1 + 2 * |s|)
          ≤ 4 * (1 / (8 * (|M| + 1) ^ 2 * (1 + 2 * |s|))) * (1 + 2 * |s|) := by gcongr
        _ = 1 / (2 * (|M| + 1) ^ 2) := by
          field_simp [show (1 + 2 * |s|) ≠ 0 by positivity]; ring
    have hp3 : 1 / (2 * (|M| + 1) ^ 2) < ((|M| + 1)⁻¹) ^ 2 := by
      rw [inv_pow, one_div]
      have hpos2 : 0 < (|M| + 1) ^ 2 := by positivity
      exact inv_strictAnti₀ hpos2 (by linarith)
    exact hp1.trans_lt (hp2.trans_lt hp3)
  have hΔ_pos := ar1Delta_pos hlam_2
  have hΔ_lt : ar1Delta s lam < (|M| + 1)⁻¹ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hΔ_sq_lt
  have hinv_gt : M < (ar1Delta s lam)⁻¹ := by
    have h1 := (lt_inv_comm₀ hΔ_pos (by linarith [abs_nonneg M])).mp hΔ_lt
    linarith [le_abs_self M]
  have hle_sup : ((ar1Delta s lam)⁻¹ : EReal) ≤ supVal :=
    le_sSup ⟨(ar1Delta s lam)⁻¹, ⟨lam, ⟨EReal.bot_lt_coe lam, EReal.coe_lt_coe_iff.mpr hlam_lt⟩,
      deriv_asymptoticCGF_ar1 hlam_2⟩, rfl⟩
  exact absurd ((EReal.coe_lt_coe_iff.mpr hinv_gt).trans_le hle_sup) (not_lt_of_ge hM.le)

/-- Non-steep regime (`σ₀⁻¹ < 1 - |s|`): `d_+ = Δ(s, λ_+)⁻¹ < +∞`. -/
theorem slopePlus_ar1_nonsteep {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀)
    (hcase : σ₀⁻¹ < 1 - |s|) :
    slopePlus
        (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) =
      (((ar1Delta s (ar1UpperBound s σ₀))⁻¹ : ℝ) : EReal) := by
  set u := ar1UpperBound s σ₀
  have hu_2 : 2 * u < (1 - |s|) ^ 2 := ar1_two_mul_upperBound_nonsteep_lt hσ₀ hcase
  have hΔu_pos : 0 < ar1Delta s u := ar1Delta_pos hu_2
  rw [slopePlus_def, lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨v, ⟨lam, hlam, rfl⟩, rfl⟩
    have hlam_lt : lam < u := EReal.coe_lt_coe_iff.mp hlam.2
    have hlam_2 : 2 * lam < (1 - |s|) ^ 2 := lt_trans (by linarith) hu_2
    rw [deriv_asymptoticCGF_ar1 hlam_2, EReal.coe_le_coe_iff,
      inv_le_inv₀ (ar1Delta_pos hlam_2) hΔu_pos, ar1Delta_def, ar1Delta_def]
    refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ _)
    have hau : 0 < 1 + s ^ 2 - 2 * u := (ar1_a_pos_and_abs_lt hu_2).1
    nlinarith
  · have hcont : ContinuousAt (fun lam : ℝ ↦ (ar1Delta s lam)⁻¹) u := by
      have hsq : ContinuousAt (fun lam : ℝ ↦ (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2) u := by
        fun_prop
      have hΔ : ContinuousAt (fun lam ↦ ar1Delta s lam) u := by
        simpa [ar1Delta_def] using hsq.sqrt
      exact hΔ.inv₀ hΔu_pos.ne'
    have htend : Tendsto (fun lam : ℝ ↦ (((ar1Delta s lam)⁻¹ : ℝ) : EReal)) (𝓝[<] u)
        (𝓝 (((ar1Delta s u)⁻¹ : ℝ) : EReal)) :=
      (EReal.tendsto_coe.mpr hcont.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (ar1UpperBound_pos hs hσ₀)] with lam hlam
    have hlam_2 : 2 * lam < (1 - |s|) ^ 2 := lt_trans (by linarith [hlam.2]) hu_2
    exact le_sSup ⟨(ar1Delta s lam)⁻¹, ⟨lam, ⟨EReal.bot_lt_coe lam,
      EReal.coe_lt_coe_iff.mpr hlam.2⟩, deriv_asymptoticCGF_ar1 hlam_2⟩, rfl⟩

/-- Explicit closed form of `φ(λ_+)` in the non-steep regime `σ₀⁻¹ < 1 - |s|`:
`φ(λ_+) = -(1/2) ln(1 - σ₀⁻¹)`. -/
theorem asymptoticCGF_ar1_upperBound {s σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hcase : σ₀⁻¹ < 1 - |s|) :
    asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 (ar1UpperBound s σ₀) =
      -(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹) := by
  set u := ar1UpperBound s σ₀
  have hu_2 : 2 * u < (1 - |s|) ^ 2 := ar1_two_mul_upperBound_nonsteep_lt hσ₀ hcase
  rw [asymptoticCGF_ar1 hu_2]
  have hα_lt : σ₀⁻¹ < 1 := lt_of_lt_of_le hcase (by linarith [abs_nonneg s])
  have h1_α : 0 < 1 - σ₀⁻¹ := sub_pos.mpr hα_lt
  have hu_eq : 2 * u = σ₀⁻¹ * (1 - s ^ 2 - σ₀⁻¹) / (1 - σ₀⁻¹) := by
    rw [show u = ar1UpperBound s σ₀ from rfl, ar1UpperBound_nonsteep_eq hσ₀ hcase]
    set r : ℝ := σ₀⁻¹; field_simp [h1_α.ne']
  set r : ℝ := σ₀⁻¹
  have hL_eq : 2 * u + 1 - s ^ 2 - 2 * r = ((1 - r) ^ 2 - s ^ 2) / (1 - r) := by
    rw [hu_eq]; field_simp [h1_α.ne']; ring
  have hL_pos : 0 < 2 * u + 1 - s ^ 2 - 2 * r := by
    rw [hL_eq]; refine div_pos ?_ h1_α
    have hlt_s : |s| < 1 - r := by linarith
    nlinarith [sq_abs s, abs_nonneg s]
  have hΔ_sq_eq : ar1Delta s u ^ 2 = (2 * u + 1 - s ^ 2 - 2 * r) ^ 2 := by
    rw [ar1Delta_sq hu_2]
    have hdiff := ar1_discriminant_diff_sq s σ₀ u
    have hzero : r * (1 - s ^ 2 - r) - (1 - r) * (2 * u) = 0 := by
      rw [hu_eq]; field_simp [h1_α.ne']; ring
    linarith
  have hΔ_eq : ar1Delta s u = 2 * u + 1 - s ^ 2 - 2 * r :=
    (sq_eq_sq₀ (ar1Delta_pos hu_2).le hL_pos.le).mp hΔ_sq_eq
  rw [show (1 + s ^ 2 - 2 * u + ar1Delta s u) / 2 = 1 - r by rw [hΔ_eq]; ring]

/-- Right endpoint limit `φ_+` in the non-steep regime `σ₀⁻¹ < 1 - |s|`. -/
theorem cgfPlus_ar1_nonsteep {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (hcase : σ₀⁻¹ < 1 - |s|) :
    cgfPlus
        (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) =
      ((-(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹) : ℝ) : EReal) := by
  set u := ar1UpperBound s σ₀
  have ht := tendsto_cgfPlus_asymptoticCGF (V := (0 : Matrix (Fin 1) (Fin 1) ℝ))
    ((isStableDrift_smul_one_iff s).mpr hs) ((posDef_smul_one_iff σ₀).mpr hσ₀)
    isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one
  have hu_2 : 2 * u < (1 - |s|) ^ 2 := ar1_two_mul_upperBound_nonsteep_lt hσ₀ hcase
  have hcomap : Filter.comap ((↑) : ℝ → EReal)
      (𝓝[Set.Ioo (⊥ : EReal) (u : EReal)] (u : EReal)) = 𝓝[<] u := by
    have heq : 𝓝[Set.Ioo (⊥ : EReal) (u : EReal)] (u : EReal) = 𝓝[<] (u : EReal) := by
      rw [show Set.Ioo (⊥ : EReal) (u : EReal) = Set.Iio (u : EReal) ∩ Set.Ioi ⊥ by
        ext x; simp [and_comm]]
      exact nhdsWithin_inter_of_mem'
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (EReal.bot_lt_coe u)))
    rw [heq, nhdsWithin, EReal.nhds_coe, Filter.comap_inf,
      Filter.comap_map EReal.coe_injective, Filter.comap_principal,
      show ((↑) : ℝ → EReal) ⁻¹' Set.Iio (u : EReal) = Set.Iio u by ext x; simp, ← nhdsWithin]
  rw [lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀] at ht
  rw [hcomap] at ht
  have hcont : ContinuousAt
      (fun lam : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / 2)) u := by
    have hsq : ContinuousAt (fun lam : ℝ ↦ (1 + s ^ 2 - 2 * lam) ^ 2 - 4 * s ^ 2) u := by fun_prop
    have hΔc : ContinuousAt (fun lam : ℝ ↦ ar1Delta s lam) u := by
      simpa only [ar1Delta_def] using hsq.sqrt
    exact continuousAt_const.mul
      ((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add hΔc).div_const
        2).log (div_ne_zero (add_ar1Delta_pos hu_2).ne' two_ne_zero))
  have ht2 : Tendsto (fun lam : ℝ ↦
      (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam : EReal))
      (𝓝[<] u)
      (𝓝 ((asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        ((2 : ℝ) • 1) 0 u : ℝ) : EReal)) := by
    have hopen : IsOpen {lam : ℝ | 2 * lam < (1 - |s|) ^ 2} :=
      isOpen_Iio.preimage (continuous_const.mul continuous_id)
    refine EReal.tendsto_coe.mpr (by
      rw [asymptoticCGF_ar1 hu_2]
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hu_2)] with lam hlam
      exact (asymptoticCGF_ar1 hlam).symm)
  rw [lambdaMinus_ar1 hs hσ₀, lambdaPlus_ar1 hs hσ₀, tendsto_nhds_unique ht ht2,
    asymptoticCGF_ar1_upperBound hσ₀ hcase]

/-- Real-valued steep rate formula `J(w)` for `w > 0` in the 1D AR(1) chain. -/
def ar1RateJReal (s w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + s ^ 2) * w - (1 / 2 : ℝ) * Real.log (2 * w) -
    (1 / 2 : ℝ) * Real.sqrt (1 + (2 * s * w) ^ 2) +
    (1 / 2 : ℝ) * Real.log (1 + Real.sqrt (1 + (2 * s * w) ^ 2))

/-- Definitional expansion of `ar1RateJReal`. -/
theorem ar1RateJReal_def (s w : ℝ) :
    ar1RateJReal s w =
      (1 / 2 : ℝ) * (1 + s ^ 2) * w - (1 / 2 : ℝ) * Real.log (2 * w) -
        (1 / 2 : ℝ) * Real.sqrt (1 + (2 * s * w) ^ 2) +
        (1 / 2 : ℝ) * Real.log (1 + Real.sqrt (1 + (2 * s * w) ^ 2)) := by rfl

/-- Extended-nonnegative steep rate formula `J(w)` equal to `+∞` for `w ≤ 0` and
`ENNReal.ofReal (ar1RateJReal s w)` for `w > 0`. -/
def ar1RateJ (s w : ℝ) : ℝ≥0∞ :=
  if w ≤ 0 then ⊤ else ENNReal.ofReal (ar1RateJReal s w)

/-- Definitional expansion of `ar1RateJ`. -/
theorem ar1RateJ_def (s w : ℝ) :
    ar1RateJ s w = if w ≤ 0 then ⊤ else ENNReal.ofReal (ar1RateJReal s w) := by rfl

/-- Value of `ar1RateJ` for nonpositive `w`. -/
@[simp]
theorem ar1RateJ_of_nonpos {s w : ℝ} (hw : w ≤ 0) : ar1RateJ s w = ⊤ := by
  rw [ar1RateJ_def, ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]

/-- Value of `ar1RateJ` for positive `w`. -/
@[simp]
theorem ar1RateJ_of_pos {s w : ℝ} (hw : 0 < w) :
    ar1RateJ s w = ENNReal.ofReal (ar1RateJReal s w) := by
  rw [ar1RateJ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hw))]

/-- Explicit rate function `I(w)` for the 1D AR(1) chain: equals `J(w)` when `1 - |s| ≤ σ₀⁻¹` or
`w < d_+`, and equals `w λ_+ - φ_+` with `φ_+ = -(1/2) ln(1 - σ₀⁻¹)` when `σ₀⁻¹ < 1 - |s|` and
`w ≥ d_+`. -/
def ar1Rate (s σ₀ w : ℝ) : ℝ≥0∞ :=
  if 1 - |s| ≤ σ₀⁻¹ then ar1RateJ s w
  else
    let u := ar1UpperBound s σ₀
    let dPlus := (ar1Delta s u)⁻¹
    if w < dPlus then ar1RateJ s w
    else ENNReal.ofReal (w * u - (-(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹)))

/-- Definitional expansion of `ar1Rate`. -/
theorem ar1Rate_def (s σ₀ w : ℝ) :
    ar1Rate s σ₀ w =
      if 1 - |s| ≤ σ₀⁻¹ then ar1RateJ s w
      else
        let u := ar1UpperBound s σ₀
        let dPlus := (ar1Delta s u)⁻¹
        if w < dPlus then ar1RateJ s w
        else ENNReal.ofReal (w * u - (-(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹))) := by rfl

/-- Simplification of `ar1Rate` in the steep regime `1 - |s| ≤ σ₀⁻¹`. -/
theorem ar1Rate_steep {s σ₀ w : ℝ} (hcase : 1 - |s| ≤ σ₀⁻¹) :
    ar1Rate s σ₀ w = ar1RateJ s w := by
  rw [ar1Rate_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase h)]

/-- Simplification of `ar1Rate` in the non-steep regime below `d_+`. -/
theorem ar1Rate_nonsteep_lt {s σ₀ w : ℝ} (hcase : σ₀⁻¹ < 1 - |s|)
    (hw : w < (ar1Delta s (ar1UpperBound s σ₀))⁻¹) :
    ar1Rate s σ₀ w = ar1RateJ s w := by
  rw [ar1Rate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hcase)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]

/-- Simplification of `ar1Rate` in the non-steep affine-stretch regime `w ≥ d_+`. -/
theorem ar1Rate_nonsteep_ge {s σ₀ w : ℝ} (hcase : σ₀⁻¹ < 1 - |s|)
    (hw : (ar1Delta s (ar1UpperBound s σ₀))⁻¹ ≤ w) :
    ar1Rate s σ₀ w =
      ENNReal.ofReal (w * ar1UpperBound s σ₀ - (-(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹))) := by
  rw [ar1Rate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hcase)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hw))]

private lemma ar1_legendre_eval_eq {s η w : ℝ} (hη : 2 * η < (1 - |s|) ^ 2)
    (hw : 0 < w) (hderiv : w = (ar1Delta s η)⁻¹) :
    w * η - asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 η =
      ar1RateJReal s w := by
  have hΔ_pos := ar1Delta_pos hη
  have hΔ_eq : ar1Delta s η = w⁻¹ := by
    rw [hderiv, inv_inv]
  have ha_pos : 0 < 1 + s ^ 2 - 2 * η := (ar1_a_pos_and_abs_lt hη).1
  have ha_sq : (1 + s ^ 2 - 2 * η) ^ 2 = (Real.sqrt (1 + (2 * s * w) ^ 2) / w) ^ 2 := by
    have h1 : (1 + s ^ 2 - 2 * η) ^ 2 = ar1Delta s η ^ 2 + 4 * s ^ 2 := by
      linarith [ar1Delta_sq hη]
    rw [h1, hΔ_eq, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hw.ne']
    ring
  have ha_eq : 1 + s ^ 2 - 2 * η = Real.sqrt (1 + (2 * s * w) ^ 2) / w :=
    (sq_eq_sq₀ ha_pos.le (by positivity)).mp ha_sq
  have hη_eq : η = ((1 + s ^ 2) - Real.sqrt (1 + (2 * s * w) ^ 2) / w) / 2 := by
    linarith
  have harg_eq : (1 + s ^ 2 - 2 * η + ar1Delta s η) / 2 =
      (1 + Real.sqrt (1 + (2 * s * w) ^ 2)) / (2 * w) := by
    rw [ha_eq, hΔ_eq]
    field_simp [hw.ne']
    ring
  rw [asymptoticCGF_ar1 hη, harg_eq, Real.log_div (by positivity) (by positivity)]
  rw [hη_eq, ar1RateJReal_def]
  field_simp [hw.ne']
  ring

private lemma ar1_convexOn_Ioo {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    ConvexOn ℝ {lam : ℝ |
        lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
            ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 < (lam : EReal) ∧
          (lam : EReal) <
            lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
              ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0}
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) := by
  have hc := convexOn_asymptoticCGF (S := s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (S₀ := σ₀ • 1) (L := (2 : ℝ) • 1) (U := (2 : ℝ) • 1) (R := (2 : ℝ) • 1) (V := 0)
    ((isStableDrift_smul_one_iff s).mpr hs) ((posDef_smul_one_iff σ₀).mpr hσ₀)
    isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one
  convert hc using 1
  ext lam; exact (mem_openEffectiveDomain_iff _ _ _ _ _ _ lam).symm

private lemma ar1_differentiableAt_Ioo {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    ∀ x ∈ {lam : ℝ |
        lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
            ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 < (lam : EReal) ∧
          (lam : EReal) <
            lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
              ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0},
      DifferentiableAt ℝ
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) x := fun x hx ↦
  differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain
    ((isStableDrift_smul_one_iff s).mpr hs) ((posDef_smul_one_iff σ₀).mpr hσ₀)
    isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one
    ((mem_openEffectiveDomain_iff _ _ _ _ _ _ x).mpr hx)

/-- For `w ≤ 0`, the rate function in the 1D AR(1) chain equals `+∞`. -/
theorem rateFunction_ar1_nonpos {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) {w : ℝ} (hw : w ≤ 0) :
    rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 w = ⊤ := by
  have hS := (isStableDrift_smul_one_iff s).mpr hs
  have hS₀ := (posDef_smul_one_iff σ₀).mpr hσ₀
  rcases lt_or_eq_of_le hw with hw_lt | rfl
  · have hw' : (w : EReal) < slopeMinus
        (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
          ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
        (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) := by
      rw [slopeMinus_ar1 hs hσ₀]; exact EReal.coe_neg'.mpr hw_lt
    exact (rateFunction_of_lt_slopeMinus hS hS₀ isSymm_two_smul_one isSymm_two_smul_one
      isSymm_two_smul_one hw').1 (lambdaMinus_ar1 hs hσ₀)
  · rw [rateFunction_def]
    refine eq_top_iff.mpr (le_of_forall_lt fun y hy ↦ ?_)
    lift y to ℝ≥0 using hy.ne
    let lam : ℝ := -(Real.exp (2 * ((y : ℝ) + 1)))
    have hlam_neg : lam < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    have hlam_dom : lam ∈ openEffectiveDomain (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 :=
      (mem_openEffectiveDomain_ar1_iff hs hσ₀ lam).mpr (hlam_neg.trans (ar1UpperBound_pos hs hσ₀))
    have hlam_2 : 2 * lam < (1 - |s|) ^ 2 :=
      lt_of_lt_of_le (by linarith [hlam_neg.trans (ar1UpperBound_pos hs hσ₀)])
        (two_mul_ar1UpperBound_le hσ₀)
    have harg_ge : Real.exp (2 * ((y : ℝ) + 1)) ≤
        (1 + s ^ 2 - 2 * lam + ar1Delta s lam) / 2 := by
      have h1 : -2 * lam ≤ 1 + s ^ 2 - 2 * lam + ar1Delta s lam := by
        linarith [sq_nonneg s, (ar1Delta_pos hlam_2).le]
      dsimp [lam] at h1 ⊢; linarith
    have hlog_ge : (y : ℝ) + 1 ≤
        0 * lam - asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam := by
      rw [zero_mul, zero_sub, asymptoticCGF_ar1 hlam_2, neg_mul, neg_neg]
      have hlog : 2 * ((y : ℝ) + 1) ≤
          Real.log ((1 + s ^ 2 - 2 * lam + ar1Delta s lam) / 2) := by
        rw [← Real.log_exp (2 * ((y : ℝ) + 1))]
        exact Real.log_le_log (Real.exp_pos _) harg_ge
      linarith
    have hy_lt : (y : ℝ≥0∞) < ENNReal.ofReal
        (0 * lam - asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam) :=
      calc (y : ℝ≥0∞) = ENNReal.ofReal (y : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ < ENNReal.ofReal ((y : ℝ) + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        _ ≤ ENNReal.ofReal
            (0 * lam - asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0 lam) :=
          ENNReal.ofReal_le_ofReal hlog_ge
    exact hy_lt.trans_le (le_sSup ⟨lam, hlam_dom, rfl⟩)

/-- For `0 < w < d_+`, the rate function in the 1D AR(1) chain equals `ar1RateJ s w`. -/
theorem rateFunction_ar1_eq_ar1RateJ_of_lt {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) {w : ℝ}
    (hw0 : 0 < w)
    (hw_top : (w : EReal) < slopePlus
      (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
      (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
      (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0)) :
    rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 w =
      ar1RateJ s w := by
  have hw_lo : slopeMinus
      (lambdaMinus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
      (lambdaPlus (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0)
      (asymptoticCGF (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((2 : ℝ) • 1) 0) < (w : EReal) := by
    rw [slopeMinus_ar1 hs hσ₀]; exact EReal.coe_pos.mpr hw0
  obtain ⟨η, hη, hderiv⟩ := exists_deriv_eq_of_mem_Ioo_slope
    (ar1_convexOn_Ioo hs hσ₀) (ar1_differentiableAt_Ioo hs hσ₀) hw_lo hw_top
  have hη_dom := (mem_openEffectiveDomain_iff _ _ _ _ _ _ η).mpr hη
  have hη_lt := (mem_openEffectiveDomain_ar1_iff hs hσ₀ η).mp hη_dom
  have hη_2 : 2 * η < (1 - |s|) ^ 2 :=
    lt_of_lt_of_le (by linarith) (two_mul_ar1UpperBound_le hσ₀)
  have hw_eq : w = (ar1Delta s η)⁻¹ := by rw [← hderiv, deriv_asymptoticCGF_ar1 hη_2]
  rw [rateFunction_of_deriv_eq ((isStableDrift_smul_one_iff s).mpr hs)
      ((posDef_smul_one_iff σ₀).mpr hσ₀) isSymm_two_smul_one isSymm_two_smul_one
      isSymm_two_smul_one hη_dom hderiv.symm,
    ar1_legendre_eval_eq hη_2 hw0 hw_eq, ar1RateJ_of_pos hw0]

/-- Steep regime rate identity: when `1 - |s| ≤ σ₀⁻¹`, `I(w) = J(w)` for all `w : ℝ`. -/
theorem rateFunction_ar1_steep {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (hcase : 1 - |s| ≤ σ₀⁻¹)
    (w : ℝ) :
    rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 w =
      ar1RateJ s w := by
  rcases le_or_gt w 0 with hw | hw
  · rw [rateFunction_ar1_nonpos hs hσ₀ hw, ar1RateJ_of_nonpos hw]
  · refine rateFunction_ar1_eq_ar1RateJ_of_lt hs hσ₀ hw ?_
    rw [slopePlus_ar1_steep hs hσ₀ hcase]; exact EReal.coe_lt_top w

/-- Non-steep regime rate identity: when `σ₀⁻¹ < 1 - |s|`, `I(w) = ar1Rate s σ₀ w` for all
`w : ℝ`. -/
theorem rateFunction_ar1_nonsteep {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀)
    (hcase : σ₀⁻¹ < 1 - |s|) (w : ℝ) :
    rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 w =
      ar1Rate s σ₀ w := by
  let u := ar1UpperBound s σ₀
  let dPlus := (ar1Delta s u)⁻¹
  let S : Matrix (Fin 1) (Fin 1) ℝ := s • 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := σ₀ • 1
  let two : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let lM := lambdaMinus S S₀ two two two 0
  let lP := lambdaPlus S S₀ two two two 0
  let φ := asymptoticCGF S two 0
  have hu_2 : 2 * u < (1 - |s|) ^ 2 := ar1_two_mul_upperBound_nonsteep_lt hσ₀ hcase
  have hd_pos : 0 < dPlus := inv_pos.mpr (ar1Delta_pos hu_2)
  have hS : IsStableDrift S := (isStableDrift_smul_one_iff s).mpr hs
  have hS₀ : S₀.PosDef := (posDef_smul_one_iff σ₀).mpr hσ₀
  have hslopePlus : slopePlus lM lP φ = (dPlus : EReal) := slopePlus_ar1_nonsteep hs hσ₀ hcase
  rcases lt_trichotomy w dPlus with hlt | rfl | hgt
  · rw [ar1Rate_nonsteep_lt hcase hlt]
    rcases le_or_gt w 0 with hw0 | hw0
    · rw [rateFunction_ar1_nonpos hs hσ₀ hw0, ar1RateJ_of_nonpos hw0]
    · exact rateFunction_ar1_eq_ar1RateJ_of_lt hs hσ₀ hw0 (by
        change (w : EReal) < slopePlus lM lP φ; rw [hslopePlus, EReal.coe_lt_coe_iff]; exact hlt)
  · rw [ar1Rate_nonsteep_ge hcase le_rfl]
    have ha := lambdaMinus_lt_zero (L := two) (U := two) (R := two) (V := 0)
      hS hS₀ isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one
    have hb := zero_lt_lambdaPlus (L := two) (U := two) (R := two) (V := 0)
      hS hS₀ isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one
    have hsm_lt : slopeMinus lM lP φ < slopePlus lM lP φ := by
      rw [show slopeMinus lM lP φ = 0 from slopeMinus_ar1 hs hσ₀, hslopePlus]
      exact EReal.coe_pos.mpr hd_pos
    have hsp_top : slopePlus lM lP φ < ⊤ := by rw [hslopePlus]; exact EReal.coe_lt_top dPlus
    have ht1 := tendsto_intervalLegendre_nhdsLT_slopePlus ha hb
      (ar1_convexOn_Ioo hs hσ₀) (ar1_differentiableAt_Ioo hs hσ₀) hsm_lt hsp_top
    have hsp_toReal : (slopePlus lM lP φ).toReal = dPlus := by rw [hslopePlus, EReal.toReal_coe]
    rw [hsp_toReal, ← rateFunction_eq_intervalLegendre] at ht1
    have hcontJ : ContinuousAt (fun v : ℝ ↦ ENNReal.ofReal (ar1RateJReal s v)) dPlus := by
      have hc_sqrt : ContinuousAt (fun v : ℝ ↦ Real.sqrt (1 + (2 * s * v) ^ 2)) dPlus :=
        Continuous.continuousAt (by fun_prop)
      have hc_log1 : ContinuousAt (fun v : ℝ ↦ Real.log (2 * v)) dPlus :=
        (continuousAt_const.mul continuousAt_id).log (mul_pos two_pos hd_pos).ne'
      have hc_log2 : ContinuousAt (fun v : ℝ ↦ Real.log (1 + Real.sqrt (1 + (2 * s * v) ^ 2)))
          dPlus :=
        (continuousAt_const.add hc_sqrt).log
          (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
      have hc_J : ContinuousAt (fun v : ℝ ↦ ar1RateJReal s v) dPlus := by
        simp_rw [ar1RateJReal_def]
        exact (((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.mul hc_log1)).sub
          (continuousAt_const.mul hc_sqrt)).add (continuousAt_const.mul hc_log2)
      exact ENNReal.continuous_ofReal.continuousAt.comp hc_J
    have ht2 : Tendsto (rateFunction S S₀ two two two 0) (𝓝[<] dPlus)
        (𝓝 (ENNReal.ofReal (ar1RateJReal s dPlus))) := by
      refine (hcontJ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hd_pos] with v hv
      have hv_lt : (v : EReal) < slopePlus lM lP φ := by
        rw [hslopePlus, EReal.coe_lt_coe_iff]; exact hv.2
      rw [rateFunction_ar1_eq_ar1RateJ_of_lt hs hσ₀ hv.1 hv_lt, ar1RateJ_of_pos hv.1]
    rw [tendsto_nhds_unique ht1 ht2,
      ← ar1_legendre_eval_eq hu_2 hd_pos rfl, asymptoticCGF_ar1_upperBound hσ₀ hcase]
  · rw [ar1Rate_nonsteep_ge hcase hgt.le]
    have hw_gt : slopePlus lM lP φ < (w : EReal) := by
      rw [hslopePlus, EReal.coe_lt_coe_iff]; exact hgt
    have hres := (rateFunction_of_slopePlus_lt hS hS₀ isSymm_two_smul_one isSymm_two_smul_one
      isSymm_two_smul_one hw_gt).2 (by rw [lambdaPlus_ar1 hs hσ₀]; exact EReal.coe_lt_top _)
    have hcgfP : cgfPlus lM lP φ = ((-(1 / 2 : ℝ) * Real.log (1 - σ₀⁻¹) : ℝ) : EReal) :=
      cgfPlus_ar1_nonsteep hs hσ₀ hcase
    rw [hres.2.2, hcgfP, lambdaPlus_ar1 hs hσ₀, EReal.toReal_coe, EReal.toReal_coe]

/-- Unified rate-function identification `rateFunction = ar1Rate` for all `|s| < 1`, `σ₀ > 0`,
and `w : ℝ`. -/
theorem rateFunction_ar1_eq_ar1Rate {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) (w : ℝ) :
    rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 w =
      ar1Rate s σ₀ w := by
  by_cases hcase : 1 - |s| ≤ σ₀⁻¹
  · rw [rateFunction_ar1_steep hs hσ₀ hcase w, ar1Rate_steep hcase]
  · exact rateFunction_ar1_nonsteep hs hσ₀ (not_le.mp hcase) w

/-- Convexity of the explicit AR(1) rate function `ar1Rate s σ₀`. -/
theorem convexOn_ar1Rate {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    ConvexOn ℝ≥0 Set.univ (ar1Rate s σ₀) := by
  rw [show ar1Rate s σ₀ = rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
      ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 from
    funext fun w ↦ (rateFunction_ar1_eq_ar1Rate hs hσ₀ w).symm]
  exact convexOn_rateFunction _ _ _ _ _ _

/-- Goodness (`IsGoodRateFunction`) of the explicit AR(1) rate function `ar1Rate s σ₀`. -/
theorem isGoodRateFunction_ar1Rate {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀) :
    IsGoodRateFunction (ar1Rate s σ₀) := by
  rw [show ar1Rate s σ₀ = rateFunction (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₀ • 1)
      ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 from
    funext fun w ↦ (rateFunction_ar1_eq_ar1Rate hs hσ₀ w).symm]
  exact isGoodRateFunction_rateFunction ((isStableDrift_smul_one_iff s).mpr hs)
    ((posDef_smul_one_iff σ₀).mpr hσ₀) isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one

/-- Full Large Deviation Principle for the 1D AR(1) chain: for a centered 1D stable
autoregressive Gauss–Markov chain `X_{n+1} = s X_n + G_n` with `|s| < 1` and initial variance
`σ₀ > 0`, the normalized empirical squares `(1 / N) ∑_{k=0}^{N-1} X_k^2` satisfy `HasLDP` at
speed `N⁻¹` with explicit good convex rate function `ar1Rate s σ₀`. -/
theorem ar1_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s σ₀ : ℝ} (hs : |s| < 1) (hσ₀ : 0 < σ₀)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hchain : IsCenteredGaussMarkovChain P (s • 1) (σ₀ • 1) X) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ P.map (fun ω ↦ (∑ k : Fin N, (X k.1 ω).ofLp 0 ^ 2) / (N : ℝ)))
      (ar1Rate s σ₀) := by
  have hmain := (thm_main (V := (0 : Matrix (Fin 1) (Fin 1) ℝ)) hchain
    ((isStableDrift_smul_one_iff s).mpr hs) ((posDef_smul_one_iff σ₀).mpr hσ₀)
    isSymm_two_smul_one isSymm_two_smul_one isSymm_two_smul_one).2.2.2.2
  rw [funext (rateFunction_ar1_eq_ar1Rate hs hσ₀)] at hmain
  have hshift := (hasLDP_inv_nat_iff_add_two
    (fun N : ℕ ↦ P.map (fun ω ↦
      quadraticFunctional ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 X N ω / (N : ℝ)))
    (ar1Rate s σ₀)).mp hmain
  have hmeas_eq :
      (fun n : ℕ ↦ P.map (fun ω ↦
        quadraticFunctional ((2 : ℝ) • 1) ((2 : ℝ) • 1) ((2 : ℝ) • 1) 0 X (n + 2) ω /
          ((n + 2 : ℕ) : ℝ))) =
        fun n : ℕ ↦ P.map (fun ω ↦
          (∑ k : Fin (n + 2), (X k.1 ω).ofLp 0 ^ 2) / ((n + 2 : ℕ) : ℝ)) := by
    funext n; congr 1; funext ω; rw [quadraticFunctional_ar1_eq X (by omega : 2 ≤ n + 2) ω]
  rw [hmeas_eq] at hshift
  exact (hasLDP_inv_nat_iff_add_two
    (fun N : ℕ ↦ P.map (fun ω ↦ (∑ k : Fin N, (X k.1 ω).ofLp 0 ^ 2) / (N : ℝ)))
    (ar1Rate s σ₀)).mpr hshift

end RateFunctionAndLDP

end Papers.arxiv_2204_08059
