module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2205_10573.FourierDuality

/-!
# ReLU Grid-Sampling Pathologies and Frequency-Band Super-Resolution

Formalization of the ReLU grid-sampling pathology and the two-stage frequency-band super-resolution
protocol from V. Fanaskov and I. Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **ReLU grid-sampling pathology**: localized piecewise-linear ReLU hat unit `reluHat`, explicit
   `5`-neuron single-hidden-layer ReLU network `pathologicalReluNet` / `pathologicalReluANN`,
   exact zero grid error across all coarse and intermediate dyadic subgrids `j / 2^k` (`k ≤ m`),
   and `O(1)` divergence (`= 1`) at the fine-grid midpoint `1 / 2^(m + 1) ∈ [-1, 1]`.
2. **Frequency-band super-resolution & out-of-band generalization lower bound**: continuous
   relative `L^2([-1, 1])` error metrics `relativeL2IntervalError` and
   `relativeL2RealIntervalError`, finite-band Fourier projection `fourierBandProj`,
   the `= 1` out-of-band relative `L^2([-1, 1])` lower bound
   (`relativeL2IntervalError_eq_one_of_out_of_band`), upward (`[-K, K]`) and downward
   (`[15, 25] ∪ [-25, -15]`) frequency-shift specializations, and exact zero relative
   `L^2([-1, 1])` error for spectral differentiation on arbitrary-degree trigonometric series.

## Main declarations

* `reluHat`, `reluHat_def`, `reluHat_apply`, `reluHat_eq_zero_of_le`, `reluHat_eq_zero_of_ge`,
  `reluHat_self`.
* `pathologicalReluNet`, `pathologicalReluNet_def`, `pathologicalReluNet_apply`,
  `pathologicalReluANN`, `pathologicalReluANN_def`, `inDim_pathologicalReluANN`,
  `outDim_pathologicalReluANN`, `instNeZeroInDimPathologicalReluANN`,
  `instNeZeroOutDimPathologicalReluANN`, `realize_pathologicalReluANN`,
  `pathologicalReluNet_eq_sum_relu`, `pathologicalReluNet_dyadic_eq`,
  `pathologicalReluNet_fine_sub_eq_one`, `pathologicalReluNet_grid_sampling_witness`.
* `relativeL2IntervalError`, `relativeL2IntervalError_def`, `relativeL2RealIntervalError`,
  `relativeL2RealIntervalError_def`, `relativeL2RealIntervalError_eq_ofReal`,
  `relativeL2IntervalError_self`, `relativeL2RealIntervalError_self`,
  `relativeL2IntervalError_nonneg`, `relativeL2RealIntervalError_nonneg`,
  `relativeL2IntervalError_zero_left`.
* `fourierBandProj`, `fourierBandProj_def`, `fourierBandProj_apply`, `fourierBandProj_zero`,
  `fourierBandProj_trigSeries_eq_zero`, `eq_zero_of_factors_through_fourierBandProj`,
  `relativeL2IntervalError_eq_one_of_out_of_band`,
  `relativeL2IntervalError_upward_shift_eq_one`,
  `relativeL2IntervalError_downward_shift_eq_one`,
  `relativeL2IntervalError_spectralDeriv_trigSeries`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 1 (Figure 1a) and Section 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open NeuralNetwork MeasureTheory intervalIntegral

/-! ### Section 1: ReLU Grid-Sampling Pathology Witness -/

/-- Localized 1D piecewise-linear ReLU hat unit centered at `c` of half-width `h`. -/
@[nolint defsWithUnderscore]
def reluHat (c h x : ℝ) : ℝ :=
  relu (x - (c - h)) - 2 * relu (x - c) + relu (x - (c + h))

/-- Unfolding equation for `reluHat`. -/
theorem reluHat_def (c h : ℝ) :
    reluHat c h = fun x ↦ relu (x - (c - h)) - 2 * relu (x - c) + relu (x - (c + h)) := by
  rfl

/-- Pointwise evaluation of `reluHat`. -/
@[simp, grind =] theorem reluHat_apply (c h x : ℝ) :
    reluHat c h x = relu (x - (c - h)) - 2 * relu (x - c) + relu (x - (c + h)) := by
  rfl

/-- `reluHat c h` vanishes to the left of its support (`x ≤ c - h`, `0 ≤ h`). -/
theorem reluHat_eq_zero_of_le {c h x : ℝ} (hh : 0 ≤ h) (hx : x ≤ c - h) :
    reluHat c h x = 0 := by
  rw [reluHat_apply, relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
  ring

/-- `reluHat c h` vanishes to the right of its support (`c + h ≤ x`, `0 ≤ h`). -/
theorem reluHat_eq_zero_of_ge {c h x : ℝ} (hh : 0 ≤ h) (hx : c + h ≤ x) :
    reluHat c h x = 0 := by
  rw [reluHat_apply, relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith)]
  ring

/-- Peak evaluation `reluHat c h c = h` at the center `c` for `0 ≤ h`. -/
theorem reluHat_self {c h : ℝ} (hh : 0 ≤ h) : reluHat c h c = h := by
  rw [reluHat_apply, sub_sub_cancel, sub_self, relu_zero, relu_eq_self_of_nonneg hh,
    relu_eq_zero_of_nonpos (by linarith)]
  ring

/-- Explicit 1D pathological ReLU network on `ℝ` at dyadic level `m : ℕ`:
`2 * x + 2^(m + 1) * reluHat (1 / 2^(m + 1)) (1 / 2^(m + 1)) x`. -/
@[nolint defsWithUnderscore]
noncomputable def pathologicalReluNet (m : ℕ) (x : ℝ) : ℝ :=
  2 * x + (2 : ℝ) ^ (m + 1) * reluHat (1 / (2 : ℝ) ^ (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) x

/-- Unfolding equation for `pathologicalReluNet`. -/
theorem pathologicalReluNet_def (m : ℕ) :
    pathologicalReluNet m = fun x ↦
      2 * x + (2 : ℝ) ^ (m + 1) * reluHat (1 / (2 : ℝ) ^ (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) x := by
  rfl

/-- Pointwise evaluation of `pathologicalReluNet`. -/
@[simp, grind =] theorem pathologicalReluNet_apply (m : ℕ) (x : ℝ) :
    pathologicalReluNet m x =
      2 * x + (2 : ℝ) ^ (m + 1) * reluHat (1 / (2 : ℝ) ^ (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) x := by
  rfl

/-- Explicit `5`-neuron single-hidden-layer `ANN` (`dims = [1, 5, 1]`) realizing
`pathologicalReluNet m` under `relu` with zero readout bias. -/
@[nolint defsWithUnderscore]
noncomputable def pathologicalReluANN (m : ℕ) : ANN :=
  let s : ℝ := 1 / (2 : ℝ) ^ (m + 1)
  let A : ℝ := (2 : ℝ) ^ (m + 1)
  ANN.singleHiddenLayer1D ![1, -1, 1, 1, 1] ![0, 0, 0, -s, -(2 * s)] ![2, -2, A, -2 * A, A] 0

/-- Unfolding equation for `pathologicalReluANN`. -/
theorem pathologicalReluANN_def (m : ℕ) :
    pathologicalReluANN m =
      let s : ℝ := 1 / (2 : ℝ) ^ (m + 1)
      let A : ℝ := (2 : ℝ) ^ (m + 1)
      ANN.singleHiddenLayer1D ![1, -1, 1, 1, 1] ![0, 0, 0, -s, -(2 * s)]
        ![2, -2, A, -2 * A, A] 0 := by
  rfl

/-- Input dimension of `pathologicalReluANN m` equals `1`. -/
@[simp, grind =] theorem inDim_pathologicalReluANN (m : ℕ) :
    (pathologicalReluANN m).inDim = 1 := by
  rfl

/-- Output dimension of `pathologicalReluANN m` equals `1`. -/
@[simp, grind =] theorem outDim_pathologicalReluANN (m : ℕ) :
    (pathologicalReluANN m).outDim = 1 := by
  rfl

/-- Input dimension of `pathologicalReluANN m` is nonzero. -/
instance instNeZeroInDimPathologicalReluANN (m : ℕ) : NeZero (pathologicalReluANN m).inDim :=
  ⟨Nat.one_ne_zero⟩

/-- Output dimension of `pathologicalReluANN m` is nonzero. -/
instance instNeZeroOutDimPathologicalReluANN (m : ℕ) : NeZero (pathologicalReluANN m).outDim :=
  ⟨Nat.one_ne_zero⟩

/-- Exact realization of `pathologicalReluANN m` under `relu` as `pathologicalReluNet m`. -/
theorem realize_pathologicalReluANN (m : ℕ) (x : ℝ) :
    (pathologicalReluANN m).realize relu (fun _ ↦ x) 0 = pathologicalReluNet m x := by
  change (ANN.singleHiddenLayer1D ![1, -1, 1, 1, 1]
    ![0, 0, 0, -(1 / (2 : ℝ) ^ (m + 1)), -(2 * (1 / (2 : ℝ) ^ (m + 1)))]
    ![2, -2, (2 : ℝ) ^ (m + 1), -2 * (2 : ℝ) ^ (m + 1), (2 : ℝ) ^ (m + 1)] 0).realize
      relu (fun _ ↦ x) 0 = _
  rw [ANN.realize_singleHiddenLayer1D, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul,
    add_zero]
  have hid := relu_sub_relu_neg x
  rw [pathologicalReluNet_apply, reluHat_apply, sub_self, sub_zero,
    show x - 1 / (2 : ℝ) ^ (m + 1) = x + -(1 / (2 : ℝ) ^ (m + 1)) from sub_eq_add_neg _ _,
    show x - (1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 1)) =
      x + -(2 * (1 / (2 : ℝ) ^ (m + 1))) by ring]
  linarith

/-- Expressibility of `pathologicalReluNet m` purely as a `5`-term linear combination of affine
`relu (a_i * x + b_i)` units. -/
theorem pathologicalReluNet_eq_sum_relu (m : ℕ) :
    let s : ℝ := 1 / (2 : ℝ) ^ (m + 1)
    let A : ℝ := (2 : ℝ) ^ (m + 1)
    ∀ x : ℝ, pathologicalReluNet m x = ∑ i : Fin 5, (![2, -2, A, -2 * A, A] : Fin 5 → ℝ) i *
      relu ((![1, -1, 1, 1, 1] : Fin 5 → ℝ) i * x +
        (![0, 0, 0, -s, -(2 * s)] : Fin 5 → ℝ) i) := by
  intro s A x
  have h := (realize_pathologicalReluANN m x).symm
  change _ = (ANN.singleHiddenLayer1D ![1, -1, 1, 1, 1] ![0, 0, 0, -s, -(2 * s)]
    ![2, -2, A, -2 * A, A] 0).realize relu (fun _ ↦ x) 0 at h
  rwa [ANN.realize_singleHiddenLayer1D, add_zero] at h

/-- Zero grid error across all coarse and intermediate dyadic subgrids (`k ≤ m`, `j : ℤ`). -/
theorem pathologicalReluNet_dyadic_eq {m k : ℕ} (hk : k ≤ m) (j : ℤ) :
    pathologicalReluNet m ((j : ℝ) / (2 : ℝ) ^ k) = 2 * ((j : ℝ) / (2 : ℝ) ^ k) := by
  set s : ℝ := 1 / (2 : ℝ) ^ (m + 1)
  have hs : 0 ≤ s := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pathologicalReluNet_apply]
  rcases le_or_gt j 0 with hj | hj
  · rw [reluHat_eq_zero_of_le hs (by
      rw [sub_self]
      exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hj) hpow_pos.le),
      mul_zero, add_zero]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    have h2s : s + s = 1 / (2 : ℝ) ^ m := by
      dsimp [s]
      rw [pow_succ]
      field_simp
      ring
    rw [reluHat_eq_zero_of_ge hs (h2s.le.trans ((one_div_le_one_div_of_le hpow_pos
      (pow_le_pow_right₀ (by norm_num) hk)).trans (div_le_div_of_nonneg_right hj1 hpow_pos.le))),
      mul_zero, add_zero]

/-- Fine-grid `O(1)` divergence at `x_* = 1 / 2^(m + 1) ∈ [-1, 1]`. -/
theorem pathologicalReluNet_fine_sub_eq_one (m : ℕ) :
    let xStar : ℝ := 1 / (2 : ℝ) ^ (m + 1)
    xStar ∈ Set.Icc (-1 : ℝ) 1 ∧ pathologicalReluNet m xStar - 2 * xStar = 1 := by
  intro xStar
  have hpow_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  refine ⟨⟨by change -1 ≤ 1 / (2 : ℝ) ^ (m + 1); linarith [show (0 : ℝ) ≤ xStar by positivity],
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩, ?_⟩
  change pathologicalReluNet m (1 / (2 : ℝ) ^ (m + 1)) - 2 * (1 / (2 : ℝ) ^ (m + 1)) = 1
  rw [pathologicalReluNet_apply, reluHat_self (by positivity)]
  field_simp [hpow_ne]
  ring

/-- Complete analytical witness for Figure 1a: `pathologicalReluNet m` is a `5`-unit ReLU network
matching `2 * x` at every node `j / 2^k` (`k ≤ m`, `j : ℤ`) while diverging by `1` at
`1 / 2^(m + 1) ∈ [-1, 1]`. -/
theorem pathologicalReluNet_grid_sampling_witness (m : ℕ) :
    (∃ (N : ℕ) (w a b : Fin N → ℝ),
      ∀ x : ℝ, pathologicalReluNet m x = ∑ i : Fin N, w i * relu (a i * x + b i)) ∧
    (∀ k ≤ m, ∀ j : ℤ,
      pathologicalReluNet m ((j : ℝ) / (2 : ℝ) ^ k) = 2 * ((j : ℝ) / (2 : ℝ) ^ k)) ∧
    1 / (2 : ℝ) ^ (m + 1) ∈ Set.Icc (-1 : ℝ) 1 ∧
    pathologicalReluNet m (1 / (2 : ℝ) ^ (m + 1)) - 2 * (1 / (2 : ℝ) ^ (m + 1)) = 1 :=
  ⟨⟨5, _, _, _, pathologicalReluNet_eq_sum_relu m⟩,
    fun _ hk j ↦ pathologicalReluNet_dyadic_eq hk j,
    (pathologicalReluNet_fine_sub_eq_one m).1,
    (pathologicalReluNet_fine_sub_eq_one m).2⟩

/-! ### Section 2: Frequency-Band Super-Resolution Protocol & Out-of-Band Error -/

/-- Continuous relative `L^2([-1, 1])` error for complex-valued functions on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def relativeL2IntervalError (u_hat u : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x in (-1 : ℝ)..1, ‖u_hat x - u x‖ ^ 2) / Real.sqrt (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2)

/-- Unfolding equation for `relativeL2IntervalError`. -/
theorem relativeL2IntervalError_def (u_hat u : ℝ → ℂ) :
    relativeL2IntervalError u_hat u =
      Real.sqrt (∫ x in (-1 : ℝ)..1, ‖u_hat x - u x‖ ^ 2) /
        Real.sqrt (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) := by
  rfl

/-- Continuous relative `L^2([-1, 1])` error for real-valued functions on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def relativeL2RealIntervalError (u_hat u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (-1 : ℝ)..1, (u_hat x - u x) ^ 2) / Real.sqrt (∫ x in (-1 : ℝ)..1, (u x) ^ 2)

/-- Unfolding equation for `relativeL2RealIntervalError`. -/
theorem relativeL2RealIntervalError_def (u_hat u : ℝ → ℝ) :
    relativeL2RealIntervalError u_hat u =
      Real.sqrt (∫ x in (-1 : ℝ)..1, (u_hat x - u x) ^ 2) /
        Real.sqrt (∫ x in (-1 : ℝ)..1, (u x) ^ 2) := by
  rfl

/-- Bridge between real and complex continuous relative `L^2([-1, 1])` errors. -/
theorem relativeL2RealIntervalError_eq_ofReal (u_hat u : ℝ → ℝ) :
    relativeL2RealIntervalError u_hat u =
      relativeL2IntervalError (fun x ↦ ((u_hat x : ℝ) : ℂ)) (fun x ↦ ((u x : ℝ) : ℂ)) := by
  rw [relativeL2RealIntervalError_def, relativeL2IntervalError_def,
    show (fun x : ℝ ↦ ‖(((u_hat x : ℝ) : ℂ) - ((u x : ℝ) : ℂ))‖ ^ 2) =
      fun x : ℝ ↦ (u_hat x - u x) ^ 2 from funext fun x ↦ by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs],
    show (fun x : ℝ ↦ ‖((u x : ℝ) : ℂ)‖ ^ 2) = fun x : ℝ ↦ (u x) ^ 2 from funext fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]

/-- Complex relative `L^2([-1, 1])` error of a function against itself vanishes. -/
@[simp] theorem relativeL2IntervalError_self (u : ℝ → ℂ) : relativeL2IntervalError u u = 0 := by
  simp [relativeL2IntervalError_def]

/-- Real relative `L^2([-1, 1])` error of a function against itself vanishes. -/
@[simp] theorem relativeL2RealIntervalError_self (u : ℝ → ℝ) :
    relativeL2RealIntervalError u u = 0 := by
  simp [relativeL2RealIntervalError_def]

/-- Nonnegativity of `relativeL2IntervalError`. -/
theorem relativeL2IntervalError_nonneg (u_hat u : ℝ → ℂ) :
    0 ≤ relativeL2IntervalError u_hat u :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Nonnegativity of `relativeL2RealIntervalError`. -/
theorem relativeL2RealIntervalError_nonneg (u_hat u : ℝ → ℝ) :
    0 ≤ relativeL2RealIntervalError u_hat u :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Zero prediction achieves relative `L^2([-1, 1])` error `1` on targets with positive norm. -/
theorem relativeL2IntervalError_zero_left {u : ℝ → ℂ} (hu : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) :
    relativeL2IntervalError 0 u = 1 := by
  rw [relativeL2IntervalError_def]
  simp only [Pi.zero_apply, zero_sub, norm_neg]
  exact div_self (Real.sqrt_pos.mpr hu).ne'

/-- Continuous Fourier projection onto an arbitrary finite training frequency set `S : Finset ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierBandProj (S : Finset ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ S, intervalFourierCoeff f k * trigHarmonic k x

/-- Unfolding equation for `fourierBandProj`. -/
theorem fourierBandProj_def (S : Finset ℤ) (f : ℝ → ℂ) :
    fourierBandProj S f = fun x ↦ ∑ k ∈ S, intervalFourierCoeff f k * trigHarmonic k x := by
  rfl

/-- Pointwise evaluation of `fourierBandProj`. -/
@[simp, grind =] theorem fourierBandProj_apply (S : Finset ℤ) (f : ℝ → ℂ) (x : ℝ) :
    fourierBandProj S f x = ∑ k ∈ S, intervalFourierCoeff f k * trigHarmonic k x := by
  rfl

/-- Finite-band Fourier projection of the zero function vanishes identically. -/
@[simp] theorem fourierBandProj_zero (S : Finset ℤ) : fourierBandProj S 0 = 0 := by
  ext x
  simp [fourierBandProj_apply]

/-- A trigonometric series `trigSeries M c` supported outside `S` projects to `0`. -/
theorem fourierBandProj_trigSeries_eq_zero {S : Finset ℤ} {M : ℕ} {c : ℤ → ℂ}
    (hdisj : ∀ k ∈ S, |k| ≤ (M : ℤ) → c k = 0) :
    fourierBandProj S (trigSeries M c) = 0 := by
  ext x
  rw [fourierBandProj_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [intervalFourierCoeff_trigSeries]
  by_cases habs : |k| ≤ (M : ℤ)
  · rw [ite_eq_left habs, hdisj k hk habs, zero_mul]
  · rw [ite_eq_right habs, zero_mul]

/-- Any operator `Φ` factoring through `fourierBandProj S` with `Φ 0 = 0` vanishes on out-of-band
trigonometric series. -/
theorem eq_zero_of_factors_through_fourierBandProj {S : Finset ℤ} {Φ : (ℝ → ℂ) → (ℝ → ℂ)}
    (hproj : ∀ f : ℝ → ℂ, Φ f = Φ (fun x ↦ ∑ k ∈ S, intervalFourierCoeff f k * trigHarmonic k x))
    (hzero : Φ 0 = 0) {M : ℕ} {c : ℤ → ℂ} (hdisj : ∀ k ∈ S, |k| ≤ (M : ℤ) → c k = 0) :
    Φ (trigSeries M c) = 0 := by
  rw [hproj (trigSeries M c), ← fourierBandProj_def, fourierBandProj_trigSeries_eq_zero hdisj,
    hzero]

/-- **Out-of-Band Generalization Lower Bound (`= 1`)**: for any operator `Φ` factoring through
finite-band Fourier projection onto `S` with `Φ 0 = 0`, any test input `f = trigSeries M c`
supported outside `S`, and any target operator `T` with `0 < ∫_{-1}^1 ‖T f x‖^2 dx`, we have
`Φ f = 0` and `relativeL2IntervalError (Φ f) (T f) = 1`. -/
theorem relativeL2IntervalError_eq_one_of_out_of_band {S : Finset ℤ} {Φ T : (ℝ → ℂ) → (ℝ → ℂ)}
    (hproj : ∀ f : ℝ → ℂ, Φ f = Φ (fun x ↦ ∑ k ∈ S, intervalFourierCoeff f k * trigHarmonic k x))
    (hzero : Φ 0 = 0) {M : ℕ} {c : ℤ → ℂ} (hdisj : ∀ k ∈ S, |k| ≤ (M : ℤ) → c k = 0)
    (hT : 0 < ∫ x in (-1 : ℝ)..1, ‖T (trigSeries M c) x‖ ^ 2) :
    Φ (trigSeries M c) = 0 ∧
      relativeL2IntervalError (Φ (trigSeries M c)) (T (trigSeries M c)) = 1 := by
  have hΦ0 := eq_zero_of_factors_through_fourierBandProj hproj hzero hdisj
  exact ⟨hΦ0, hΦ0 ▸ relativeL2IntervalError_zero_left hT⟩

/-- Upward frequency-shift specialization (Figure 2b): an operator factoring through `[-K, K]`
incurs `relativeL2IntervalError = 1` on every trigonometric series supported strictly above `K`. -/
theorem relativeL2IntervalError_upward_shift_eq_one {K M : ℕ} {Φ T : (ℝ → ℂ) → (ℝ → ℂ)}
    (hproj : ∀ f : ℝ → ℂ, Φ f = Φ (fun x ↦
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), intervalFourierCoeff f k * trigHarmonic k x))
    (hzero : Φ 0 = 0) {c : ℤ → ℂ} (hhigh : ∀ k : ℤ, |k| ≤ (K : ℤ) → c k = 0)
    (hT : 0 < ∫ x in (-1 : ℝ)..1, ‖T (trigSeries M c) x‖ ^ 2) :
    Φ (trigSeries M c) = 0 ∧
      relativeL2IntervalError (Φ (trigSeries M c)) (T (trigSeries M c)) = 1 :=
  relativeL2IntervalError_eq_one_of_out_of_band hproj hzero
    (fun k hk _ ↦ hhigh k (abs_le.mpr (Finset.mem_Icc.mp hk))) hT

/-- Downward frequency-shift specialization (Table 1): an operator factoring through the high-pass
band `[15, 25] ∪ [-25, -15]` incurs `relativeL2IntervalError = 1` whenever `M < 15`. -/
theorem relativeL2IntervalError_downward_shift_eq_one {M : ℕ} (hM : M < 15)
    {Φ T : (ℝ → ℂ) → (ℝ → ℂ)}
    (hproj : ∀ f : ℝ → ℂ, Φ f = Φ (fun x ↦
      ∑ k ∈ Finset.Icc (15 : ℤ) 25 ∪ Finset.Icc (-25 : ℤ) (-15),
        intervalFourierCoeff f k * trigHarmonic k x))
    (hzero : Φ 0 = 0) (c : ℤ → ℂ)
    (hT : 0 < ∫ x in (-1 : ℝ)..1, ‖T (trigSeries M c) x‖ ^ 2) :
    Φ (trigSeries M c) = 0 ∧
      relativeL2IntervalError (Φ (trigSeries M c)) (T (trigSeries M c)) = 1 :=
  relativeL2IntervalError_eq_one_of_out_of_band hproj hzero (fun k hk habs ↦ by
    exfalso
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hk
    rw [abs_le] at habs
    omega) hT

/-- Exact spectral differentiation achieves `relativeL2IntervalError = 0` against `deriv` on all
trigonometric series of arbitrary degree `M`. -/
theorem relativeL2IntervalError_spectralDeriv_trigSeries (M : ℕ) (c : ℤ → ℂ) :
    relativeL2IntervalError (fun x ↦ trigSeries M (fun k ↦ Complex.I * Real.pi * (k : ℂ) *
      intervalFourierCoeff (trigSeries M c) k) x) (deriv (trigSeries M c)) = 0 := by
  have heq : (fun x ↦ trigSeries M (fun k ↦ Complex.I * Real.pi * (k : ℂ) *
      intervalFourierCoeff (trigSeries M c) k) x) = deriv (trigSeries M c) := funext fun x ↦ by
    rw [deriv_trigSeries]
    exact trigSeries_congr (fun k hk ↦ by
      rw [intervalFourierCoeff_trigSeries_of_abs_le (abs_le.mpr (Finset.mem_Icc.mp hk))]) x
  rw [heq, relativeL2IntervalError_self]

end Papers.arxiv_2205_10573
