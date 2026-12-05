module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.DiscreteNash
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence

/-!
# Markov-Chain Green Functions, Spectral Radius, and First-Return Renewal Equations

General Markov-chain Green-function theory formalized under standard Lean axioms for a
homogeneous Markov kernel `κ` on a measurable state space `V`:

- **Spectral radius and Green convergence radius**: directional spectral radius
  `spectralRadiusAt κ x y = limsup_{n → ∞} p_n(x, y)^{1/n}`, diagonal spectral radius
  `spectralRadius κ x`, convergence radius `greenConvRadius κ x y`, complex and real Green
  generating functions `greenGenFun` and `greenGenFunReal`, and the Cauchy–Hadamard root test.
- **Irreducibility invariance**: under `Kernel.IsIrreducible Measure.count κ`, `spectralRadiusAt`,
  `greenConvRadius`, and `spectralRadius` are independent of the endpoints `(x, y)`.
- **First-return renewal equations**: first-return probability `firstReturnProb κ x n`, first-return
  generating functions `firstReturnGenFun` and `firstReturnGenFunReal`, the strong-Markov renewal
  identity `transProbPow_succ_self_eq_sum_firstReturnProb`, the Green-to-first-return renewal
  theorem `G(x, x | z) = (1 - U(x, x | z))⁻¹` (real and complex forms plus converse), the
  recurrence corollary `spectralRadius κ x = 1`, and a concrete sanity witness on the symmetric
  `TauCeti.Probability.integerWalk`.

## Main declarations

- `Papers.arxiv_2207_06685.spectralRadiusAt`, `Papers.arxiv_2207_06685.spectralRadius`,
  `Papers.arxiv_2207_06685.greenConvRadius`, `Papers.arxiv_2207_06685.greenGenFun`,
  `Papers.arxiv_2207_06685.greenGenFunReal`
- `Papers.arxiv_2207_06685.summable_greenGenFun_of_mul_lt_one`,
  `Papers.arxiv_2207_06685.summable_greenGenFunReal_of_mul_lt_one`,
  `Papers.arxiv_2207_06685.not_summable_greenGenFun_of_one_lt_mul`,
  `Papers.arxiv_2207_06685.not_summable_greenGenFunReal_of_one_lt_mul`,
  `Papers.arxiv_2207_06685.spectralRadiusAt_eq_of_forall_lt_forall_gt`
- `Papers.arxiv_2207_06685.spectralRadiusAt_eq_of_isIrreducible`,
  `Papers.arxiv_2207_06685.greenConvRadius_eq_of_isIrreducible`,
  `Papers.arxiv_2207_06685.spectralRadius_eq_of_isIrreducible`
- `Papers.arxiv_2207_06685.firstReturnProb`, `Papers.arxiv_2207_06685.firstReturnGenFun`,
  `Papers.arxiv_2207_06685.firstReturnGenFunReal`,
  `Papers.arxiv_2207_06685.transProbPow_succ_self_eq_sum_firstReturnProb`,
  `Papers.arxiv_2207_06685.summable_transProbPow_mul_pow_of_firstReturnGenFunReal_lt_one`,
  `Papers.arxiv_2207_06685.greenGenFun_self_eq_inv_one_sub_firstReturnGenFun`,
  `Papers.arxiv_2207_06685.firstReturnGenFunReal_lt_one_of_summable_transProbPow`,
  `Papers.arxiv_2207_06685.spectralRadius_eq_one_of_isRecurrent`,
  `Papers.arxiv_2207_06685.spectralRadius_integerWalk_half`

## Source correspondence

Corresponds to Section 1 (Green function, convergence radius, and spectral radius definitions and
basic properties) and Section 2 (first-return probabilities, generating functions, and renewal
equations) of `Spectral.tex` (`arXiv:2207.06685v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Spectral radius, convergence radius, and Green generating function -/

section SpectralDefs

variable {V : Type*} [MeasurableSpace V]

/-- Directional spectral radius $\limsup_{n \to \infty} p_n(x, y)^{1/n}$ of a transition
kernel `κ` from `x` to `y`. -/
noncomputable def spectralRadiusAt (κ : Kernel V V) (x y : V) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Definitional unfolding of `Papers.arxiv_2207_06685.spectralRadiusAt`. -/
lemma spectralRadiusAt_def (κ : Kernel V V) (x y : V) :
    spectralRadiusAt κ x y =
      Filter.limsup (fun n : ℕ ↦ (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹)) Filter.atTop := rfl

private lemma rpow_inv_transProbPow_nonneg (κ : Kernel V V) (x y : V) (n : ℕ) :
    0 ≤ (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹) :=
  Real.rpow_nonneg (κ.transProbPow_nonneg n x y) _

private lemma rpow_inv_transProbPow_le_one (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) (n : ℕ) : (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹) ≤ 1 :=
  Real.rpow_le_one (κ.transProbPow_nonneg n x y) (κ.transProbPow_le_one n x y) (by positivity)

private lemma isBoundedUnder_le_rpow_inv_transProbPow (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹)) :=
  ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ rpow_inv_transProbPow_le_one κ x y n⟩⟩

private lemma isCoboundedUnder_le_rpow_inv_transProbPow (κ : Kernel V V)
    (x y : V) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹)) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall (fun n ↦ rpow_inv_transProbPow_nonneg κ x y n))

/-- The directional spectral radius of a Markov kernel is nonnegative. -/
lemma spectralRadiusAt_nonneg (κ : Kernel V V) [IsMarkovKernel κ] (x y : V) :
    0 ≤ spectralRadiusAt κ x y :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (rpow_inv_transProbPow_nonneg κ x y))
    (isBoundedUnder_le_rpow_inv_transProbPow κ x y)

/-- The directional spectral radius of a Markov kernel is at most `1`. -/
lemma spectralRadiusAt_le_one (κ : Kernel V V) [IsMarkovKernel κ] (x y : V) :
    spectralRadiusAt κ x y ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_rpow_inv_transProbPow κ x y)
    (Filter.Eventually.of_forall (rpow_inv_transProbPow_le_one κ x y))

/-- Diagonal spectral radius $\rho(x) = \limsup_{n \to \infty} p_n(x, x)^{1/n}$ at state `x`. -/
noncomputable def spectralRadius (κ : Kernel V V) (x : V) : ℝ := spectralRadiusAt κ x x

/-- Definitional unfolding of `Papers.arxiv_2207_06685.spectralRadius`. -/
lemma spectralRadius_def (κ : Kernel V V) (x : V) :
    spectralRadius κ x = spectralRadiusAt κ x x := rfl

/-- The diagonal spectral radius of a Markov kernel is nonnegative. -/
lemma spectralRadius_nonneg (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    0 ≤ spectralRadius κ x :=
  spectralRadiusAt_nonneg κ x x

/-- The diagonal spectral radius of a Markov kernel is at most `1`. -/
lemma spectralRadius_le_one (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    spectralRadius κ x ≤ 1 :=
  spectralRadiusAt_le_one κ x x

/-- Radius of convergence $R_{\mathbb{G}}(x, y) = (\mathrm{spectralRadiusAt}\ \kappa\ x\ y)^{-1}$
in `ℝ≥0∞` of the Green generating function from `x` to `y`. -/
noncomputable def greenConvRadius (κ : Kernel V V) (x y : V) : ℝ≥0∞ :=
  (ENNReal.ofReal (spectralRadiusAt κ x y))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2207_06685.greenConvRadius`. -/
lemma greenConvRadius_def (κ : Kernel V V) (x y : V) :
    greenConvRadius κ x y = (ENNReal.ofReal (spectralRadiusAt κ x y))⁻¹ := rfl

/-- The convergence radius of the Green function of a Markov kernel is at least `1`. -/
lemma one_le_greenConvRadius (κ : Kernel V V) [IsMarkovKernel κ] (x y : V) :
    1 ≤ greenConvRadius κ x y := by
  rw [greenConvRadius_def, ENNReal.one_le_inv, ENNReal.ofReal_le_one]
  exact spectralRadiusAt_le_one κ x y

/-- Reciprocal of the Green convergence radius equals the directional spectral radius in `ℝ≥0∞`. -/
@[simp, grind =]
lemma inv_greenConvRadius (κ : Kernel V V) (x y : V) :
    (greenConvRadius κ x y)⁻¹ = ENNReal.ofReal (spectralRadiusAt κ x y) := by
  rw [greenConvRadius_def, inv_inv]

/-- Real value of the reciprocal Green convergence radius equals `spectralRadiusAt κ x y`. -/
lemma toReal_inv_greenConvRadius (κ : Kernel V V) [IsMarkovKernel κ] (x y : V) :
    (greenConvRadius κ x y)⁻¹.toReal = spectralRadiusAt κ x y := by
  rw [inv_greenConvRadius, ENNReal.toReal_ofReal (spectralRadiusAt_nonneg κ x y)]

/-- Complex-variable Green generating function
$\mathbb{G}(x, y \mid z) = \sum_{n=0}^{\infty} p_n(x, y) z^n$. -/
noncomputable def greenGenFun (κ : Kernel V V) (x y : V) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (κ.transProbPow n x y : ℂ) * z ^ n

/-- Definitional unfolding of `Papers.arxiv_2207_06685.greenGenFun`. -/
lemma greenGenFun_def (κ : Kernel V V) (x y : V) (z : ℂ) :
    greenGenFun κ x y z = ∑' n : ℕ, (κ.transProbPow n x y : ℂ) * z ^ n := rfl

/-- Real-variable Green generating function
$\mathbb{G}(x, y \mid r) = \sum_{n=0}^{\infty} p_n(x, y) r^n$. -/
noncomputable def greenGenFunReal (κ : Kernel V V) (x y : V) (r : ℝ) : ℝ :=
  ∑' n : ℕ, κ.transProbPow n x y * r ^ n

/-- Definitional unfolding of `Papers.arxiv_2207_06685.greenGenFunReal`. -/
lemma greenGenFunReal_def (κ : Kernel V V) (x y : V) (r : ℝ) :
    greenGenFunReal κ x y r = ∑' n : ℕ, κ.transProbPow n x y * r ^ n := rfl

/-- Evaluating `greenGenFun` at a real scalar agrees with casting `greenGenFunReal`. -/
lemma greenGenFun_ofReal_eq_ofReal (κ : Kernel V V) (x y : V) (r : ℝ) :
    greenGenFun κ x y (r : ℂ) = (greenGenFunReal κ x y r : ℂ) := by
  rw [greenGenFun_def, greenGenFunReal_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- At `z = 0`, the diagonal Green generating function equals `1`. -/
@[simp, grind =]
lemma greenGenFun_zero [MeasurableSingletonClass V] (κ : Kernel V V) (x : V) :
    greenGenFun κ x x 0 = 1 := by
  classical
  rw [greenGenFun_def, tsum_eq_single 0]
  · simp [Kernel.transProbPow_zero]
  · intro n hn
    simp [zero_pow hn]

/-- At `r = 0`, the diagonal real Green generating function equals `1`. -/
@[simp, grind =]
lemma greenGenFunReal_zero [MeasurableSingletonClass V] (κ : Kernel V V) (x : V) :
    greenGenFunReal κ x x 0 = 1 := by
  classical
  rw [greenGenFunReal_def, tsum_eq_single 0]
  · simp [Kernel.transProbPow_zero]
  · intro n hn
    simp [zero_pow hn]

/-- At `z = 0`, the off-diagonal Green generating function vanishes. -/
lemma greenGenFun_zero_of_ne [MeasurableSingletonClass V] (κ : Kernel V V) {x y : V}
    (hxy : x ≠ y) : greenGenFun κ x y 0 = 0 := by
  classical
  rw [greenGenFun_def, tsum_eq_single 0]
  · simp [Kernel.transProbPow_zero, hxy]
  · intro n hn
    simp [zero_pow hn]

/-- At `r = 0`, the off-diagonal real Green generating function vanishes. -/
lemma greenGenFunReal_zero_of_ne [MeasurableSingletonClass V] (κ : Kernel V V) {x y : V}
    (hxy : x ≠ y) : greenGenFunReal κ x y 0 = 0 := by
  classical
  rw [greenGenFunReal_def, tsum_eq_single 0]
  · simp [Kernel.transProbPow_zero, hxy]
  · intro n hn
    simp [zero_pow hn]

end SpectralDefs

/-! ### 2. Cauchy–Hadamard root test for the Green generating function -/

section CauchyHadamard

variable {V : Type*} [MeasurableSpace V]

private lemma summable_transProbPow_mul_pow_of_nonneg_mul_lt_one (κ : Kernel V V)
    [IsMarkovKernel κ] (x y : V) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r * spectralRadiusAt κ x y < 1) :
    Summable (fun n : ℕ ↦ κ.transProbPow n x y * r ^ n) := by
  rcases hr₀.eq_or_lt with rfl | hr_pos
  · rw [← summable_nat_add_iff 1]
    simp only [pow_succ, mul_zero, summable_zero]
  · set q : ℝ := (r * spectralRadiusAt κ x y + 1) / 2
    have hq_eq : q = (r * spectralRadiusAt κ x y + 1) / 2 := rfl
    have hq_nonneg : 0 ≤ q := by
      have : 0 ≤ r * spectralRadiusAt κ x y := mul_nonneg hr_pos.le (spectralRadiusAt_nonneg κ x y)
      linarith
    have hq_lt_one : q < 1 := by linarith
    have hlt_u : spectralRadiusAt κ x y < q / r := by
      rw [lt_div_iff₀ hr_pos, mul_comm, hq_eq]
      linarith
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (κ.transProbPow n x y) ^ ((n : ℝ)⁻¹) < q / r :=
      Filter.eventually_lt_of_limsup_lt hlt_u (isBoundedUnder_le_rpow_inv_transProbPow κ x y)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (κ.transProbPow_nonneg _ x y) (pow_nonneg hr_pos.le _))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one hq_nonneg hq_lt_one).comp_injective
        (add_left_injective N))
    obtain ⟨hk_lt, hk_ge⟩ := hN (k + N) (Nat.le_add_left N k)
    have hn_ne : k + N ≠ 0 := by omega
    have hpow : κ.transProbPow (k + N) x y ≤ (q / r) ^ (k + N) := by
      have hn_pos : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
      have h1 := Real.rpow_le_rpow (rpow_inv_transProbPow_nonneg κ x y (k + N)) hk_lt.le hn_pos.le
      rw [← Real.rpow_mul (κ.transProbPow_nonneg _ x y), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    calc κ.transProbPow (k + N) x y * r ^ (k + N)
        ≤ (q / r) ^ (k + N) * r ^ (k + N) :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hr_pos.le _)
      _ = q ^ (k + N) := by
          rw [← mul_pow, div_mul_cancel₀ _ hr_pos.ne']

/-- Norm-summability of the Green generating function when `‖z‖ * spectralRadiusAt κ x y < 1`. -/
theorem summable_norm_greenGenFun_of_mul_lt_one (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) {z : ℂ} (hz : ‖z‖ * spectralRadiusAt κ x y < 1) :
    Summable (fun n : ℕ ↦ ‖(κ.transProbPow n x y : ℂ) * z ^ n‖) := by
  have h := summable_transProbPow_mul_pow_of_nonneg_mul_lt_one κ x y (norm_nonneg z) hz
  refine h.congr fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (κ.transProbPow_nonneg n x y), norm_pow]

/-- Summability of the complex Green generating function when
`‖z‖ * spectralRadiusAt κ x y < 1`. -/
theorem summable_greenGenFun_of_mul_lt_one (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) {z : ℂ} (hz : ‖z‖ * spectralRadiusAt κ x y < 1) :
    Summable (fun n : ℕ ↦ (κ.transProbPow n x y : ℂ) * z ^ n) :=
  (summable_norm_greenGenFun_of_mul_lt_one κ x y hz).of_norm

/-- Summability of the real Green generating function when `|r| * spectralRadiusAt κ x y < 1`. -/
theorem summable_greenGenFunReal_of_mul_lt_one (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) {r : ℝ} (hr : |r| * spectralRadiusAt κ x y < 1) :
    Summable (fun n : ℕ ↦ κ.transProbPow n x y * r ^ n) := by
  have h := summable_transProbPow_mul_pow_of_nonneg_mul_lt_one κ x y (abs_nonneg r) hr
  refine Summable.of_norm_bounded (g := fun n ↦ κ.transProbPow n x y * |r| ^ n) h fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (κ.transProbPow_nonneg n x y), abs_pow]

private lemma frequently_one_le_transProbPow_mul_pow_of_one_lt_mul (κ : Kernel V V)
    (x y : V) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : 1 < r * spectralRadiusAt κ x y) :
    ∃ᶠ n : ℕ in Filter.atTop, 1 ≤ κ.transProbPow n x y * r ^ n := by
  have hr_pos : 0 < r := by
    by_contra hle
    have h0 : r = 0 := le_antisymm (not_lt.mp hle) hr₀
    rw [h0, zero_mul] at hr
    linarith
  have hlt : r⁻¹ < spectralRadiusAt κ x y := by
    rw [inv_lt_iff_one_lt_mul₀ hr_pos, mul_comm]
    exact hr
  have hfreq := Filter.frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_rpow_inv_transProbPow κ x y) hlt
  refine (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn_ge⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpow : (r⁻¹) ^ n ≤ κ.transProbPow n x y := by
    have h1 := Real.rpow_le_rpow (inv_nonneg.mpr hr_pos.le) hn_lt.le hn_pos.le
    rw [← Real.rpow_mul (κ.transProbPow_nonneg n x y), inv_mul_cancel₀ hn_pos.ne',
      Real.rpow_one, Real.rpow_natCast] at h1
    exact h1
  calc (1 : ℝ) = (r⁻¹ * r) ^ n := by rw [inv_mul_cancel₀ hr_pos.ne', one_pow]
    _ = (r⁻¹) ^ n * r ^ n := mul_pow _ _ _
    _ ≤ κ.transProbPow n x y * r ^ n :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hr_pos.le _)

/-- Divergence of the complex Green generating function when
`1 < ‖z‖ * spectralRadiusAt κ x y`. -/
theorem not_summable_greenGenFun_of_one_lt_mul (κ : Kernel V V)
    (x y : V) {z : ℂ} (hz : 1 < ‖z‖ * spectralRadiusAt κ x y) :
    ¬ Summable (fun n : ℕ ↦ (κ.transProbPow n x y : ℂ) * z ^ n) := by
  intro hsum
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ‖(κ.transProbPow n x y : ℂ) * z ^ n‖)
      Filter.atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, ‖(κ.transProbPow n x y : ℂ) * z ^ n‖ < 1 :=
    h0.eventually (Iio_mem_nhds zero_lt_one)
  have hfreq := frequently_one_le_transProbPow_mul_pow_of_one_lt_mul κ x y (norm_nonneg z) hz
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hlt).exists
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (κ.transProbPow_nonneg n x y),
    norm_pow] at hn2
  exact (hn1.trans_lt hn2).false

/-- Divergence of the real Green generating function when `1 < |r| * spectralRadiusAt κ x y`. -/
theorem not_summable_greenGenFunReal_of_one_lt_mul (κ : Kernel V V)
    (x y : V) {r : ℝ} (hr : 1 < |r| * spectralRadiusAt κ x y) :
    ¬ Summable (fun n : ℕ ↦ κ.transProbPow n x y * r ^ n) := by
  intro hsum
  have h0 : Filter.Tendsto (fun n : ℕ ↦ |κ.transProbPow n x y * r ^ n|) Filter.atTop (𝓝 0) := by
    simpa only [abs_zero] using hsum.tendsto_atTop_zero.abs
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, |κ.transProbPow n x y * r ^ n| < 1 :=
    h0.eventually (Iio_mem_nhds zero_lt_one)
  have hfreq := frequently_one_le_transProbPow_mul_pow_of_one_lt_mul κ x y (abs_nonneg r) hr
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hlt).exists
  rw [abs_mul, abs_of_nonneg (κ.transProbPow_nonneg n x y), abs_pow] at hn2
  exact (hn1.trans_lt hn2).false

/-- Summability of `greenGenFun` strictly inside the convergence disk
`(‖z‖ : ℝ≥0∞) < greenConvRadius κ x y`. -/
theorem summable_greenGenFun_of_lt_greenConvRadius (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) {z : ℂ} (hz : ENNReal.ofReal ‖z‖ < greenConvRadius κ x y) :
    Summable (fun n : ℕ ↦ (κ.transProbPow n x y : ℂ) * z ^ n) := by
  rw [greenConvRadius_def, ← one_div] at hz
  have hmul : ENNReal.ofReal ‖z‖ * ENNReal.ofReal (spectralRadiusAt κ x y) < 1 :=
    ENNReal.mul_lt_of_lt_div hz
  rw [← ENNReal.ofReal_mul (norm_nonneg z), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hmul
  exact summable_greenGenFun_of_mul_lt_one κ x y hmul

/-- Divergence of `greenGenFun` strictly outside the convergence disk
`greenConvRadius κ x y < (‖z‖ : ℝ≥0∞)`. -/
theorem not_summable_greenGenFun_of_greenConvRadius_lt (κ : Kernel V V)
    (x y : V) {z : ℂ} (hz : greenConvRadius κ x y < ENNReal.ofReal ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ (κ.transProbPow n x y : ℂ) * z ^ n) := by
  have hρ_ne0 : ENNReal.ofReal (spectralRadiusAt κ x y) ≠ 0 := by
    intro h0
    rw [greenConvRadius_def, h0, ENNReal.inv_zero] at hz
    exact (not_lt.mpr le_top) hz
  rw [greenConvRadius_def, ← one_div,
    ENNReal.div_lt_iff (Or.inl hρ_ne0) (Or.inr ENNReal.one_ne_top),
    ← ENNReal.ofReal_mul (norm_nonneg z), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hz
  exact not_summable_greenGenFun_of_one_lt_mul κ x y hz

/-- Identification of the directional spectral radius and Green convergence radius from
convergence on `(0, R)` and divergence on `(R, ∞)`. -/
theorem spectralRadiusAt_eq_of_forall_lt_forall_gt (κ : Kernel V V) [IsMarkovKernel κ]
    (x y : V) {R : ℝ} (hR : 0 < R)
    (hconv : ∀ r ∈ Set.Ioo 0 R, Summable (fun n : ℕ ↦ κ.transProbPow n x y * r ^ n))
    (hdiv : ∀ r > R, ¬ Summable (fun n : ℕ ↦ κ.transProbPow n x y * r ^ n)) :
    spectralRadiusAt κ x y = R⁻¹ ∧ greenConvRadius κ x y = ENNReal.ofReal R := by
  set ρ := spectralRadiusAt κ x y
  have hρ_nonneg : 0 ≤ ρ := spectralRadiusAt_nonneg κ x y
  have hρ_eq : ρ = R⁻¹ := by
    apply le_antisymm
    · by_contra hgt
      have hgt' : R⁻¹ < ρ := lt_of_not_ge hgt
      have hρ_pos : 0 < ρ := (inv_pos.mpr hR).trans hgt'
      have hinv_lt : ρ⁻¹ < R := (inv_lt_comm₀ hR hρ_pos).mp hgt'
      obtain ⟨r, hr1, hr2⟩ := exists_between hinv_lt
      have hr_pos : 0 < r := (inv_pos.mpr hρ_pos).trans hr1
      have hsum := hconv r ⟨hr_pos, hr2⟩
      have hmul : 1 < |r| * ρ := by
        rw [abs_of_pos hr_pos, ← inv_lt_iff_one_lt_mul₀ hρ_pos]
        exact hr1
      exact not_summable_greenGenFunReal_of_one_lt_mul κ x y hmul hsum
    · by_contra hlt
      have hlt' : ρ < R⁻¹ := lt_of_not_ge hlt
      rcases hρ_nonneg.eq_or_lt with hρ0 | hρ_pos
      · have hmul0 : |R + 1| * ρ < 1 := by
          rw [← hρ0, mul_zero]
          exact zero_lt_one
        exact hdiv (R + 1) (lt_add_one R) (summable_greenGenFunReal_of_mul_lt_one κ x y hmul0)
      · have hR_lt : R < ρ⁻¹ := (lt_inv_comm₀ hρ_pos hR).mp hlt'
        obtain ⟨r, hr1, hr2⟩ := exists_between hR_lt
        have hr_pos : 0 < r := hR.trans hr1
        have hmul : |r| * ρ < 1 := by
          rw [abs_of_pos hr_pos]
          calc r * ρ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_right hr2 hρ_pos
            _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
        exact hdiv r hr1 (summable_greenGenFunReal_of_mul_lt_one κ x y hmul)
  refine ⟨hρ_eq, ?_⟩
  change (ENNReal.ofReal ρ)⁻¹ = ENNReal.ofReal R
  rw [hρ_eq, ENNReal.ofReal_inv_of_pos hR, inv_inv]

end CauchyHadamard

/-! ### 3. Independence of endpoints under irreducibility -/

section Irreducible

variable {V : Type*} [MeasurableSpace V]

private lemma spectralRadiusAt_le_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (x₁ y₁ x₂ y₂ : V) :
    spectralRadiusAt κ x₁ y₁ ≤ spectralRadiusAt κ x₂ y₂ := by
  obtain ⟨a, ha⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) x₂ x₁
  obtain ⟨b, hb⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) y₁ y₂
  have ha_pos : 0 < κ.transProbPow a x₂ x₁ := by
    rw [Kernel.transProbPow_def]
    exact ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hb_pos : 0 < κ.transProbPow b y₁ y₂ := by
    rw [Kernel.transProbPow_def]
    exact ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
  set c : ℝ := κ.transProbPow a x₂ x₁ * κ.transProbPow b y₁ y₂
  have hc_pos : 0 < c := mul_pos ha_pos hb_pos
  have hstep : ∀ n : ℕ, c * κ.transProbPow n x₁ y₁ ≤ κ.transProbPow (n + (a + b)) x₂ y₂ := by
    intro n
    have hck : (κ ^ a) x₂ {x₁} * (κ ^ n) x₁ {y₁} * (κ ^ b) y₁ {y₂} ≤
        (κ ^ (a + n + b)) x₂ {y₂} := by
      calc (κ ^ a) x₂ {x₁} * (κ ^ n) x₁ {y₁} * (κ ^ b) y₁ {y₂}
          ≤ (κ ^ (a + n)) x₂ {y₁} * (κ ^ b) y₁ {y₂} := by
            gcongr; exact Kernel.pow_apply_singleton_mul_le_pow_add_apply κ a n x₂ x₁
        _ ≤ (κ ^ (a + n + b)) x₂ {y₂} :=
            Kernel.pow_apply_singleton_mul_le_pow_add_apply κ (a + n) b x₂ y₁
    have hck_real := ENNReal.toReal_mono (measure_ne_top _ _) hck
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Kernel.transProbPow_def,
      ← Kernel.transProbPow_def, ← Kernel.transProbPow_def, ← Kernel.transProbPow_def,
      show a + n + b = n + (a + b) by omega] at hck_real
    linarith [hck_real]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 1) :=
    ((Real.continuous_const_rpow hc_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  obtain ⟨v, hv1, hv2⟩ := exists_between hu
  have hv_pos : 0 < v := (spectralRadiusAt_nonneg κ x₂ y₂).trans_lt hv1
  have hu_pos : 0 < u := hv_pos.trans hv2
  have hvu_lt : v / u < 1 := (div_lt_one hu_pos).mpr hv2
  have hev_c : ∀ᶠ n : ℕ in Filter.atTop, v / u < c ^ ((n : ℝ)⁻¹) :=
    hlim.eventually (Ioi_mem_nhds hvu_lt)
  have hev_f : ∀ᶠ n : ℕ in Filter.atTop,
      (κ.transProbPow (n + (a + b)) x₂ y₂) ^ (((n + (a + b) : ℕ) : ℝ)⁻¹) < v := by
    have hf :=
      Filter.eventually_lt_of_limsup_lt hv1 (isBoundedUnder_le_rpow_inv_transProbPow κ x₂ y₂)
    exact (Filter.tendsto_add_atTop_nat (a + b)).eventually hf
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_rpow_inv_transProbPow κ x₁ y₁) ?_
  filter_upwards [hev_c, hev_f, Filter.eventually_ge_atTop 1] with n hnc hnf hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnm_pos : (0 : ℝ) < (n + (a + b) : ℕ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : (((n + (a + b) : ℕ) : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ :=
    inv_anti₀ hn_pos (by exact_mod_cast Nat.le_add_right n (a + b))
  have hc_pow_pos : 0 < c ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hc_pos _
  have h1 : c ^ ((n : ℝ)⁻¹) * (κ.transProbPow n x₁ y₁) ^ ((n : ℝ)⁻¹) ≤
      (κ.transProbPow (n + (a + b)) x₂ y₂) ^ (((n + (a + b) : ℕ) : ℝ)⁻¹) := by
    calc c ^ ((n : ℝ)⁻¹) * (κ.transProbPow n x₁ y₁) ^ ((n : ℝ)⁻¹)
        = (c * κ.transProbPow n x₁ y₁) ^ ((n : ℝ)⁻¹) :=
          (Real.mul_rpow hc_pos.le (κ.transProbPow_nonneg n x₁ y₁)).symm
      _ ≤ (κ.transProbPow (n + (a + b)) x₂ y₂) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (mul_nonneg hc_pos.le (κ.transProbPow_nonneg n x₁ y₁)) (hstep n)
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ (κ.transProbPow (n + (a + b)) x₂ y₂) ^ (((n + (a + b) : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_ge' (κ.transProbPow_nonneg _ x₂ y₂)
            (κ.transProbPow_le_one _ x₂ y₂) (inv_nonneg.mpr hnm_pos.le) hexp_le
  have h2 : v < c ^ ((n : ℝ)⁻¹) * u := by
    rw [div_lt_iff₀ hu_pos] at hnc
    linarith
  have h3 : c ^ ((n : ℝ)⁻¹) * (κ.transProbPow n x₁ y₁) ^ ((n : ℝ)⁻¹) < c ^ ((n : ℝ)⁻¹) * u :=
    (h1.trans_lt hnf).trans h2
  exact ((mul_lt_mul_iff_right₀ hc_pow_pos).mp h3).le

/-- For a counting-measure irreducible Markov kernel, `spectralRadiusAt κ x y` is independent of
`(x, y)`. -/
theorem spectralRadiusAt_eq_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (x₁ y₁ x₂ y₂ : V) :
    spectralRadiusAt κ x₁ y₁ = spectralRadiusAt κ x₂ y₂ :=
  le_antisymm (spectralRadiusAt_le_of_isIrreducible κ x₁ y₁ x₂ y₂)
    (spectralRadiusAt_le_of_isIrreducible κ x₂ y₂ x₁ y₁)

/-- For a counting-measure irreducible Markov kernel, the Green convergence radius
`greenConvRadius κ x y` is independent of `(x, y)`. -/
theorem greenConvRadius_eq_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (x₁ y₁ x₂ y₂ : V) :
    greenConvRadius κ x₁ y₁ = greenConvRadius κ x₂ y₂ := by
  rw [greenConvRadius_def, greenConvRadius_def,
    spectralRadiusAt_eq_of_isIrreducible κ x₁ y₁ x₂ y₂]

/-- For a counting-measure irreducible Markov kernel, the diagonal spectral radius
`spectralRadius κ x` is independent of `x`. -/
theorem spectralRadius_eq_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (x y : V) :
    spectralRadius κ x = spectralRadius κ y := by
  rw [spectralRadius_def, spectralRadius_def]
  exact spectralRadiusAt_eq_of_isIrreducible κ x x y y

end Irreducible

/-! ### 4. First-return probabilities, generating functions, and renewal equations -/

section FirstReturn

variable {V : Type*} [MeasurableSpace V]

/-- First-return probability $f^{(n)}(x, x) = \mathbb{P}_x(\tau_x^+ = n)$ of returning to `x`
at positive time `n` for the chain started at `x`. -/
noncomputable def firstReturnProb (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (n : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x) κ).real
    {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)}

/-- Definitional unfolding of `Papers.arxiv_2207_06685.firstReturnProb`. -/
lemma firstReturnProb_def (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (n : ℕ) :
    firstReturnProb κ x n = (markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)} := rfl

/-- The zeroth first-return probability vanishes since the first return time is at least `1`. -/
@[simp, grind =]
lemma firstReturnProb_zero (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    firstReturnProb κ x 0 = 0 := by
  rw [firstReturnProb_def]
  have hempty : {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = ((0 : ℕ) : WithTop ℕ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle : (1 : WithTop ℕ) ≤ hittingAfter (fun k (ω : ℕ → V) ↦ ω k) {x} 1 ω :=
      le_hittingAfter ω
    intro h0
    rw [h0] at hle
    exact (by decide : ¬ ((1 : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ))) hle
  rw [hempty, measureReal_empty]

/-- Every first-return probability is nonnegative. -/
lemma firstReturnProb_nonneg (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (n : ℕ) :
    0 ≤ firstReturnProb κ x n :=
  measureReal_nonneg

/-- Every first-return probability is at most `1`. -/
lemma firstReturnProb_le_one (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (n : ℕ) :
    firstReturnProb κ x n ≤ 1 :=
  measureReal_le_one

private lemma isStoppingTime_hittingAfter_singleton [MeasurableSingletonClass V] (x : V) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V))
      (hittingAfter (fun k (ω : ℕ → V) ↦ ω k) {x} 1) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x)

private lemma measurableSet_hittingAfter_eq [MeasurableSingletonClass V] (x : V) (n : ℕ) :
    MeasurableSet {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)} :=
  (measurableSet_singleton (n : WithTop ℕ)).preimage
    (isStoppingTime_hittingAfter_singleton x).measurable'

omit [MeasurableSpace V] in
private lemma iUnion_hittingAfter_eq (x : V) :
    (⋃ n : ℕ, {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)}) =
      {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {x} 1 ω ≠ ⊤} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ne_eq, WithTop.ne_top_iff_exists]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma tsum_markovChainLaw_hittingAfter_eq (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) :
    ∑' n : ℕ, (markovChainLaw (Measure.dirac x) κ)
        {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)} =
      (markovChainLaw (Measure.dirac x) κ)
        {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω ≠ ⊤} := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {x} 1 ω = (n : WithTop ℕ)}) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω hm hn ↦ hmn (WithTop.coe_injective (hm.symm.trans hn))
  rw [← measure_iUnion hdisj (measurableSet_hittingAfter_eq x), iUnion_hittingAfter_eq]

/-- First-return probabilities are summable over `n : ℕ`. -/
lemma summable_firstReturnProb (κ : Kernel V V) [IsMarkovKernel κ] [MeasurableSingletonClass V]
    (x : V) : Summable (fun n : ℕ ↦ firstReturnProb κ x n) :=
  ENNReal.summable_toReal
    (by rw [tsum_markovChainLaw_hittingAfter_eq]; exact measure_ne_top _ _)

/-- Total first-return probability $\sum_{n=0}^{\infty} f^{(n)}(x, x)$ equals the probability of
eventually returning to `x` at a positive time. -/
theorem tsum_firstReturnProb_eq (κ : Kernel V V) [IsMarkovKernel κ] [MeasurableSingletonClass V]
    (x : V) :
    ∑' n : ℕ, firstReturnProb κ x n =
      (markovChainLaw (Measure.dirac x) κ).real
        {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω ≠ ⊤} := by
  simp only [firstReturnProb_def, Measure.real]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), tsum_markovChainLaw_hittingAfter_eq]

/-- A state `x` is recurrent if and only if its first-return probabilities sum to `1`. -/
theorem isRecurrent_iff_tsum_firstReturnProb_eq_one (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) :
    κ.IsRecurrent x ↔ ∑' n : ℕ, firstReturnProb κ x n = 1 := by
  rw [Kernel.isRecurrent_iff, tsum_firstReturnProb_eq, Measure.real, ENNReal.toReal_eq_one_iff]

/-- Complex-variable first-return generating function
$U(x, x \mid z) = \sum_{n=0}^{\infty} f^{(n)}(x, x) z^n$. -/
noncomputable def firstReturnGenFun (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (firstReturnProb κ x n : ℂ) * z ^ n

/-- Definitional unfolding of `Papers.arxiv_2207_06685.firstReturnGenFun`. -/
lemma firstReturnGenFun_def (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (z : ℂ) :
    firstReturnGenFun κ x z = ∑' n : ℕ, (firstReturnProb κ x n : ℂ) * z ^ n := rfl

/-- Real-variable first-return generating function
$U(x, x \mid r) = \sum_{n=0}^{\infty} f^{(n)}(x, x) r^n$. -/
noncomputable def firstReturnGenFunReal (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (r : ℝ) : ℝ :=
  ∑' n : ℕ, firstReturnProb κ x n * r ^ n

/-- Definitional unfolding of `Papers.arxiv_2207_06685.firstReturnGenFunReal`. -/
lemma firstReturnGenFunReal_def (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (r : ℝ) :
    firstReturnGenFunReal κ x r = ∑' n : ℕ, firstReturnProb κ x n * r ^ n := rfl

/-- At `z = 0`, the complex first-return generating function vanishes. -/
@[simp, grind =]
lemma firstReturnGenFun_zero (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    firstReturnGenFun κ x 0 = 0 := by
  rw [firstReturnGenFun_def, tsum_congr (fun n ↦ ?_), tsum_zero]
  cases n with
  | zero => simp [firstReturnProb_zero]
  | succ n => simp

/-- At `r = 0`, the real first-return generating function vanishes. -/
@[simp, grind =]
lemma firstReturnGenFunReal_zero (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    firstReturnGenFunReal κ x 0 = 0 := by
  rw [firstReturnGenFunReal_def, tsum_congr (fun n ↦ ?_), tsum_zero]
  cases n with
  | zero => simp [firstReturnProb_zero]
  | succ n => simp

/-- Evaluating `firstReturnGenFun` at a real scalar agrees with casting `firstReturnGenFunReal`. -/
lemma firstReturnGenFun_ofReal_eq_ofReal (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (r : ℝ) :
    firstReturnGenFun κ x (r : ℂ) = (firstReturnGenFunReal κ x r : ℂ) := by
  rw [firstReturnGenFun_def, firstReturnGenFunReal_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- At `r = 1`, `firstReturnGenFunReal κ x 1` equals the return probability
$\mathbb{P}_x(\tau_x^+ < \infty)$. -/
lemma firstReturnGenFunReal_one (κ : Kernel V V) [IsMarkovKernel κ] [MeasurableSingletonClass V]
    (x : V) :
    firstReturnGenFunReal κ x 1 =
      (markovChainLaw (Measure.dirac x) κ).real
        {ω | hittingAfter (fun k ω ↦ ω k) {x} 1 ω ≠ ⊤} := by
  rw [firstReturnGenFunReal_def]
  simp only [one_pow, mul_one]
  exact tsum_firstReturnProb_eq κ x

/-- For `|r| ≤ 1`, the first-return generating series converges absolutely. -/
lemma summable_firstReturnGenFunReal_of_abs_le_one (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun n : ℕ ↦ firstReturnProb κ x n * r ^ n) := by
  refine Summable.of_norm_bounded (summable_firstReturnProb κ x) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (firstReturnProb_nonneg κ x n), abs_pow]
  exact mul_le_of_le_one_right (firstReturnProb_nonneg κ x n) (pow_le_one₀ (abs_nonneg r) hr)

/-- **Strong-Markov renewal identity** for return transition probabilities:
$p_{n + 1}(x, x) = \sum_{k=0}^{n} f^{(k + 1)}(x, x) p_{n - k}(x, x)$. -/
theorem transProbPow_succ_self_eq_sum_firstReturnProb (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) (n : ℕ) :
    κ.transProbPow (n + 1) x x =
      ∑ k ∈ Finset.range (n + 1), firstReturnProb κ x (k + 1) * κ.transProbPow (n - k) x x := by
  let P := markovChainLaw (Measure.dirac x) κ
  let τ : (ℕ → V) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) {x} 1
  let θ : (ℕ → V) → (ℕ → V) := stoppedValue (fun m ↦ (shift V)^[m]) τ
  let E : ℕ → Set (ℕ → V) := fun k ↦ {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ)}
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) τ :=
    isStoppingTime_hittingAfter_singleton x
  have hE_stop : ∀ k, MeasurableSet[hτ.measurableSpace] (E k) := fun k ↦
    hτ.measurableSet_eq_of_countable' (k + 1)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ hτ.measurableSpace_le _ (hE_stop k)
  have hX_meas : MeasurableSet {ω : ℕ → V | ω (n + 1) = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply (n + 1))
  have hpart : {ω : ℕ → V | ω (n + 1) = x} =
      ⋃ k ∈ Finset.range (n + 1), (E k ∩ {ω | ω (n + 1) = x}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, exists_prop]
    constructor
    · intro hω
      have hle : τ ω ≤ ((n + 1 : ℕ) : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.le_add_left 1 n) (Set.mem_singleton_iff.mpr hω)
      have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm1 : 1 ≤ m :=
        WithTop.coe_le_coe.mp (hm ▸ le_hittingAfter (u := fun k ω ↦ ω k) (s := {x}) (n := 1) ω)
      have hmn : m ≤ n + 1 := WithTop.coe_le_coe.mp (hm ▸ hle)
      refine ⟨m - 1, by omega, ?_, hω⟩
      change τ ω = (((m - 1 + 1 : ℕ)) : WithTop ℕ)
      rw [Nat.sub_add_cancel hm1]
      exact hm.symm
    · rintro ⟨_, _, _, hω⟩
      exact hω
  have hdisj : Set.Pairwise (↑(Finset.range (n + 1)))
      (Function.onFun Disjoint fun k ↦ E k ∩ {ω : ℕ → V | ω (n + 1) = x}) := by
    intro k₁ _ k₂ _ hk
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hk ?_
    exact Nat.succ_injective (WithTop.coe_injective (h1.1.symm.trans h2.1))
  have hterm : ∀ k ∈ Finset.range (n + 1),
      P (E k ∩ {ω | ω (n + 1) = x}) = P (E k) * P {η : ℕ → V | η (n - k) = x} := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let B : Set (ℕ → V) := {η | η (n - k) = x}
    have hB : MeasurableSet B := (measurableSet_singleton x).preimage (measurable_pi_apply (n - k))
    have hsm : ((P.restrict (E k ∩ {ω | τ ω ≠ ⊤})).map θ) = P (E k ∩ {ω | τ ω ≠ ⊤}) • P := by
      refine Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
        (Measure.dirac x) κ hτ (hE_stop k) (y := x) fun ω hω ↦ ?_
      have hτ_eq : τ ω = ((k + 1 : ℕ) : WithTop ℕ) := hω.1
      have hmem := hittingAfter_mem_set_of_ne_top (u := fun k (ω : ℕ → V) ↦ ω k)
        (s := {x}) (n := 1) hω.2
      change stoppedValue (fun m (ω : ℕ → V) ↦ ω m) τ ω ∈ ({x} : Set V) at hmem
      rw [stoppedValue_of_eq hτ_eq] at hmem ⊢
      exact Set.mem_singleton_iff.mp hmem
    have hEk_inter : E k ∩ {ω | τ ω ≠ ⊤} = E k := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, and_iff_left_iff_imp, E]
      intro hEq; rw [hEq]; exact WithTop.coe_ne_top
    have hpre : E k ∩ θ ⁻¹' B = E k ∩ {ω | ω (n + 1) = x} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B]
      refine and_congr_right fun hωE ↦ ?_
      have hτ_eq : τ ω = ((k + 1 : ℕ) : WithTop ℕ) := hωE
      have hτ_some : τ ω = WithTop.some (k + 1) := by simpa only [Nat.cast_withTop] using hτ_eq
      change (stoppedValue (fun m ↦ (shift V)^[m]) τ ω) (n - k) = x ↔ ω (n + 1) = x
      rw [stoppedValue_of_eq hτ_some, shift_iterate_apply, show n - k + (k + 1) = n + 1 by omega]
    have hθ_meas : Measurable θ :=
      measurable_stoppedValue_of_countable (fun m ↦ measurable_shift_iterate m) hτ.measurable'
    have hB_eval := congrArg (fun m ↦ m B) hsm
    rw [Measure.map_apply hθ_meas hB, Measure.restrict_apply (hB.preimage hθ_meas), hEk_inter,
      Set.inter_comm (θ ⁻¹' B) (E k), hpre, smul_apply, smul_eq_mul] at hB_eval
    exact hB_eval
  have hP_succ : P {ω : ℕ → V | ω (n + 1) = x} = (κ ^ (n + 1)) x {x} := by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ (n + 1)).measurable]
  have hP_sub : ∀ k, P {η : ℕ → V | η (n - k) = x} = (κ ^ (n - k)) x {x} := fun k ↦ by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ (n - k)).measurable]
  rw [Kernel.transProbPow_def, ← hP_succ, hpart,
    measure_biUnion_finset hdisj (fun k _ ↦ (hE_meas k).inter hX_meas),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hterm k hk, ENNReal.toReal_mul, hP_sub k, firstReturnProb_def,
    Kernel.transProbPow_def, Measure.real]

private lemma transProbPow_mul_pow_succ_eq_sum (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) (r : ℝ) (n : ℕ) :
    κ.transProbPow (n + 1) x x * r ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (firstReturnProb κ x (k + 1) * r ^ (k + 1)) *
          (κ.transProbPow (n - k) x x * r ^ (n - k)) := by
  rw [transProbPow_succ_self_eq_sum_firstReturnProb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : r ^ (n + 1) = r ^ (k + 1) * r ^ (n - k) := by
    rw [← _root_.pow_add, show k + 1 + (n - k) = n + 1 by omega]
  rw [hexp]
  ring

private lemma cauchy_prod_renewal_eq {𝕜 : Type*} [NormedRing 𝕜] [CompleteSpace 𝕜]
    {f u : ℕ → 𝕜} (hf0 : f 0 = 0) (hu0 : u 0 = 1)
    (hrec : ∀ n : ℕ, u (n + 1) = ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k))
    (hfnorm : Summable (fun n : ℕ ↦ ‖f n‖)) (hunorm : Summable (fun n : ℕ ↦ ‖u n‖)) :
    (1 - ∑' n : ℕ, f n) * (∑' n : ℕ, u n) = 1 := by
  have hu : Summable u := hunorm.of_norm
  have hprod : (∑' n : ℕ, f n) * (∑' n : ℕ, u n) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * u (n - k) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfnorm hunorm
  have hterm0 : (∑ k ∈ Finset.range (0 + 1), f k * u (0 - k)) = 0 := by simp [hf0]
  have hterm_succ : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1 + 1), f k * u (n + 1 - k)) = u (n + 1) := fun n ↦ by
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
    simpa only [Nat.succ_sub_succ] using (hrec n).symm
  have hsum_prod : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k * u (n - k)) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hterm_succ]
    exact (summable_nat_add_iff 1).mpr hu
  rw [hsum_prod.tsum_eq_zero_add, hterm0, zero_add] at hprod
  simp_rw [hterm_succ] at hprod
  rw [sub_mul, one_mul, hprod, hu.tsum_eq_zero_add, hu0, add_sub_cancel_right]

private lemma cauchy_prod_firstReturnProb_transProbPow_real (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) {r : ℝ}
    (hsf : Summable (fun n : ℕ ↦ firstReturnProb κ x n * r ^ n))
    (hsg : Summable (fun n : ℕ ↦ κ.transProbPow n x x * r ^ n)) :
    (1 - firstReturnGenFunReal κ x r) * greenGenFunReal κ x x r = 1 := by
  rw [firstReturnGenFunReal_def, greenGenFunReal_def]
  exact cauchy_prod_renewal_eq
    (by simp [firstReturnProb_zero])
    (by classical simp [Kernel.transProbPow_zero])
    (transProbPow_mul_pow_succ_eq_sum κ x r) hsf.norm hsg.norm

/-- If the real first-return generating function converges at `r ≥ 0` with value `< 1`, then the
real diagonal Green generating function also converges at `r` and equals
`(1 - firstReturnGenFunReal κ x r)⁻¹`. -/
theorem summable_transProbPow_mul_pow_of_firstReturnGenFunReal_lt_one (κ : Kernel V V)
    [IsMarkovKernel κ] [MeasurableSingletonClass V] (x : V) {r : ℝ} (hr₀ : 0 ≤ r)
    (hsf : Summable (fun n : ℕ ↦ firstReturnProb κ x n * r ^ n))
    (hlt : firstReturnGenFunReal κ x r < 1) :
    Summable (fun n : ℕ ↦ κ.transProbPow n x x * r ^ n) ∧
      greenGenFunReal κ x x r = (1 - firstReturnGenFunReal κ x r)⁻¹ := by
  let f : ℕ → ℝ := fun n ↦ firstReturnProb κ x n * r ^ n
  let u : ℕ → ℝ := fun n ↦ κ.transProbPow n x x * r ^ n
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (firstReturnProb_nonneg κ x n) (pow_nonneg hr₀ n)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg (κ.transProbPow_nonneg n x x) (pow_nonneg hr₀ n)
  have hu0 : u 0 = 1 := by classical simp [u, Kernel.transProbPow_zero]
  have h1F_pos : 0 < 1 - firstReturnGenFunReal κ x r := sub_pos.mpr hlt
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, u n ≤ (1 - firstReturnGenFunReal κ x r)⁻¹ := by
    intro N
    cases N with
    | zero => simp [inv_nonneg.mpr h1F_pos.le]
    | succ M =>
      set S : ℝ := ∑ n ∈ Finset.range (M + 1), u n
      have hS_split : S = 1 + ∑ m ∈ Finset.range M, u (m + 1) := by
        dsimp [S]
        rw [Finset.sum_range_succ', hu0, add_comm]
      have hdouble : ∑ m ∈ Finset.range M, u (m + 1) =
          ∑ k ∈ Finset.range M, f (k + 1) * ∑ j ∈ Finset.range (M - k), u j := by
        calc ∑ m ∈ Finset.range M, u (m + 1)
            = ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (m + 1), f (k + 1) * u (m - k) :=
              Finset.sum_congr rfl fun m _ ↦ transProbPow_mul_pow_succ_eq_sum κ x r m
          _ = ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range M,
                if k ≤ m then f (k + 1) * u (m - k) else 0 :=
              Finset.sum_congr rfl fun m hm ↦ by
                have hm_lt : m < M := Finset.mem_range.mp hm
                rw [← Finset.sum_filter, show (Finset.range M).filter (· ≤ m) = Finset.range (m + 1)
                  from by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
          _ = ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range M,
                if k ≤ m then f (k + 1) * u (m - k) else 0 := Finset.sum_comm
          _ = ∑ k ∈ Finset.range M, f (k + 1) * ∑ j ∈ Finset.range (M - k), u j := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_lt : k < M := Finset.mem_range.mp hk
              rw [← Finset.sum_filter, show (Finset.range M).filter (k ≤ ·) = Finset.Ico k M
                  from by ext m; simp only [Finset.mem_filter, Finset.mem_range,
                    Finset.mem_Ico]; omega,
                ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
              exact congrArg (f (k + 1) * ·)
                (Finset.sum_congr rfl fun j _ ↦ by rw [show k + j - k = j by omega])
      have hsub_sum : ∀ k ∈ Finset.range M, ∑ j ∈ Finset.range (M - k), u j ≤ S := fun k _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ ↦ hu_nn j
      have hf_sum : ∑ k ∈ Finset.range M, f (k + 1) ≤ firstReturnGenFunReal κ x r := by
        have h1 : ∑ k ∈ Finset.range M, f (k + 1) = (∑ n ∈ Finset.range (M + 1), f n) - f 0 := by
          rw [Finset.sum_range_succ']; ring
        have hf0 : f 0 = 0 := by simp [f, firstReturnProb_zero]
        rw [h1, hf0, sub_zero, firstReturnGenFunReal_def]
        exact hsf.sum_le_tsum (Finset.range (M + 1)) fun n _ ↦ hf_nn n
      have hS_le : S ≤ 1 + firstReturnGenFunReal κ x r * S := by
        calc S = 1 + ∑ k ∈ Finset.range M, f (k + 1) * ∑ j ∈ Finset.range (M - k), u j := by
              rw [hS_split, hdouble]
          _ ≤ 1 + ∑ k ∈ Finset.range M, f (k + 1) * S := by
              gcongr with k hk; exacts [hf_nn (k + 1), hsub_sum k hk]
          _ = 1 + (∑ k ∈ Finset.range M, f (k + 1)) * S := by rw [← Finset.sum_mul]
          _ ≤ 1 + firstReturnGenFunReal κ x r * S := by
              gcongr; exact Finset.sum_nonneg fun j _ ↦ hu_nn j
      have hmul_le : (1 - firstReturnGenFunReal κ x r) * S ≤ 1 := by linarith
      rw [← one_div, le_div_iff₀ h1F_pos, mul_comm]
      exact hmul_le
  have hsg : Summable u := summable_of_sum_range_le hu_nn hbound
  exact ⟨hsg,
    eq_inv_of_mul_eq_one_right (cauchy_prod_firstReturnProb_transProbPow_real κ x hsf hsg)⟩

/-- **Strong-Markov Green-to-first-return renewal theorem** (complex form): whenever
`firstReturnGenFunReal κ x ‖z‖ < 1` with summable first-return series at `‖z‖`, the diagonal
Green series converges at `z` and equals `(1 - firstReturnGenFun κ x z)⁻¹`. -/
theorem greenGenFun_self_eq_inv_one_sub_firstReturnGenFun (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) {z : ℂ}
    (hsf : Summable (fun n : ℕ ↦ firstReturnProb κ x n * ‖z‖ ^ n))
    (hlt : firstReturnGenFunReal κ x ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (κ.transProbPow n x x : ℂ) * z ^ n) ∧
      greenGenFun κ x x z = (1 - firstReturnGenFun κ x z)⁻¹ := by
  have hreal := (summable_transProbPow_mul_pow_of_firstReturnGenFunReal_lt_one κ x
    (norm_nonneg z) hsf hlt).1
  let F : ℕ → ℂ := fun n ↦ (firstReturnProb κ x n : ℂ) * z ^ n
  let U : ℕ → ℂ := fun n ↦ (κ.transProbPow n x x : ℂ) * z ^ n
  have hF_norm : Summable (fun n ↦ ‖F n‖) := hsf.congr fun n ↦ by
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (firstReturnProb_nonneg κ x n), norm_pow]
  have hU_norm : Summable (fun n ↦ ‖U n‖) := hreal.congr fun n ↦ by
    dsimp [U]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (κ.transProbPow_nonneg n x x), norm_pow]
  refine ⟨hU_norm.of_norm, ?_⟩
  have hrec : ∀ n : ℕ, U (n + 1) = ∑ k ∈ Finset.range (n + 1), F (k + 1) * U (n - k) := by
    intro n
    have hc : U (n + 1) = (∑ k ∈ Finset.range (n + 1),
        (firstReturnProb κ x (k + 1) : ℂ) * (κ.transProbPow (n - k) x x : ℂ)) * z ^ (n + 1) := by
      dsimp [U]
      rw [transProbPow_succ_self_eq_sum_firstReturnProb]
      push_cast
      rfl
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : z ^ (n + 1) = z ^ (k + 1) * z ^ (n - k) := by
      rw [← _root_.pow_add, show k + 1 + (n - k) = n + 1 by omega]
    dsimp [F, U]
    rw [hexp]
    ring
  have hmul : (1 - firstReturnGenFun κ x z) * greenGenFun κ x x z = 1 := by
    rw [firstReturnGenFun_def, greenGenFun_def]
    exact cauchy_prod_renewal_eq (by simp [firstReturnProb_zero])
      (by classical simp [Kernel.transProbPow_zero]) hrec hF_norm hU_norm
  exact eq_inv_of_mul_eq_one_right hmul

/-- Converse of the renewal theorem: if the real diagonal Green series converges at `r ≥ 0`, then
the first-return generating function converges at `r` and is strictly less than `1`. -/
theorem firstReturnGenFunReal_lt_one_of_summable_transProbPow (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) {r : ℝ} (hr₀ : 0 ≤ r)
    (hsg : Summable (fun n : ℕ ↦ κ.transProbPow n x x * r ^ n)) :
    Summable (fun n : ℕ ↦ firstReturnProb κ x n * r ^ n) ∧ firstReturnGenFunReal κ x r < 1 := by
  let f : ℕ → ℝ := fun n ↦ firstReturnProb κ x n * r ^ n
  let u : ℕ → ℝ := fun n ↦ κ.transProbPow n x x * r ^ n
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (firstReturnProb_nonneg κ x n) (pow_nonneg hr₀ n)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg (κ.transProbPow_nonneg n x x) (pow_nonneg hr₀ n)
  have hu0 : u 0 = 1 := by classical simp [u, Kernel.transProbPow_zero]
  have hle : ∀ n : ℕ, f n ≤ u n := by
    intro n
    cases n with
    | zero =>
      have hf0 : f 0 = 0 := by simp [f, firstReturnProb_zero]
      linarith [hf0, hu0]
    | succ m =>
      have hterm_eq : f (m + 1) = f (m + 1) * u (m - m) := by
        rw [Nat.sub_self, hu0, mul_one]
      rw [hterm_eq]
      change f (m + 1) * u (m - m) ≤ κ.transProbPow (m + 1) x x * r ^ (m + 1)
      rw [transProbPow_mul_pow_succ_eq_sum κ x r m]
      exact Finset.single_le_sum (f := fun k ↦ f (k + 1) * u (m - k))
        (fun k _ ↦ mul_nonneg (hf_nn (k + 1)) (hu_nn (m - k)))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hsf : Summable f := Summable.of_nonneg_of_le hf_nn hle hsg
  refine ⟨hsf, ?_⟩
  have heq := cauchy_prod_firstReturnProb_transProbPow_real κ x hsf hsg
  have hG_ge : 1 ≤ greenGenFunReal κ x x r := by
    rw [greenGenFunReal_def, ← hu0]
    exact hsg.le_tsum 0 (fun n _ ↦ hu_nn n)
  have hG_pos : 0 < greenGenFunReal κ x x r := zero_lt_one.trans_le hG_ge
  have h1F_pos : 0 < 1 - firstReturnGenFunReal κ x r :=
    (mul_pos_iff_of_pos_right hG_pos).mp (heq.symm ▸ zero_lt_one)
  linarith

/-- Inside the spectral disk `‖z‖ * spectralRadius κ x < 1`, the diagonal Green function
satisfies `greenGenFun κ x x z = (1 - firstReturnGenFun κ x z)⁻¹`. -/
theorem greenGenFun_self_eq_inv_one_sub_firstReturnGenFun_of_mul_lt_one (κ : Kernel V V)
    [IsMarkovKernel κ] [MeasurableSingletonClass V] (x : V) {z : ℂ}
    (hz : ‖z‖ * spectralRadius κ x < 1) :
    greenGenFun κ x x z = (1 - firstReturnGenFun κ x z)⁻¹ := by
  have hmul : |‖z‖| * spectralRadiusAt κ x x < 1 := by
    simpa only [abs_norm, spectralRadius_def] using hz
  have hsg := summable_greenGenFunReal_of_mul_lt_one κ x x hmul
  obtain ⟨hsf, hlt⟩ := firstReturnGenFunReal_lt_one_of_summable_transProbPow κ x (norm_nonneg z) hsg
  exact (greenGenFun_self_eq_inv_one_sub_firstReturnGenFun κ x hsf hlt).2

/-- Every recurrent state has diagonal spectral radius equal to `1`. -/
theorem spectralRadius_eq_one_of_isRecurrent (κ : Kernel V V) [IsMarkovKernel κ]
    [MeasurableSingletonClass V] (x : V) (hrec : κ.IsRecurrent x) :
    spectralRadius κ x = 1 := by
  refine le_antisymm (spectralRadius_le_one κ x) ?_
  by_contra hlt
  have hlt' : spectralRadius κ x < 1 := lt_of_not_ge hlt
  have hmul : |(1 : ℝ)| * spectralRadiusAt κ x x < 1 := by
    simpa [spectralRadius_def] using hlt'
  have hsum := summable_greenGenFunReal_of_mul_lt_one κ x x hmul
  have hlt1 := (firstReturnGenFunReal_lt_one_of_summable_transProbPow κ x zero_le_one hsum).2
  have heq1 : firstReturnGenFunReal κ x 1 = 1 := by
    rw [firstReturnGenFunReal_def]
    simpa only [one_pow, mul_one] using (isRecurrent_iff_tsum_firstReturnProb_eq_one κ x).mp hrec
  linarith

end FirstReturn

/-! ### 5. Concrete sanity witness on symmetric nearest-neighbor integer walk -/

/-- The symmetric nearest-neighbor walk on `ℤ` (`p = 1 / 2`) has spectral radius `1` at `0`. -/
theorem spectralRadius_integerWalk_half :
    spectralRadius (integerWalk ⟨1 / 2, by norm_num⟩) (0 : ℤ) = 1 :=
  spectralRadius_eq_one_of_isRecurrent (integerWalk ⟨1 / 2, by norm_num⟩) 0
    ((integerWalk_isRecurrent_iff _ 0).mpr rfl)

end Papers.arxiv_2207_06685
