module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Papers.arxiv_2205_00708.Defs
public import Papers.arxiv_2205_00708.TensorSigmaApprox
public import Papers.arxiv_2205_00708.ZToWDecomposition

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Encodable
import Papers.arxiv_2205_00708.BarbourChenConcentration
import TauCeti.Probability.Cdf

/-!
# Section 11.2: Preliminary Berry–Esseen Estimate (Proposition `p11.1`)

Formalizes Section 11.2 of `arXiv:2205.00708v3`: the permutation-mixture Hoeffding decomposition
of `⟨θ, X⟩`, Claims `c11.2`–`c11.4` (`\label{e11.16}`, `\label{e11.25}`, `\label{e11.27}`), a
sharpened preliminary Berry–Esseen bound (`preliminary_berry_esseen_tight` with coefficient `11/3`
obtained by taking threshold `1/3` in the variance-concentration event `Γ`), and verbatim
Proposition `p11.1` (`preliminary_berry_esseen`, `\label{e11.1}`–`\label{e11.5}`).

## Main declarations

- `sum_abs_sub_avg_cube_le`: sharp deterministic cubic centering inequality
  `∑ p, |z p - (∑ q, z q) / n|^3 ≤ (3 / 2) * ∑ p, |z p|^3`.
- `permLambda`, `decompWeight_eq_choose_mul_one_add`, `abs_permLambda_le`: relative weight error
  `λ_s` with `|λ_s| ≤ κ(d) / 20`.
- `claim_c11_2` (`\label{c11.2}`, `\label{e11.16}`), `claim_c11_3` (`\label{c11.3}`,
  `\label{e11.25}`), `claim_c11_4` (`\label{c11.4}`, `\label{e11.27}`).
- `preliminary_berry_esseen_tight`: tightened Proposition `p11.1` with coefficient `11 / 3` in
  `E₁'`.
- `preliminary_berry_esseen`: verbatim Proposition `p11.1` (`\label{e11.1}`–`\label{e11.5}`).

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsec11.2}`, `\label{p11.1}` (`\label{e11.1}`–`\label{e11.5}`),
  `\label{c11.2}`–`\label{c11.4}` (`\label{e11.16}`, `\label{e11.25}`, `\label{e11.27}`),
  `\label{e11.6}`–`\label{e11.32}`.

## Formalization notes

- In `\label{e11.26}` (line 2476), centering `A_{[1]}[X](p) - X̄` does not have `L^3`-norm at most
  `K^{1/3}` by the triangle inequality alone; using the sharp deterministic cubic centering bound
  `∑_p |z_p - z̄|^3 ≤ (3/2) ∑_p |z_p|^3` together with `(21/20)^3 * (3/2) = 27783/16000 ≤ 2`
  proves Claim `\label{c11.3}` (`\label{e11.25}`) verbatim.
- In `\label{e11.32}` (line 2530), the exponent on `‖H[S_{[s]}[θ]]‖_s` is printed as `2` instead of
  `1`; the proposition statement `\label{e11.5}` (line 2304) has the correct exponent `1`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Elementary Algebraic, Cubic Centering, and `κ(d)` Bounds -/

section ElementaryHelpers

private lemma abs_sub_cube_le_three_halves_of_nonneg (z m : ℝ) (hm : 0 ≤ m) :
    |z - m| ^ 3 ≤ (3 / 2 : ℝ) * |z| ^ 3 - 6 * m ^ 2 * (z - m) := by
  by_cases hz0 : z ≤ 0
  · set t : ℝ := -z; have ht : 0 ≤ t := neg_nonneg.mpr hz0
    rw [show |z - m| = t + m by rw [abs_of_nonpos (by linarith)]; linarith,
      abs_of_nonpos hz0, show z - m = -(t + m) by linarith]
    have hnn : 0 ≤ (1 / 2 : ℝ) * t * (t - (7 / 2 : ℝ) * m) ^ 2 +
        (1 / 2 : ℝ) * m * (t - (25 / 8 : ℝ) * m) ^ 2 + (15 / 128 : ℝ) * m ^ 3 := by positivity
    linarith [show (3 / 2 : ℝ) * t ^ 3 - 6 * m ^ 2 * -(t + m) - (t + m) ^ 3 =
      (1 / 2 : ℝ) * t * (t - (7 / 2 : ℝ) * m) ^ 2 +
      (1 / 2 : ℝ) * m * (t - (25 / 8 : ℝ) * m) ^ 2 + (15 / 128 : ℝ) * m ^ 3 by ring]
  · push Not at hz0
    by_cases hzm : z ≤ m
    · rw [abs_of_nonpos (sub_nonpos.mpr hzm), abs_of_pos hz0,
        show (-(z - m)) ^ 3 = (m - z) ^ 3 by ring]
      have hsq : (m - z) ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith [pow_nonneg hz0.le 3, sq_nonneg m, show 0 ≤ m - z by linarith]
    · push Not at hzm; set u : ℝ := z - m; have hu : 0 ≤ u := sub_nonneg.mpr hzm.le
      rw [abs_of_nonneg hu, abs_of_pos hz0, show z = m + u by linarith]
      have hnn : 0 ≤ (1 / 2 : ℝ) * u ^ 3 + (9 / 2 : ℝ) * m * (u - (1 / 6 : ℝ) * m) ^ 2 +
          (11 / 8 : ℝ) * m ^ 3 := by positivity
      linarith [show (3 / 2 : ℝ) * (m + u) ^ 3 - 6 * m ^ 2 * u - u ^ 3 =
        (1 / 2 : ℝ) * u ^ 3 + (9 / 2 : ℝ) * m * (u - (1 / 6 : ℝ) * m) ^ 2 +
        (11 / 8 : ℝ) * m ^ 3 by ring]

/-- **Sharp deterministic cubic centering inequality**: for any `0 < n` and `z : Fin n → ℝ`,
`∑ p, |z p - (∑ q, z q) / n|^3 ≤ (3 / 2) * ∑ p, |z p|^3`. -/
theorem sum_abs_sub_avg_cube_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    ∑ p : Fin n, |z p - (∑ q : Fin n, z q) / (n : ℝ)| ^ 3 ≤
      (3 / 2 : ℝ) * ∑ p : Fin n, |z p| ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set m : ℝ := (∑ q : Fin n, z q) / (n : ℝ)
  have hsum_zero : ∑ p : Fin n, (z p - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [m]; field_simp [hn_pos.ne']; ring
  rcases le_total 0 m with hm | hm
  · calc ∑ p : Fin n, |z p - m| ^ 3
        ≤ ∑ p : Fin n, ((3 / 2 : ℝ) * |z p| ^ 3 - 6 * m ^ 2 * (z p - m)) :=
          Finset.sum_le_sum fun p _ ↦ abs_sub_cube_le_three_halves_of_nonneg (z p) m hm
      _ = (3 / 2 : ℝ) * (∑ p : Fin n, |z p| ^ 3) - 6 * m ^ 2 * (∑ p : Fin n, (z p - m)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (3 / 2 : ℝ) * ∑ p : Fin n, |z p| ^ 3 := by rw [hsum_zero, mul_zero, sub_zero]
  · calc ∑ p : Fin n, |z p - m| ^ 3
        = ∑ p : Fin n, |(-z p) - (-m)| ^ 3 := Finset.sum_congr rfl fun p _ ↦ by
            rw [show (-z p) - (-m) = -(z p - m) by ring, abs_neg]
      _ ≤ ∑ p : Fin n, ((3 / 2 : ℝ) * |-z p| ^ 3 - 6 * (-m) ^ 2 * ((-z p) - (-m))) :=
          Finset.sum_le_sum fun p _ ↦
            abs_sub_cube_le_three_halves_of_nonneg (-z p) (-m) (neg_nonneg.mpr hm)
      _ = (3 / 2 : ℝ) * (∑ p : Fin n, |z p| ^ 3) + 6 * m ^ 2 * (∑ p : Fin n, (z p - m)) := by
          simp_rw [abs_neg, neg_sq, show ∀ p, (-z p) - (-m) = -(z p - m) by intro p; ring,
            mul_neg, sub_neg_eq_add]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (3 / 2 : ℝ) * ∑ p : Fin n, |z p| ^ 3 := by rw [hsum_zero, mul_zero, add_zero]

/-- If `0 ≤ a`, `0 < M`, `0 < α < 1`, and `a ^ α ≤ M`, then `a / M ≤ a ^ (1 - α)`. -/
lemma div_le_rpow_one_sub_of_rpow_le {a M α : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hα : 0 < α ∧ α < 1) (hle : a ^ α ≤ M) : a / M ≤ a ^ (1 - α) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_div, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  · rw [div_le_iff₀ hM]
    calc a = a ^ α * a ^ (1 - α) := by rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]
      _ ≤ M * a ^ (1 - α) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha _)
      _ = a ^ (1 - α) * M := mul_comm _ _

/-- Elementary Cauchy–Schwarz inequality on a probability space: `∫ f ≤ √(∫ f^2)`. -/
lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  set c : ℝ := ∫ ω, f ω ∂P
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := integral_add (hf2.sub (hf.const_mul (2 * c))) (integrable_const (c ^ 2))
  have h2 := integral_sub hf2 (hf.const_mul (2 * c))
  simp only [Pi.sub_apply] at h1 h2
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [integral_const_mul] at h2
  have hpt : ∫ ω, (f ω - c) ^ 2 ∂P = ∫ ω, (f ω ^ 2 - 2 * c * f ω + c ^ 2) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Lower bound `720 ≤ tensorKappa d` for `1 ≤ d`. -/
lemma tensorKappa_ge_720 {d : ℕ} (hd : 1 ≤ d) : (720 : ℝ) ≤ tensorKappa d := by
  rw [tensorKappa_def]
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
  have h18 : (18 : ℝ) ≤ (18 : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 18) hd
  have hfac : (2 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
    exact_mod_cast (show 2 ≤ (2 * d).factorial from
      (by decide : 2 = (2 : ℕ).factorial).trans_le (Nat.factorial_le (by omega)))
  nlinarith [mul_le_mul h18 hfac (by norm_num) (by positivity)]

/-- `6^d * d^2 ≤ tensorKappa d` for `1 ≤ d`. -/
lemma six_pow_mul_sq_le_tensorKappa {d : ℕ} (hd : 1 ≤ d) :
    (6 : ℝ) ^ d * (d : ℝ) ^ 2 ≤ tensorKappa d := by
  rw [tensorKappa_def]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * d)
  have h1 : (6 : ℝ) ^ d * (d : ℝ) ^ 2 ≤ (18 : ℝ) ^ d * (d : ℝ) ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by nlinarith) (sq_nonneg _)
      (by positivity)
  have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 3 * (18 : ℝ) ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ 20 * (d : ℝ) ^ 3 * (18 : ℝ) ^ d by
    positivity)]

/-- `8 * d^2 * 2^d ≤ tensorKappa d` for `1 ≤ d`. -/
lemma eight_mul_sq_mul_two_pow_le_tensorKappa {d : ℕ} (hd : 1 ≤ d) :
    8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d ≤ tensorKappa d := by
  rw [tensorKappa_def]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * d)
  have h1 : (d : ℝ) ^ 2 * (2 : ℝ) ^ d ≤ (d : ℝ) ^ 3 * (18 : ℝ) ^ d :=
    mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (by positivity) (by positivity)
  have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 3 * (18 : ℝ) ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ 20 * (d : ℝ) ^ 3 * (18 : ℝ) ^ d by
    positivity)]

/-- Natural-number inequalities implied by `1 ≤ d` and `tensorKappa d ≤ n`. -/
lemma nat_bounds_of_tensorKappa_le {n d : ℕ} (hd : 1 ≤ d) (hκn : tensorKappa d ≤ (n : ℝ)) :
    720 ≤ n ∧ 2 * d ≤ n ∧ 4 * d ^ 2 ≤ n ∧ 6 ^ d * d ^ 2 ≤ n := by
  have h720 : 720 ≤ n := by exact_mod_cast (tensorKappa_ge_720 hd).trans hκn
  have h6d : 6 ^ d * d ^ 2 ≤ n := by exact_mod_cast (six_pow_mul_sq_le_tensorKappa hd).trans hκn
  have h6_ge : 6 ≤ 6 ^ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 6) hd
  exact ⟨h720, by nlinarith, by nlinarith, h6d⟩

end ElementaryHelpers

/-! ## Order-One Hoeffding Identities and Relative Decomposition Weight Errors `λ_s` -/

section HoeffdingAndWeights

private lemma tensorHoeffdingOp_one_eq {n : ℕ} (hn : 0 < n)
    (a : (Fin 1 → Fin n) → ℝ) (j : Fin n) :
    tensorHoeffdingOp a (fun _ ↦ j) =
      a (fun _ ↦ j) - (∑ p : Fin n, a (fun _ ↦ p)) / (n : ℝ) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  rw [tensorHoeffdingOp_apply, huniv, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ univ)]
  have hEmpty : Finset.univ.filter
      (ExtendsSubset (restrictSubset (∅ : Finset (Fin 1)) (fun _ ↦ j))) = Finset.univ := by
    ext i; simp [extendsSubset_iff]
  have hFull : Finset.univ.filter
      (ExtendsSubset (restrictSubset (Finset.univ : Finset (Fin 1)) (fun _ ↦ j))) =
      {fun _ ↦ j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      extendsSubset_iff, restrictSubset_apply]
    exact ⟨fun h ↦ funext fun r ↦ by fin_cases r; exact h ⟨0, Finset.mem_univ _⟩,
      fun h r ↦ by rw [h]⟩
  have hsum_eq : (∑ k : Fin 1 → Fin n, a k) = ∑ p : Fin n, a (fun _ ↦ p) :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm a).symm
  simp only [Finset.card_empty, Nat.sub_zero, pow_one, tensorAvgOp_apply, tensorSumOp_apply,
    hEmpty, hsum_eq, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, div_one, one_mul,
    hFull, Finset.sum_singleton]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

private lemma sum_tensorHoeffdingOp_one_sq {n : ℕ} (hn : 0 < n) (a : (Fin 1 → Fin n) → ℝ) :
    (∑ j : Fin n, tensorHoeffdingOp a (fun _ ↦ j) ^ 2) =
      (∑ j : Fin n, a (fun _ ↦ j) ^ 2) - (∑ j : Fin n, a (fun _ ↦ j)) ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℝ := ∑ p : Fin n, a (fun _ ↦ p)
  simp_rw [tensorHoeffdingOp_one_eq hn a]
  change (∑ j : Fin n, (a (fun _ ↦ j) - S / (n : ℝ)) ^ 2) =
    (∑ j : Fin n, a (fun _ ↦ j) ^ 2) - S ^ 2 / (n : ℝ)
  simp_rw [show ∀ j : Fin n, (a (fun _ ↦ j) - S / (n : ℝ)) ^ 2 =
    a (fun _ ↦ j) ^ 2 - (2 * S / (n : ℝ)) * a (fun _ ↦ j) + (S / (n : ℝ)) ^ 2 from
    fun _ ↦ by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ j : Fin n, a (fun _ ↦ j) ^ 2) - (2 * S / (n : ℝ)) * S + (n : ℝ) * (S / (n : ℝ)) ^ 2 =
    (∑ j : Fin n, a (fun _ ↦ j) ^ 2) - S ^ 2 / (n : ℝ)
  field_simp [hn0]; ring

private lemma tensorHoeffdingOp_const_mul {n s : ℕ} (c : ℝ) (a : (Fin s → Fin n) → ℝ)
    (i : Fin s → Fin n) :
    tensorHoeffdingOp (fun j ↦ c * a j) i = c * tensorHoeffdingOp a i := by
  simp only [tensorHoeffdingOp_apply, tensorAvgOp_apply, tensorSumOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma tensorHoeffdingOp_tensorSumPrefix_eq {n d s : ℕ} (hn : 0 < n) (hs : s ≤ d)
    (a : (Fin d → Fin n) → ℝ) (i : Fin s → Fin n) :
    (n : ℝ) ^ (d - s) * tensorHoeffdingOp (tensorAvgPrefix hs a) i =
      tensorHoeffdingOp (tensorSumPrefix hs a) i := by
  have hfn : tensorAvgPrefix hs a = fun j ↦ (1 / (n : ℝ) ^ (d - s)) * tensorSumPrefix hs a j :=
    funext fun j ↦ tensorAvgPrefix_apply hs a j
  rw [hfn, tensorHoeffdingOp_const_mul]
  have hpow : (n : ℝ) ^ (d - s) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  field_simp [hpow]

private lemma doubleTensorAvgPrefix_mul {n d s : ℕ} (hs : s ≤ d)
    (θ x : (Fin d → Fin n) → ℝ) (i p : Fin s → Fin n) :
    doubleTensorAvgPrefix hs (fun j q ↦ θ j * x q) i p =
      tensorAvgPrefix hs θ i * tensorAvgPrefix hs x p := by
  simp only [doubleTensorAvgPrefix_apply, tensorAvgPrefix_apply, tensorSumPrefix_apply,
    two_mul, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma isDoubleTensorA5_mul {n d : ℕ} {θ x : (Fin d → Fin n) → ℝ}
    (hθ : IsSymmetricTensor θ) (hx : IsSymmetricTensor x) :
    IsDoubleTensorA5 (fun i p ↦ θ i * x p) :=
  fun i p τ ρ ↦ by dsimp only; rw [hθ i τ, hx p ρ]

private lemma isDoubleTensorA6_mul {n d : ℕ} {θ x : (Fin d → Fin n) → ℝ}
    (hθ : IsVanishingDiagTensor θ) (hx : IsVanishingDiagTensor x) :
    IsDoubleTensorA6 (fun i p ↦ θ i * x p) :=
  fun i p h ↦ by rcases h with hi | hp <;> simp [hθ i, hx p, *]

private lemma filter_extendsPrefix_one {n d : ℕ} (hd : 1 ≤ d) (j : Fin n) :
    Finset.univ.filter (ExtendsPrefix hd (fun _ ↦ j)) =
      Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendsPrefix_iff]
  exact ⟨fun h ↦ h 0, fun h r ↦ by fin_cases r; exact h⟩

private lemma sum_tensorSumPrefix_one {n d : ℕ} (hd : 1 ≤ d) (a : (Fin d → Fin n) → ℝ) :
    (∑ j : Fin n, tensorSumPrefix hd a (fun _ ↦ j)) = ∑ i : Fin d → Fin n, a i := by
  simp_rw [tensorSumPrefix_apply, filter_extendsPrefix_one hd]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) a

private lemma sum_tensorAvgPrefix_one_eq_avg {n d : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (a : (Fin d → Fin n) → ℝ) :
    (∑ j : Fin n, tensorAvgPrefix hd a (fun _ ↦ j)) / (n : ℝ) =
      (1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, a i := by
  simp only [tensorAvgPrefix_apply, ← Finset.mul_sum, sum_tensorSumPrefix_one hd a]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) by
    rw [← pow_succ, show d - 1 + 1 = d by omega]]
  field_simp [hn0]

private lemma sum_tensorSumPrefix_one_sq {n d : ℕ} (hd : 1 ≤ d) (θ : (Fin d → Fin n) → ℝ) :
    (∑ j : Fin n, tensorSumPrefix hd θ (fun _ ↦ j) ^ 2) = tensorSeminorm 1 hd θ ^ 2 := by
  rw [tensorSeminorm_sq, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]; rfl

/-- Relative decomposition weight error `λ_s` satisfying `w_{s,d} = C(d, s) * (1 + λ_s / n)`. -/
noncomputable def permLambda (n s d : ℕ) : ℝ :=
  (n : ℝ) * (decompWeight n s d / (Nat.choose d s : ℝ) - 1)

theorem permLambda_def (n s d : ℕ) :
    permLambda n s d = (n : ℝ) * (decompWeight n s d / (Nat.choose d s : ℝ) - 1) := rfl

/-- Exact factorization `decompWeight n s d = C(d, s) * (1 + permLambda n s d / n)`. -/
theorem decompWeight_eq_choose_mul_one_add {n s d : ℕ} (hn : 0 < n) (hsd : s ≤ d) :
    decompWeight n s d = (Nat.choose d s : ℝ) * (1 + permLambda n s d / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (Nat.choose d s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsd).ne'
  rw [permLambda_def]; field_simp [hn0, hc0]; ring

/-- Relative weight error bound `|permLambda n s d| ≤ tensorKappa d / 20` (`(e11.12)`). -/
theorem abs_permLambda_le {n s d : ℕ} (hd : 1 ≤ d) (hκn : tensorKappa d ≤ (n : ℝ))
    (hsd : s ≤ d) : |permLambda n s d| ≤ tensorKappa d / 20 := by
  obtain ⟨h720, _, _, h6d⟩ := nat_bounds_of_tensorKappa_le hd hκn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ge : (1 : ℝ) ≤ (Nat.choose d s : ℝ) := by exact_mod_cast Nat.choose_pos hsd
  have heq : permLambda n s d =
      ((n : ℝ) / (Nat.choose d s : ℝ)) * (decompWeight n s d - (Nat.choose d s : ℝ)) := by
    rw [permLambda_def]; field_simp [show (Nat.choose d s : ℝ) ≠ 0 by linarith]
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  calc ((n : ℝ) / (Nat.choose d s : ℝ)) * |decompWeight n s d - (Nat.choose d s : ℝ)|
      ≤ (n : ℝ) * |decompWeight n s d - (Nat.choose d s : ℝ)| :=
        mul_le_mul_of_nonneg_right (div_le_self hn_pos.le hc_ge) (abs_nonneg _)
    _ ≤ (n : ℝ) * ((d : ℝ) ^ 3 * (18 : ℝ) ^ d * (d.factorial : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_decompWeight_sub_choose_le hd h6d hsd) hn_pos.le
    _ = (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (d.factorial : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ (d : ℝ) ^ 3 * (18 : ℝ) ^ d * ((2 * d).factorial : ℝ) := by gcongr; omega
    _ = tensorKappa d / 20 := by rw [tensorKappa_def]; ring

/-- Bounds `19 / 20 ≤ 1 + permLambda n s d / n ≤ 21 / 20` (`(e11.12)`). -/
theorem one_add_permLambda_div_bounds {n s d : ℕ} (hd : 1 ≤ d) (hκn : tensorKappa d ≤ (n : ℝ))
    (hsd : s ≤ d) :
    (19 / 20 : ℝ) ≤ 1 + permLambda n s d / (n : ℝ) ∧
      1 + permLambda n s d / (n : ℝ) ≤ 21 / 20 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (tensorKappa_pos hd).trans_le hκn
  have h1 : |permLambda n s d / (n : ℝ)| ≤ 1 / 20 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; linarith [abs_permLambda_le hd hκn hsd]
  rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩

end HoeffdingAndWeights

/-! ## Permutation Mixture Disintegration, Measurability, and Exchangeability Moments -/

section PermutationMixture

private lemma aemeasurable_permZStat_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X)
    (θ : (Fin d → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    AEMeasurable (fun ω ↦ permZStat (fun i p ↦ θ i * X p ω) π) P := by
  simp_rw [permZStat_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hA1 (π ∘ i)).1.const_mul (θ i)

private lemma map_permZStat_eq_map_tensorInner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (θ : (Fin d → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    P.map (fun ω ↦ permZStat (fun i p ↦ θ i * X p ω) π) =
      P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) := by
  have hmeas_inner : Measurable (fun v : (Fin d → Fin n) → ℝ ↦ tensorInner θ v) := by
    simp_rw [tensorInner_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  rw [show (fun ω ↦ permZStat (fun i p ↦ θ i * X p ω) π) =
        (fun v ↦ tensorInner θ v) ∘ (fun ω i ↦ X (π ∘ i) ω) from rfl,
    show (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) =
        (fun v ↦ tensorInner θ v) ∘ (fun ω i ↦ X i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas_inner.aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hA1 (π ∘ i)).1),
    ← AEMeasurable.map_map_of_aemeasurable hmeas_inner.aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hA1 i).1), hA2.2.1 π]

private lemma cdf_perm_map_eq_avg {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (f : Equiv.Perm (Fin n) → ℝ) (x : ℝ) :
    cdf ((Equiv.Perm.uniformMeasure (Fin n)).map f) x =
      ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        Set.indicator {π' : Equiv.Perm (Fin n) | f π' ≤ x} (fun _ ↦ (1 : ℝ)) π := by
  classical
  rw [Measure.cdf_map _ _ (measurable_of_countable f).aemeasurable x,
    show f ⁻¹' Set.Iic x = {π : Equiv.Perm (Fin n) | f π ≤ x} from rfl,
    Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun S : Finset _ ↦ (S.card : ℝ)) (by ext π; simp)

private lemma cdf_perm_mul_pw {Ω : Type*} {n d : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (X : (Fin d → Fin n) → Ω → ℝ) (θ : (Fin d → Fin n) → ℝ) (x : ℝ) (ω : Ω) :
    cdf ((Equiv.Perm.uniformMeasure (Fin n)).map (permZStat (fun i p ↦ θ i * X p ω))) x =
      ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        Set.indicator {ω' | permZStat (fun i p ↦ θ i * X p ω') π ≤ x} (fun _ ↦ (1 : ℝ)) ω := by
  rw [cdf_perm_map_eq_avg]; congr 1

private lemma cdf_tensorInner_eq_integral_perm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (θ : (Fin d → Fin n) → ℝ) (x : ℝ) :
    cdf (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) x =
      ∫ ω, cdf ((Equiv.Perm.uniformMeasure (Fin n)).map
        (permZStat (fun i p ↦ θ i * X p ω))) x ∂P := by
  simp_rw [cdf_perm_mul_pw]
  have hint : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun ω ↦ Set.indicator {ω' | permZStat (fun i p ↦ θ i * X p ω') π ≤ x}
        (fun _ ↦ (1 : ℝ)) ω) P := fun π ↦
    (integrable_const (1 : ℝ)).indicator₀
      ((aemeasurable_permZStat_mul hA1 θ π).nullMeasurable measurableSet_Iic)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hint π]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ∫ ω, Set.indicator {ω' | permZStat (fun i p ↦ θ i * X p ω') π ≤ x} (fun _ ↦ (1 : ℝ)) ω ∂P =
        cdf (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) x := fun π ↦ by
    change ∫ ω, ((fun ω' ↦ permZStat (fun i p ↦ θ i * X p ω') π) ⁻¹' Set.Iic x).indicator
      (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_indicator₀ ((aemeasurable_permZStat_mul hA1 θ π).nullMeasurable measurableSet_Iic),
      setIntegral_const, smul_eq_mul, mul_one, ← map_permZStat_eq_map_tensorInner hA1 hA2 θ π,
      Measure.cdf_map P _ (aemeasurable_permZStat_mul hA1 θ π) x]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [show (n.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma integrable_cdf_perm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (θ : (Fin d → Fin n) → ℝ) (x : ℝ) :
    Integrable (fun ω ↦
      cdf ((Equiv.Perm.uniformMeasure (Fin n)).map (permZStat (fun i p ↦ θ i * X p ω))) x) P := by
  simp_rw [cdf_perm_mul_pw]
  exact (integrable_finsetSum Finset.univ fun π _ ↦ (integrable_const (1 : ℝ)).indicator₀
    ((aemeasurable_permZStat_mul hA1 θ π).nullMeasurable measurableSet_Iic)).const_mul _

private lemma aemeasurable_kolmogorovSmirnovDist_of_rat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {κ₁ κ₂ : Ω → Measure ℝ}
    (h1 : ∀ q : ℚ, AEMeasurable (fun ω ↦ cdf (κ₁ ω) q) P)
    (h2 : ∀ q : ℚ, AEMeasurable (fun ω ↦ cdf (κ₂ ω) q) P) :
    AEMeasurable (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) P := by
  have hrat : (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) =
      fun ω ↦ (⨆ q : ℚ, ENNReal.ofReal |cdf (κ₁ ω) q - cdf (κ₂ ω) q|).toReal := by
    ext ω; rw [kolmogorovSmirnovDist_eq_sSup_rat]
    have hle1 : ∀ q : ℚ, |cdf (κ₁ ω) q - cdf (κ₂ ω) q| ≤ 1 := fun q ↦
      (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ q).trans (kolmogorovSmirnovDist_le_one _ _)
    have hne_top : (⨆ q : ℚ, ENNReal.ofReal |cdf (κ₁ ω) q - cdf (κ₂ ω) q|) ≠ ⊤ :=
      ne_of_lt ((iSup_le fun q ↦ by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hle1 q)).trans_lt
        ENNReal.one_lt_top)
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨q, rfl⟩
      exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.le.trans
        (ENNReal.toReal_mono hne_top (le_iSup (fun q' : ℚ ↦
          ENNReal.ofReal |cdf (κ₁ ω) q' - cdf (κ₂ ω) q'|) q))
    · have hs_nn : 0 ≤ sSup (Set.range fun q : ℚ ↦ |cdf (κ₁ ω) q - cdf (κ₂ ω) q|) :=
        Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨q, rfl⟩; exact abs_nonneg _
      rw [← ENNReal.ofReal_le_ofReal_iff hs_nn, ENNReal.ofReal_toReal hne_top]
      exact iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
        (le_csSup ⟨1, fun y hy ↦ by rcases hy with ⟨q', rfl⟩; exact hle1 q'⟩ ⟨q, rfl⟩)
  rw [hrat]
  exact (AEMeasurable.iSup fun q ↦ ((h1 q).sub (h2 q)).norm.ennreal_ofReal).ennreal_toReal

private lemma aemeasurable_cdf_gaussianReal_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (v : ℝ≥0) (x : ℝ) :
    AEMeasurable (fun ω ↦ cdf (gaussianReal (Y ω) v) x) P := by
  have hshift : (fun ω ↦ cdf (gaussianReal (Y ω) v) x) =
      (cdf (gaussianReal 0 v)) ∘ (fun ω ↦ x - Y ω) := by
    ext ω; dsimp only [Function.comp_apply]
    rw [show gaussianReal (Y ω) v = (gaussianReal 0 v).map (fun z : ℝ ↦ z + Y ω) by
        rw [gaussianReal_map_add_const, zero_add],
      Measure.cdf_map _ _ (by fun_prop), cdf_eq_real]
    congr 1; ext z; simp [le_sub_iff_add_le]
  rw [hshift]
  exact (monotone_cdf (gaussianReal 0 v)).measurable.comp_aemeasurable (aemeasurable_const.sub hY)

private lemma memLp_tensorAvgPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d s : ℕ} (hs : s ≤ d) {X : (Fin d → Fin n) → Ω → ℝ} {p : ℝ≥0∞}
    (hX : ∀ i, MemLp (X i) p P) (j : Fin s → Fin n) :
    MemLp (fun ω ↦ tensorAvgPrefix hs (fun i ↦ X i ω) j) p P := by
  simp_rw [tensorAvgPrefix_apply, tensorSumPrefix_apply]
  exact (memLp_finsetSum _ fun i _ ↦ hX i).const_mul _

private lemma memLp_tensorHoeffdingOp_tensorAvgPrefix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d s : ℕ} (hs : s ≤ d) {X : (Fin d → Fin n) → Ω → ℝ} {p : ℝ≥0∞}
    (hX : ∀ i, MemLp (X i) p P) (j : Fin s → Fin n) :
    MemLp (fun ω ↦ tensorHoeffdingOp (tensorAvgPrefix hs (fun i ↦ X i ω)) j) p P := by
  simp_rw [tensorHoeffdingOp_apply, tensorAvgOp_apply, tensorSumOp_apply]
  exact memLp_finsetSum Finset.univ fun _ _ ↦
    ((memLp_finsetSum _ fun q _ ↦ memLp_tensorAvgPrefix hs hX q).const_mul _).const_mul _

private lemma integrable_abs_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 3 P) : Integrable (fun ω ↦ |f ω| ^ 3) P := by
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
    hf.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integral_abs_cube_le_canonIdx₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (h2d : 2 * d ≤ n) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) (i : Fin d → Fin n) :
    (∫ ω, |X i ω| ^ 3 ∂P) ≤ ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
  by_cases hi : Function.Injective i
  · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (canonIdx₀ h2d) i
      (injective_canonIdx₀ h2d) hi
    have hmeas : Measurable (fun x : (Fin d → Fin n) → ℝ ↦ |x (canonIdx₀ h2d)| ^ 3) :=
      (continuous_abs.measurable.comp (continuous_apply (canonIdx₀ h2d)).measurable).pow_const 3
    have hEq : (∫ ω, |X i ω| ^ 3 ∂P) = ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
      calc (∫ ω, |X i ω| ^ 3 ∂P)
          = ∫ ω, |X (π ∘ canonIdx₀ h2d) ω| ^ 3 ∂P := by
              rw [show π ∘ canonIdx₀ h2d = i from funext hπ]
        _ = ∫ x, |x (canonIdx₀ h2d)| ^ 3 ∂(P.map (fun ω k ↦ X (π ∘ k) ω)) :=
            (integral_map (AEMeasurable.of_eval fun k ↦ (hA1 (π ∘ k)).1)
              hmeas.aestronglyMeasurable).symm
        _ = ∫ x, |x (canonIdx₀ h2d)| ^ 3 ∂(P.map (fun ω k ↦ X k ω)) := by rw [hA2.2.1 π]
        _ = ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P :=
            integral_map (AEMeasurable.of_eval fun k ↦ (hA1 k).1) hmeas.aestronglyMeasurable
    exact hEq.le
  · have hz : (fun ω ↦ |X i ω| ^ 3) = fun _ ↦ 0 := funext fun ω ↦ by
      rw [show X i ω = 0 from hA2.2.2 ω i hi, abs_zero, zero_pow (by decide)]
    rw [hz, integral_zero]; exact integral_nonneg fun _ ↦ by positivity

private lemma integral_abs_cube_tensorAvgPrefix_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) (p : Fin n) :
    (∫ ω, |tensorAvgPrefix hd (fun i ↦ X i ω) (fun _ ↦ p)| ^ 3 ∂P) ≤
      ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
  set S : Finset (Fin d → Fin n) := Finset.univ.filter (ExtendsPrefix hd (fun _ ↦ p))
  have hcard : S.card = n ^ (d - 1) := by
    have hbij : S.card = Fintype.card (Fin (d - 1) → Fin n) := by
      refine Finset.card_bij
        (fun i _ (r : Fin (d - 1)) ↦ i ⟨r.1 + 1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ hEq
        funext k; by_cases hk : k.1 = 0
        · have hk0 : k = ⟨0, hd⟩ := Fin.ext hk; subst hk0
          exact ((Finset.mem_filter.mp hi₁).2 0).trans ((Finset.mem_filter.mp hi₂).2 0).symm
        · simpa [show k.1 - 1 + 1 = k.1 by omega] using congrFun hEq ⟨k.1 - 1, by omega⟩
      · intro g _
        refine ⟨fun k ↦ if hk : k.1 = 0 then p else g ⟨k.1 - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ by fin_cases r; simp⟩,
          funext fun r ↦ by simp⟩
    simpa [Fintype.card_fun, Fintype.card_fin] using hbij
  set N : ℝ := (n : ℝ) ^ (d - 1)
  have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr (by omega)) (d - 1)
  have hpw : ∀ ω : Ω, |tensorAvgPrefix hd (fun i ↦ X i ω) (fun _ ↦ p)| ^ 3 ≤
      (1 / N) * ∑ i ∈ S, |X i ω| ^ 3 := fun ω ↦ by
    rw [tensorAvgPrefix_apply, tensorSumPrefix_apply, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / N), mul_pow]
    have hconv := (convexOn_pow 3).map_sum_le (t := S) (w := fun _ ↦ (1 : ℝ) / N)
      (p := fun i ↦ |X i ω|) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]; dsimp only [N] at hN_pos ⊢
          field_simp [hN_pos.ne']) (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow] at hconv
    calc (1 / N) ^ 3 * |∑ i ∈ S, X i ω| ^ 3
        ≤ (1 / N) ^ 3 * (∑ i ∈ S, |X i ω|) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            (Finset.abs_sum_le_sum_abs _ _) 3) (by positivity)
      _ ≤ (1 / N) * ∑ i ∈ S, |X i ω| ^ 3 := hconv
  have hint_lhs : Integrable (fun ω ↦ |tensorAvgPrefix hd (fun i ↦ X i ω) (fun _ ↦ p)| ^ 3) P :=
    integrable_abs_cube_of_memLp_three (memLp_tensorAvgPrefix hd hA1.memLp_three _)
  have hint_rhs : Integrable (fun ω ↦ (1 / N) * ∑ i ∈ S, |X i ω| ^ 3) P :=
    (integrable_finsetSum S fun i _ ↦
      integrable_abs_cube_of_memLp_three (hA1.memLp_three i)).const_mul _
  calc (∫ ω, |tensorAvgPrefix hd (fun i ↦ X i ω) (fun _ ↦ p)| ^ 3 ∂P)
      ≤ ∫ ω, (1 / N) * ∑ i ∈ S, |X i ω| ^ 3 ∂P := integral_mono hint_lhs hint_rhs hpw
    _ = (1 / N) * ∑ i ∈ S, ∫ ω, |X i ω| ^ 3 ∂P := by
        rw [integral_const_mul, integral_finsetSum S fun i _ ↦
          integrable_abs_cube_of_memLp_three (hA1.memLp_three i)]
    _ ≤ (1 / N) * ∑ _i ∈ S, ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ integral_abs_cube_le_canonIdx₀ h2d hA1 hA2 i) (by positivity)
    _ = ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]; dsimp only [N] at hN_pos ⊢
        field_simp [hN_pos.ne']

end PermutationMixture

/-! ## Claims `c11.2`, `c11.3`, `c11.4` and Proposition `p11.1` -/

section Proposition11_1

/-- Error term `E_ω` in the variance decomposition `(e11.14)`–`(e11.15)` of `σ_ω^2`. -/
noncomputable def sec11VarError {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) : ℝ :=
  ((1 / (n : ℝ)) * ∑ p : Fin n,
      tensorHoeffdingOp (tensorAvgPrefix hd (fun i ↦ X i ω)) (fun _ ↦ p) ^ 2) *
    (((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2 +
      2 * permLambda n 1 d + permLambda n 1 d ^ 2 / (n : ℝ)) -
    (n : ℝ) * ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2

theorem sec11VarError_def {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) :
    sec11VarError hd X ω =
      ((1 / (n : ℝ)) * ∑ p : Fin n,
          tensorHoeffdingOp (tensorAvgPrefix hd (fun i ↦ X i ω)) (fun _ ↦ p) ^ 2) *
        (((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2 +
          2 * permLambda n 1 d + permLambda n 1 d ^ 2 / (n : ℝ)) -
        (n : ℝ) * ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 := rfl

private lemma integrable_sq_tensorMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) :
    Integrable (fun ω ↦ ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2) P :=
  ((memLp_finsetSum Finset.univ fun i _ ↦ hA1.memLp_two i).const_mul _).integrable_sq

private lemma integrable_sec11VarError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) : Integrable (sec11VarError hd X) P :=
  (((integrable_finsetSum Finset.univ fun p _ ↦
    (memLp_tensorHoeffdingOp_tensorAvgPrefix hd hA1.memLp_two (fun _ ↦ p)).integrable_sq).const_mul
      _).mul_const _).sub ((integrable_sq_tensorMean hA1).const_mul _)

/-- **Claim `c11.2` (`(e11.16)`)**: `E[|E_ω|] ≤ n * B(X) + κ(d)`. -/
theorem claim_c11_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (hκn : tensorKappa d ≤ (n : ℝ))
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    (∫ ω, |sec11VarError hd X ω| ∂P) ≤ (n : ℝ) * tensorB P X + tensorKappa d := by
  obtain ⟨h720, _, _, _⟩ := nat_bounds_of_tensorKappa_le hd hκn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_ge : (720 : ℝ) ≤ tensorKappa d := tensorKappa_ge_720 hd
  set H₁ : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ p : Fin n,
    tensorHoeffdingOp (tensorAvgPrefix hd (fun i ↦ X i ω)) (fun _ ↦ p) ^ 2
  set C_E : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2 +
    2 * permLambda n 1 d + permLambda n 1 d ^ 2 / (n : ℝ)
  have hH₁_nn : ∀ ω, 0 ≤ H₁ ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH₁_int : Integrable H₁ P :=
    (integrable_finsetSum Finset.univ fun p _ ↦
      (memLp_tensorHoeffdingOp_tensorAvgPrefix hd hA1.memLp_two
        (fun _ ↦ p)).integrable_sq).const_mul _
  have hH₁_bnd : ∫ ω, H₁ ω ∂P ≤ 3 := by
    have happrox := abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le hd h2d hd hA1 hA2
    have hsum_eq : (∑ p : Fin 1 → Fin n,
        ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hd (fun i ↦ X i ω)) p ^ 2 ∂P) =
        (n : ℝ) * ∫ ω, H₁ ω ∂P := by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
      change (∑ p : Fin n, ∫ ω, tensorHoeffdingOp (tensorAvgPrefix hd (fun i ↦ X i ω))
        (fun _ ↦ p) ^ 2 ∂P) = (n : ℝ) * ∫ ω, H₁ ω ∂P
      rw [← integral_finsetSum Finset.univ fun p _ ↦
        (memLp_tensorHoeffdingOp_tensorAvgPrefix hd hA1.memLp_two (fun _ ↦ p)).integrable_sq]
      dsimp only [H₁]; rw [integral_const_mul]; field_simp [hn_pos.ne']
    rw [hsum_eq, pow_one] at happrox
    have hsig_le : tensorSigma h2d 1 hd P X ≤ 2 := by
      rw [show tensorSigma h2d 1 hd P X = tensorDelta h2d 1 hd P X -
        tensorDelta h2d 0 (Nat.zero_le d) P X by
          rw [tensorSigma_def, Fin.sum_univ_two]; norm_num; ring]
      linarith [(le_abs_self _).trans (abs_tensorDelta_le_one h2d 1 hd hA1),
        (neg_le_abs _).trans (abs_tensorDelta_le_one h2d 0 (Nat.zero_le d) hA1)]
    have h8_le : 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr ((eight_mul_sq_mul_two_pow_le_tensorKappa hd).trans hκn)
    exact le_of_mul_le_mul_left (by nlinarith [(le_abs_self _).trans happrox]) hn_pos
  have hCE_bnd : |C_E| ≤ tensorKappa d / 3 := by
    have hlam := abs_permLambda_le hd hκn hd
    have h1lam := one_add_permLambda_div_bounds hd hκn hd
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hfrac_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hterm1 : |((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hn_pos.le (by linarith)) (sq_nonneg _))]
      nlinarith [show (1 + permLambda n 1 d / (n : ℝ)) ^ 2 ≤ 2 by nlinarith]
    have hterm2 : |2 * permLambda n 1 d| ≤ tensorKappa d / 10 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hterm3 : |permLambda n 1 d ^ 2 / (n : ℝ)| ≤ tensorKappa d / 400 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hn_pos]
      have hsq : permLambda n 1 d ^ 2 ≤ (tensorKappa d / 20) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (permLambda n 1 d)]) hlam
      nlinarith
    linarith [abs_add_le (((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2 +
        2 * permLambda n 1 d) (permLambda n 1 d ^ 2 / (n : ℝ)),
      abs_add_le (((n : ℝ) / ((n : ℝ) - 1)) * (1 + permLambda n 1 d / (n : ℝ)) ^ 2)
        (2 * permLambda n 1 d)]
  have hpw : ∀ ω, |sec11VarError hd X ω| ≤
      |C_E| * H₁ ω + (n : ℝ) * ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 := fun ω ↦ by
    rw [sec11VarError_def]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (hH₁_nn ω), mul_comm,
      abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg _))]
  calc (∫ ω, |sec11VarError hd X ω| ∂P)
      ≤ ∫ ω, (|C_E| * H₁ ω +
          (n : ℝ) * ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2) ∂P :=
        integral_mono (integrable_sec11VarError hd hA1).abs
          ((hH₁_int.const_mul _).add ((integrable_sq_tensorMean hA1).const_mul _)) hpw
    _ = |C_E| * (∫ ω, H₁ ω ∂P) + (n : ℝ) * tensorB P X := by
        rw [integral_add (hH₁_int.const_mul _) ((integrable_sq_tensorMean hA1).const_mul _),
          integral_const_mul |C_E|, integral_const_mul (n : ℝ), tensorB_def]
    _ ≤ (tensorKappa d / 3) * 3 + (n : ℝ) * tensorB P X := by
        nlinarith [mul_le_mul hCE_bnd hH₁_bnd (integral_nonneg hH₁_nn) (by positivity)]
    _ = (n : ℝ) * tensorB P X + tensorKappa d := by ring

/-- Order-one cubic term `Λ_ω` from `(e11.22)`. -/
noncomputable def sec11Lambda {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) : ℝ :=
  (d : ℝ) ^ 3 * (1 + permLambda n 1 d / (n : ℝ)) ^ 3 *
    (∑ i : Fin n, |tensorHoeffdingOp (tensorSumPrefix hd θ) (fun _ ↦ i)| ^ 3) *
    (∑ p : Fin n, |tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p)| ^ 3)

theorem sec11Lambda_def {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) :
    sec11Lambda hd θ X ω =
      (d : ℝ) ^ 3 * (1 + permLambda n 1 d / (n : ℝ)) ^ 3 *
        (∑ i : Fin n, |tensorHoeffdingOp (tensorSumPrefix hd θ) (fun _ ↦ i)| ^ 3) *
        (∑ p : Fin n, |tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p)| ^ 3) :=
  rfl

private lemma sec11Lambda_nonneg {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d)
    (hκn : tensorKappa d ≤ (n : ℝ)) (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ)
    (ω : Ω) : 0 ≤ sec11Lambda hd θ X ω := by
  have hlam_nn : 0 ≤ 1 + permLambda n 1 d / (n : ℝ) := by
    linarith [(one_add_permLambda_div_bounds hd hκn hd).1]
  rw [sec11Lambda_def]
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma integrable_sec11Lambda {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (θ : (Fin d → Fin n) → ℝ) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) : Integrable (sec11Lambda hd θ X) P :=
  (integrable_finsetSum Finset.univ fun p _ ↦ integrable_abs_cube_of_memLp_three
    (memLp_tensorHoeffdingOp_tensorAvgPrefix hd hA1.memLp_three (fun _ ↦ p))).const_mul _

/-- **Claim `c11.3` (`(e11.25)`)**: `E[1_Γ Λ_ω] ≤ 2 d^3 K n ∑_j |(∑_{i(0)=j} θ_i) - θ_+/n|^3`. -/
theorem claim_c11_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (hκn : tensorKappa d ≤ (n : ℝ))
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (θ : (Fin d → Fin n) → ℝ) (Γ : Set Ω) :
    (∫ ω in Γ, sec11Lambda hd θ X ω ∂P) ≤
      2 * (d : ℝ) ^ 3 * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) * (n : ℝ) *
        ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
          (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 := by
  obtain ⟨h720, _, _, _⟩ := nat_bounds_of_tensorKappa_le hd hκn
  have hn : 0 < n := by omega
  have h1lam := one_add_permLambda_div_bounds hd hκn hd
  have hlam_nn : 0 ≤ 1 + permLambda n 1 d / (n : ℝ) := by linarith
  have hθ_eq : (∑ j : Fin n, |tensorHoeffdingOp (tensorSumPrefix hd θ) (fun _ ↦ j)| ^ 3) =
      ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
        (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [tensorHoeffdingOp_one_eq hn, sum_tensorSumPrefix_one hd θ, tensorSumPrefix_apply,
        filter_extendsPrefix_one hd]
  have hint_avg : ∀ p : Fin n,
      Integrable (fun ω ↦ |tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p)| ^ 3) P := fun p ↦
    integrable_abs_cube_of_memLp_three (memLp_tensorAvgPrefix hd hA1.memLp_three (fun _ ↦ p))
  have hint_H : Integrable (fun ω ↦
      ∑ p : Fin n, |tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p)| ^ 3) P :=
    integrable_finsetSum Finset.univ fun p _ ↦ integrable_abs_cube_of_memLp_three
      (memLp_tensorHoeffdingOp_tensorAvgPrefix hd hA1.memLp_three (fun _ ↦ p))
  have hX_bnd : (∫ ω, ∑ p : Fin n,
      |tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p)| ^ 3 ∂P) ≤
      (3 / 2 : ℝ) * (n : ℝ) * ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
    calc _ ≤ ∫ ω, (3 / 2 : ℝ) *
            ∑ p : Fin n, |tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p)| ^ 3 ∂P :=
          integral_mono hint_H ((integrable_finsetSum Finset.univ fun p _ ↦ hint_avg p).const_mul _)
            (fun ω ↦ by simp_rw [tensorHoeffdingOp_one_eq hn]
                        exact sum_abs_sub_avg_cube_le hn _)
      _ = (3 / 2 : ℝ) * ∑ p : Fin n,
            ∫ ω, |tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p)| ^ 3 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hint_avg p]
      _ ≤ (3 / 2 : ℝ) * ∑ _p : Fin n, ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ ↦ integral_abs_cube_tensorAvgPrefix_one_le hd h2d hA1 hA2 p)
            (by norm_num)
      _ = (3 / 2 : ℝ) * (n : ℝ) * ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hconst_le : (1 + permLambda n 1 d / (n : ℝ)) ^ 3 * (3 / 2 : ℝ) ≤ 2 := by
    have := pow_le_pow_left₀ hlam_nn h1lam.2 3; nlinarith
  have hK_nn : 0 ≤ ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
  have hθ_nn : 0 ≤ ∑ j : Fin n,
      |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
        (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc (∫ ω in Γ, sec11Lambda hd θ X ω ∂P)
      ≤ ∫ ω, sec11Lambda hd θ X ω ∂P :=
        setIntegral_le_integral (integrable_sec11Lambda hd θ hA1)
          (ae_of_all _ (sec11Lambda_nonneg hd hκn θ X))
    _ = (d : ℝ) ^ 3 * (1 + permLambda n 1 d / (n : ℝ)) ^ 3 *
          (∑ i : Fin n, |tensorHoeffdingOp (tensorSumPrefix hd θ) (fun _ ↦ i)| ^ 3) *
          (∫ ω, ∑ p : Fin n,
            |tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p)| ^ 3 ∂P) := by
        simp_rw [sec11Lambda_def]; rw [integral_const_mul]
    _ ≤ (d : ℝ) ^ 3 * (1 + permLambda n 1 d / (n : ℝ)) ^ 3 *
          (∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
            (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3) *
          ((3 / 2 : ℝ) * (n : ℝ) * ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) := by
        rw [hθ_eq]; exact mul_le_mul_of_nonneg_left hX_bnd (by positivity)
    _ ≤ 2 * (d : ℝ) ^ 3 * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) * (n : ℝ) *
          ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
            (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hconst_le
          (show 0 ≤ (d : ℝ) ^ 3 * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) * (n : ℝ) *
            ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
              (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 by positivity)
        linarith

/-- Order-`s` squared Frobenius term `β_{s,ω}` from `(e11.23)`. -/
noncomputable def sec11Beta {Ω : Type*} {n d s : ℕ} (hsd : s ≤ d)
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) : ℝ :=
  (Nat.choose d s : ℝ) ^ 2 * (1 + permLambda n s d / (n : ℝ)) ^ 2 *
    (∑ i : Fin s → Fin n, tensorHoeffdingOp (tensorSumPrefix hsd θ) i ^ 2) *
    (∑ p : Fin s → Fin n, tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p ^ 2)

theorem sec11Beta_def {Ω : Type*} {n d s : ℕ} (hsd : s ≤ d)
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) :
    sec11Beta hsd θ X ω =
      (Nat.choose d s : ℝ) ^ 2 * (1 + permLambda n s d / (n : ℝ)) ^ 2 *
        (∑ i : Fin s → Fin n, tensorHoeffdingOp (tensorSumPrefix hsd θ) i ^ 2) *
        (∑ p : Fin s → Fin n, tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p ^ 2) :=
  rfl

private lemma sec11Beta_nonneg {Ω : Type*} {n d s : ℕ} (hsd : s ≤ d)
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) :
    0 ≤ sec11Beta hsd θ X ω := by
  rw [sec11Beta_def]
  exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma integrable_sec11Beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d s : ℕ} (hsd : s ≤ d) (θ : (Fin d → Fin n) → ℝ)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) :
    Integrable (sec11Beta hsd θ X) P :=
  (integrable_finsetSum Finset.univ fun p _ ↦
    (memLp_tensorHoeffdingOp_tensorAvgPrefix hsd hA1.memLp_two p).integrable_sq).const_mul _

/-- **Claim `c11.4` (`(e11.27)`)**: for `s ≤ d`,
`E[1_Γ β_{s,ω}] ≤ 2 n^s C(d, s)^2 (Σ_s + 8 d^2 2^d / n) ‖H[S_{[s]}[θ]]‖_s^2`. -/
theorem claim_c11_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d s : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (hκn : tensorKappa d ≤ (n : ℝ)) (hsd : s ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (θ : (Fin d → Fin n) → ℝ) (Γ : Set Ω) :
    (∫ ω in Γ, sec11Beta hsd θ X ω ∂P) ≤
      2 * (n : ℝ) ^ s * (Nat.choose d s : ℝ) ^ 2 *
        (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
        tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 := by
  have h1lam := one_add_permLambda_div_bounds hd hκn hsd
  have hlam_sq : (1 + permLambda n s d / (n : ℝ)) ^ 2 ≤ 2 := by nlinarith
  have hX_bnd : (∫ ω, ∑ p : Fin s → Fin n,
      tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p ^ 2 ∂P) ≤
      (n : ℝ) ^ s * (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) := by
    rw [integral_finsetSum Finset.univ fun p _ ↦
      (memLp_tensorHoeffdingOp_tensorAvgPrefix hsd hA1.memLp_two p).integrable_sq]
    linarith [(le_abs_self _).trans
      (abs_sum_integral_hoeffding_sq_sub_mul_tensorSigma_le hd h2d hsd hA1 hA2)]
  have hsem_eq : (∑ i : Fin s → Fin n, tensorHoeffdingOp (tensorSumPrefix hsd θ) i ^ 2) =
      tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 := by
    rw [tensorSeminorm_self, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsig_nn : 0 ≤ tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) := by
    linarith [neg_le_tensorSigma hd h2d hsd hA1 hA2]
  calc (∫ ω in Γ, sec11Beta hsd θ X ω ∂P)
      ≤ ∫ ω, sec11Beta hsd θ X ω ∂P :=
        setIntegral_le_integral (integrable_sec11Beta hsd θ hA1)
          (ae_of_all _ (sec11Beta_nonneg hsd θ X))
    _ = (Nat.choose d s : ℝ) ^ 2 * (1 + permLambda n s d / (n : ℝ)) ^ 2 *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 *
          (∫ ω, ∑ p : Fin s → Fin n,
            tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p ^ 2 ∂P) := by
        simp_rw [sec11Beta_def, hsem_eq]; rw [integral_const_mul]
    _ ≤ (Nat.choose d s : ℝ) ^ 2 * (1 + permLambda n s d / (n : ℝ)) ^ 2 *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 *
          ((n : ℝ) ^ s *
            (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hX_bnd (by positivity)
    _ ≤ 2 * (n : ℝ) ^ s * (Nat.choose d s : ℝ) ^ 2 *
          (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hlam_sq
          (show 0 ≤ (n : ℝ) ^ s * (Nat.choose d s : ℝ) ^ 2 *
            (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2 by positivity)
        linarith

/-- Positivity helper for `σ₁²` in Proposition `p11.1`. -/
lemma sec11Sigma1Sq_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (hκn : tensorKappa d ≤ (n : ℝ))
    {X : (Fin d → Fin n) → Ω → ℝ} {θ : (Fin d → Fin n) → ℝ}
    (hθ0 : tensorSeminorm 0 (Nat.zero_le d) θ < Real.sqrt (n : ℝ)) {α : ℝ}
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X) :
    0 < (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
      tensorDelta h2d 1 hd P X := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := hκ_pos.trans_le hκn
  have hδ1_pos : 0 < tensorDelta h2d 1 hd P X :=
    (Real.rpow_pos_of_pos (div_pos hκ_pos hn_pos) α).trans_le ((le_max_right _ _).trans hnondeg)
  have hθ0_sq : tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 < (n : ℝ) :=
    (sq_lt_sq' (by linarith [tensorSeminorm_nonneg 0 (Nat.zero_le d) θ,
      Real.sqrt_nonneg (n : ℝ)]) hθ0).trans_eq (Real.sq_sqrt hn_pos.le)
  have h1sub : 0 < 1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr hθ0_sq)
  positivity

private lemma pointwise_ks_bound_on_good_event {Ω : Type*} {n d : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hd : 1 ≤ d) (hκn : tensorKappa d ≤ (n : ℝ))
    (θ : (Fin d → Fin n) → ℝ) (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω)
    {σ₁sq : ℝ} (hσ₁sq_pos : 0 < σ₁sq)
    (ξ : ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hξ_eq : ∀ s (hsd : s ≤ d) i p,
      ξ s i p = (Nat.choose d s : ℝ) * (1 + permLambda n s d / (n : ℝ)) *
        tensorHoeffdingOp (tensorSumPrefix hsd θ) i *
        tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p)
    (hξ_hoeff : ∀ s ∈ Finset.Icc 1 d, IsHoeffdingTensor (ξ s))
    (hgood : |hoeffdingBeta 1 (ξ 1) / ((n : ℝ) - 1) - σ₁sq| ≤ (1 / 3 : ℝ) * σ₁sq) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ))
        (gaussianReal 0 ⟨σ₁sq, hσ₁sq_pos.le⟩) ≤
      (2 / 3 : ℝ) * (|hoeffdingBeta 1 (ξ 1) / ((n : ℝ) - 1) - σ₁sq| / σ₁sq) +
      ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * Real.sqrt σ₁sq ^ 3)) * sec11Lambda hd θ X ω +
      (2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) / Real.sqrt σ₁sq) *
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0 := by
  obtain ⟨h720, _, h4d2, _⟩ := nat_bounds_of_tensorKappa_le hd hκn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 ≤ n by omega)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set σ₁ : ℝ := Real.sqrt σ₁sq
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr hσ₁sq_pos
  have hσ₁_sq : σ₁ ^ 2 = σ₁sq := Real.sq_sqrt hσ₁sq_pos.le
  set σSq : ℝ := hoeffdingBeta 1 (ξ 1) / ((n : ℝ) - 1)
  have hσSq_nn : 0 ≤ σSq := div_nonneg (hoeffdingBeta_nonneg 1 _) hn1_pos.le
  set σω : ℝ := Real.sqrt σSq
  have hσω_ge : σ₁ / 2 ≤ σω := by
    have h1 : σ₁sq - σSq ≤ |σSq - σ₁sq| := by rw [abs_sub_comm]; exact le_abs_self _
    exact Real.le_sqrt_of_sq_le (by rw [div_pow, hσ₁_sq]; linarith)
  have hσω_pos : 0 < σω := by linarith
  have hσω_sq : σω ^ 2 = σSq := Real.sq_sqrt hσSq_nn
  let vω : ℝ≥0 := ⟨σω ^ 2, sq_nonneg σω⟩
  have hgauss : kolmogorovSmirnovDist (gaussianReal 0 vω) (gaussianReal 0 ⟨σ₁sq, hσ₁sq_pos.le⟩) ≤
      (2 / 3 : ℝ) * (|σSq - σ₁sq| / σ₁sq) := by
    have hv₁ : (⟨σ₁sq, hσ₁sq_pos.le⟩ : ℝ≥0) = ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := NNReal.eq hσ₁_sq.symm
    rw [hv₁]
    have h1 := kolmogorovSmirnovDist_gaussianReal_le 0 0 hσω_pos.le hσ₁_pos.le
      (hσ₁_pos.trans_le (le_max_right _ _))
    rw [sub_self, abs_zero, zero_add] at h1
    refine h1.trans ?_
    have hdiff : |σSq - σ₁sq| = |σω - σ₁| * (σω + σ₁) := by
      rw [← abs_of_pos (add_pos hσω_pos hσ₁_pos), ← abs_mul, ← hσω_sq, ← hσ₁_sq]; congr 1; ring
    rw [hdiff, show (2 / 3 : ℝ) * (|σω - σ₁| * (σω + σ₁) / σ₁sq) =
        (2 / 3 * (|σω - σ₁| * (σω + σ₁))) / σ₁sq by ring,
      div_le_div_iff₀ (hσ₁_pos.trans_le (le_max_right _ _)) hσ₁sq_pos, ← hσ₁_sq]
    have hprod : (3 / 2 : ℝ) * σ₁ ^ 2 ≤ max σω σ₁ * (σω + σ₁) := by
      nlinarith [le_max_right σω σ₁]
    nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg (σω - σ₁))]
  have hclt := high_dim_combinatorial_clt_gaussianReal hd h4d2 hξ_hoeff hσω_pos
    (by rw [hσω_sq]; dsimp only [σSq]; field_simp [hn1_pos.ne'])
  have hΛ_eq : hoeffdingLambda (ξ 1) = sec11Lambda hd θ X ω := by
    rw [hoeffdingLambda_apply, sec11Lambda_def,
      mul_assoc ((d : ℝ) ^ 3 * (1 + permLambda n 1 d / (n : ℝ)) ^ 3),
      Finset.sum_mul, Finset.mul_sum]
    have hlam1_nn : 0 ≤ 1 + permLambda n 1 d / (n : ℝ) := by
      linarith [(one_add_permLambda_div_bounds hd hκn hd).1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hξ_eq 1 hd, Nat.choose_one_right, abs_mul, abs_mul, abs_mul,
      abs_of_pos hd_pos, abs_of_nonneg hlam1_nn]; ring
  have hβs_eq : (∑ s ∈ Finset.Icc 2 d, Real.sqrt (hoeffdingBeta s (ξ s) / (n : ℝ) ^ s)) =
      ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0 :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2
      rw [dite_eq_left hsd]; congr 2
      rw [hoeffdingBeta_apply, sec11Beta_def,
        mul_assoc ((Nat.choose d s : ℝ) ^ 2 * (1 + permLambda n s d / (n : ℝ)) ^ 2),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hξ_eq s hsd]; ring
  have h1 : (2 : ℝ) ^ 18 * 451 / ((n : ℝ) * σω ^ 3) ≤
      (2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ σ₁ / 2) hσω_ge 3
    have hcube' : σ₁ ^ 3 ≤ 8 * σω ^ 3 := by
      linarith [show (σ₁ / 2) ^ 3 = σ₁ ^ 3 / 8 by ring]
    have hmul := mul_le_mul_of_nonneg_left hcube'
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 18 * 451 * (n : ℝ))
    linarith
  have h2 : 5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) / σω ≤
      2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) / σ₁ := by
    rw [div_le_div_iff₀ hσω_pos hσ₁_pos]
    have hmul := mul_le_mul_of_nonneg_left hσω_ge
      (by positivity : (0 : ℝ) ≤ 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)))
    linarith
  rw [hΛ_eq, hβs_eq] at hclt
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d,
      if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  linarith [kolmogorovSmirnovDist_triangle
      ((Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d ξ))
      (gaussianReal 0 vω) (gaussianReal 0 ⟨σ₁sq, hσ₁sq_pos.le⟩),
    mul_le_mul_of_nonneg_right h1 (sec11Lambda_nonneg hd hκn θ X ω),
    mul_le_mul_of_nonneg_right h2 hsum_nn]

private lemma integrable_sqrt_sec11Beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d s : ℕ} (hsd : s ≤ d) (θ : (Fin d → Fin n) → ℝ)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) :
    Integrable (fun ω ↦ Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s)) P := by
  have hsq : Integrable (fun ω ↦ sec11Beta hsd θ X ω / (n : ℝ) ^ s) P :=
    (integrable_sec11Beta hsd θ hA1).div_const _
  refine ((integrable_const (1 : ℝ)).add hsq).mono'
    hsq.aemeasurable.sqrt.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]
  have hnn : 0 ≤ sec11Beta hsd θ X ω / (n : ℝ) ^ s :=
    div_nonneg (sec11Beta_nonneg hsd θ X ω) (by positivity)
  nlinarith [sq_nonneg (Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) - 1), Real.sq_sqrt hnn]

private lemma integral_sqrt_sec11Beta_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d s : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    (hκn : tensorKappa d ≤ (n : ℝ)) (hsd : s ≤ d)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (θ : (Fin d → Fin n) → ℝ) {Γ : Set Ω} (hΓ_nm : NullMeasurableSet Γ P) :
    (∫ ω in Γ, Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) ∂P) ≤
      Real.sqrt 2 * ((Nat.choose d s : ℝ) *
        Real.sqrt (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
        tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (tensorKappa_pos hd).trans_le hκn
  have hsq_int : Integrable (fun ω ↦ sec11Beta hsd θ X ω / (n : ℝ) ^ s) P :=
    (integrable_sec11Beta hsd θ hA1).div_const _
  have hcs : ∫ ω in Γ, Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) ∂P ≤
      Real.sqrt ((∫ ω in Γ, sec11Beta hsd θ X ω ∂P) / (n : ℝ) ^ s) := by
    let f : Ω → ℝ := Γ.indicator (fun ω ↦ Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s))
    have hf2_eq : (fun ω ↦ f ω ^ 2) = Γ.indicator (fun ω ↦ sec11Beta hsd θ X ω / (n : ℝ) ^ s) :=
      funext fun ω ↦ by
        by_cases hω : ω ∈ Γ
        · simp only [f, Set.indicator_of_mem hω]
          exact Real.sq_sqrt (div_nonneg (sec11Beta_nonneg hsd θ X ω) (by positivity))
        · simp [f, hω]
    have hle := integral_le_sqrt_integral_sq
      ((integrable_sqrt_sec11Beta hsd θ hA1).indicator₀ hΓ_nm)
      (by rw [hf2_eq]; exact hsq_int.indicator₀ hΓ_nm)
    rwa [hf2_eq, integral_indicator₀ hΓ_nm, integral_indicator₀ hΓ_nm, integral_div] at hle
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hn_pos s
  have hsig_nn : 0 ≤ tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) := by
    linarith [neg_le_tensorSigma hd h2d hsd hA1 hA2]
  calc ∫ ω in Γ, Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) ∂P
      ≤ Real.sqrt ((∫ ω in Γ, sec11Beta hsd θ X ω ∂P) / (n : ℝ) ^ s) := hcs
    _ ≤ Real.sqrt ((2 * (n : ℝ) ^ s * (Nat.choose d s : ℝ) ^ 2 *
          (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2) /
            (n : ℝ) ^ s) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (claim_c11_4 hd h2d hκn hsd hA1 hA2 θ Γ) hns_pos.le)
    _ = Real.sqrt (2 * ((Nat.choose d s : ℝ) ^ 2 *
          ((tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ^ 2))) := by
        congr 1; field_simp [hns_pos.ne']
    _ = Real.sqrt 2 * ((Nat.choose d s : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul hsig_nn,
          Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (tensorSeminorm_nonneg _ _ _)]; ring

private noncomputable def sec11Xi {Ω : Type*} {n d : ℕ} (θ : (Fin d → Fin n) → ℝ)
    (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) (s : ℕ) (i p : Fin s → Fin n) : ℝ :=
  if hsd : s ≤ d then
    (Nat.choose d s : ℝ) * (1 + permLambda n s d / (n : ℝ)) *
      tensorHoeffdingOp (tensorSumPrefix hsd θ) i *
      tensorHoeffdingOp (tensorAvgPrefix hsd (fun j ↦ X j ω)) p
  else 0

private lemma sec11_permZStat_sub_eq_permWStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) {X : (Fin d → Fin n) → Ω → ℝ} (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (ω : Ω) (π : Equiv.Perm (Fin n)) :
    permZStat (fun i p ↦ θ i * X p ω) π -
        (1 + permLambda n 0 d / (n : ℝ)) * (∑ i : Fin d → Fin n, θ i) *
          ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) =
      permWStat d (sec11Xi θ X ω) π := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hdec := permZStat_eq_sum_decompWeight_mul_permWStatTerm hd (by omega : d ≤ n)
    (isDoubleTensorA5_mul hA3.1 (hA2.1 ω)) (isDoubleTensorA6_mul hA3.2 (hA2.2.2 ω)) π
  have h0term : (n : ℝ) ^ d * decompWeight n 0 d *
      doubleTensorAvgPrefix (Nat.zero_le d) (fun i p ↦ θ i * X p ω) Fin.elim0 Fin.elim0 =
      (1 + permLambda n 0 d / (n : ℝ)) * (∑ i : Fin d → Fin n, θ i) *
        ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) := by
    rw [decompWeight_eq_choose_mul_one_add hn_pos_nat (Nat.zero_le d), Nat.choose_zero_right,
      Nat.cast_one, one_mul, doubleTensorAvgPrefix_mul, tensorAvgPrefix_apply,
      tensorAvgPrefix_apply, tensorSumPrefix_apply, tensorSumPrefix_apply, Nat.sub_zero,
      show Finset.univ.filter (ExtendsPrefix (Nat.zero_le d) (Fin.elim0 : Fin 0 → Fin n)) =
        Finset.univ by ext i; simp [extendsPrefix_iff]]
    field_simp [pow_ne_zero d hn_pos.ne']
  rw [hdec, h0term, add_sub_cancel_right, permWStat_apply]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2
  rw [dite_eq_left hsd, permWStatTerm_apply, permWStatTerm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show doubleTensorAvgPrefix hsd (fun j q ↦ θ j * X q ω) =
      fun a b ↦ tensorAvgPrefix hsd θ a * tensorAvgPrefix hsd (fun j ↦ X j ω) b from
      funext fun a ↦ funext fun b ↦ doubleTensorAvgPrefix_mul hsd θ _ a b,
    doubleTensorHoeffdingOp_mul, decompWeight_eq_choose_mul_one_add hn_pos_nat hsd]
  dsimp only [sec11Xi]
  rw [dite_eq_left hsd, ← tensorHoeffdingOp_tensorSumPrefix_eq hn_pos_nat hsd θ]; ring

private lemma sec11_isHoeffding_xi {Ω : Type*} {n d : ℕ} (hn : 0 < n) (θ : (Fin d → Fin n) → ℝ)
    (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) {s : ℕ} (hs : s ∈ Finset.Icc 1 d) :
    IsHoeffdingTensor (sec11Xi θ X ω s) := by
  have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2
  have hEq : sec11Xi θ X ω s = fun i p ↦ ((Nat.choose d s : ℝ) * (1 + permLambda n s d / (n : ℝ))) *
      doubleTensorHoeffdingOp (fun j q ↦
        tensorSumPrefix hsd θ j * tensorAvgPrefix hsd (fun k ↦ X k ω) q) i p := by
    ext i p; dsimp only [sec11Xi]; rw [dite_eq_left hsd, doubleTensorHoeffdingOp_mul]; ring
  rw [hEq, isHoeffdingTensor_iff_sum_update hn]
  have hH := (isHoeffdingTensor_iff_sum_update hn).mp
    (isHoeffdingTensor_doubleTensorHoeffdingOp hn
      (fun j q ↦ tensorSumPrefix hsd θ j * tensorAvgPrefix hsd (fun k ↦ X k ω) q))
  intro r i₀ p₀
  exact ⟨by simp_rw [← Finset.mul_sum, (hH r i₀ p₀).1, mul_zero],
    by simp_rw [← Finset.mul_sum, (hH r i₀ p₀).2, mul_zero]⟩

private lemma sec11_sigmaSq_decomp {Ω : Type*} {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {θ : (Fin d → Fin n) → ℝ} (hθ1 : tensorSeminorm 1 hd θ = 1)
    (X : (Fin d → Fin n) → Ω → ℝ) (ω : Ω) :
    hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) =
      (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
        ((1 / (n : ℝ)) * ∑ p : Fin n, tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2) +
      (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
        (1 / (n : ℝ)) * sec11VarError hd X ω := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 ≤ n by omega)]
  have hβ1 : hoeffdingBeta 1 (sec11Xi θ X ω 1) =
      (d : ℝ) ^ 2 * (1 + permLambda n 1 d / (n : ℝ)) ^ 2 *
        (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
        ∑ p : Fin n, tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p) ^ 2 := by
    rw [hoeffdingBeta_one_eq_sum_fin, show (∑ i : Fin n, ∑ p : Fin n,
        sec11Xi θ X ω 1 (fun _ ↦ i) (fun _ ↦ p) ^ 2) =
        ((d : ℝ) ^ 2 * (1 + permLambda n 1 d / (n : ℝ)) ^ 2) *
          (∑ i : Fin n, tensorHoeffdingOp (tensorSumPrefix hd θ) (fun _ ↦ i) ^ 2) *
          (∑ p : Fin n,
            tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p) ^ 2) by
        rw [mul_assoc ((d : ℝ) ^ 2 * (1 + permLambda n 1 d / (n : ℝ)) ^ 2),
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [sec11Xi]; rw [dite_eq_left hd, Nat.choose_one_right]; ring,
      sum_tensorHoeffdingOp_one_sq hn_pos_nat, sum_tensorSumPrefix_one_sq hd θ,
      sum_tensorSumPrefix_one hd θ, hθ1, one_pow, tensorSeminorm_zero, sq_abs]
  rw [hβ1, sec11VarError_def]
  have hH_eq : (1 / (n : ℝ)) * ∑ p : Fin n,
        tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p) ^ 2 =
      (1 / (n : ℝ)) * (∑ p : Fin n, tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2) -
        ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 := by
    rw [sum_tensorHoeffdingOp_one_sq hn_pos_nat,
      show (∑ j : Fin n, tensorAvgPrefix hd (fun i ↦ X i ω) (fun _ ↦ j)) ^ 2 / (n : ℝ) =
        (n : ℝ) * ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 by
        rw [← sum_tensorAvgPrefix_one_eq_avg hd hn_pos_nat]; field_simp [hn_pos.ne']]
    field_simp [hn_pos.ne']
  set H := (1 / (n : ℝ)) * ∑ p : Fin n,
    tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p) ^ 2
  set A := (1 / (n : ℝ)) * ∑ p : Fin n, tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2
  have hsum_H : (∑ p : Fin n,
      tensorHoeffdingOp (tensorAvgPrefix hd (fun j ↦ X j ω)) (fun _ ↦ p) ^ 2) = (n : ℝ) * H := by
    dsimp only [H]; field_simp [hn_pos.ne']
  rw [hsum_H, show A = H + ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 by linarith]
  field_simp [hn_pos.ne', hn1_pos.ne']; ring

private lemma sec11_sigmaSq_int_and_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    (hκn : tensorKappa d ≤ (n : ℝ)) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) {θ : (Fin d → Fin n) → ℝ}
    (hθ1 : tensorSeminorm 1 hd θ = 1)
    (hθ0 : tensorSeminorm 0 (Nat.zero_le d) θ < Real.sqrt (n : ℝ)) :
    let c₀ : ℝ := (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ))
    let σ₁sq : ℝ := c₀ * tensorDelta h2d 1 hd P X
    Integrable (fun ω ↦ hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) - σ₁sq) P ∧
      (∫ ω, |hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) - σ₁sq| ∂P) ≤
        c₀ * (tensorOsc hd h2d P X + tensorB P X + tensorKappa d / (n : ℝ)) := by
  intro c₀ σ₁sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1sub_pos : 0 < 1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr ((sq_lt_sq' (by
      linarith [tensorSeminorm_nonneg 0 (Nat.zero_le d) θ, Real.sqrt_nonneg (n : ℝ)])
      hθ0).trans_eq (Real.sq_sqrt hn_pos.le)))
  have hc₀_pos : 0 < c₀ := by positivity
  have hA1_int : Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ p : Fin n,
      tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun p _ ↦
      (memLp_tensorAvgPrefix hd hA1.memLp_two (fun _ ↦ p)).integrable_sq).const_mul _
  have hσSq_int : Integrable
      (fun ω ↦ hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) - σ₁sq) P :=
    (((hA1_int.const_mul c₀).add ((integrable_sec11VarError hd hA1).const_mul
      (c₀ * (1 / (n : ℝ))))).sub (integrable_const σ₁sq)).congr
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]; rw [sec11_sigmaSq_decomp hd h2d hθ1 X ω])
  refine ⟨hσSq_int, ?_⟩
  let oscFn : Ω → ℝ := fun ω ↦ |(1 / (n : ℝ)) *
    ∑ p : Fin n, tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2 - tensorDelta h2d 1 hd P X|
  have hosc_eq : ∫ ω, oscFn ω ∂P = tensorOsc hd h2d P X := by
    rw [tensorOsc_def]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [oscFn]; congr 2; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tensorAvgPrefix_apply, tensorSumPrefix_apply, filter_extendsPrefix_one hd]
  have hosc_int : Integrable oscFn P := (hA1_int.sub (integrable_const _)).abs
  have hpw : ∀ ω, |hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) - σ₁sq| ≤
      c₀ * oscFn ω + (c₀ / (n : ℝ)) * |sec11VarError hd X ω| := fun ω ↦ by
    rw [sec11_sigmaSq_decomp hd h2d hθ1 X ω, show c₀ * ((1 / (n : ℝ)) * ∑ p : Fin n,
          tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2) +
        c₀ * (1 / (n : ℝ)) * sec11VarError hd X ω - σ₁sq =
        c₀ * ((1 / (n : ℝ)) * ∑ p : Fin n,
          tensorAvgPrefix hd (fun j ↦ X j ω) (fun _ ↦ p) ^ 2 - tensorDelta h2d 1 hd P X) +
        (c₀ / (n : ℝ)) * sec11VarError hd X ω by dsimp only [c₀, σ₁sq]; ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul c₀, abs_mul (c₀ / (n : ℝ)), abs_of_pos hc₀_pos, abs_of_pos (div_pos hc₀_pos hn_pos)]
  calc ∫ ω, |hoeffdingBeta 1 (sec11Xi θ X ω 1) / ((n : ℝ) - 1) - σ₁sq| ∂P
      ≤ ∫ ω, (c₀ * oscFn ω + (c₀ / (n : ℝ)) * |sec11VarError hd X ω|) ∂P :=
        integral_mono hσSq_int.abs
          ((hosc_int.const_mul _).add ((integrable_sec11VarError hd hA1).abs.const_mul _)) hpw
    _ = c₀ * tensorOsc hd h2d P X + (c₀ / (n : ℝ)) * ∫ ω, |sec11VarError hd X ω| ∂P := by
        rw [integral_add (hosc_int.const_mul _) ((integrable_sec11VarError hd hA1).abs.const_mul _),
          integral_const_mul, integral_const_mul, hosc_eq]
    _ ≤ c₀ * tensorOsc hd h2d P X + (c₀ / (n : ℝ)) * ((n : ℝ) * tensorB P X + tensorKappa d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (claim_c11_2 hd h2d hκn hA1 hA2)
          (div_nonneg hc₀_pos.le hn_pos.le))
    _ = c₀ * (tensorOsc hd h2d P X + tensorB P X + tensorKappa d / (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring

/-- **Sharpened Proposition `p11.1`**: identical to `p11.1` (`\label{e11.1}`–`\label{e11.5}`)
except with tightened coefficient `11 / 3` (instead of `5`) on `osc^{1-α}`, `B^{1-α}`, and
`(κ/n)^{1-α}`, obtained by taking threshold `1 / 3` in the variance-concentration event `Γ`. -/
theorem preliminary_berry_esseen_tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    (hκn : tensorKappa d ≤ (n : ℝ))
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (hθ1 : tensorSeminorm 1 hd θ = 1)
    (hθ0 : tensorSeminorm 0 (Nat.zero_le d) θ < Real.sqrt (n : ℝ))
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X) :
    let σ₁sq : ℝ := (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
      tensorDelta h2d 1 hd P X
    let hσ₁sq_nn : 0 ≤ σ₁sq := (sec11Sigma1Sq_pos hd h2d hκn hθ0 hnondeg).le
    let E₁' : ℝ :=
      (11 / 3 : ℝ) * tensorOsc hd h2d P X ^ (1 - α) +
      (11 / 3 : ℝ) * tensorB P X ^ (1 - α) +
      (11 / 3 : ℝ) * (tensorKappa d / (n : ℝ)) ^ (1 - α) +
      tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 * tensorB P X /
        (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq)
    let E₂' : ℝ :=
      (2 : ℝ) ^ 22 * 451 * (d : ℝ) ^ 3 *
        ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / Real.sqrt σ₁sq ^ 3) *
        ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
          (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3
    let E₃' : ℝ :=
      (2 * Real.sqrt 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) /
          Real.sqrt σ₁sq) *
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then
            (Nat.choose d s : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
              tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))
          else 0
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) (gaussianReal 0 ⟨σ₁sq, hσ₁sq_nn⟩) ≤
      E₁' + E₂' + E₃' := by
  intro σ₁sq hσ₁sq_nn E₁' E₂' E₃'
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hσ₁sq_pos : 0 < σ₁sq := sec11Sigma1Sq_pos hd h2d hκn hθ0 hnondeg
  set σ₁ : ℝ := Real.sqrt σ₁sq
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr hσ₁sq_pos
  have hσ₁_sq : σ₁ ^ 2 = σ₁sq := Real.sq_sqrt hσ₁sq_nn
  set M : ℝ := max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
    ((tensorKappa d / (n : ℝ)) ^ α)
  have hM_pos : 0 < M :=
    (Real.rpow_pos_of_pos (div_pos hκ_pos hn_pos) α).trans_le (le_max_right _ _)
  have hδ1_pos : 0 < tensorDelta h2d 1 hd P X := hM_pos.trans_le hnondeg
  have h1sub_pos : 0 < 1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr ((sq_lt_sq' (by
      linarith [tensorSeminorm_nonneg 0 (Nat.zero_le d) θ, Real.sqrt_nonneg (n : ℝ)])
      hθ0).trans_eq (Real.sq_sqrt hn_pos.le)))
  set c₀ : ℝ := (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let Xbar : Ω → ℝ := fun ω ↦ (1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω
  let Y : Ω → ℝ := fun ω ↦ (1 + permLambda n 0 d / (n : ℝ)) * (∑ i : Fin d → Fin n, θ i) * Xbar ω
  let κ : Ω → Measure ℝ := fun ω ↦
    (Equiv.Perm.uniformMeasure (Fin n)).map (permZStat (fun i p ↦ θ i * X p ω))
  let ξ : Ω → ∀ s : ℕ, (Fin s → Fin n) → (Fin s → Fin n) → ℝ := sec11Xi θ X
  let μW : Ω → Measure ℝ := fun ω ↦ (Equiv.Perm.uniformMeasure (Fin n)).map (permWStat d (ξ ω))
  let v₁ : ℝ≥0 := ⟨σ₁sq, hσ₁sq_nn⟩
  have hY2 : MemLp Y 2 P :=
    (((memLp_finsetSum Finset.univ fun i _ ↦ hA1.memLp_two i).const_mul _).const_mul _)
  have hYaem : AEMeasurable Y P := hY2.aestronglyMeasurable.aemeasurable
  have hYmean : ∫ ω, Y ω ∂P = 0 := by
    dsimp only [Y, Xbar]; rw [integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hA1.integrable i]; simp [fun i ↦ (hA1 i).2.1]
  have hY_mix : kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v₁)) (gaussianReal 0 v₁) ≤
      tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 * tensorB P X /
        (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq) := by
    rw [show v₁ = ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ from NNReal.eq hσ₁_sq.symm]
    refine (kolmogorovSmirnovDist_conv_gaussianReal_le_of_integral_eq_zero hY2 hYmean
      hσ₁_pos).trans ?_
    rw [hσ₁_sq, show ∫ ω, Y ω ^ 2 ∂P = (1 + permLambda n 0 d / (n : ℝ)) ^ 2 *
        tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 * tensorB P X by
      rw [show (fun ω ↦ Y ω ^ 2) = fun ω ↦ ((1 + permLambda n 0 d / (n : ℝ)) ^ 2 *
          (∑ i : Fin d → Fin n, θ i) ^ 2) * Xbar ω ^ 2 from funext fun _ ↦ by dsimp only [Y]; ring,
        integral_const_mul, tensorSeminorm_zero, sq_abs, tensorB_def]]
    have h1lam0 := one_add_permLambda_div_bounds hd hκn (Nat.zero_le d)
    have hnum : (1 + permLambda n 0 d / (n : ℝ)) ^ 2 * tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 *
        tensorB P X ≤ 2 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 * tensorB P X) := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 + permLambda n 0 d / (n : ℝ)) ^ 2 ≤ 2 by
        nlinarith) (mul_nonneg (sq_nonneg (tensorSeminorm 0 (Nat.zero_le d) θ))
          (tensorB_nonneg P X))]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    field_simp [show Real.sqrt (2 * Real.pi * Real.exp 1) ≠ 0 by positivity, hσ₁sq_pos.ne']
  have hks_aem : AEStronglyMeasurable
      (fun ω ↦ kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v₁)) P :=
    (aemeasurable_kolmogorovSmirnovDist_of_rat
      (fun q ↦ (integrable_cdf_perm hA1 θ q).aemeasurable)
      (fun q ↦ aemeasurable_cdf_gaussianReal_shift hYaem v₁ q)).aestronglyMeasurable
  have hdisint := kolmogorovSmirnovDist_le_integral_gaussianReal_of_cdf_eq_integral v₁ hYaem
    (fun x ↦ cdf_tensorInner_eq_integral_perm hA1 hA2 θ x)
    (fun x ↦ integrable_cdf_perm hA1 θ x) hks_aem
  have hshift_ks : ∀ ω : Ω, kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v₁) =
      kolmogorovSmirnovDist (μW ω) (gaussianReal 0 v₁) := fun ω ↦ by
    have _ : IsProbabilityMeasure (κ ω) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    rw [← kolmogorovSmirnovDist_map_add_const (κ ω) (gaussianReal (Y ω) v₁) (-Y ω),
      gaussianReal_map_add_const, add_neg_cancel]
    congr 1; dsimp only [κ, μW]; rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
    congr 1; funext π; dsimp only [Function.comp_apply]
    linarith [sec11_permZStat_sub_eq_permWStat hd h2d hA2 hA3 ω π]
  have hksW_int : Integrable (fun ω ↦ kolmogorovSmirnovDist (μW ω) (gaussianReal 0 v₁)) P :=
    (integrable_const (1 : ℝ)).mono' (by simpa only [hshift_ks] using hks_aem)
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
        exact kolmogorovSmirnovDist_le_one _ _)
  let σSq : Ω → ℝ := fun ω ↦ hoeffdingBeta 1 (ξ ω 1) / ((n : ℝ) - 1)
  obtain ⟨hσSq_int, hσSq_L1⟩ := sec11_sigmaSq_int_and_L1 hd h2d hκn hA1 hA2 hθ1 hθ0
  set thresh : ℝ := (1 / 3 : ℝ) * c₀ * M
  let Γ : Set Ω := {ω : Ω | |σSq ω - σ₁sq| ≤ thresh}
  have hΓ_nm : NullMeasurableSet Γ P := hσSq_int.aemeasurable.norm.nullMeasurable measurableSet_Iic
  have hosc_M := div_le_rpow_one_sub_of_rpow_le (tensorOsc_nonneg hd h2d P X) hM_pos hα
    ((le_max_left _ _).trans (le_max_left _ _))
  have hB_M := div_le_rpow_one_sub_of_rpow_le (tensorB_nonneg P X) hM_pos hα
    ((le_max_right _ _).trans (le_max_left _ _))
  have hκ_M := div_le_rpow_one_sub_of_rpow_le (div_nonneg hκ_pos.le hn_pos.le) hM_pos hα
    (le_max_right _ _)
  have hosc_δ := div_le_rpow_one_sub_of_rpow_le (tensorOsc_nonneg hd h2d P X) hδ1_pos hα
    (((le_max_left _ _).trans (le_max_left _ _)).trans hnondeg)
  have hB_δ := div_le_rpow_one_sub_of_rpow_le (tensorB_nonneg P X) hδ1_pos hα
    (((le_max_right _ _).trans (le_max_left _ _)).trans hnondeg)
  have hκ_δ := div_le_rpow_one_sub_of_rpow_le (div_nonneg hκ_pos.le hn_pos.le) hδ1_pos hα
    ((le_max_right _ _).trans hnondeg)
  have hΓc_prob : P.real Γᶜ ≤ 3 * tensorOsc hd h2d P X ^ (1 - α) + 3 * tensorB P X ^ (1 - α) +
      3 * (tensorKappa d / (n : ℝ)) ^ (1 - α) := by
    have hmarkov : thresh * P.real Γᶜ ≤ ∫ ω, |σSq ω - σ₁sq| ∂P :=
      (by rw [setIntegral_const, smul_eq_mul, mul_comm] : thresh * P.real Γᶜ = _).trans_le
        ((integral_mono_ae (integrableOn_const (measure_ne_top P _)) hσSq_int.abs.integrableOn
          ((ae_restrict_mem₀ hΓ_nm.compl).mono fun _ hω ↦ (not_le.mp hω).le)).trans
          (setIntegral_le_integral hσSq_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)))
    have htr := hmarkov.trans hσSq_L1
    have hdiv : P.real Γᶜ ≤
        3 * (tensorOsc hd h2d P X + tensorB P X + tensorKappa d / (n : ℝ)) / M :=
      (le_div_iff₀ hM_pos).mpr
        (le_of_mul_le_mul_left (by dsimp only [thresh] at htr; linarith) hc₀_pos)
    linarith [show 3 * (tensorOsc hd h2d P X + tensorB P X + tensorKappa d / (n : ℝ)) / M =
      3 * (tensorOsc hd h2d P X / M + tensorB P X / M + (tensorKappa d / (n : ℝ)) / M) by ring]
  have hpw_Γ : ∀ ω ∈ Γ, kolmogorovSmirnovDist (μW ω) (gaussianReal 0 v₁) ≤
      (2 / 3 : ℝ) * (|σSq ω - σ₁sq| / σ₁sq) +
      ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) * sec11Lambda hd θ X ω +
      (2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) / σ₁) *
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0 := by
    intro ω hω
    have hthresh_le : thresh ≤ (1 / 3 : ℝ) * σ₁sq := by
      have h1 := mul_le_mul_of_nonneg_left hnondeg hc₀_pos.le
      have h2 : σ₁sq = c₀ * tensorDelta h2d 1 hd P X := rfl
      have h3 : thresh = (1 / 3 : ℝ) * (c₀ * M) := by dsimp only [thresh]; ring
      linarith
    exact pointwise_ks_bound_on_good_event hd hκn θ X ω hσ₁sq_pos (ξ ω)
      (fun s hsd i p ↦ by dsimp only [ξ, sec11Xi]; exact dite_eq_left hsd)
      (fun s hs ↦ sec11_isHoeffding_xi hn_pos_nat θ X ω hs) (hω.trans hthresh_le)
  have hint_sqrt_beta : ∀ s ∈ Finset.Icc 2 d, Integrable (fun ω ↦
      if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0) P := fun s hs ↦ by
    have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2; simp only [hsd, ↓reduceDIte]
    exact integrable_sqrt_sec11Beta hsd θ hA1
  have hInt_Γc : ∫ ω in Γᶜ, kolmogorovSmirnovDist (μW ω) (gaussianReal 0 v₁) ∂P ≤ P.real Γᶜ :=
    (integral_mono_ae hksW_int.integrableOn (integrableOn_const (measure_ne_top P _))
      (ae_of_all _ fun _ ↦ kolmogorovSmirnovDist_le_one _ _)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  have hInt_gauss : (2 / 3 : ℝ) * (∫ ω in Γ, |σSq ω - σ₁sq| / σ₁sq ∂P) ≤
      (2 / 3 : ℝ) * tensorOsc hd h2d P X ^ (1 - α) + (2 / 3 : ℝ) * tensorB P X ^ (1 - α) +
      (2 / 3 : ℝ) * (tensorKappa d / (n : ℝ)) ^ (1 - α) := by
    have h1 : ∫ ω in Γ, |σSq ω - σ₁sq| / σ₁sq ∂P ≤ (∫ ω, |σSq ω - σ₁sq| ∂P) / σ₁sq := by
      rw [← integral_div]; exact setIntegral_le_integral (hσSq_int.abs.div_const _)
        (ae_of_all _ fun _ ↦ div_nonneg (abs_nonneg _) hσ₁sq_nn)
    have h2 : (∫ ω, |σSq ω - σ₁sq| ∂P) / σ₁sq ≤
        (tensorOsc hd h2d P X + tensorB P X + tensorKappa d / (n : ℝ)) /
          tensorDelta h2d 1 hd P X := by
      have hmul := mul_le_mul_of_nonneg_right hσSq_L1 hδ1_pos.le
      rw [div_le_div_iff₀ hσ₁sq_pos hδ1_pos, show σ₁sq = c₀ * tensorDelta h2d 1 hd P X from rfl]
      linarith
    rw [add_div, add_div] at h2; linarith
  have hInt_E2 : ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) *
      (∫ ω in Γ, sec11Lambda hd θ X ω ∂P) ≤ E₂' := by
    have h1 := mul_le_mul_of_nonneg_left (claim_c11_3 hd h2d hκn hA1 hA2 θ Γ)
      (by positivity : 0 ≤ (2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3))
    refine h1.trans_eq ?_
    have h2 : ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) *
        (2 * (d : ℝ) ^ 3 * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) * (n : ℝ)) =
        (2 : ℝ) ^ 22 * 451 * (d : ℝ) ^ 3 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / σ₁ ^ 3) := by
      field_simp [hn_pos.ne', pow_ne_zero 3 hσ₁_pos.ne']
    dsimp only [E₂']; rw [← mul_assoc, h2]
  set c₃ : ℝ := 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) / σ₁
  have hInt_E3 : c₃ * (∫ ω in Γ, ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0 ∂P) ≤ E₃' := by
    rw [integral_finsetSum (Finset.Icc 2 d) fun s hs ↦ (hint_sqrt_beta s hs).integrableOn]
    dsimp only [E₃']
    rw [show 2 * Real.sqrt 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) /
        Real.sqrt σ₁sq = c₃ * Real.sqrt 2 by dsimp only [c₃, σ₁]; ring, mul_assoc c₃]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2; simp only [hsd, ↓reduceDIte]
    exact integral_sqrt_sec11Beta_le hd h2d hκn hsd hA1 hA2 θ hΓ_nm
  have hi1 : IntegrableOn (fun ω ↦ (2 / 3 : ℝ) * (|σSq ω - σ₁sq| / σ₁sq)) Γ P :=
    ((hσSq_int.abs.div_const σ₁sq).const_mul _).integrableOn
  have hi2 : IntegrableOn (fun ω ↦ ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) * sec11Lambda hd θ X ω)
      Γ P := ((integrable_sec11Lambda hd θ hA1).const_mul _).integrableOn
  have hi3 : IntegrableOn (fun ω ↦ c₃ * ∑ s ∈ Finset.Icc 2 d,
      if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0) Γ P :=
    ((integrable_finsetSum (Finset.Icc 2 d) hint_sqrt_beta).const_mul _).integrableOn
  have hi12 : IntegrableOn (fun ω ↦ (2 / 3 : ℝ) * (|σSq ω - σ₁sq| / σ₁sq) +
      ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) * sec11Lambda hd θ X ω) Γ P := hi1.add hi2
  have hInt_Γ := integral_mono_ae hksW_int.integrableOn
    (show IntegrableOn (fun ω ↦ (2 / 3 : ℝ) * (|σSq ω - σ₁sq| / σ₁sq) +
      ((2 : ℝ) ^ 21 * 451 / ((n : ℝ) * σ₁ ^ 3)) * sec11Lambda hd θ X ω + c₃ * ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then Real.sqrt (sec11Beta hsd θ X ω / (n : ℝ) ^ s) else 0) Γ P from
      hi12.add hi3) ((ae_restrict_mem₀ hΓ_nm).mono hpw_Γ)
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hInt_Γ
  have hsplit_all := (integral_add_compl₀ hΓ_nm hksW_int).symm
  have htri_main := kolmogorovSmirnovDist_triangle (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
    ((P.map Y).conv (gaussianReal 0 v₁)) (gaussianReal 0 v₁)
  have hdisint' : kolmogorovSmirnovDist (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
      ((P.map Y).conv (gaussianReal 0 v₁)) ≤
      ∫ ω, kolmogorovSmirnovDist (μW ω) (gaussianReal 0 v₁) ∂P :=
    hdisint.trans_eq (integral_congr_ae (ae_of_all _ hshift_ks))
  dsimp only [E₁', v₁, c₃] at htri_main hY_mix hdisint' hInt_Γ ⊢; linarith

/-- **Proposition `p11.1` (Preliminary Berry–Esseen estimate, `\label{e11.1}`–`\label{e11.5}`)**:
under `1 ≤ d`, `2 * d ≤ n`, `κ(d) ≤ n`, `IsTensorA1`, `IsTensorA2`, `IsTensorA3`, `‖θ‖₁ = 1`,
`‖θ‖₀ < √n`, `α ∈ (0, 1)`, and the non-degeneracy condition `(e1.11)`,
`d_K(⟨θ, X⟩, N(0, σ₁²)) ≤ E₁' + E₂' + E₃'`. -/
theorem preliminary_berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    (hκn : tensorKappa d ≤ (n : ℝ))
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (hθ1 : tensorSeminorm 1 hd θ = 1)
    (hθ0 : tensorSeminorm 0 (Nat.zero_le d) θ < Real.sqrt (n : ℝ))
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X) :
    let σ₁sq : ℝ := (d : ℝ) ^ 2 * (1 - tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ)) *
      tensorDelta h2d 1 hd P X
    let hσ₁sq_nn : 0 ≤ σ₁sq := (sec11Sigma1Sq_pos hd h2d hκn hθ0 hnondeg).le
    let E₁' : ℝ :=
      5 * tensorOsc hd h2d P X ^ (1 - α) +
      5 * tensorB P X ^ (1 - α) +
      5 * (tensorKappa d / (n : ℝ)) ^ (1 - α) +
      tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 * tensorB P X /
        (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq)
    let E₂' : ℝ :=
      (2 : ℝ) ^ 22 * 451 * (d : ℝ) ^ 3 *
        ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / Real.sqrt σ₁sq ^ 3) *
        ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
          (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3
    let E₃' : ℝ :=
      (2 * Real.sqrt 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) /
          Real.sqrt σ₁sq) *
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then
            (Nat.choose d s : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
              tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))
          else 0
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) (gaussianReal 0 ⟨σ₁sq, hσ₁sq_nn⟩) ≤
      E₁' + E₂' + E₃' := by
  have htight := preliminary_berry_esseen_tight hd h2d hκn hA1 hA2 hA3 hθ1 hθ0 hα hnondeg
  dsimp only at htight ⊢
  linarith [Real.rpow_nonneg (tensorOsc_nonneg hd h2d P X) (1 - α),
    Real.rpow_nonneg (tensorB_nonneg P X) (1 - α),
    Real.rpow_nonneg (div_nonneg (tensorKappa_pos hd).le (Nat.cast_nonneg n)) (1 - α)]

end Proposition11_1

end Papers.arxiv_2205_00708
