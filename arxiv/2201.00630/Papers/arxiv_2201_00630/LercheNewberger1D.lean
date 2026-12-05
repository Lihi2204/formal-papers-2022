module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Michael Warnock, David A.
   Hague, "A Generalized Lerche-Newberger Formula", arXiv:2201.00630v1,
   https://arxiv.org/abs/2201.00630v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlternatingLogSeries
public import PaperLib.Analysis.SpecialFunctions.BesselProductIntegral
public import Papers.arxiv_2201_00630.AppendixGlobalMax
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# One-Dimensional Lerche–Newberger Formula (Section 2)

Formalization of Section 2 (Eqs. (1)–(13)) of Parker Kuklinski, Michael Warnock, and David A.
Hague, "A Generalized Lerche-Newberger Formula", `arXiv:2201.00630`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fPartialSum`, `gPartialSum`, `fPartialSum_triangle_bound`, `tendsto_cosLogSeries`,
  `cosPartialSum_sub_limit_le`, `abs_cosPartialSum_le_eq11`, `norm_fPartialSum_le`,
  `norm_gPartialSum_le`: partial sums (Eq. (5)), triangle-inequality splitting (Eq. (6)),
  logarithmic-singularity bound (Eqs. (7)–(11)), and uniform sawtooth bound.
* `lercheTerm1D`, `lerchePosIntegrand`, `lercheNegIntegrand`, `lerchePosPartialSum`,
  `lercheNegPartialSum`, `lercheTerm1D_eq_integral`, `sum_lercheTerm1D_eq_integral`,
  `sum_lercheTerm1D_split_asym`, `sum_lercheTerm1D_split`: Watson integral substitution (Eqs.
  (2)–(3)) and positive/negative/zero splitting (Eq. (4)).
* `eq12_cos`, `eq12_sin`, `erratum_eq12_sin_at_pi`: symmetric Lerch cosine identity on `[-π, π]`,
  sine identity on `(-π, π)` (Eq. (12)), and counterexample showing the sine series evaluates to
  `0 ≠ -π` at `θ = π`.
* `lerchePosLimit`, `lercheNegLimit`, `tendsto_lerchePos1D`, `tendsto_lercheNeg1D`,
  `lercheLimit1D_eq_eq13`, `lercheLimit1D_eq_rhs`, `lercheNewberger_1d_split`,
  `lercheNewberger_1d`: dominated convergence interchange (Eq. (13)) and the 1D Lerche–Newberger
  summation theorem (Eq. (1)).
-/

public section

namespace Papers.arxiv_2201_00630

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

/-! ### 1. Partial Sums `fPartialSum`, `gPartialSum`, and Dominating Bounds (Eqs. (5)–(11)) -/

/-- Positive-frequency cosine Lerch partial sum `f_N(θ)` of Eq. (5). -/
noncomputable def fPartialSum (μ : ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos ((k : ℂ) * θ)

/-- Definitional expansion of `fPartialSum`. -/
theorem fPartialSum_def (μ : ℂ) (N : ℕ) :
    fPartialSum μ N = fun θ : ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos ((k : ℂ) * θ) := by
  rfl

/-- Applied definitional expansion of `fPartialSum`. -/
@[simp]
theorem fPartialSum_apply (μ : ℂ) (N : ℕ) (θ : ℝ) :
    fPartialSum μ N θ =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos ((k : ℂ) * θ) := by
  rfl

/-- Positive-frequency sine Lerch partial sum `g_N(θ)` of Eq. (5). -/
noncomputable def gPartialSum (μ : ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin ((k : ℂ) * θ)

/-- Definitional expansion of `gPartialSum`. -/
theorem gPartialSum_def (μ : ℂ) (N : ℕ) :
    gPartialSum μ N = fun θ : ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin ((k : ℂ) * θ) := by
  rfl

/-- Applied definitional expansion of `gPartialSum`. -/
@[simp]
theorem gPartialSum_apply (μ : ℂ) (N : ℕ) (θ : ℝ) :
    gPartialSum μ N θ =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin ((k : ℂ) * θ) := by
  rfl

private lemma continuous_fPartialSum (μ : ℂ) (N : ℕ) : Continuous (fPartialSum μ N) := by
  simp only [fPartialSum_def]
  fun_prop

private lemma continuous_gPartialSum (μ : ℂ) (N : ℕ) : Continuous (gPartialSum μ N) := by
  simp only [gPartialSum_def]
  fun_prop

private lemma nat_cast_add_ne_zero {μ : ℂ} (hμ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ))
    {k : ℕ} (hk : 1 ≤ k) : (k : ℂ) + μ ≠ 0 :=
  fun h ↦ hμ k hk (by linear_combination h)

private lemma ccos_nat_mul (k : ℕ) (θ : ℝ) :
    Complex.cos ((k : ℂ) * θ) = (Real.cos ((k : ℝ) * θ) : ℂ) := by
  rw [Complex.ofReal_cos]; push_cast; rfl

private lemma csin_nat_mul (k : ℕ) (θ : ℝ) :
    Complex.sin ((k : ℂ) * θ) = (Real.sin ((k : ℝ) * θ) : ℂ) := by
  rw [Complex.ofReal_sin]; push_cast; rfl

private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]

private lemma summable_lerchRemainder (μ : ℂ) :
    Summable (fun k : ℕ ↦ ‖μ‖ / (((k + 1 : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℂ) + μ‖)) := by
  refine ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
    (2 * ‖μ‖))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 * ‖μ‖), fun k hk ↦ ?_⟩
  have hk_cast : 2 * ‖μ‖ ≤ (k : ℝ) := (Nat.le_ceil (2 * ‖μ‖)).trans (by exact_mod_cast hk)
  have hsub := norm_sub_le (((k + 1 : ℕ) : ℂ) + μ) μ
  rw [add_sub_cancel_right, Complex.norm_natCast] at hsub
  have hhalf : ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + 1 : ℕ) : ℂ) + μ‖ := by
    push_cast at hsub ⊢; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left (norm_nonneg μ) (by positivity)
    (mul_le_mul_of_nonneg_left hhalf (by positivity))).trans_eq (by ring)

private lemma norm_sum_lerchRemainder_le (μ : ℂ) (N : ℕ) (f : ℕ → ℂ) (hf : ∀ k : ℕ, ‖f k‖ ≤ 1) :
    ‖μ‖ * ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * f k‖ ≤
      Fourier.lerchRemainderNormSum μ := by
  calc ‖μ‖ * ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * f k‖
      ≤ ‖μ‖ * ∑ k ∈ Finset.Icc 1 N,
          ‖(-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * f k‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 1 N, ‖μ‖ * ‖(-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * f k‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ‖μ‖ / ((k : ℝ) * ‖(k : ℂ) + μ‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul,
          Complex.norm_natCast, div_eq_mul_inv, one_mul]
        calc ‖μ‖ * (((k : ℝ) * ‖(k : ℂ) + μ‖)⁻¹ * ‖f k‖)
            ≤ ‖μ‖ * (((k : ℝ) * ‖(k : ℂ) + μ‖)⁻¹ * 1) := by gcongr; exact hf k
          _ = ‖μ‖ / ((k : ℝ) * ‖(k : ℂ) + μ‖) := by rw [mul_one, ← div_eq_mul_inv]
    _ ≤ Fourier.lerchRemainderNormSum μ := by
        rw [sum_Icc_one_eq_sum_range
          (fun k : ℕ ↦ ‖μ‖ / ((k : ℝ) * ‖(k : ℂ) + μ‖)) N,
          Fourier.lerchRemainderNormSum_def]
        exact (summable_lerchRemainder μ).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

/-- Algebraic difference identity between `fPartialSum` and the alternating logarithmic cosine
partial sum (Eq. (6)). -/
theorem fPartialSum_sub_logSeries_eq {μ : ℂ} (hμ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ))
    (N : ℕ) (θ : ℝ) :
    fPartialSum μ N θ -
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos ((k : ℂ) * θ) =
      -μ * ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.cos ((k : ℂ) * θ) := by
  rw [fPartialSum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm : (k : ℂ) + μ ≠ 0 := nat_cast_add_ne_zero hμ hk1
  field_simp [hk0, hkm]; ring

/-- Triangle-inequality decomposition for `fPartialSum` (Eq. (6)). -/
theorem fPartialSum_triangle_bound {μ : ℂ} (hμ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ))
    (N : ℕ) (θ : ℝ) :
    ‖fPartialSum μ N θ‖ ≤
      ‖μ‖ * ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.cos ((k : ℂ) * θ)‖ +
      |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)| := by
  have hsplit : fPartialSum μ N θ =
      (-μ * ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.cos ((k : ℂ) * θ)) +
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos ((k : ℂ) * θ) :=
    eq_add_of_sub_eq (fPartialSum_sub_logSeries_eq hμ N θ)
  have hreal : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos ((k : ℂ) * θ)‖ =
      |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)| := by
    rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos ((k : ℂ) * θ) =
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [ccos_nat_mul],
      Complex.norm_real, Real.norm_eq_abs]
  calc ‖fPartialSum μ N θ‖
      ≤ ‖-μ * ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.cos ((k : ℂ) * θ)‖ +
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos ((k : ℂ) * θ)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = ‖μ‖ * ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.cos ((k : ℂ) * θ)‖ +
        |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)| := by
        rw [norm_mul, norm_neg, hreal]

/-- Pointwise convergence of the alternating cosine logarithmic series on `(-π, π)` (Eq. (7)). -/
theorem tendsto_cosLogSeries {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ))
      atTop (𝓝 (-Real.log (Real.cos (θ / 2)) - Real.log 2)) :=
  Fourier.tendsto_sum_neg_one_pow_mul_cos_div hθ

/-- Uniform overshoot upper bound above the Eq. (7) pointwise limit across all `N : ℕ` and
`θ ∈ (-π, π)` (Eqs. (8)–(10), via `AppendixGlobalMax.exists_const_diffFn_le`). -/
theorem cosPartialSum_sub_limit_le :
    ∃ M : ℝ, ∀ N : ℕ, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) ≤
        (-Real.log (Real.cos (θ / 2)) - Real.log 2) + M := by
  obtain ⟨C, hC⟩ := exists_const_diffFn_le
  refine ⟨C + 1, fun N θ hθ ↦ ?_⟩
  have hcos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hlog : Real.log (2 * Real.cos (θ / 2)) = -(-Real.log (Real.cos (θ / 2)) - Real.log 2) := by
    rw [Real.log_mul two_ne_zero hcos.ne']; ring
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · have hn := hC n θ hθ
    rw [diffFn_apply, hlog] at hn
    linarith
  · have hn := hC n θ hθ
    rw [diffFn_apply, hlog] at hn
    have hstep : ∑ k ∈ Finset.Icc 1 (2 * n + 1),
          (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) =
        (∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)) +
          (-1 : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) *
            Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hlast : (-1 : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) *
        Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) ≤ 1 := by
      refine (le_abs_self _).trans ?_
      have hk1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by linarith : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)), one_div]
      exact (mul_le_mul (inv_le_one_of_one_le₀ hk1) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith

private lemma log_cos_half_eq_half_log_one_add_cos {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    -Real.log (Real.cos (θ / 2)) - Real.log 2 =
      -(1 / 2 : ℝ) * (Real.log (1 + Real.cos θ) + Real.log 2) := by
  have hcos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1c : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul (θ / 2)]; ring
  rw [h1c, Real.log_mul two_ne_zero (pow_ne_zero 2 hcos.ne'), Real.log_pow]
  push_cast; ring

/-- Logarithmic-singularity bound for the alternating cosine partial sums on `(-π, π)`
(Eq. (11)), combining `cosPartialSum_sub_limit_le` and
`Fourier.abs_sum_neg_one_pow_mul_cos_div_le`. -/
theorem abs_cosPartialSum_le_eq11 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)| ≤
        (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + M := by
  obtain ⟨M₀, hM₀⟩ := cosPartialSum_sub_limit_le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨max M₀ (3 + Real.log 2), le_trans (by linarith) (le_max_right _ _), fun N θ hθ ↦ ?_⟩
  have hlo : -((1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + max M₀ (3 + Real.log 2)) ≤
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) := by
    have h2 := (abs_le.mp (Fourier.abs_sum_neg_one_pow_mul_cos_div_le N hθ)).1
    linarith [le_max_right M₀ (3 + Real.log 2)]
  have hhi : ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + max M₀ (3 + Real.log 2) := by
    have h1 := hM₀ N θ hθ
    rw [log_cos_half_eq_half_log_one_add_cos hθ] at h1
    have habs : -(1 / 2 : ℝ) * (Real.log (1 + Real.cos θ) + Real.log 2) ≤
        (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| := by
      have := neg_le_abs (Real.log (1 + Real.cos θ) + Real.log 2)
      linarith
    linarith [le_max_left M₀ (3 + Real.log 2)]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Integrable logarithmic-singularity dominating bound for `fPartialSum μ N θ` on
`(-π, π)` and `[a, b]` (linking Eqs. (6)–(11)). -/
theorem norm_fPartialSum_le {μ : ℂ} (hμ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ)) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ N : ℕ, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        ‖fPartialSum μ N θ‖ ≤
          (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + M) ∧
      MeasureTheory.IntegrableOn
        (fun θ : ℝ ↦ (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + M)
        (Set.Icc a b) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := abs_cosPartialSum_le_eq11
  refine ⟨Fourier.lerchRemainderNormSum μ + M₀,
    add_nonneg (Fourier.lerchRemainderNormSum_nonneg μ) hM₀_nn, fun N θ hθ ↦ ?_, ?_⟩
  · have htri := fPartialSum_triangle_bound hμ N θ
    have hrem := norm_sum_lerchRemainder_le μ N (fun k ↦ Complex.cos ((k : ℂ) * θ)) fun k ↦ by
      rw [ccos_nat_mul, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hcos := hM₀ N θ hθ
    linarith
  · exact ((Fourier.integrableOn_abs_log_one_add_cos a b).const_mul (1 / 2)).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))

/-- Uniform bound for `gPartialSum μ N θ` across all `N : ℕ` and `θ : ℝ`. -/
theorem norm_gPartialSum_le {μ : ℂ} (hμ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ))
    (N : ℕ) (θ : ℝ) :
    ‖gPartialSum μ N θ‖ ≤ 1 + Real.pi + Fourier.lerchRemainderNormSum μ := by
  have hsplit : gPartialSum μ N θ =
      (-μ * ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.sin ((k : ℂ) * θ)) +
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin ((k : ℂ) * θ) := by
    rw [← sub_eq_iff_eq_add, gPartialSum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm : (k : ℂ) + μ ≠ 0 := nat_cast_add_ne_zero hμ hk1
    field_simp [hk0, hkm]; ring
  have hreal : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin ((k : ℂ) * θ)‖ =
      |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin ((k : ℝ) * θ)| := by
    rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin ((k : ℂ) * θ) =
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [csin_nat_mul],
      Complex.norm_real, Real.norm_eq_abs]
  have hrem := norm_sum_lerchRemainder_le μ N (fun k ↦ Complex.sin ((k : ℂ) * θ)) fun k ↦ by
    rw [csin_nat_mul, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hsin := Fourier.abs_sum_neg_one_pow_mul_sin_div_le N θ
  calc ‖gPartialSum μ N θ‖
      ≤ ‖-μ * ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.sin ((k : ℂ) * θ)‖ +
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin ((k : ℂ) * θ)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = ‖μ‖ * ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) * ((k : ℂ) + μ)) * Complex.sin ((k : ℂ) * θ)‖ +
        |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin ((k : ℝ) * θ)| := by
        rw [norm_mul, norm_neg, hreal]
    _ ≤ Fourier.lerchRemainderNormSum μ + (1 + Real.pi) := add_le_add hrem hsin
    _ = 1 + Real.pi + Fourier.lerchRemainderNormSum μ := by ring

/-! ### 2. `lercheTerm1D` and Splitting into `S_+`, `S_-`, and `n = 0` (Eqs. (2)–(4)) -/

/-- General `n`-th term of the 1D Lerche–Newberger summation in Eq. (1). -/
noncomputable def lercheTerm1D (α β μ : ℂ) (γ : ℝ) (z : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.besselJ (α - γ * n) z * Complex.besselJ (β + γ * n) z / (n + μ)

/-- Definitional expansion of `lercheTerm1D`. -/
theorem lercheTerm1D_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) :
    lercheTerm1D α β μ γ z = fun n : ℤ ↦
      (-1 : ℂ) ^ n * Complex.besselJ (α - γ * n) z * Complex.besselJ (β + γ * n) z / (n + μ) := by
  rfl

/-- Applied definitional expansion of `lercheTerm1D`. -/
@[simp]
theorem lercheTerm1D_apply (α β μ : ℂ) (γ : ℝ) (z : ℂ) (n : ℤ) :
    lercheTerm1D α β μ γ z n =
      (-1 : ℂ) ^ n * Complex.besselJ (α - γ * n) z * Complex.besselJ (β + γ * n) z / (n + μ) := by
  rfl

/-- Positive-index integrand for `S_+` in the Lerche–Newberger decomposition. -/
noncomputable def lerchePosIntegrand (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  Complex.besselJ (α + β) (2 * z * Real.cos θ) *
    (Complex.cos ((α - β) * θ) * fPartialSum μ N (2 * γ * θ) +
      Complex.sin ((α - β) * θ) * gPartialSum μ N (2 * γ * θ))

/-- Definitional expansion of `lerchePosIntegrand`. -/
theorem lerchePosIntegrand_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) :
    lerchePosIntegrand α β μ γ z N = fun θ : ℝ ↦
      Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (Complex.cos ((α - β) * θ) * fPartialSum μ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ N (2 * γ * θ)) := by
  rfl

/-- Applied definitional expansion of `lerchePosIntegrand`. -/
@[simp]
theorem lerchePosIntegrand_apply (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) :
    lerchePosIntegrand α β μ γ z N θ =
      Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (Complex.cos ((α - β) * θ) * fPartialSum μ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ N (2 * γ * θ)) := by
  rfl

/-- Negative-index integrand for `S_-` in the Lerche–Newberger decomposition. -/
noncomputable def lercheNegIntegrand (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  Complex.besselJ (α + β) (2 * z * Real.cos θ) *
    (-Complex.cos ((α - β) * θ) * fPartialSum (-μ) N (2 * γ * θ) +
      Complex.sin ((α - β) * θ) * gPartialSum (-μ) N (2 * γ * θ))

/-- Definitional expansion of `lercheNegIntegrand`. -/
theorem lercheNegIntegrand_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) :
    lercheNegIntegrand α β μ γ z N = fun θ : ℝ ↦
      Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (-Complex.cos ((α - β) * θ) * fPartialSum (-μ) N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum (-μ) N (2 * γ * θ)) := by
  rfl

/-- Applied definitional expansion of `lercheNegIntegrand`. -/
@[simp]
theorem lercheNegIntegrand_apply (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) :
    lercheNegIntegrand α β μ γ z N θ =
      Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (-Complex.cos ((α - β) * θ) * fPartialSum (-μ) N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum (-μ) N (2 * γ * θ)) := by
  rfl

/-- `N`-th partial sum approximation to `S_+` in Eq. (4). -/
noncomputable def lerchePosPartialSum (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), lerchePosIntegrand α β μ γ z N θ

/-- Definitional expansion of `lerchePosPartialSum`. -/
theorem lerchePosPartialSum_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) :
    lerchePosPartialSum α β μ γ z = fun N : ℕ ↦
      ∫ θ in (0 : ℝ)..(Real.pi / 2), lerchePosIntegrand α β μ γ z N θ := by
  rfl

/-- Applied definitional expansion of `lerchePosPartialSum`. -/
@[simp]
theorem lerchePosPartialSum_apply (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) :
    lerchePosPartialSum α β μ γ z N =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), lerchePosIntegrand α β μ γ z N θ := by
  rfl

/-- `N`-th partial sum approximation to `S_-` in Eq. (4). -/
noncomputable def lercheNegPartialSum (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), lercheNegIntegrand α β μ γ z N θ

/-- Definitional expansion of `lercheNegPartialSum`. -/
theorem lercheNegPartialSum_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) :
    lercheNegPartialSum α β μ γ z = fun N : ℕ ↦
      ∫ θ in (0 : ℝ)..(Real.pi / 2), lercheNegIntegrand α β μ γ z N θ := by
  rfl

/-- Applied definitional expansion of `lercheNegPartialSum`. -/
@[simp]
theorem lercheNegPartialSum_apply (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) :
    lercheNegPartialSum α β μ γ z N =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), lercheNegIntegrand α β μ γ z N θ := by
  rfl

private lemma besselJ_two_mul_cos_eq {ν z : ℂ} {θ : ℝ} (hcos : 0 < Real.cos θ) :
    Complex.besselJ ν (2 * z * Real.cos θ) =
      (Real.cos θ : ℂ) ^ ν *
        (z ^ ν * Complex.regularizedHGFun 0 {ν + 1} (-((Real.cos θ : ℂ) * z) ^ 2)) := by
  rw [Complex.besselJ_def]
  dsimp only
  rw [show 2 * z * (Real.cos θ : ℂ) / 2 = (Real.cos θ : ℂ) * z by ring,
    TauCeti.ofReal_mul_cpow hcos.le z ν, mul_assoc]

private lemma norm_besselJ_two_mul_cos_le (ν z : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ‖Complex.besselJ ν (2 * z * Real.cos θ)‖ ≤ C * (Real.cos θ) ^ ν.re := by
  let g : ℝ → ℂ := fun w ↦ z ^ ν * Complex.regularizedHGFun 0 {ν + 1} (-((w : ℂ) * z) ^ 2)
  have hg_cont : Continuous g := by
    dsimp [g]
    exact continuous_const.mul (Complex.analyticOnNhd_regularizedHGFun_zero.continuous.comp
      (by fun_prop))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun θ hθ ↦ ?_⟩
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, Complex.besselJ_zero]
    split_ifs with hν
    · subst hν
      simp only [norm_one, Complex.zero_re, Real.rpow_zero, mul_one, le_max_iff]
      exact Or.inr le_rfl
    · simp only [norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg le_rfl _)
  · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩
    have hcos_mem : Real.cos θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hcos.le, Real.cos_le_one θ⟩
    rw [besselJ_two_mul_cos_eq hcos, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hcos]
    exact (mul_le_mul_of_nonneg_left ((hC₀ _ hcos_mem).trans (le_max_left _ _))
      (Real.rpow_nonneg hcos.le _)).trans_eq (mul_comm _ _)

private lemma aestronglyMeasurable_besselJ_two_mul_cos (ν z : ℂ) :
    AEStronglyMeasurable (fun θ : ℝ ↦ Complex.besselJ ν (2 * z * Real.cos θ))
      (volume.restrict (Set.Ioc 0 (Real.pi / 2))) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hcont : ContinuousOn
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν *
        (z ^ ν * Complex.regularizedHGFun 0 {ν + 1} (-((Real.cos θ : ℂ) * z) ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
    intro θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc1 : ContinuousAt (fun t : ℝ ↦ (Real.cos t : ℂ) ^ ν) θ :=
      ((Complex.continuous_ofReal.continuousAt.comp Real.continuous_cos.continuousAt).cpow
        continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hcos))
    have hc2 : ContinuousAt
        (fun t : ℝ ↦ z ^ ν * Complex.regularizedHGFun 0 {ν + 1} (-((Real.cos t : ℂ) * z) ^ 2))
        θ :=
      (continuous_const.mul (Complex.analyticOnNhd_regularizedHGFun_zero.continuous.comp
        (by fun_prop))).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
    (Eventually.mono (ae_restrict_mem measurableSet_Ioo) fun θ hθ ↦
      (besselJ_two_mul_cos_eq (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)).symm)

private lemma intervalIntegrable_besselJ_two_mul_cos_mul {ν : ℂ} (hν : -1 < ν.re) (z : ℂ)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc 0 (Real.pi / 2))) :
    IntervalIntegrable (fun θ : ℝ ↦ Complex.besselJ ν (2 * z * Real.cos θ) * h θ)
      volume 0 (Real.pi / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  obtain ⟨C_J, hCJ_pos, hJ⟩ := norm_besselJ_two_mul_cos_le ν z
  obtain ⟨C_h, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ (C_J * max C_h 0) * (Real.cos θ) ^ ν.re)
      volume 0 (Real.pi / 2) :=
    (Real.intervalIntegrable_cos_rpow hν ⟨by linarith [Real.pi_pos], hpi⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩).const_mul _
  refine hint_cos.mono_fun' ?_ ?_
  · rw [uIoc_of_le hpi]
    exact (aestronglyMeasurable_besselJ_two_mul_cos ν z).mul
      ((hh.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le hpi] at hθ
    have hθ_cc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [norm_mul]
    exact (mul_le_mul (hJ θ hθ_cc) ((hCh θ hθ_cc).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg hCJ_pos.le (Real.rpow_nonneg hcos_nn _))).trans_eq (by ring)

/-- Watson integral substitution for each term `lercheTerm1D α β μ γ z n` (Eq. (3)). -/
theorem lercheTerm1D_eq_integral {α β : ℂ} (hab : -1 < (α + β).re) (μ : ℂ) (γ : ℝ)
    {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    lercheTerm1D α β μ γ z n =
      (2 / (Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) *
            Complex.besselJ (α + β) (2 * z * Real.cos θ) *
            Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ) := by
  have hab_n : -1 < ((α - (γ : ℂ) * n) + (β + (γ : ℂ) * n)).re := by
    rwa [show (α - (γ : ℂ) * n) + (β + (γ : ℂ) * n) = α + β by ring]
  have hw := Complex.besselJ_mul_besselJ_eq_integral hab_n hz
  rw [show (α - (γ : ℂ) * n) + (β + (γ : ℂ) * n) = α + β by ring,
    show (α - (γ : ℂ) * n) - (β + (γ : ℂ) * n) = α - β - 2 * (γ : ℂ) * n by ring] at hw
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) * Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ) =
      ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [lercheTerm1D_apply, mul_assoc ((-1 : ℂ) ^ n), hw, hcongr]
  ring

/-- Watson integral substitution for the symmetric partial sum of `lercheTerm1D` (Eq. (3)). -/
theorem sum_lercheTerm1D_eq_integral {α β : ℂ} (hab : -1 < (α + β).re) (μ : ℂ) (γ : ℝ)
    {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lercheTerm1D α β μ γ z n =
      (2 / (Real.pi : ℂ)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) *
              Complex.besselJ (α + β) (2 * z * Real.cos θ) *
              Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ) := by
  simp_rw [lercheTerm1D_eq_integral hab μ γ hz, ← Finset.mul_sum]

private lemma sum_Icc_neg_pos_split {E : Type*} [AddCommGroup E] (N₁ N₂ : ℕ) (f : ℤ → E) :
    ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ), f n =
      f 0 + (∑ k ∈ Finset.Icc 1 N₁, f (k : ℤ)) + ∑ k ∈ Finset.Icc 1 N₂, f (-(k : ℤ)) := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) N₁) (Finset.Icc (-(N₂ : ℤ)) (-1)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega
  have hset : Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ) =
      insert (0 : ℤ) (Finset.Icc (1 : ℤ) N₁ ∪ Finset.Icc (-(N₂ : ℤ)) (-1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hpos : ∑ n ∈ Finset.Icc (1 : ℤ) N₁, f n = ∑ k ∈ Finset.Icc 1 N₁, f (k : ℤ) :=
    Finset.sum_bij (fun n _ ↦ n.toNat)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ h1 n₂ h2 heq ↦ by rw [Finset.mem_Icc] at h1 h2; omega)
      (fun k hk ↦ ⟨(k : ℤ), Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; simp [show 0 ≤ n by omega])
  have hneg : ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (-1), f n =
      ∑ k ∈ Finset.Icc 1 N₂, f (-(k : ℤ)) :=
    Finset.sum_bij (fun n _ ↦ (-n).toNat)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ h1 n₂ h2 heq ↦ by rw [Finset.mem_Icc] at h1 h2; omega)
      (fun k hk ↦ ⟨-(k : ℤ), Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; congr 1; omega)
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.sum_union hdisj, hpos, hneg]; abel

private lemma neg_one_zpow_neg_nat (k : ℕ) : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, zpow_natCast]; exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)

private lemma sum_pos_integrand_eq (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℂ) ^ (k : ℤ) / (((k : ℤ) : ℂ) + μ)) *
          Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          Complex.cos ((α - β - 2 * (γ : ℂ) * (k : ℤ)) * θ) =
      lerchePosIntegrand α β μ γ z N θ := by
  rw [lerchePosIntegrand_apply, fPartialSum_apply, gPartialSum_apply]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcos : Complex.cos ((α - β - 2 * (γ : ℂ) * (k : ℤ)) * θ) =
      Complex.cos ((α - β) * θ) * Complex.cos ((k : ℂ) * (2 * γ * θ)) +
        Complex.sin ((α - β) * θ) * Complex.sin ((k : ℂ) * (2 * γ * θ)) := by
    rw [show (α - β - 2 * (γ : ℂ) * (k : ℤ)) * θ =
        (α - β) * θ - (k : ℂ) * (2 * γ * θ) by push_cast; ring, Complex.cos_sub]
  rw [hcos, zpow_natCast]; push_cast; ring

private lemma sum_neg_integrand_eq (α β μ : ℂ) (γ : ℝ) (z : ℂ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℂ) ^ (-(k : ℤ)) / (((-(k : ℤ) : ℤ) : ℂ) + μ)) *
          Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          Complex.cos ((α - β - 2 * (γ : ℂ) * (-(k : ℤ) : ℤ)) * θ) =
      lercheNegIntegrand α β μ γ z N θ := by
  rw [lercheNegIntegrand_apply, fPartialSum_apply, gPartialSum_apply]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcos : Complex.cos ((α - β - 2 * (γ : ℂ) * (-(k : ℤ) : ℤ)) * θ) =
      Complex.cos ((α - β) * θ) * Complex.cos ((k : ℂ) * (2 * γ * θ)) -
        Complex.sin ((α - β) * θ) * Complex.sin ((k : ℂ) * (2 * γ * θ)) := by
    rw [show (α - β - 2 * (γ : ℂ) * (-(k : ℤ) : ℤ)) * θ =
        (α - β) * θ + (k : ℂ) * (2 * γ * θ) by push_cast; ring, Complex.cos_add]
  have hdiv : (-1 : ℂ) ^ (-(k : ℤ)) / (((-(k : ℤ) : ℤ) : ℂ) + μ) =
      -((-1 : ℂ) ^ k / ((k : ℂ) + (-μ))) := by
    rw [neg_one_zpow_neg_nat,
      show (((-(k : ℤ) : ℤ) : ℂ) + μ) = -((k : ℂ) + (-μ)) by push_cast; ring, div_neg]
  rw [hcos, hdiv]; push_cast; ring

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : IntervalIntegrable (fun θ ↦ ∑ j ∈ s, f j θ) volume a b :=
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).congr
        fun θ _ ↦ Finset.sum_apply θ s f
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Asymmetric positive/negative/zero splitting of the Lerche–Newberger partial sum (Eq. (4)). -/
theorem sum_lercheTerm1D_split_asym {α β : ℂ} (hab : -1 < (α + β).re) (μ : ℂ) (γ : ℝ)
    {z : ℂ} (hz : z ≠ 0) (N₁ N₂ : ℕ) :
    ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ), lercheTerm1D α β μ γ z n =
      (2 / (Real.pi : ℂ)) *
        (lerchePosPartialSum α β μ γ z N₁ + lercheNegPartialSum α β μ γ z N₂ +
          μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ)) := by
  have hterm (n : ℤ) : lercheTerm1D α β μ γ z n =
      (2 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) * Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ) :=
    lercheTerm1D_eq_integral hab μ γ hz n
  simp_rw [hterm]
  rw [sum_Icc_neg_pos_split N₁ N₂]
  simp_rw [← Finset.mul_sum, ← mul_add]
  congr 1
  have hint_fn (n : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ ((-1 : ℂ) ^ n / ((n : ℂ) + μ)) *
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ)) volume 0 (Real.pi / 2) := by
    simpa only [mul_assoc] using (intervalIntegrable_besselJ_two_mul_cos_mul hab z
      (h := fun θ : ℝ ↦ Complex.cos ((α - β - 2 * (γ : ℂ) * n) * θ)) (by fun_prop)).const_mul _
  have h0 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-1 : ℂ) ^ (0 : ℤ) / (((0 : ℤ) : ℂ) + μ)) *
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β - 2 * (γ : ℂ) * (0 : ℤ)) * θ) =
      μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [mul_assoc]
  have hpos : ∑ k ∈ Finset.Icc 1 N₁, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-1 : ℂ) ^ (k : ℤ) / (((k : ℤ) : ℂ) + μ)) *
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β - 2 * (γ : ℂ) * (k : ℤ)) * θ) =
      lerchePosPartialSum α β μ γ z N₁ := by
    rw [← intervalIntegral_sum (Finset.Icc 1 N₁) fun k _ ↦ hint_fn (k : ℤ),
      lerchePosPartialSum_apply]
    exact intervalIntegral.integral_congr fun θ _ ↦ sum_pos_integrand_eq α β μ γ z N₁ θ
  have hneg : ∑ k ∈ Finset.Icc 1 N₂, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-1 : ℂ) ^ (-(k : ℤ)) / (((-(k : ℤ) : ℤ) : ℂ) + μ)) *
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β - 2 * (γ : ℂ) * (-(k : ℤ) : ℤ)) * θ) =
      lercheNegPartialSum α β μ γ z N₂ := by
    rw [← intervalIntegral_sum (Finset.Icc 1 N₂) fun k _ ↦ hint_fn (-(k : ℤ)),
      lercheNegPartialSum_apply]
    exact intervalIntegral.integral_congr fun θ _ ↦ sum_neg_integrand_eq α β μ γ z N₂ θ
  rw [h0, hpos, hneg]; ring

/-- Symmetric positive/negative/zero splitting of the Lerche–Newberger partial sum (Eq. (4)). -/
theorem sum_lercheTerm1D_split {α β : ℂ} (hab : -1 < (α + β).re) (μ : ℂ) (γ : ℝ)
    {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lercheTerm1D α β μ γ z n =
      (2 / (Real.pi : ℂ)) *
        (lerchePosPartialSum α β μ γ z N + lercheNegPartialSum α β μ γ z N +
          μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ)) :=
  sum_lercheTerm1D_split_asym hab μ γ hz N N

/-! ### 3. Symmetric Lerch Cosine/Sine Identities and Sine Endpoint Erratum (Eq. (12)) -/

/-- Symmetric Lerch cosine identity on `[-π, π]` (Eq. (12), cosine part). -/
theorem eq12_cos {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.cos ((n : ℂ) * θ))
      atTop (𝓝 (Real.pi * Complex.cos (μ * θ) / Complex.sin (Real.pi * μ))) := by
  simpa only [div_mul_eq_mul_div] using Fourier.tendsto_sum_neg_one_pow_div_add_mul_cos hμ hθ

/-- Symmetric Lerch sine identity on `(-π, π)` (Eq. (12), sine part). -/
theorem eq12_sin {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.sin ((n : ℂ) * θ))
      atTop (𝓝 (-Real.pi * Complex.sin (μ * θ) / Complex.sin (Real.pi * μ))) := by
  simpa only [div_mul_eq_mul_div] using Fourier.tendsto_sum_neg_one_pow_div_add_mul_sin hμ hθ

private lemma sin_pi_mul_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    Complex.sin (Real.pi * μ) ≠ 0 := by
  intro h
  rcases Complex.sin_eq_zero_iff.mp h with ⟨k, hk⟩
  exact hμ k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hk.trans (mul_comm _ _)))

/-- Erratum on Eq. (12): the preprint states the sine formula on the closed interval `[-π, π]`,
but at `θ = π` every partial sum vanishes (`0`) whereas the right-hand side equals `-π ≠ 0`. -/
theorem erratum_eq12_sin_at_pi {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    (∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.sin ((n : ℂ) * Real.pi) = 0) ∧
      (-(Real.pi : ℂ) * Complex.sin (μ * Real.pi) / Complex.sin (Real.pi * μ) =
        -(Real.pi : ℂ)) ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.sin ((n : ℂ) * Real.pi))
        atTop (𝓝 (-(Real.pi : ℂ) * Complex.sin (μ * Real.pi) / Complex.sin (Real.pi * μ))) := by
  have hzero (N : ℕ) : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.sin ((n : ℂ) * Real.pi) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [Complex.sin_int_mul_pi, mul_zero]
  have hsin := sin_pi_mul_ne_zero hμ
  have hrhs : -(Real.pi : ℂ) * Complex.sin (μ * Real.pi) / Complex.sin (Real.pi * μ) =
      -(Real.pi : ℂ) := by
    rw [mul_comm μ (Real.pi : ℂ), mul_div_cancel_right₀ _ hsin]
  refine ⟨hzero, hrhs, fun ht ↦ ?_⟩
  have heq : (0 : ℂ) = -(Real.pi : ℂ) :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := (0 : ℂ))).congr fun N ↦ (hzero N).symm)
      (hrhs ▸ ht)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hpi (neg_eq_zero.mp heq.symm)

/-- Non-vacuity witness for `erratum_eq12_sin_at_pi` at `μ = 1 / 2`. -/
theorem erratum_eq12_sin_at_pi_half :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + (1 / 2 : ℂ)) * Complex.sin ((n : ℂ) * Real.pi))
      atTop (𝓝 (-(Real.pi : ℂ) * Complex.sin ((1 / 2 : ℂ) * Real.pi) /
        Complex.sin (Real.pi * (1 / 2 : ℂ)))) := by
  refine (erratum_eq12_sin_at_pi fun k h ↦ ?_).2.2
  have hre := congrArg Complex.re h
  simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, Complex.intCast_re]
    at hre
  have : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  exact absurd (Int.cast_injective this) (by omega)

/-! ### 4. Dominated Convergence Interchange and 1D Lerche–Newberger Theorem (Eqs. (13), (1)) -/

/-- Limiting positive-frequency integral `S_+` in Eqs. (4) and (13). -/
noncomputable def lerchePosLimit (α β μ : ℂ) (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Complex.besselJ (α + β) (2 * z * Real.cos θ) *
      (Complex.cos ((α - β) * θ) *
          ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
            Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
        Complex.sin ((α - β) * θ) *
          ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
            Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I)))

/-- Definitional expansion of `lerchePosLimit`. -/
theorem lerchePosLimit_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) :
    lerchePosLimit α β μ γ z =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) := by
  rfl

/-- Limiting negative-frequency integral `S_-` in Eqs. (4) and (13). -/
noncomputable def lercheNegLimit (α β μ : ℂ) (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Complex.besselJ (α + β) (2 * z * Real.cos θ) *
      (Complex.cos ((α - β) * θ) *
          ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
            Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
        Complex.sin ((α - β) * θ) *
          ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
            Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I)))

/-- Definitional expansion of `lercheNegLimit`. -/
theorem lercheNegLimit_def (α β μ : ℂ) (γ : ℝ) (z : ℂ) :
    lercheNegLimit α β μ γ z =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) *
              ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
                Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
                Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) := by
  rfl

private lemma abs_log_one_add_cos_scaled_le {γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| ≤
      2 * |Real.log (Real.cos θ)| + 2 * Real.log 2 := by
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hγθ_lo : 0 ≤ γ * θ := mul_nonneg hγ0.le hθ.1.le
  have hγθ_le : γ * θ ≤ θ := mul_le_of_le_one_left hθ.1.le hγ1
  have hcos_le : Real.cos θ ≤ Real.cos (γ * θ) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hγθ_lo, hγθ_le.trans (by linarith [hθ.2, Real.pi_pos])⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hγθ_le
  have hcos_γ : 0 < Real.cos (γ * θ) := lt_of_lt_of_le hcos_θ hcos_le
  have hcos_γ_le : Real.cos (γ * θ) ≤ 1 := Real.cos_le_one _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_neg : |Real.log (Real.cos (γ * θ))| ≤ |Real.log (Real.cos θ)| := by
    rw [abs_of_nonpos (Real.log_nonpos hcos_γ.le hcos_γ_le),
      abs_of_nonpos (Real.log_nonpos hcos_θ.le (Real.cos_le_one θ)), neg_le_neg_iff]
    exact Real.log_le_log hcos_θ hcos_le
  have hid : 1 + Real.cos (2 * γ * θ) = 2 * Real.cos (γ * θ) ^ 2 := by
    rw [show 2 * γ * θ = 2 * (γ * θ) by ring, Real.cos_two_mul (γ * θ)]; ring
  rw [hid, Real.log_mul two_ne_zero (pow_ne_zero 2 hcos_γ.ne'), Real.log_pow]
  push_cast
  have heq : Real.log 2 + 2 * Real.log (Real.cos (γ * θ)) + Real.log 2 =
      2 * Real.log (Real.cos (γ * θ)) + 2 * Real.log 2 := by ring
  rw [heq]
  calc |2 * Real.log (Real.cos (γ * θ)) + 2 * Real.log 2|
      ≤ |2 * Real.log (Real.cos (γ * θ))| + |2 * Real.log 2| := abs_add_le _ _
    _ = 2 * |Real.log (Real.cos (γ * θ))| + 2 * Real.log 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hlog2]
    _ ≤ 2 * |Real.log (Real.cos θ)| + 2 * Real.log 2 := by gcongr

private lemma abs_log_le_rpow_neg_div {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    |Real.log x| ≤ ε⁻¹ * x ^ (-ε) := by
  rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
  have hrpow_pos : 0 < x⁻¹ ^ ε := Real.rpow_pos_of_pos (inv_pos.mpr hx0) ε
  have hlog := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow (inv_pos.mpr hx0), Real.log_inv] at hlog
  have h1 : ε * -Real.log x ≤ x⁻¹ ^ ε := by linarith
  rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le] at h1
  exact (le_inv_mul_iff₀ hε).mpr h1

private lemma integrableOn_cos_rpow_mul_log_one_add_cos
    {r : ℝ} (hr : -1 < r) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ) ^ r *
        ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C))
      (Set.Ioc 0 (Real.pi / 2)) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ (Real.cos θ) ^ r *
        ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C))
      (volume.restrict (Set.Ioc 0 (Real.pi / 2))) :=
    (((Real.continuous_cos.measurable.pow_const r).mul
      (((continuous_abs.measurable.comp
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.const_add
          1).log.add_const _)).const_mul (1 / 2)).add_const C))).aestronglyMeasurable
  by_cases hr0 : 0 ≤ r
  · have h_log_int : IntervalIntegrable
        (fun θ : ℝ ↦ |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2|)
        volume 0 (Real.pi / 2) := by
      have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
        ((Fourier.integrableOn_abs_log_one_add_cos 0 (γ * Real.pi)).mono_set Ioc_subset_Icc_self)
      have h1 := h0.comp_mul_left (c := 2 * γ)
      have hdiv_eq : γ * Real.pi / (2 * γ) = Real.pi / 2 := by field_simp [hγ0.ne']
      rw [zero_div, hdiv_eq] at h1
      exact h1
    have h_dom : IntegrableOn
        (fun θ : ℝ ↦ (1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C)
        (Set.Ioc 0 (Real.pi / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
        ((h_log_int.const_mul (1 / 2)).add intervalIntegrable_const))
    refine h_dom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrpow_le : (Real.cos θ) ^ r ≤ 1 := Real.rpow_le_one hcos_nn (Real.cos_le_one θ) hr0
    have hnn : 0 ≤ (1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hcos_nn r) hnn)]
    exact mul_le_of_le_one_left hnn hrpow_le
  · push Not at hr0
    let ε : ℝ := (r + 1) / 2
    let q : ℝ := (r - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hq : -1 < q := by dsimp [q]; linarith
    have hq_eq : r - ε = q := by dsimp [ε, q]; ring
    let K : ℝ := Real.log 2 + C + ε⁻¹
    have h_dom : IntegrableOn (fun θ : ℝ ↦ K * (Real.cos θ) ^ q)
        (Set.Ioc 0 (Real.pi / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
        ((Real.intervalIntegrable_cos_rpow hq ⟨by linarith [Real.pi_pos], hpi⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩).const_mul K)
    refine h_dom.mono' hmeas ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hfac1 : (1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C ≤
        |Real.log (Real.cos θ)| + (Real.log 2 + C) := by
      linarith [abs_log_one_add_cos_scaled_le hγ0 hγ1 hθ]
    have hlog_abs := abs_log_le_rpow_neg_div hcos hcos1 hε
    have hrpow_q : (Real.cos θ) ^ r ≤ (Real.cos θ) ^ q :=
      Real.rpow_le_rpow_of_exponent_ge hcos hcos1 (by dsimp [q]; linarith)
    have hprod : (Real.cos θ) ^ r * |Real.log (Real.cos θ)| ≤ ε⁻¹ * (Real.cos θ) ^ q := by
      calc (Real.cos θ) ^ r * |Real.log (Real.cos θ)|
          ≤ (Real.cos θ) ^ r * (ε⁻¹ * (Real.cos θ) ^ (-ε)) := by gcongr
        _ = ε⁻¹ * ((Real.cos θ) ^ r * (Real.cos θ) ^ (-ε)) := by ring
        _ = ε⁻¹ * (Real.cos θ) ^ q := by rw [← Real.rpow_add hcos, ← hq_eq, sub_eq_add_neg]
    have hnn : 0 ≤ (1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hcos.le r) hnn)]
    calc (Real.cos θ) ^ r *
          ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + C)
        ≤ (Real.cos θ) ^ r * (|Real.log (Real.cos θ)| + (Real.log 2 + C)) := by
          gcongr
      _ = (Real.cos θ) ^ r * |Real.log (Real.cos θ)| +
            (Real.log 2 + C) * (Real.cos θ) ^ r := by ring
      _ ≤ ε⁻¹ * (Real.cos θ) ^ q + (Real.log 2 + C) * (Real.cos θ) ^ q := by
          gcongr
      _ = K * (Real.cos θ) ^ q := by dsimp [K]; ring

private lemma tendsto_lerche_integral_of_dominated {α β μ₀ : ℂ} (hab : -1 < (α + β).re)
    (hμ₀ : ∀ k : ℕ, 1 ≤ k → μ₀ ≠ -(k : ℂ)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (z : ℂ)
    (s : ℝ) {limF limG : ℝ → ℂ}
    (hlimF : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ fPartialSum μ₀ N (2 * γ * θ)) atTop (𝓝 (limF θ)))
    (hlimG : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ gPartialSum μ₀ N (2 * γ * θ)) atTop (𝓝 (limG θ))) :
    Tendsto
      (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (s * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
            Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)))
      atTop
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (s * Complex.cos ((α - β) * θ) * limF θ +
            Complex.sin ((α - β) * θ) * limG θ))) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi]
  obtain ⟨C_J, hCJ_pos, hJ⟩ := norm_besselJ_two_mul_cos_le (α + β) z
  obtain ⟨C_c, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun θ : ℝ ↦ (s : ℂ) * Complex.cos ((α - β) * θ))
    (Continuous.continuousOn (by fun_prop))
  obtain ⟨C_s, hCs⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun θ : ℝ ↦ Complex.sin ((α - β) * θ)) (Continuous.continuousOn (by fun_prop))
  obtain ⟨M₁, hM₁, h_f_le, _⟩ := norm_fPartialSum_le hμ₀ (-Real.pi) Real.pi
  let M₂ : ℝ := 1 + Real.pi + Fourier.lerchRemainderNormSum μ₀
  have hM₂ : 0 ≤ M₂ :=
    add_nonneg (by positivity [Real.pi_pos]) (Fourier.lerchRemainderNormSum_nonneg μ₀)
  let K_T : ℝ := max (max C_c C_s) 0
  have hKT : 0 ≤ K_T := le_max_right _ _
  let bound : ℝ → ℝ := fun θ ↦
    (C_J * K_T) * ((Real.cos θ) ^ (α + β).re *
      ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc 0 (Real.pi / 2))) :=
    (integrableOn_cos_rpow_mul_log_one_add_cos hab hγ0 hγ1
      (add_nonneg hM₁ hM₂)).const_mul (C_J * K_T)
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable
      (fun θ : ℝ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (s * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)))
      (volume.restrict (Set.Ioc 0 (Real.pi / 2))) := fun N ↦ by
    have hcont : Continuous fun θ : ℝ ↦
        (s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ) :=
      ((continuous_const.mul (Complex.continuous_cos.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul
        ((continuous_fPartialSum μ₀ N).comp (continuous_const.mul continuous_id))).add
        ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((continuous_gPartialSum μ₀ N).comp (continuous_const.mul continuous_id)))
    exact (aestronglyMeasurable_besselJ_two_mul_cos (α + β) z).mul hcont.aestronglyMeasurable
  have h_bound : ∀ N : ℕ, ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (Real.pi / 2))),
      ‖Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (s * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ))‖ ≤ bound θ := by
    intro N
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ_cc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1.le, hθ.2.le⟩
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
    have hc_le : ‖(s : ℂ) * Complex.cos ((α - β) * θ)‖ ≤ K_T :=
      (hCc θ hθ_cc).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hs_le : ‖Complex.sin ((α - β) * θ)‖ ≤ K_T :=
      (hCs θ hθ_cc).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hinner : ‖(s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)‖ ≤
        K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)) := by
      calc ‖(s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
              Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)‖
          ≤ ‖(s : ℂ) * Complex.cos ((α - β) * θ)‖ * ‖fPartialSum μ₀ N (2 * γ * θ)‖ +
              ‖Complex.sin ((α - β) * θ)‖ * ‖gPartialSum μ₀ N (2 * γ * θ)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul ((s : ℂ) * _), norm_mul (Complex.sin _)])
        _ ≤ K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + M₁) +
              K_T * M₂ :=
            add_le_add (mul_le_mul hc_le (h_f_le N (2 * γ * θ) h2γθ) (norm_nonneg _) hKT)
              (mul_le_mul hs_le (norm_gPartialSum_le hμ₀ N (2 * γ * θ)) (norm_nonneg _) hKT)
        _ = K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)) := by
            ring
    rw [norm_mul]
    exact (mul_le_mul (hJ θ hθ_cc) hinner (norm_nonneg _)
      (mul_nonneg hCJ_pos.le (Real.rpow_nonneg hcos_nn _))).trans_eq (by dsimp [bound]; ring)
  have h_lim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (Real.pi / 2))),
      Tendsto (fun N ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (s * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)))
        atTop (𝓝 (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (s * Complex.cos ((α - β) * θ) * limF θ +
            Complex.sin ((α - β) * θ) * limG θ))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hlimF θ hθ)).add (tendsto_const_nhds.mul (hlimG θ hθ)))
  exact MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int h_bound
    h_lim

/-- Dominated convergence interchange for `S_+` (Eq. (13), positive branch). -/
theorem tendsto_lerchePos1D {α β μ : ℂ} (hab : -1 < (α + β).re) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ lerchePosPartialSum α β μ γ z N) atTop
      (𝓝 (lerchePosLimit α β μ γ z)) := by
  have hμ₀ : ∀ k : ℕ, 1 ≤ k → μ ≠ -(k : ℂ) := fun k _ ↦ by simpa using hμ (-(k : ℤ))
  have hlimF : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ fPartialSum μ N (2 * γ * θ)) atTop
        (𝓝 ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
          Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2)) := fun θ hθ ↦ by
    simpa only [fPartialSum_def] using Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_cos hμ
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
  have hlimG : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ gPartialSum μ N (2 * γ * θ)) atTop
        (𝓝 ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
          Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) := fun θ hθ ↦ by
    simpa only [gPartialSum_def] using Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_sin hμ
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
  simpa only [lerchePosPartialSum_def, lerchePosIntegrand_apply, lerchePosLimit_def,
    Complex.ofReal_one, one_mul] using
    tendsto_lerche_integral_of_dominated hab hμ₀ hγ0 hγ1 z 1 hlimF hlimG

/-- Dominated convergence interchange for `S_-` (Eq. (13), negative branch). -/
theorem tendsto_lercheNeg1D {α β μ : ℂ} (hab : -1 < (α + β).re) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ lercheNegPartialSum α β μ γ z N) atTop
      (𝓝 (lercheNegLimit α β μ γ z)) := by
  have hneg_μ : ∀ k : ℤ, -μ ≠ k := fun k h ↦ hμ (-k) (by push_cast; linear_combination -h)
  have hμ₀ : ∀ k : ℕ, 1 ≤ k → -μ ≠ -(k : ℂ) := fun k _ ↦ by simpa using hneg_μ (-(k : ℤ))
  have hlimF : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ fPartialSum (-μ) N (2 * γ * θ)) atTop
        (𝓝 (-((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
          Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2))) := fun θ hθ ↦ by
    have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
    rw [show -((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
          Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) =
        (Fourier.posAlternatingLerchLimit (-μ) (2 * γ * θ) +
          Fourier.posAlternatingLerchLimit (-μ) (-(2 * γ * θ))) / 2 by
        simp only [Fourier.negAlternatingLerchLimit_def, neg_neg]; ring]
    simpa only [fPartialSum_def] using
      Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_cos hneg_μ h2γθ
  have hlimG : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun N : ℕ ↦ gPartialSum (-μ) N (2 * γ * θ)) atTop
        (𝓝 ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
          Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) := fun θ hθ ↦ by
    have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
    rw [show (Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
          Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I) =
        (Fourier.posAlternatingLerchLimit (-μ) (2 * γ * θ) -
          Fourier.posAlternatingLerchLimit (-μ) (-(2 * γ * θ))) / (2 * Complex.I) by
        simp only [Fourier.negAlternatingLerchLimit_def, neg_neg]; ring]
    simpa only [gPartialSum_def] using
      Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_sin hneg_μ h2γθ
  have hd := tendsto_lerche_integral_of_dominated hab hμ₀ hγ0 hγ1 z (-1) hlimF hlimG
  simpa only [lercheNegPartialSum_def, lercheNegIntegrand_apply, lercheNegLimit_def,
    Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg, neg_neg] using hd

private lemma intervalIntegrable_lercheLimit_aux {α β μ₀ : ℂ} (hab : -1 < (α + β).re)
    (hμ₀ : ∀ k : ℤ, μ₀ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (z : ℂ) (s : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (s * Complex.cos ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) +
              Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / 2) +
          Complex.sin ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) -
              Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / (2 * Complex.I))))
      volume 0 (Real.pi / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  obtain ⟨C_J, hCJ_pos, hJ⟩ := norm_besselJ_two_mul_cos_le (α + β) z
  obtain ⟨C_c, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun θ : ℝ ↦ (s : ℂ) * Complex.cos ((α - β) * θ))
    (Continuous.continuousOn (by fun_prop))
  obtain ⟨C_s, hCs⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun θ : ℝ ↦ Complex.sin ((α - β) * θ)) (Continuous.continuousOn (by fun_prop))
  have hμ_nat : ∀ k : ℕ, 1 ≤ k → μ₀ ≠ -(k : ℂ) := fun k _ ↦ by simpa using hμ₀ (-(k : ℤ))
  obtain ⟨M₁, hM₁, h_f_le, _⟩ := norm_fPartialSum_le hμ_nat (-Real.pi) Real.pi
  let M₂ : ℝ := 1 + Real.pi + Fourier.lerchRemainderNormSum μ₀
  have hM₂ : 0 ≤ M₂ :=
    add_nonneg (by positivity [Real.pi_pos]) (Fourier.lerchRemainderNormSum_nonneg μ₀)
  let K_T : ℝ := max (max C_c C_s) 0
  have hKT : 0 ≤ K_T := le_max_right _ _
  let bound : ℝ → ℝ := fun θ ↦
    (C_J * K_T) * ((Real.cos θ) ^ (α + β).re *
      ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)))
  have hbound_int : IntegrableOn bound (Set.Ioc 0 (Real.pi / 2)) :=
    (integrableOn_cos_rpow_mul_log_one_add_cos hab hγ0 hγ1
      (add_nonneg hM₁ hM₂)).const_mul (C_J * K_T)
  have hlim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (Real.pi / 2))),
      Tendsto (fun N : ℕ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          ((s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
            Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ))) atTop
        (𝓝 (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (s * Complex.cos ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) +
                Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / 2) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) -
                Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / (2 * Complex.I))))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_cos hμ₀ h2γθ)).add
        (tendsto_const_nhds.mul (Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_sin hμ₀ h2γθ)))
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (s * Complex.cos ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) +
              Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / 2) +
          Complex.sin ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ₀ (2 * γ * θ) -
              Fourier.posAlternatingLerchLimit μ₀ (-(2 * γ * θ))) / (2 * Complex.I))))
      (volume.restrict (Set.Ioc 0 (Real.pi / 2))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_) hlim
    have hcont : Continuous fun θ : ℝ ↦
        (s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ) :=
      ((continuous_const.mul (Complex.continuous_cos.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul
        ((continuous_fPartialSum μ₀ N).comp (continuous_const.mul continuous_id))).add
        ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((continuous_gPartialSum μ₀ N).comp (continuous_const.mul continuous_id)))
    exact (aestronglyMeasurable_besselJ_two_mul_cos (α + β) z).mul hcont.aestronglyMeasurable
  refine hbound_int.mono' hmeas ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hθ_cc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1.le, hθ.2.le⟩
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
      by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
  have hN (N : ℕ) : ‖Complex.besselJ (α + β) (2 * z * Real.cos θ) *
      ((s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
        Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ))‖ ≤ bound θ := by
    have hc_le : ‖(s : ℂ) * Complex.cos ((α - β) * θ)‖ ≤ K_T :=
      (hCc θ hθ_cc).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hs_le : ‖Complex.sin ((α - β) * θ)‖ ≤ K_T :=
      (hCs θ hθ_cc).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hinner : ‖(s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
          Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)‖ ≤
        K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)) := by
      calc ‖(s : ℂ) * Complex.cos ((α - β) * θ) * fPartialSum μ₀ N (2 * γ * θ) +
              Complex.sin ((α - β) * θ) * gPartialSum μ₀ N (2 * γ * θ)‖
          ≤ ‖(s : ℂ) * Complex.cos ((α - β) * θ)‖ * ‖fPartialSum μ₀ N (2 * γ * θ)‖ +
              ‖Complex.sin ((α - β) * θ)‖ * ‖gPartialSum μ₀ N (2 * γ * θ)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul ((s : ℂ) * _), norm_mul (Complex.sin _)])
        _ ≤ K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + M₁) +
              K_T * M₂ :=
            add_le_add (mul_le_mul hc_le (h_f_le N (2 * γ * θ) h2γθ) (norm_nonneg _) hKT)
              (mul_le_mul hs_le (norm_gPartialSum_le hμ_nat N (2 * γ * θ)) (norm_nonneg _) hKT)
        _ = K_T * ((1 / 2) * |Real.log (1 + Real.cos (2 * γ * θ)) + Real.log 2| + (M₁ + M₂)) := by
            ring
    rw [norm_mul]
    exact (mul_le_mul (hJ θ hθ_cc) hinner (norm_nonneg _)
      (mul_nonneg hCJ_pos.le (Real.rpow_nonneg hcos_nn _))).trans_eq (by dsimp [bound]; ring)
  exact le_of_tendsto (tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul (Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_cos hμ₀ h2γθ)).add
      (tendsto_const_nhds.mul
        (Fourier.tendsto_sum_pos_neg_one_pow_div_add_mul_sin hμ₀ h2γθ)))).norm
    (Eventually.of_forall hN)

/-- Closed-form integral reduction of `S_+ + S_- + μ⁻¹ ∫ ...` (Eq. (13)). -/
theorem lercheLimit1D_eq_eq13 {α β μ : ℂ} (hab : -1 < (α + β).re) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (z : ℂ) :
    (2 / (Real.pi : ℂ)) * (lerchePosLimit α β μ γ z + lercheNegLimit α β μ γ z +
        μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ)) =
      (2 / Complex.sin (Real.pi * μ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          Complex.cos ((α - β + 2 * (γ : ℂ) * μ) * θ) := by
  have hint_pos : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (Complex.cos ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
              Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
          Complex.sin ((α - β) * θ) *
            ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
              Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))))
      volume 0 (Real.pi / 2) := by
    simpa only [Complex.ofReal_one, one_mul] using
      intervalIntegrable_lercheLimit_aux hab hμ hγ0 hγ1 z 1
  have hneg_μ : ∀ k : ℤ, -μ ≠ k := fun k h ↦ hμ (-k) (by push_cast; linear_combination -h)
  have hint_neg : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        (Complex.cos ((α - β) * θ) *
            ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
              Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
          Complex.sin ((α - β) * θ) *
            ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
              Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))))
      volume 0 (Real.pi / 2) := by
    refine IntervalIntegrable.congr (fun θ _ ↦ ?_)
      (intervalIntegrable_lercheLimit_aux hab hneg_μ hγ0 hγ1 z (-1))
    simp only [Fourier.negAlternatingLerchLimit_def, Complex.ofReal_neg, Complex.ofReal_one,
      neg_neg]
    ring
  have hint_zero : IntervalIntegrable
      (fun θ : ℝ ↦ μ⁻¹ * (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
        Complex.cos ((α - β) * θ))) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_besselJ_two_mul_cos_mul hab z (h := fun θ ↦ Complex.cos ((α - β) * θ))
      (by fun_prop)).const_mul _
  rw [lerchePosLimit_def, lercheNegLimit_def, ← intervalIntegral.integral_const_mul μ⁻¹,
    ← intervalIntegral.integral_add hint_pos hint_neg,
    ← intervalIntegral.integral_add (hint_pos.add hint_neg) hint_zero]
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) +
        Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) *
              ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
                Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
                Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) +
        μ⁻¹ * (Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.pi : ℂ) / Complex.sin (Real.pi * μ)) *
          (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
            Complex.cos ((α - β + 2 * (γ : ℂ) * μ) * θ)) := by
    have hpi : 0 ≤ Real.pi / 2 := by positivity
    simp_rw [intervalIntegral.integral_of_le hpi]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have h2γθ : 2 * γ * θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mul_pos (mul_pos two_pos hγ0) hθ.1],
        by nlinarith [hθ.1, hθ.2, hγ0, hγ1]⟩
    have hc := Fourier.tendsto_sum_neg_one_pow_div_add_mul_cos_split hμ h2γθ
    have hs := Fourier.tendsto_sum_neg_one_pow_div_add_mul_sin_split hμ h2γθ
    have hcos_add : Complex.cos ((α - β + 2 * (γ : ℂ) * μ) * θ) =
        Complex.cos ((α - β) * θ) * Complex.cos (μ * (2 * γ * θ)) -
          Complex.sin ((α - β) * θ) * Complex.sin (μ * (2 * γ * θ)) := by
      rw [show (α - β + 2 * (γ : ℂ) * μ) * θ = (α - β) * θ + μ * (2 * γ * θ) by ring,
        Complex.cos_add]
    calc _ = Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) +
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / 2 +
                (Fourier.negAlternatingLerchLimit μ (2 * γ * θ) +
                  Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / 2 + μ⁻¹) +
            Complex.sin ((α - β) * θ) *
              ((Fourier.posAlternatingLerchLimit μ (2 * γ * θ) -
                Fourier.posAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I) +
                (Fourier.negAlternatingLerchLimit μ (2 * γ * θ) -
                  Fourier.negAlternatingLerchLimit μ (-(2 * γ * θ))) / (2 * Complex.I))) := by
          ring
      _ = Complex.besselJ (α + β) (2 * z * Real.cos θ) *
          (Complex.cos ((α - β) * θ) * ((Real.pi : ℂ) / Complex.sin (Real.pi * μ) *
              Complex.cos (μ * ↑(2 * γ * θ))) +
            Complex.sin ((α - β) * θ) * (-(Real.pi : ℂ) / Complex.sin (Real.pi * μ) *
              Complex.sin (μ * ↑(2 * γ * θ)))) := by
          rw [hc, hs]
      _ = ((Real.pi : ℂ) / Complex.sin (Real.pi * μ)) *
            (Complex.besselJ (α + β) (2 * z * Real.cos θ) *
              Complex.cos ((α - β + 2 * (γ : ℂ) * μ) * θ)) := by
          rw [hcos_add]; push_cast; ring
  have hpref : (2 / (Real.pi : ℂ)) * ((Real.pi : ℂ) / Complex.sin (Real.pi * μ)) =
      2 / Complex.sin (Real.pi * μ) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc, hpref]

/-- Evaluation of `(2 / π) * (S_+ + S_- + μ⁻¹ ∫ ...)` to the Eq. (1) right-hand side. -/
theorem lercheLimit1D_eq_rhs {α β μ : ℂ} (hab : -1 < (α + β).re) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    (2 / (Real.pi : ℂ)) * (lerchePosLimit α β μ γ z + lercheNegLimit α β μ γ z +
        μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ)) =
      (Real.pi / Complex.sin (μ * Real.pi)) *
        Complex.besselJ (α + (γ : ℂ) * μ) z * Complex.besselJ (β - (γ : ℂ) * μ) z := by
  have hab_μ : -1 < ((α + (γ : ℂ) * μ) + (β - (γ : ℂ) * μ)).re := by
    rwa [show (α + (γ : ℂ) * μ) + (β - (γ : ℂ) * μ) = α + β by ring]
  have hw := Complex.besselJ_mul_besselJ_eq_integral hab_μ hz
  rw [show (α + (γ : ℂ) * μ) + (β - (γ : ℂ) * μ) = α + β by ring,
    show (α + (γ : ℂ) * μ) - (β - (γ : ℂ) * μ) = α - β + 2 * (γ : ℂ) * μ by ring] at hw
  rw [lercheLimit1D_eq_eq13 hab hμ hγ0 hγ1 z,
    mul_assoc ((Real.pi : ℂ) / Complex.sin (μ * Real.pi)), hw, mul_comm μ (Real.pi : ℂ)]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, sin_pi_mul_ne_zero hμ]

/-- **1D Lerche–Newberger Formula (asymmetric double-limit form matching Eq. (4))**: for
`-1 < (α + β).re`, `μ ∉ ℤ`, `γ ∈ (0, 1]`, and `z ≠ 0`, the asymmetric partial sums converge to
`(2 / π) * (S_+ + S_- + μ⁻¹ ∫ ...)` as both truncation bounds tend to infinity. -/
theorem lercheNewberger_1d_eq4 {α β μ : ℂ} (hab : -1 < (α + β).re)
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ∑ n ∈ Finset.Icc (-(p.2 : ℤ)) (p.1 : ℤ), lercheTerm1D α β μ γ z n)
      (atTop ×ˢ atTop)
      (𝓝 ((2 / (Real.pi : ℂ)) * (lerchePosLimit α β μ γ z + lercheNegLimit α β μ γ z +
        μ⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Complex.besselJ (α + β) (2 * z * Real.cos θ) * Complex.cos ((α - β) * θ)))) := by
  simp_rw [fun p : ℕ × ℕ ↦ sum_lercheTerm1D_split_asym hab μ γ hz p.1 p.2]
  have hp : Tendsto (fun p : ℕ × ℕ ↦ lerchePosPartialSum α β μ γ z p.1) (atTop ×ˢ atTop)
      (𝓝 (lerchePosLimit α β μ γ z)) :=
    (tendsto_lerchePos1D hab hμ hγ0 hγ1 z).comp tendsto_fst
  have hn : Tendsto (fun p : ℕ × ℕ ↦ lercheNegPartialSum α β μ γ z p.2) (atTop ×ˢ atTop)
      (𝓝 (lercheNegLimit α β μ γ z)) :=
    (tendsto_lercheNeg1D hab hμ hγ0 hγ1 z).comp tendsto_snd
  exact tendsto_const_nhds.mul ((hp.add hn).add tendsto_const_nhds)

/-- **1D Lerche–Newberger Formula (asymmetric split form, Eq. (1))**: for `-1 < (α + β).re`,
`μ ∉ ℤ`, `γ ∈ (0, 1]`, and `z ≠ 0`, the doubly-infinite sum converges independently over positive
and negative indices to `(π / sin(μ π)) J_{α + γ μ}(z) J_{β - γ μ}(z)`. -/
theorem lercheNewberger_1d_split {α β μ : ℂ} (hab : -1 < (α + β).re)
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ∑ n ∈ Finset.Icc (-(p.2 : ℤ)) (p.1 : ℤ), lercheTerm1D α β μ γ z n)
      (atTop ×ˢ atTop)
      (𝓝 ((Real.pi / Complex.sin (μ * Real.pi)) *
        Complex.besselJ (α + (γ : ℂ) * μ) z * Complex.besselJ (β - (γ : ℂ) * μ) z)) := by
  rw [← lercheLimit1D_eq_rhs hab hμ hγ0 hγ1 hz]
  exact lercheNewberger_1d_eq4 hab hμ hγ0 hγ1 hz

/-- **1D Lerche–Newberger Formula (symmetric form, Eq. (1))**: for `-1 < (α + β).re`, `μ ∉ ℤ`,
`γ ∈ (0, 1]`, and `z ≠ 0`,
`∑_{n=-∞}^∞ (-1)^n J_{α - γ n}(z) J_{β + γ n}(z) / (n + μ) =`
`(π / sin(μ π)) J_{α + γ μ}(z) J_{β - γ μ}(z)`. -/
theorem lercheNewberger_1d {α β μ : ℂ} (hab : -1 < (α + β).re)
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lercheTerm1D α β μ γ z n)
      atTop
      (𝓝 ((Real.pi / Complex.sin (μ * Real.pi)) *
        Complex.besselJ (α + (γ : ℂ) * μ) z * Complex.besselJ (β - (γ : ℂ) * μ) z)) := by
  rw [← lercheLimit1D_eq_rhs hab hμ hγ0 hγ1 hz]
  simp_rw [sum_lercheTerm1D_split hab μ γ hz]
  exact tendsto_const_nhds.mul
    (((tendsto_lerchePos1D hab hμ hγ0 hγ1 z).add (tendsto_lercheNeg1D hab hμ hγ0 hγ1 z)).add
      tendsto_const_nhds)

end Papers.arxiv_2201_00630
