module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.IntegralSolutions
public import Papers.arxiv_2203_13142.WeakSolutions

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntegerOrder
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Growth, Bessel-`I` Identity, and Completeness of Weak Solutions

This module formalizes the remaining results of Section 7.4 (`Stokes2DToda-20220324f.tex`, lines
1531–1605) of `arXiv:2203.13142v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Super-exponential growth and non-extendability of `ds_p(ζ)` to `T*_{λ̂₀} M` (Remark 7.5).
* Bessel-`I` evaluation of `dy_{σ(p)}(ζ)` and the identity `dy_{σ(p)}(ζ) = ds_p(ζ) - ds_{-p}(ζ)`
  (Proposition 7.6, Eqs. (7.55)–(7.60)).
* Injectivity / completeness of `{ds_p(ζ)}` on `TodaTestTangent` (Proposition 7.7).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology MeasureTheory
open scoped Real

/-! ### 5. Remark 7.5: Super-exponential growth & non-extendability (§7.4) -/

private lemma abs_digamma_nat_add_one_le (n : ℕ) : |Real.digamma ((n : ℝ) + 1)| ≤ (n : ℝ) + 3 := by
  have hy : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog : |Real.log ((n : ℝ) + 1)| ≤ (n : ℝ) + 1 := by
    rw [abs_of_nonneg (Real.log_nonneg hy)]; linarith [Real.log_le_sub_one_of_pos hy0]
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hy0).mpr hy
  have htri : |Real.digamma ((n : ℝ) + 1)| ≤
      |Real.digamma ((n : ℝ) + 1) - Real.log ((n : ℝ) + 1)| + |Real.log ((n : ℝ) + 1)| := by
    simpa using abs_add_le (Real.digamma ((n : ℝ) + 1) - Real.log ((n : ℝ) + 1))
      (Real.log ((n : ℝ) + 1))
  linarith [Real.abs_digamma_sub_log_le hy0]

private lemma two_mul_add_six_le_eight_factorial (n : ℕ) :
    2 * (n : ℝ) + 6 ≤ 8 * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      push_cast [Nat.factorial_succ] at ih ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.factorial_pos n]

private lemma norm_besselI_natCast_le (m : ℕ) (z : ℂ) :
    ‖Complex.besselI (m : ℂ) z‖ ≤ (‖z‖ / 2) ^ m * Real.exp (‖z‖ ^ 2 / 4) := by
  set u₀ : ℝ := ‖z‖ ^ 2 / 4
  have hbd : ∀ j : ℕ, ‖(z / 2) ^ (2 * j + m) / ((j.factorial : ℂ) * ((j + m).factorial : ℂ))‖ ≤
      (‖z‖ / 2) ^ m * (u₀ ^ j / (j.factorial : ℝ)) := fun j ↦ by
    rw [norm_div, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul,
      show (‖z‖ / 2) ^ 2 = u₀ by dsimp only [u₀]; ring]
    have h1 : (1 : ℝ) ≤ ((j + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + m)
    calc u₀ ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * ((j + m).factorial : ℝ))
        ≤ u₀ ^ j * (‖z‖ / 2) ^ m / (j.factorial : ℝ) := div_le_div_of_nonneg_left
          (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) h1)
      _ = (‖z‖ / 2) ^ m * (u₀ ^ j / (j.factorial : ℝ)) := by ring
  have hsum_rhs : HasSum (fun j : ℕ ↦ (‖z‖ / 2) ^ m * (u₀ ^ j / (j.factorial : ℝ)))
      ((‖z‖ / 2) ^ m * Real.exp u₀) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp u₀).mul_left ((‖z‖ / 2) ^ m)
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_rhs.summable
  rw [← (Complex.hasSum_besselI_natCast m z).tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_lhs).trans
    ((hsum_lhs.tsum_le_tsum hbd hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq)

private lemma norm_digamma_series_le (m : ℕ) (w : ℂ) :
    ‖∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((m + k).factorial : ℂ))‖ ≤
      8 * Real.exp (‖Complex.exp w‖ ^ 2 / 4) := by
  set u₀ : ℝ := ‖Complex.exp w‖ ^ 2 / 4
  have hexp2w : ‖Complex.exp (2 * w) / 4‖ = u₀ := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num,
      show Complex.exp (2 * w) = Complex.exp w ^ 2 by rw [two_mul, Complex.exp_add, sq], norm_pow]
  have hterm : ∀ k : ℕ, ‖((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
      (Complex.exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((m + k).factorial : ℂ))‖ ≤
      8 * (u₀ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hexp2w, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    have hdig : |Real.digamma (k + 1) + Real.digamma (m + k + 1)| ≤ 8 * ((m + k).factorial : ℝ) :=
      calc _ ≤ |Real.digamma ((k : ℝ) + 1)| + |Real.digamma (((m + k : ℕ) : ℝ) + 1)| := by
            push_cast; exact abs_add_le _ _
        _ ≤ ((k : ℝ) + 3) + (((m + k : ℕ) : ℝ) + 3) :=
            add_le_add (abs_digamma_nat_add_one_le k) (abs_digamma_nat_add_one_le (m + k))
        _ ≤ 2 * (((m + k : ℕ) : ℝ)) + 6 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        _ ≤ 8 * ((m + k).factorial : ℝ) := two_mul_add_six_le_eight_factorial (m + k)
    have hne : ((m + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    calc _ ≤ 8 * ((m + k).factorial : ℝ) * u₀ ^ k / ((k.factorial : ℝ) * ((m + k).factorial : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdig (by positivity))
            (by positivity)
      _ = 8 * (u₀ ^ k / (k.factorial : ℝ)) := by field_simp [hne]
  have hsum8 : HasSum (fun k : ℕ ↦ 8 * (u₀ ^ k / (k.factorial : ℝ))) (8 * Real.exp u₀) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp u₀).mul_left 8
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum8.summable
  exact (norm_tsum_le_tsum_norm hsum_lhs).trans
    ((hsum_lhs.tsum_le_tsum hterm hsum8.summable).trans_eq hsum8.tsum_eq)

private lemma exists_besselKUniv_large_norm (w : ℂ) (R : ℝ) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ R ^ m < ‖Complex.besselKUniv (m : ℤ) w‖ := by
  set z : ℂ := Complex.exp w; set a : ℝ := ‖z‖
  have ha : 0 < a := norm_pos_iff.mpr (Complex.exp_ne_zero w)
  set u₀ : ℝ := a ^ 2 / 4; have hu₀ : 0 ≤ u₀ := by positivity
  set C : ℝ := (‖w - Real.log 2‖ + 4) * Real.exp u₀; have hC : 0 ≤ C := by positivity
  set M : ℝ := max 1 (max |R| (a / 2)); set B : ℝ := M * a / 2
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    (Real.summable_pow_div_factorial B).tendsto_atTop_zero) (1 / (4 * (C + 1) * B)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * Real.exp u₀)
  let n : ℕ := max (max N N₁) (max N₂ 1)
  refine ⟨n + 1, (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_succ n)),
    Nat.succ_pos n, ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hnN₂ : 2 * Real.exp u₀ < (n : ℝ) :=
    hN₂.trans_le (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hexp2w : ‖Complex.exp (2 * w) / 4‖ = u₀ := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num,
      show Complex.exp (2 * w) = z ^ 2 by rw [two_mul, Complex.exp_add, sq], norm_pow]
  set S : ℂ := ∑ k ∈ Finset.range (n + 1),
    ((n + 1 - 1 - k).factorial : ℂ) / (k.factorial : ℂ) * (-Complex.exp (2 * w) / 4) ^ k
  set T₁ : ℂ := (1 / 2 : ℂ) * Complex.exp (-((n + 1 : ℕ) : ℂ) * w) * (2 : ℂ) ^ (n + 1) * S
  set T₂ : ℂ := (-1 : ℂ) ^ (n + 1 + 1) * (w - Real.log 2) * Complex.besselI ((n + 1 : ℕ) : ℂ) z
  set T₃ : ℂ := (-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) * Complex.exp (((n + 1 : ℕ) : ℂ) * w) /
    (2 : ℂ) ^ (n + 1) * ∑' k : ℕ,
      ((Real.digamma (k + 1) + Real.digamma ((n + 1) + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * (((n + 1) + k).factorial : ℂ))
  have hS_lower : (1 / 2 : ℝ) * (n.factorial : ℝ) ≤ ‖S‖ := by
    set tail : ℂ := ∑ j ∈ Finset.range n, ((n - 1 - j).factorial : ℂ) /
      ((j + 1).factorial : ℂ) * (-Complex.exp (2 * w) / 4) ^ (j + 1)
    have hS_eq : S = (n.factorial : ℂ) + tail := by
      dsimp only [S, tail]; rw [Finset.sum_range_succ']; simp [Nat.sub_sub, add_comm]
    have htail : ‖tail‖ ≤ ((n - 1).factorial : ℝ) * Real.exp u₀ :=
      calc ‖tail‖ ≤ ∑ j ∈ Finset.range n, ‖((n - 1 - j).factorial : ℂ) / ((j + 1).factorial : ℂ) *
            (-Complex.exp (2 * w) / 4) ^ (j + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, ((n - 1).factorial : ℝ) *
            (u₀ ^ (j + 1) / ((j + 1).factorial : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow, neg_div,
            norm_neg, hexp2w, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)) (by positivity)
        _ = ((n - 1).factorial : ℝ) * ∑ j ∈ Finset.range n,
            u₀ ^ (j + 1) / ((j + 1).factorial : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((n - 1).factorial : ℝ) * Real.exp u₀ := mul_le_mul_of_nonneg_left (by
          have hle := Real.sum_le_exp_of_nonneg hu₀ (n + 1); rw [Finset.sum_range_succ'] at hle
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle; linarith)
          (by positivity)
    have hfac_n : ((n - 1).factorial : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_factorial_pred (by omega : n ≠ 0))
    have hrev := norm_add_le ((n.factorial : ℂ) + tail) (-tail)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_natCast, ← hS_eq] at hrev
    have hhalf : ((n - 1).factorial : ℝ) * Real.exp u₀ ≤ (1 / 2 : ℝ) * (n.factorial : ℝ) := by
      rw [← hfac_n]; nlinarith [Nat.factorial_pos (n - 1), hnN₂]
    linarith
  have hT1 : (1 / 4 : ℝ) * (2 / a) ^ (n + 1) * (n.factorial : ℝ) ≤ ‖T₁‖ := by
    dsimp only [T₁]
    rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      show ‖Complex.exp (-((n + 1 : ℕ) : ℂ) * w)‖ = a⁻¹ ^ (n + 1) by
        rw [show -((n + 1 : ℕ) : ℂ) * w = -(((n + 1 : ℕ) : ℂ) * w) by ring, Complex.exp_neg,
          Complex.exp_nat_mul, norm_inv, norm_pow, inv_pow],
      norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc (1 / 2 : ℝ),
      show a⁻¹ ^ (n + 1) * 2 ^ (n + 1) = (2 / a) ^ (n + 1) by
        rw [← mul_pow, div_eq_mul_inv, mul_comm]]
    nlinarith [pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le) (n + 1)]
  have hT2 : ‖T₂‖ ≤ ‖w - Real.log 2‖ * Real.exp u₀ * (a / 2) ^ (n + 1) := by
    dsimp only [T₂]; rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hBI : ‖Complex.besselI ((n + 1 : ℕ) : ℂ) z‖ ≤ (a / 2) ^ (n + 1) * Real.exp u₀ :=
      norm_besselI_natCast_le (n + 1) z
    nlinarith [norm_nonneg (w - Real.log 2)]
  have hT3 : ‖T₃‖ ≤ 4 * Real.exp u₀ * (a / 2) ^ (n + 1) := by
    dsimp only [T₃]
    have hdig : ‖∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma ((n + 1) + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * (((n + 1) + k).factorial : ℂ))‖ ≤
        8 * Real.exp u₀ := by
      have h := norm_digamma_series_le (n + 1) w; push_cast at h ⊢; exact h
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.exp_nat_mul, norm_pow, norm_pow,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_div_assoc, ← div_pow]
    change 1 / 2 * (a / 2) ^ (n + 1) * _ ≤ _
    nlinarith [pow_nonneg (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 2)) (n + 1)]
  have hsmall := hN₁ n hnN₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hbeat : (C + 1) * M ^ (n + 1) < (1 / 4 : ℝ) * (2 / a) ^ (n + 1) * (n.factorial : ℝ) := by
    have h1 : B ^ n / (n.factorial : ℝ) * (4 * (C + 1) * B) < 1 := by
      have := mul_lt_mul_of_pos_right hsmall (show 0 < 4 * (C + 1) * B by positivity)
      rwa [one_div_mul_cancel (by positivity)] at this
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : 4 * (C + 1) * B ^ (n + 1) < (n.factorial : ℝ) := by
      rw [pow_succ]; have := mul_lt_mul_of_pos_right h1 hfac_pos
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hfac_pos.ne', one_mul] at this; linarith
    have hmul : (2 / a) ^ (n + 1) * B ^ (n + 1) = M ^ (n + 1) := by
      rw [← mul_pow]; congr 1; dsimp only [B]; field_simp [ha.ne']
    have := mul_lt_mul_of_pos_left h2 (pow_pos (div_pos zero_lt_two ha) (n + 1))
    rw [show (2 / a) ^ (n + 1) * (4 * (C + 1) * B ^ (n + 1)) = 4 * (C + 1) * M ^ (n + 1) by
      rw [← hmul]; ring] at this; linarith
  have hRM : R ^ (n + 1) ≤ M ^ (n + 1) :=
    ((le_abs_self _).trans_eq (abs_pow R (n + 1))).trans
      (pow_le_pow_left₀ (abs_nonneg R) ((le_max_left _ _).trans (le_max_right _ _)) _)
  have hCsum : C * (a / 2) ^ (n + 1) ≤ C * M ^ (n + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _)) _) hC
  have hT23 : ‖w - Real.log 2‖ * Real.exp u₀ * (a / 2) ^ (n + 1) +
      4 * Real.exp u₀ * (a / 2) ^ (n + 1) = C * (a / 2) ^ (n + 1) := by dsimp only [C]; ring
  have htri : ‖T₁‖ - (‖T₂‖ + ‖T₃‖) ≤ ‖T₁ + T₂ + T₃‖ := by
    have h1 := norm_add_le (T₁ + (T₂ + T₃)) (-(T₂ + T₃))
    rw [add_neg_cancel_right, norm_neg, ← add_assoc] at h1; linarith [norm_add_le T₂ T₃]
  have hK : Complex.besselKUniv ((n + 1 : ℕ) : ℤ) w = T₁ + T₂ + T₃ := by
    rw [Complex.besselKUniv_natCast]; dsimp only [T₁, T₂, T₃, S, z]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hK]; linarith

private lemma exists_large_norm_weakSolDsUniv_testBasisZ_ge (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) (R : ℝ) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ R ^ m < ‖weakSolDsUniv v u θ_p η (testBasisZ (m : ℤ))‖ := by
  let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  let K₀ : ℂ := (Complex.I * (Real.pi : ℂ))⁻¹ * (Complex.exp u / p ^ 2 + 1) *
    Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)
  have hK₀_pos : 0 < ‖K₀‖ := norm_pos_iff.mpr <| by
    have hfac : Complex.exp u / p ^ 2 + 1 ≠ 0 := fun h0 ↦ hu <| by
      simpa [p, norm_div, norm_pow, Complex.norm_exp_ofReal_mul_I] using
        congrArg norm (eq_neg_of_add_eq_zero_left h0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (inv_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      hfac) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  obtain ⟨m, hmN, hm1, hm_gt⟩ := exists_besselKUniv_large_norm
    (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))
    (max 1 |R| * (‖K₀‖⁻¹ + 1)) (max N 1)
  refine ⟨m, (le_max_left _ _).trans hmN, ?_⟩
  rw [weakSolDsUniv_testBasisZ_pos v u θ_p η (by exact_mod_cast hm1),
    show (Complex.I * (Real.pi : ℂ))⁻¹ * (Complex.exp u / p ^ 2 + 1) * p ^ (m : ℤ) *
        Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv (m : ℤ)
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) =
      p ^ (m : ℤ) * (K₀ * Complex.besselKUniv (m : ℤ)
        (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))) by
      dsimp only [K₀]; ring, norm_mul, norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow,
    one_mul, norm_mul]
  have h1 : 1 ≤ ‖K₀‖ * (‖K₀‖⁻¹ + 1) ^ m :=
    (by rw [mul_add, mul_inv_cancel₀ hK₀_pos.ne']; linarith :
      (1 : ℝ) ≤ ‖K₀‖ * (‖K₀‖⁻¹ + 1)).trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ (by linarith [inv_pos.mpr hK₀_pos]) (by omega)) hK₀_pos.le)
  have hpow_ge : R ^ m ≤ ‖K₀‖ * (max 1 |R| * (‖K₀‖⁻¹ + 1)) ^ m :=
    calc R ^ m ≤ |R| ^ m := (le_abs_self _).trans_eq (abs_pow R m)
      _ ≤ (max 1 |R|) ^ m := pow_le_pow_left₀ (abs_nonneg R) (le_max_right _ _) m
      _ ≤ (max 1 |R|) ^ m * (‖K₀‖ * (‖K₀‖⁻¹ + 1) ^ m) := le_mul_of_one_le_right (by positivity) h1
      _ = ‖K₀‖ * (max 1 |R| * (‖K₀‖⁻¹ + 1)) ^ m := by rw [mul_pow]; ring
  exact hpow_ge.trans_lt (mul_lt_mul_of_pos_left hm_gt hK₀_pos)

/-- **Remark 7.5 (super-exponential growth)**: at the special point `λ̂₀ ∈ M₀` (`‖e^u‖ ≠ 1`),
the coefficients `⟨ds_p(e^η), e_m⟩` grow faster than any geometric sequence `R^m` as `m → ∞`. -/
theorem exists_large_norm_weakSolDsUniv_testBasisZ (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) (R : ℝ) :
    ∃ m : ℕ, R ^ m < ‖weakSolDsUniv v u θ_p η (testBasisZ (m : ℤ))‖ :=
  let ⟨m, _, h⟩ := exists_large_norm_weakSolDsUniv_testBasisZ_ge v u hu θ_p η R 0; ⟨m, h⟩

/-- **Remark 7.5 (non-extendability to `T*_{λ̂₀} M`)**: for any `r > 1` (representing the geometric
holomorphic germ `(1 - z/r)⁻¹ ∈ ℋ(S¹)`), the pairing series `∑ r⁻ᵐ ⟨ds_p(e^η), e_m⟩` diverges. -/
theorem not_summable_weakSolDsUniv_geometric (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) {r : ℝ} (hr : 1 < r) :
    ¬ Summable (fun m : ℕ ↦ (r : ℂ)⁻¹ ^ m * weakSolDsUniv v u θ_p η (testBasisZ (m : ℤ))) := by
  intro hsum
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (by simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm)) 1 zero_lt_one
  obtain ⟨m, hmN, hm_gt⟩ := exists_large_norm_weakSolDsUniv_testBasisZ_ge v u hu θ_p η r N
  have hlt := hN m hmN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.le), inv_pow] at hlt
  have hle := mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_one.trans hr) m)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos (zero_lt_one.trans hr) m).ne', one_mul, mul_one] at hle
  linarith

/-! ### 6. Proposition 7.6: `dy_{σ(p)}(ζ) = ds_p(ζ) - ds_{-p}(ζ)` (§7.4, Eqs. (7.55)–(7.60)) -/

private lemma evalCircle_lambdaSigma_specialPoint (v u σ : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {z : ℂ} (hz : z ∈ unitCircle) :
    evalCircle (lambdaSigma (specialPoint v u hu) σ) z =
      (σ - 1) * z + v + Complex.exp u / z := by
  have hp1 : projGe 1 coordZ = coordZ := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, laurentCoeff_coordZ]; split_ifs <;> first | omega | rfl
  rw [lambdaSigma_eq, specialPoint_w, specialPoint_v, specialPoint_u, hp1, add_sub_cancel_right,
    evalCircle_add, evalCircle_add, evalCircle_smul, evalCircle_coordZ hz,
    evalCircle_algebraMap _ hz, evalCircle_smul, evalCircle_coordZInv hz, div_eq_mul_inv]

private lemma projGe_one_coordZPow (m : ℤ) :
    projGe 1 (coordZPow m) = if 1 ≤ m then coordZPow m else 0 := laurentCoeff_ext fun k ↦ by
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, laurentCoeff_projGe, laurentCoeff_coordZPow]
    split_ifs <;> first | omega | rfl
  · simp only [hm, ↓reduceIte, laurentCoeff_projGe, laurentCoeff_coordZPow, map_zero]
    split_ifs <;> first | omega | rfl

private lemma exp_sub_pi_mul_I (θ_p : ℝ) :
    Complex.exp (((θ_p - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [show ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I =
      (θ_p : ℂ) * Complex.I + (-((Real.pi : ℂ) * Complex.I)) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

private lemma circleIntegral_exp_specialPoint_zpow (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) (m : ℤ) :
    let pt := specialPoint v u hu
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    let σ : ℂ := 1 + Complex.exp u / p ^ 2
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ z in C(0, 1),
        Complex.exp (Complex.exp η * evalCircle (lambdaSigma pt σ) z) * z ^ m / z =
      Complex.exp (Complex.exp η * v) * p ^ m *
        Complex.besselI (m : ℂ) (Complex.exp η * 2 * Complex.exp u / p) := by
  intro pt p σ; have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  let Z : ℂ := Complex.exp η * 2 * Complex.exp u / p
  have hcongr : (∮ z in C(0, 1),
      Complex.exp (Complex.exp η * evalCircle (lambdaSigma pt σ) z) * z ^ m / z) =
      Complex.exp (Complex.exp η * v) * ∮ z in C(0, 1),
        Complex.exp (Z * (z / p + (z / p)⁻¹) / 2) * z ^ (m - 1) := by
    rw [← circleIntegral.integral_const_mul (Complex.exp (Complex.exp η * v))]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    rw [← unitCircle_def] at hz; have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    rw [evalCircle_lambdaSigma_specialPoint v u σ hu hz,
      show Complex.exp η * ((σ - 1) * z + v + Complex.exp u / z) =
        Complex.exp η * v + Z * (z / p + (z / p)⁻¹) / 2 by
        dsimp only [σ, Z]; field_simp [hp0, hz0]; ring,
      Complex.exp_add, zpow_sub₀ hz0, zpow_one]; ring
  rw [hcongr, mul_left_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
    Complex.besselI_eq_circleIntegral m Z, mul_assoc (Complex.exp (Complex.exp η * v))]
  congr 1; rw [mul_left_comm (p ^ m)]; congr 1
  simp only [circleIntegral, smul_eq_mul, deriv_circleMap, circleMap, zero_add, Complex.ofReal_one,
    one_mul]
  let G : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * Complex.I *
    (Complex.exp (Z * (Complex.exp ((t : ℂ) * Complex.I) +
      (Complex.exp ((t : ℂ) * Complex.I))⁻¹) / 2) * Complex.exp ((t : ℂ) * Complex.I) ^ (m - 1))
  have hper : Function.Periodic G (2 * Real.pi) := fun t ↦ by
    have h2pi : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [G, h2pi]
  have hshift := hper.intervalIntegral_add_eq (-θ_p) 0; rw [zero_add] at hshift
  have hsub : (∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
        (Complex.exp (Z * (Complex.exp ((θ : ℂ) * Complex.I) / p +
          (Complex.exp ((θ : ℂ) * Complex.I) / p)⁻¹) / 2) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ (m - 1))) =
      p ^ m * ∫ θ in (0 : ℝ)..2 * Real.pi, G (θ - θ_p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have heq : Complex.exp ((θ : ℂ) * Complex.I) =
        p * Complex.exp (((θ - θ_p : ℝ) : ℂ) * Complex.I) := by
      dsimp only [p]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [G]; rw [heq, mul_div_cancel_left₀ _ hp0, mul_zpow, zpow_sub₀ hp0, zpow_one]
    field_simp [hp0]
  rw [hsub, intervalIntegral.integral_comp_sub_right G θ_p, zero_sub,
    show 2 * Real.pi - θ_p = -θ_p + 2 * Real.pi by ring, hshift]

private lemma dIntegralSolYUniv_specialPoint_of_mul_zpow (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) (X : TodaWTangent) (c : ℂ) (m : ℤ)
    (hX : ∀ z (hz : z ∈ unitCircle),
      dLambdaSigma u (1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) z hz X =
        c * z ^ m) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η X =
      c * Complex.exp (η / 2) * Complex.exp (Complex.exp η * v) * p ^ m *
        Complex.besselI (m : ℂ) (Complex.exp η * 2 * Complex.exp u / p) := by
  intro p; let σ : ℂ := 1 + Complex.exp u / p ^ 2; rw [dIntegralSolYUniv_apply]
  have hcongr : (∮ z in C(0, 1),
      Complex.exp (Complex.exp η * evalCircle (lambdaSigma (specialPoint v u hu) σ) z) *
        (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
          (fun hp ↦ dLambdaSigma (specialPoint v u hu).u σ z hp X) (fun _ ↦ 0)) / z) =
      c * ∮ z in C(0, 1),
        Complex.exp (Complex.exp η * evalCircle (lambdaSigma (specialPoint v u hu) σ) z) *
          z ^ m / z := by
    rw [← circleIntegral.integral_const_mul c]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    rw [← unitCircle_def] at hz; rw [dite_eq_left hz, specialPoint_u, hX z hz]; ring
  rw [hcongr, mul_assoc (Complex.exp (η / 2)),
    mul_left_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
    circleIntegral_exp_specialPoint_zpow v u hu θ_p η m]; ring

/-- **Proposition 7.6 (Eq. (7.57))**: Bessel-`I` evaluation of `dy_{σ(p)}(e^η)` on `e_m`
(`1 ≤ m`) at the special point `λ̂₀`. -/
theorem dIntegralSolYUniv_specialPoint_testBasisZ_pos (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) {m : ℤ} (hm : 1 ≤ m) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η
        (testToWTangent (testBasisZ m)) =
      (Complex.exp u / p ^ 2 + 1) * Complex.exp (η / 2) * Complex.exp (Complex.exp η * v) *
        p ^ m * Complex.besselI (m : ℂ) (Complex.exp η * 2 * Complex.exp u / p) :=
  dIntegralSolYUniv_specialPoint_of_mul_zpow v u hu θ_p η _ _ m fun z hz ↦ by
    rw [dLambdaSigma_apply, testToWTangent_testBasisZ, projGe_one_coordZPow,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm h), evalCircle_coordZPow m hz]; ring

/-- **Proposition 7.6 (Eq. (7.58))**: Bessel-`I` evaluation of `dy_{σ(p)}(e^η)` on `e_m`
(`m ≤ 0`) at the special point `λ̂₀`. -/
theorem dIntegralSolYUniv_specialPoint_testBasisZ_nonpos (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) {m : ℤ} (hm : m ≤ 0) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η
        (testToWTangent (testBasisZ m)) =
      (Complex.exp u / p ^ 2) * Complex.exp (η / 2) * Complex.exp (Complex.exp η * v) *
        p ^ m * Complex.besselI (m : ℂ) (Complex.exp η * 2 * Complex.exp u / p) :=
  dIntegralSolYUniv_specialPoint_of_mul_zpow v u hu θ_p η _ _ m fun z hz ↦ by
    have hnot : ¬ (1 : ℤ) ≤ m := by omega
    rw [dLambdaSigma_apply, testToWTangent_testBasisZ, projGe_one_coordZPow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), evalCircle_coordZPow m hz,
        evalCircle_zero]; ring

/-- **Proposition 7.6 (Eq. (7.59))**: Bessel-`I` evaluation of `dy_{σ(p)}(e^η)` on `e_v`
at the special point `λ̂₀`. -/
theorem dIntegralSolYUniv_specialPoint_testBasisV (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η
        (testToWTangent testBasisV) =
      Complex.exp (η / 2) * Complex.exp (Complex.exp η * v) *
        Complex.besselI 0 (Complex.exp η * 2 * Complex.exp u / p) := by
  simpa only [one_mul, zpow_zero, mul_one, Int.cast_zero] using
    dIntegralSolYUniv_specialPoint_of_mul_zpow v u hu θ_p η (testToWTangent testBasisV) 1 0
      fun z _ ↦ by
        rw [dLambdaSigma_apply, testToWTangent_testBasisV, map_zero, evalCircle_zero, zpow_zero]
        ring

/-- **Proposition 7.6 (Eq. (7.60))**: Bessel-`I` evaluation of `dy_{σ(p)}(e^η)` on `e_u`
at the special point `λ̂₀`. -/
theorem dIntegralSolYUniv_specialPoint_testBasisU (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η
        (testToWTangent testBasisU) =
      (Complex.exp u / p) * Complex.exp (η / 2) * Complex.exp (Complex.exp η * v) *
        Complex.besselI 1 (Complex.exp η * 2 * Complex.exp u / p) := by
  have h := dIntegralSolYUniv_specialPoint_of_mul_zpow v u hu θ_p η (testToWTangent testBasisU)
    (Complex.exp u) (-1) fun z _ ↦ by
      rw [dLambdaSigma_apply, testToWTangent_testBasisU, map_zero, evalCircle_zero, zpow_neg_one]
      ring
  dsimp only at h ⊢
  rw [h, zpow_neg_one, show ((-1 : ℤ) : ℂ) = -((1 : ℤ) : ℂ) by norm_num, Complex.besselI_neg_int]
  simp only [Int.cast_one]; ring

private lemma inv_I_pi_mul_besselKUniv_sub (m : ℤ) (w' : ℂ) :
    (Complex.I * (Real.pi : ℂ))⁻¹ *
      (Complex.besselKUniv m (w' + (Real.pi : ℂ) * Complex.I) -
        (-1 : ℂ) ^ m * Complex.besselKUniv m (w' + 2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.besselI (m : ℂ) (Complex.exp w') := by
  have hadd := Complex.besselKUniv_add_pi_I m (w' + (Real.pi : ℂ) * Complex.I)
  rw [show w' + (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I =
      w' + 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.besselI_int_neg] at hadd
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_zpow]; norm_num
  have hdiff : Complex.besselKUniv m (w' + (Real.pi : ℂ) * Complex.I) -
      (-1 : ℂ) ^ m * Complex.besselKUniv m (w' + 2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I * (Real.pi : ℂ) * Complex.besselI (m : ℂ) (Complex.exp w') := by
    rw [hadd]
    linear_combination -(Complex.besselKUniv m (w' + (Real.pi : ℂ) * Complex.I) -
      (Real.pi : ℂ) * Complex.I * Complex.besselI (m : ℂ) (Complex.exp w')) * hsq
  rw [hdiff, inv_mul_cancel_left₀
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

/-- **Proposition 7.6 (Eq. (7.55))**: at the special point `λ̂₀`, the integral solution differential
`dy_{σ(p)}(e^η)` restricted to `TodaTestTangent` equals `ds_p(e^η) - ds_{-p}(e^η)`. -/
theorem dIntegralSolYUniv_eq_weakSolDsUniv_sub (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (η : ℂ) (X : TodaTestTangent) :
    dIntegralSolYUniv (specialPoint v u hu)
        (1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) η (testToWTangent X) =
      weakSolDsUniv v u θ_p η X - weakSolDsUniv v u (θ_p - Real.pi) η X := by
  let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  let w' : ℂ := η + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)
  have hexp_w' : Complex.exp w' = Complex.exp η * 2 * Complex.exp u / p := by
    have hlog2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_exp, Real.exp_log zero_lt_two]; norm_num
    rw [show w' = η + u + (-((θ_p : ℂ) * Complex.I)) + (Real.log 2 : ℂ) by dsimp only [w']; ring]
    simp only [Complex.exp_add, Complex.exp_neg, hlog2, p]; ring
  have hw1 : η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) =
      w' + (Real.pi : ℂ) * Complex.I := by dsimp only [w']; ring
  have hw2 : η + (Real.pi : ℂ) * Complex.I + u - ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I +
      (Real.log 2 : ℂ) = w' + 2 * (Real.pi : ℂ) * Complex.I := by dsimp only [w']; push_cast; ring
  have hlin : (dIntegralSolYUniv (specialPoint v u hu) (1 + Complex.exp u / p ^ 2) η).comp
      testToWTangent = weakSolDsUniv v u θ_p η - weakSolDsUniv v u (θ_p - Real.pi) η := by
    refine weakCotangent_ext (fun m ↦ ?_) ?_ ?_
    · have hpow : (-p) ^ m = (-1 : ℂ) ^ m * p ^ m := by rw [neg_eq_neg_one_mul, mul_zpow]
      by_cases hm : 1 ≤ m
      · rw [LinearMap.comp_apply, LinearMap.sub_apply,
          dIntegralSolYUniv_specialPoint_testBasisZ_pos v u hu θ_p η hm,
          weakSolDsUniv_testBasisZ_pos v u θ_p η hm, weakSolDsUniv_testBasisZ_pos v u _ η hm,
          hw1, hw2, exp_sub_pi_mul_I, neg_sq, hpow, ← hexp_w', ← inv_I_pi_mul_besselKUniv_sub m w']
        ring
      · have hm0 : m ≤ 0 := by omega
        rw [LinearMap.comp_apply, LinearMap.sub_apply,
          dIntegralSolYUniv_specialPoint_testBasisZ_nonpos v u hu θ_p η hm0,
          weakSolDsUniv_testBasisZ_nonpos v u θ_p η hm0,
            weakSolDsUniv_testBasisZ_nonpos v u _ η hm0,
          hw1, hw2, exp_sub_pi_mul_I, neg_sq, hpow, ← hexp_w', ← inv_I_pi_mul_besselKUniv_sub m w']
        ring
    · have h0 := inv_I_pi_mul_besselKUniv_sub 0 w'
      simp only [Int.cast_zero, zpow_zero, one_mul] at h0
      rw [LinearMap.comp_apply, LinearMap.sub_apply, dIntegralSolYUniv_specialPoint_testBasisV,
        weakSolDsUniv_testBasisV, weakSolDsUniv_testBasisV, hw1, hw2, ← hexp_w', ← h0]; ring
    · have h1 := inv_I_pi_mul_besselKUniv_sub 1 w'
      simp only [Int.cast_one, zpow_one] at h1
      rw [LinearMap.comp_apply, LinearMap.sub_apply, dIntegralSolYUniv_specialPoint_testBasisU,
        weakSolDsUniv_testBasisU, weakSolDsUniv_testBasisU, hw1, hw2, exp_sub_pi_mul_I, ← hexp_w',
        ← h1]; ring
  exact LinearMap.congr_fun hlin X

/-! ### 7. Proposition 7.7: Injectivity / completeness of `{ds_p(ζ)}` (§7.4) -/

private lemma tendsto_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_cexp_neg_mul_real (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-((c : ℂ) * (t : ℂ)))) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).congr fun t ↦ by
      simp [Complex.ofReal_exp]

private lemma tendsto_mul_cexp_neg_real (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-((c : ℂ) * (t : ℂ)))) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ ↦ t * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, pow_one, id_eq]; field_simp [hc.ne']
  exact ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun t ↦ by simp [Complex.ofReal_exp]

private lemma norm_exp_sub_real (w₀ : ℂ) (t : ℝ) :
    ‖Complex.exp (w₀ - (t : ℂ))‖ = ‖Complex.exp w₀‖ * Real.exp (-t) := by
  rw [sub_eq_add_neg, Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re]

private lemma exp_sq_div_four_sub_le (w₀ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (‖Complex.exp (w₀ - (t : ℂ))‖ ^ 2 / 4) ≤ Real.exp (‖Complex.exp w₀‖ ^ 2 / 4) := by
  rw [norm_exp_sub_real, mul_pow]
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsq : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hsq) (by norm_num))

private lemma tendsto_exp_neg_mul_besselKUniv_sub (m : ℕ) (hm : 1 ≤ m) (w₀ : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ))) *
        Complex.besselKUniv (m : ℤ) (w₀ - (t : ℂ))) atTop
      (𝓝 ((1 / 2 : ℂ) * Complex.exp (-(m : ℂ) * w₀) * (2 : ℂ) ^ m * ((m - 1).factorial : ℂ))) := by
  set a : ℝ := ‖Complex.exp w₀‖
  have hexp_m : ∀ t : ℝ, 0 ≤ t → Real.exp (-((m : ℝ) * t)) * Real.exp (-t) ^ m ≤ Real.exp (-t) := by
    intro t ht; rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hT1 : Tendsto (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ))) *
      ((1 / 2 : ℂ) * Complex.exp (-(m : ℂ) * (w₀ - (t : ℂ))) * (2 : ℂ) ^ m *
        ∑ k ∈ Finset.range m, ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) *
          (-Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k)) atTop
      (𝓝 ((1 / 2 : ℂ) * Complex.exp (-(m : ℂ) * w₀) * (2 : ℂ) ^ m * ((m - 1).factorial : ℂ))) := by
    have hS : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range m, ((m - 1 - k).factorial : ℂ) /
        (k.factorial : ℂ) * (-Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k) atTop
        (𝓝 ((m - 1).factorial : ℂ)) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [show (fun t : ℝ ↦ ∑ k ∈ Finset.range m, ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) *
            (-Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k) =
          fun t : ℝ ↦ ((m - 1).factorial : ℂ) + ∑ j ∈ Finset.range (m - 1),
            ((m - 1 - (j + 1)).factorial : ℂ) / ((j + 1).factorial : ℂ) *
              (-Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ (j + 1) from funext fun t ↦ by
        conv_lhs => rw [hm_eq, Finset.sum_range_succ']
        simp [← hm_eq, add_comm]]
      have h0 : Tendsto (fun t : ℝ ↦ -Complex.exp (2 * (w₀ - (t : ℂ))) / 4) atTop (𝓝 0) := by
        have := (tendsto_cexp_neg_mul_real 2 zero_lt_two).const_mul (-Complex.exp (2 * w₀) / 4)
        rw [mul_zero] at this
        exact this.congr fun t ↦ by
          rw [show 2 * (w₀ - (t : ℂ)) = 2 * w₀ + -((2 : ℂ) * (t : ℂ)) by ring, Complex.exp_add]
          simp; ring
      convert (tendsto_const_nhds (x := ((m - 1).factorial : ℂ))).add
        (tendsto_finset_sum_c (Finset.range (m - 1)) fun j _ ↦ by
          simpa [zero_pow (Nat.succ_ne_zero j)] using
            (h0.pow (j + 1)).const_mul
              (((m - 1 - (j + 1)).factorial : ℂ) / ((j + 1).factorial : ℂ))) using 2
      simp
    refine (hS.const_mul ((1 / 2 : ℂ) * Complex.exp (-(m : ℂ) * w₀) * (2 : ℂ) ^ m)).congr fun t ↦ ?_
    have hexp : Complex.exp (-((m : ℂ) * (t : ℂ))) * Complex.exp (-(m : ℂ) * (w₀ - (t : ℂ))) =
        Complex.exp (-(m : ℂ) * w₀) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination ((1 / 2 : ℂ) * (2 : ℂ) ^ m * ∑ k ∈ Finset.range m,
      ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) *
        (-Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k) * hexp.symm
  have hT2 : Tendsto (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ))) *
      ((-1 : ℂ) ^ (m + 1) * (w₀ - (t : ℂ) - Real.log 2) *
        Complex.besselI (m : ℂ) (Complex.exp (w₀ - (t : ℂ))))) atTop (𝓝 0) := by
    let C : ℝ := (a / 2) ^ m * Real.exp (a ^ 2 / 4)
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (‖w₀ - Real.log 2‖ * Real.exp (-t) +
        t * Real.exp (-t)) * C) ?_ (by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using ((h1.const_mul ‖w₀ - Real.log 2‖).add h2).mul_const C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hBI : ‖Complex.besselI (m : ℂ) (Complex.exp (w₀ - (t : ℂ)))‖ ≤
        (a / 2) ^ m * Real.exp (-t) ^ m * Real.exp (a ^ 2 / 4) := by
      have h1 := (norm_besselI_natCast_le m (Complex.exp (w₀ - (t : ℂ)))).trans
        (mul_le_mul_of_nonneg_left (exp_sq_div_four_sub_le w₀ ht) (by positivity))
      rwa [norm_exp_sub_real, mul_div_right_comm, mul_pow] at h1
    have hw : ‖w₀ - (t : ℂ) - Real.log 2‖ ≤ ‖w₀ - Real.log 2‖ + t := by
      rw [show w₀ - (t : ℂ) - Real.log 2 = (w₀ - Real.log 2) + (-(t : ℂ)) by ring]
      exact (norm_add_le _ _).trans (by simp [abs_of_nonneg ht])
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show ‖Complex.exp (-((m : ℂ) * (t : ℂ)))‖ = Real.exp (-((m : ℝ) * t)) by
        rw [Complex.norm_exp]; simp]
    calc Real.exp (-((m : ℝ) * t)) * (‖w₀ - (t : ℂ) - Real.log 2‖ *
            ‖Complex.besselI (m : ℂ) (Complex.exp (w₀ - (t : ℂ)))‖)
        ≤ Real.exp (-((m : ℝ) * t)) * ((‖w₀ - Real.log 2‖ + t) *
            ((a / 2) ^ m * Real.exp (-t) ^ m * Real.exp (a ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw hBI (norm_nonneg _) (by positivity))
            (Real.exp_pos _).le
      _ = (Real.exp (-((m : ℝ) * t)) * Real.exp (-t) ^ m) * ((‖w₀ - Real.log 2‖ + t) * C) := by
          dsimp only [C]; ring
      _ ≤ Real.exp (-t) * ((‖w₀ - Real.log 2‖ + t) * C) :=
          mul_le_mul_of_nonneg_right (hexp_m t ht) (by positivity)
      _ = _ := by ring
  have hT3 : Tendsto (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ))) *
      ((-1 : ℂ) ^ m * (1 / 2 : ℂ) * Complex.exp ((m : ℂ) * (w₀ - (t : ℂ))) / (2 : ℂ) ^ m *
        ∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
          (Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k /
            ((k.factorial : ℂ) * ((m + k).factorial : ℂ)))) atTop (𝓝 0) := by
    let C : ℝ := (1 / 2) * (a / 2) ^ m * (8 * Real.exp (a ^ 2 / 4))
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-t)) ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hdig : ‖∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k /
          ((k.factorial : ℂ) * ((m + k).factorial : ℂ))‖ ≤ 8 * Real.exp (a ^ 2 / 4) :=
      (norm_digamma_series_le m (w₀ - (t : ℂ))).trans
        (mul_le_mul_of_nonneg_left (exp_sq_div_four_sub_le w₀ ht) (by norm_num))
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.exp_nat_mul, norm_pow,
      norm_exp_sub_real, mul_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show ‖Complex.exp (-((m : ℂ) * (t : ℂ)))‖ = Real.exp (-((m : ℝ) * t)) by
        rw [Complex.norm_exp]; simp]
    calc Real.exp (-((m : ℝ) * t)) * (1 / 2 * (a ^ m * Real.exp (-t) ^ m) / 2 ^ m * _)
        ≤ Real.exp (-((m : ℝ) * t)) * (1 / 2 * (a ^ m * Real.exp (-t) ^ m) / 2 ^ m *
            (8 * Real.exp (a ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdig (by positivity))
            (Real.exp_pos _).le
      _ = C * (Real.exp (-((m : ℝ) * t)) * Real.exp (-t) ^ m) := by
        dsimp only [C]; rw [div_pow]; ring
      _ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_left (hexp_m t ht) (by positivity)
  have hsum := (hT1.add hT2).add hT3
  rw [add_zero, add_zero] at hsum
  exact hsum.congr fun t ↦ by rw [Complex.besselKUniv_natCast]; ring

private lemma tendsto_besselKUniv_zero_sub_div (w₀ : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.besselKUniv 0 (w₀ - (t : ℂ)) / (t : ℂ)) atTop (𝓝 1) := by
  set a : ℝ := ‖Complex.exp w₀‖
  have hBI0 : Tendsto (fun t : ℝ ↦ Complex.besselI 0 (Complex.exp (w₀ - (t : ℂ)))) atTop (𝓝 1) := by
    have he : Tendsto (fun t : ℝ ↦ Complex.exp (w₀ - (t : ℂ))) atTop (𝓝 0) := by
      have := (tendsto_cexp_neg_mul_real 1 zero_lt_one).const_mul (Complex.exp w₀)
      rw [mul_zero] at this
      exact this.congr fun t ↦ by rw [sub_eq_add_neg, Complex.exp_add]; simp
    have hcont : Continuous (fun z : ℂ ↦ Complex.besselI (0 : ℂ) z) := by
      simpa using (Complex.differentiable_besselI_int 0).continuous
    have hcomp : Tendsto ((fun z : ℂ ↦ Complex.besselI 0 z) ∘
        fun t : ℝ ↦ Complex.exp (w₀ - (t : ℂ))) atTop (𝓝 1) := by
      simpa [Complex.besselI_zero] using (hcont.tendsto 0).comp he
    exact hcomp.congr fun _ ↦ rfl
  have h1 : Tendsto (fun t : ℝ ↦ (1 - (w₀ - Real.log 2) / (t : ℂ)) *
      Complex.besselI 0 (Complex.exp (w₀ - (t : ℂ)))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (w₀ - Real.log 2) / (t : ℂ)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun t : ℝ ↦ ‖w₀ - Real.log 2‖ * t⁻¹)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv])
        (by simpa using tendsto_inv_atTop_zero.const_mul ‖w₀ - Real.log 2‖)
    simpa using (tendsto_const_nhds.sub hdiv).mul hBI0
  have h3 : Tendsto (fun t : ℝ ↦ ((1 / 2 : ℂ) * ∑' k : ℕ,
      ((Real.digamma (k + 1) + Real.digamma ((0 : ℕ) + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k /
          ((k.factorial : ℂ) * ((0 + k).factorial : ℂ))) / (t : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (4 * Real.exp (a ^ 2 / 4)) * t⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (4 * Real.exp (a ^ 2 / 4)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hdig : ‖∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma ((0 : ℕ) + k + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * (w₀ - (t : ℂ))) / 4) ^ k /
          ((k.factorial : ℂ) * ((0 + k).factorial : ℂ))‖ ≤ 8 * Real.exp (a ^ 2 / 4) :=
      (norm_digamma_series_le 0 (w₀ - (t : ℂ))).trans
        (mul_le_mul_of_nonneg_left (exp_sq_div_four_sub_le w₀ (by linarith)) (by norm_num))
    rw [norm_div, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ t), div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ t)]
  have h13 := h1.add h3
  rw [add_zero] at h13
  refine h13.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hK := Complex.besselKUniv_natCast 0 (w₀ - (t : ℂ))
  simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, zero_mul,
    Complex.exp_zero, pow_zero, pow_one, mul_one, div_one, one_mul] at hK
  rw [hK, add_div]; simp only [Nat.cast_zero, zero_add]; congr 1; field_simp [ht0]; ring

private lemma tendsto_exp_mul_besselI_exp_neg (j : ℕ) (c : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.exp ((j : ℂ) * (t : ℂ)) *
        Complex.besselI (j : ℂ) (c * Complex.exp (-(t : ℂ)))) atTop
      (𝓝 ((c / 2) ^ j / (j.factorial : ℂ))) := by
  set u₀ : ℝ := ‖c‖ ^ 2 / 4
  have htail : Tendsto (fun t : ℝ ↦ Complex.exp ((j : ℂ) * (t : ℂ)) *
      ∑' k : ℕ, (c * Complex.exp (-(t : ℂ)) / 2) ^ (2 * (k + 1) + j) /
        (((k + 1).factorial : ℂ) * ((k + 1 + j).factorial : ℂ))) atTop (𝓝 0) := by
    let C : ℝ := (‖c‖ / 2) ^ j * u₀ * Real.exp u₀
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-t)) ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hbd : ∀ k : ℕ, ‖(c * Complex.exp (-(t : ℂ)) / 2) ^ (2 * (k + 1) + j) /
        (((k + 1).factorial : ℂ) * ((k + 1 + j).factorial : ℂ))‖ ≤
        ((‖c‖ / 2) ^ j * Real.exp (-((j : ℝ) * t)) * (u₀ * Real.exp (-t))) *
          (u₀ ^ k / (k.factorial : ℝ)) := fun k ↦ by
      rw [norm_div, norm_pow, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) by rw [Complex.norm_exp]; simp,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_div_right_comm, mul_pow,
        pow_add, pow_add, pow_mul, pow_mul, pow_add, pow_add, pow_one, pow_one,
        show (‖c‖ / 2) ^ 2 = u₀ by dsimp only [u₀]; ring,
        show Real.exp (-t) ^ j = Real.exp (-((j : ℝ) * t)) by rw [← Real.exp_nat_mul]; ring_nf]
      have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) * ((k + 1 + j).factorial : ℝ) := by
        exact_mod_cast (Nat.factorial_le (Nat.le_succ k)).trans
          (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      have he2 : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
      have hek : (Real.exp (-t) ^ 2) ^ k ≤ 1 :=
        pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.exp_pos (-t)])
      calc u₀ ^ k * u₀ * (‖c‖ / 2) ^ j * ((Real.exp (-t) ^ 2) ^ k * Real.exp (-t) ^ 2 *
              Real.exp (-((j : ℝ) * t))) /
              (((k + 1).factorial : ℝ) * ((k + 1 + j).factorial : ℝ))
          ≤ u₀ ^ k * u₀ * (‖c‖ / 2) ^ j * (1 * Real.exp (-t) * Real.exp (-((j : ℝ) * t))) /
              (k.factorial : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul hek he2 (sq_nonneg _) zero_le_one) (Real.exp_pos _).le) (by positivity))
              (by exact_mod_cast Nat.factorial_pos k) hfac
        _ = _ := by ring
    have hsum_rhs : HasSum (fun k : ℕ ↦ ((‖c‖ / 2) ^ j * Real.exp (-((j : ℝ) * t)) *
        (u₀ * Real.exp (-t))) * (u₀ ^ k / (k.factorial : ℝ)))
        (((‖c‖ / 2) ^ j * Real.exp (-((j : ℝ) * t)) * (u₀ * Real.exp (-t))) * Real.exp u₀) := by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp u₀).mul_left _
    have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_rhs.summable
    have htsum := (norm_tsum_le_tsum_norm hsum_lhs).trans
      ((hsum_lhs.tsum_le_tsum hbd hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq)
    rw [norm_mul, show ‖Complex.exp ((j : ℂ) * (t : ℂ))‖ = Real.exp ((j : ℝ) * t) by
      rw [Complex.norm_exp]; simp]
    calc Real.exp ((j : ℝ) * t) * _ ≤ Real.exp ((j : ℝ) * t) *
          (((‖c‖ / 2) ^ j * Real.exp (-((j : ℝ) * t)) * (u₀ * Real.exp (-t))) * Real.exp u₀) :=
          mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
      _ = C * Real.exp (-t) := by
          dsimp only [C]; rw [show Real.exp ((j : ℝ) * t) *
            ((‖c‖ / 2) ^ j * Real.exp (-((j : ℝ) * t)) * (u₀ * Real.exp (-t)) * Real.exp u₀) =
            (Real.exp ((j : ℝ) * t) * Real.exp (-((j : ℝ) * t))) *
              ((‖c‖ / 2) ^ j * u₀ * Real.exp u₀ * Real.exp (-t)) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hadd : Tendsto (fun t : ℝ ↦ (c / 2) ^ j / (j.factorial : ℂ) +
      Complex.exp ((j : ℂ) * (t : ℂ)) * ∑' k : ℕ, (c * Complex.exp (-(t : ℂ)) / 2) ^
        (2 * (k + 1) + j) / (((k + 1).factorial : ℂ) * ((k + 1 + j).factorial : ℂ))) atTop
      (𝓝 ((c / 2) ^ j / (j.factorial : ℂ))) := by simpa using tendsto_const_nhds.add htail
  refine hadd.congr fun t ↦ ?_
  have hsum := Complex.hasSum_besselI_natCast j (c * Complex.exp (-(t : ℂ)))
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, mul_add]
  congr 1
  simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [mul_div_assoc', mul_div_right_comm c, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
    show (j : ℂ) * (t : ℂ) + (j : ℕ) * (-(t : ℂ)) = 0 by ring, Complex.exp_zero, mul_one]

private lemma besselKUniv_add_two_pi_I_sub (m : ℤ) (w : ℂ) :
    Complex.besselKUniv m (w + 2 * (Real.pi : ℂ) * Complex.I) - Complex.besselKUniv m w =
      -2 * (-1 : ℂ) ^ m * (Real.pi : ℂ) * Complex.I * Complex.besselI (m : ℂ) (Complex.exp w) := by
  have h1 := Complex.besselKUniv_add_pi_I m w
  have h2 := Complex.besselKUniv_add_pi_I m (w + (Real.pi : ℂ) * Complex.I)
  rw [show w + (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I =
      w + 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.besselI_int_neg, h1] at h2
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_zpow]; norm_num
  linear_combination h2 + Complex.besselKUniv m w * hsq

/-- **Proposition 7.7 (injectivity / completeness)**: if a test tangent `X ∈ TodaTestTangent`
annihilates `ds_p(e^η)` for all `p = e^{i θ_p}` (`θ_p ∈ [φ₀, φ₀ + 2π)`), then `X = 0`. -/
theorem weakSolDsUniv_injective (v u : ℂ) (η : ℂ) (φ₀ : ℝ) {X : TodaTestTangent}
    (hX : ∀ θ_p ∈ Set.Ico φ₀ (φ₀ + 2 * Real.pi), weakSolDsUniv v u θ_p η X = 0) :
    X = 0 := by
  let w₀ : ℂ := η + (Real.pi : ℂ) * Complex.I + u + (Real.log 2 : ℂ)
  let F : ℂ → ℂ := fun τ ↦
    (∑ m ∈ X.1.coeff.support, X.1.coeff m *
      (if 1 ≤ m then Complex.exp u * Complex.exp (-2 * τ * Complex.I) + 1
       else Complex.exp u * Complex.exp (-2 * τ * Complex.I)) *
      Complex.exp ((m : ℂ) * (τ * Complex.I)) * Complex.besselKUniv m (w₀ - τ * Complex.I)) +
    X.2.1 * Complex.besselKUniv 0 (w₀ - τ * Complex.I) +
    X.2.2 * (Complex.exp u * Complex.exp (-(τ * Complex.I))) *
      Complex.besselKUniv 1 (w₀ - τ * Complex.I)
  have hF_real : ∀ θ_p ∈ Set.Ico φ₀ (φ₀ + 2 * Real.pi), F (θ_p : ℂ) = 0 := fun θ_p hθ ↦ by
    have hpre : (Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) *
        Complex.exp (η / 2) ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero
      Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
    have hw_eq : η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) =
        w₀ - (θ_p : ℂ) * Complex.I := by dsimp only [w₀]; ring
    have heq : weakSolDsUniv v u θ_p η X =
        ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) *
          F (θ_p : ℂ) := by
      conv_lhs => rw [testTangent_eq_sum X]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, weakSolDsUniv_testBasisZ,
        weakSolDsUniv_testBasisV, weakSolDsUniv_testBasisU, F, hw_eq, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) (by ring)) ?_
      · rw [show Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 =
            Complex.exp u * Complex.exp (-2 * (θ_p : ℂ) * Complex.I) by
          rw [div_eq_mul_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 2; ring,
          ← Complex.exp_int_mul]; ring
      · rw [show Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) =
            Complex.exp u * Complex.exp (-((θ_p : ℂ) * Complex.I)) by
          rw [div_eq_mul_inv, Complex.exp_neg]]; ring
    exact (mul_eq_zero.mp (heq.symm.trans (hX θ_p hθ))).resolve_left hpre
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun τ _ ↦ by
    have hK : ∀ n : ℤ, AnalyticAt ℂ (fun s ↦ Complex.besselKUniv n (w₀ - s * Complex.I)) τ :=
      fun n ↦ (Complex.analyticOnNhd_besselKUniv n _ (mem_univ _)).comp
        (analyticAt_const.fun_sub (analyticAt_id.fun_mul analyticAt_const))
    refine AnalyticAt.fun_add (AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun m _ ↦ ?_)
      (analyticAt_const.fun_mul (hK 0)))
      ((analyticAt_const.fun_mul (analyticAt_const.fun_mul
        ((analyticAt_id.fun_mul analyticAt_const).neg.cexp))).fun_mul (hK 1))
    refine ((analyticAt_const.fun_mul ?_).fun_mul
      ((analyticAt_const.fun_mul (analyticAt_id.fun_mul analyticAt_const)).cexp)).fun_mul (hK m)
    split_ifs
    · exact (analyticAt_const.fun_mul
        (((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const).cexp)).fun_add
          analyticAt_const
    · exact analyticAt_const.fun_mul
        (((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const).cexp)
  have hF_freq : ∃ᶠ z in 𝓝[≠] (φ₀ : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let δ : ℝ := min (ε / 2) Real.pi
    have hδ_pos : 0 < δ := lt_min (half_pos hε) Real.pi_pos
    refine ⟨((φ₀ + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩,
      hF_real (φ₀ + δ) ⟨by linarith, by linarith [min_le_right (ε / 2) Real.pi, Real.pi_pos]⟩⟩
    · rw [mem_ball, dist_eq_norm, show ((φ₀ + δ : ℝ) : ℂ) - (φ₀ : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
  have hF : ∀ τ : ℂ, F τ = 0 := fun τ ↦
    hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
      hF_freq (mem_univ τ)
  have hFt : ∀ t : ℝ, (∑ m ∈ X.1.coeff.support, X.1.coeff m *
      (if 1 ≤ m then Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ))) + 1
       else Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
      Complex.exp ((m : ℂ) * (t : ℂ)) * Complex.besselKUniv m (w₀ - (t : ℂ))) +
      X.2.1 * Complex.besselKUniv 0 (w₀ - (t : ℂ)) +
      X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
        Complex.besselKUniv 1 (w₀ - (t : ℂ)) = 0 := fun t ↦ by
    have h := hF (-Complex.I * (t : ℂ))
    have hI : (-Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
      rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    simpa only [F, hI, show -2 * (-Complex.I * (t : ℂ)) * Complex.I = -((2 : ℂ) * (t : ℂ)) by
      linear_combination -2 * hI] using h
  have hdecay_nonpos : ∀ m : ℤ, m ≤ 0 → Tendsto (fun t : ℝ ↦
      Complex.exp (-((2 : ℂ) * (t : ℂ))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
        Complex.besselKUniv m (w₀ - (t : ℂ))) atTop (𝓝 0) := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0
      have hprod : Tendsto (fun t : ℝ ↦ ((t : ℂ) * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
          (Complex.besselKUniv 0 (w₀ - (t : ℂ)) / (t : ℂ))) atTop (𝓝 0) := by
        simpa using (tendsto_mul_cexp_neg_real 2 zero_lt_two).mul
          (tendsto_besselKUniv_zero_sub_div w₀)
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]; field_simp [ht0]
    · let j : ℕ := (-m).toNat
      have hj1 : 1 ≤ j := by omega
      have hmj : m = -(j : ℤ) := by omega
      have hlim := (tendsto_cexp_neg_mul_real 2 zero_lt_two).mul
        (tendsto_exp_neg_mul_besselKUniv_sub j hj1 w₀)
      rw [zero_mul] at hlim
      refine hlim.congr fun t ↦ ?_
      rw [hmj, Complex.besselKUniv_neg_left]; push_cast; rw [neg_mul]; ring
  have h1lim : Tendsto (fun t : ℝ ↦ Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ))) + 1)
      atTop (𝓝 1) := by
    simpa using ((tendsto_cexp_neg_mul_real 2 zero_lt_two).const_mul (Complex.exp u)).add
      tendsto_const_nhds
  -- Step A: All positive Laurent coefficients `X.1.coeff m` (`1 ≤ m`) vanish
  have hpos_zero : ∀ m : ℤ, 1 ≤ m → X.1.coeff m = 0 := by
    by_contra hne_all; push Not at hne_all
    let S := X.1.coeff.support.filter fun m : ℤ ↦ 1 ≤ m
    have hSne : S.Nonempty := let ⟨m, hm1, hmnz⟩ := hne_all
      ⟨m, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hmnz, hm1⟩⟩
    let r : ℤ := S.max' hSne
    have hrS : r ∈ S := Finset.max'_mem S hSne
    have hr1 : 1 ≤ r := (Finset.mem_filter.mp hrS).2
    have hr_ne : X.1.coeff r ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hrS).1
    let rn : ℕ := r.toNat
    have hrn1 : 1 ≤ rn := by omega
    have hr_eq : r = (rn : ℤ) := by omega
    let Lr : ℂ :=
      (1 / 2 : ℂ) * Complex.exp (-(rn : ℂ) * w₀) * (2 : ℂ) ^ rn * ((rn - 1).factorial : ℂ)
    have hLr_ne : Lr ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.exp_ne_zero _)) (pow_ne_zero _ two_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero _)
    have hterm : ∀ m ∈ X.1.coeff.support, Tendsto (fun t : ℝ ↦
        Complex.exp (-((2 * rn : ℝ) : ℂ) * (t : ℂ)) * (X.1.coeff m *
          (if 1 ≤ m then Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ))) + 1
           else Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
          Complex.exp ((m : ℂ) * (t : ℂ)) * Complex.besselKUniv m (w₀ - (t : ℂ)))) atTop
        (𝓝 (if m = r then X.1.coeff r * Lr else 0)) := fun m hm_supp ↦ by
      by_cases hmr : m = r
      · subst hmr
        have hlim := ((h1lim.mul (tendsto_exp_neg_mul_besselKUniv_sub rn hrn1 w₀)).const_mul
          (X.1.coeff r))
        simp only [↓reduceIte, hr1, one_mul] at hlim ⊢
        refine hlim.congr fun t ↦ ?_
        rw [hr_eq]; push_cast
        have hexp : Complex.exp (-(2 * (rn : ℂ)) * (t : ℂ)) * Complex.exp ((rn : ℂ) * (t : ℂ)) =
            Complex.exp (-((rn : ℂ) * (t : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
        linear_combination (X.1.coeff (rn : ℤ) * (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))
          + 1) * Complex.besselKUniv (rn : ℤ) (w₀ - (t : ℂ))) * hexp.symm
      · simp only [hmr, ↓reduceIte]
        by_cases hm1 : 1 ≤ m
        · have hmr_lt : m < r := lt_of_le_of_ne
            (Finset.le_max' S m (Finset.mem_filter.mpr ⟨hm_supp, hm1⟩)) hmr
          let mn : ℕ := m.toNat
          have hmn1 : 1 ≤ mn := by omega
          have hm_eq : m = (mn : ℤ) := by omega
          have hdiff : (0 : ℝ) < 2 * (rn - mn : ℝ) := by
            have : (mn : ℝ) < (rn : ℝ) := by exact_mod_cast (by omega : mn < rn)
            linarith
          have hlim := ((tendsto_cexp_neg_mul_real (2 * (rn - mn : ℝ)) hdiff).mul
            (h1lim.mul (tendsto_exp_neg_mul_besselKUniv_sub mn hmn1 w₀))).const_mul (X.1.coeff m)
          simp only [hm1, ↓reduceIte, one_mul, zero_mul, mul_zero] at hlim ⊢
          refine hlim.congr fun t ↦ ?_
          rw [hm_eq]; push_cast
          have hexp : Complex.exp (-(2 * (rn : ℂ)) * (t : ℂ)) * Complex.exp ((mn : ℂ) * (t : ℂ)) =
              Complex.exp (-(2 * ((rn : ℂ) - (mn : ℂ)) * (t : ℂ))) *
                Complex.exp (-((mn : ℂ) * (t : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
          linear_combination (X.1.coeff (mn : ℤ) * (Complex.exp u * Complex.exp (-((2 : ℂ) *
            (t : ℂ))) + 1) * Complex.besselKUniv (mn : ℤ) (w₀ - (t : ℂ))) * hexp.symm
        · have hlim := ((tendsto_cexp_neg_mul_real (2 * rn : ℝ) (by positivity)).mul
            (hdecay_nonpos m (by omega))).const_mul (X.1.coeff m * Complex.exp u)
          simp only [hm1, ↓reduceIte, mul_zero] at hlim ⊢
          refine hlim.congr fun t ↦ ?_
          push_cast; rw [neg_mul]; ring
    have hV0 : Tendsto (fun t : ℝ ↦ Complex.exp (-((2 * rn : ℝ) : ℂ) * (t : ℂ)) *
        (X.2.1 * Complex.besselKUniv 0 (w₀ - (t : ℂ)))) atTop (𝓝 0) := by
      have hprod : Tendsto (fun t : ℝ ↦ X.2.1 * (((t : ℂ) *
          Complex.exp (-((2 * rn : ℝ) : ℂ) * (t : ℂ))) *
          (Complex.besselKUniv 0 (w₀ - (t : ℂ)) / (t : ℂ)))) atTop (𝓝 0) := by
        simpa using ((tendsto_mul_cexp_neg_real (2 * rn : ℝ) (by positivity)).mul
          (tendsto_besselKUniv_zero_sub_div w₀)).const_mul X.2.1
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith); field_simp [ht0]
    have hU0 : Tendsto (fun t : ℝ ↦ Complex.exp (-((2 * rn : ℝ) : ℂ) * (t : ℂ)) *
        (X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
          Complex.besselKUniv 1 (w₀ - (t : ℂ)))) atTop (𝓝 0) := by
      have hlim := ((tendsto_cexp_neg_mul_real (2 * rn : ℝ) (by positivity)).mul
        (tendsto_exp_neg_mul_besselKUniv_sub 1 le_rfl w₀)).const_mul (X.2.2 * Complex.exp u)
      simp only [zero_mul, mul_zero, Nat.cast_one, one_mul] at hlim
      refine hlim.congr fun t ↦ ?_
      push_cast; rw [neg_mul]; ring
    have hsum_eq : (∑ m ∈ X.1.coeff.support, if m = r then X.1.coeff r * Lr else 0) =
        X.1.coeff r * Lr := by simp [Finset.sum_ite_eq', (Finset.mem_filter.mp hrS).1]
    have hsum_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-((2 * rn : ℝ) : ℂ) * (t : ℂ)) *
        ((∑ m ∈ X.1.coeff.support, X.1.coeff m *
          (if 1 ≤ m then Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ))) + 1
           else Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
          Complex.exp ((m : ℂ) * (t : ℂ)) * Complex.besselKUniv m (w₀ - (t : ℂ))) +
          X.2.1 * Complex.besselKUniv 0 (w₀ - (t : ℂ)) +
          X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
            Complex.besselKUniv 1 (w₀ - (t : ℂ)))) atTop (𝓝 (X.1.coeff r * Lr)) := by
      simpa [hsum_eq, mul_add, Finset.mul_sum] using
        (((tendsto_finset_sum_c X.1.coeff.support hterm).add hV0).add hU0)
    have hzero : X.1.coeff r * Lr = 0 := tendsto_nhds_unique hsum_lim
      (tendsto_const_nhds.congr fun t ↦ by rw [hFt t, mul_zero])
    exact hr_ne ((mul_eq_zero.mp hzero).resolve_right hLr_ne)
  -- Shared reduction once positive modes vanish
  have hnonpos : ∀ m ∈ X.1.coeff.support, m ≤ 0 := fun m hm ↦ by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hm) (hpos_zero m (by omega))
  have hFt0 : ∀ t : ℝ, (∑ m ∈ X.1.coeff.support, X.1.coeff m *
      (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
      Complex.besselKUniv m (w₀ - (t : ℂ))) + X.2.1 * Complex.besselKUniv 0 (w₀ - (t : ℂ)) +
      X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
        Complex.besselKUniv 1 (w₀ - (t : ℂ)) = 0 := fun t ↦ by
    rw [← hFt t]; congr 2
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [ite_eq_right_iff.mpr (by have := hnonpos m hm; omega)]
  have hS0 : Tendsto (fun t : ℝ ↦ ∑ m ∈ X.1.coeff.support, X.1.coeff m *
      (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
      Complex.besselKUniv m (w₀ - (t : ℂ))) atTop (𝓝 0) := by
    have hm_lim : ∀ m ∈ X.1.coeff.support, Tendsto (fun t : ℝ ↦ X.1.coeff m *
        (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
        Complex.besselKUniv m (w₀ - (t : ℂ))) atTop (𝓝 0) := fun m hm ↦ by
      have h := (hdecay_nonpos m (hnonpos m hm)).const_mul (X.1.coeff m * Complex.exp u)
      rw [mul_zero] at h; exact h.congr fun t ↦ by ring
    simpa using tendsto_finset_sum_c X.1.coeff.support hm_lim
  -- Step B: `X.2.1 = 0`
  have hV_zero : X.2.1 = 0 := by
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ))⁻¹) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun t : ℝ ↦ t⁻¹)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)])
        tendsto_inv_atTop_zero
    have hU0 : Tendsto (fun t : ℝ ↦ (X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
        Complex.besselKUniv 1 (w₀ - (t : ℂ))) / (t : ℂ)) atTop (𝓝 0) := by
      have h := ((tendsto_exp_neg_mul_besselKUniv_sub 1 le_rfl w₀).mul hinv).const_mul
        (X.2.2 * Complex.exp u)
      simp only [mul_zero, Nat.cast_one, one_mul] at h
      exact h.congr fun t ↦ by ring
    have hSdiv : Tendsto (fun t : ℝ ↦ (∑ m ∈ X.1.coeff.support, X.1.coeff m *
        (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
        Complex.besselKUniv m (w₀ - (t : ℂ))) / (t : ℂ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hS0.mul hinv
    have hsum_lim : Tendsto (fun t : ℝ ↦ ((∑ m ∈ X.1.coeff.support, X.1.coeff m *
        (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) * Complex.exp ((m : ℂ) * (t : ℂ)) *
        Complex.besselKUniv m (w₀ - (t : ℂ))) + X.2.1 * Complex.besselKUniv 0 (w₀ - (t : ℂ)) +
        X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
          Complex.besselKUniv 1 (w₀ - (t : ℂ))) / (t : ℂ)) atTop (𝓝 X.2.1) := by
      simpa [add_div, mul_div_assoc] using
        ((hSdiv.add ((tendsto_besselKUniv_zero_sub_div w₀).const_mul X.2.1)).add hU0)
    exact tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun t ↦ by rw [hFt0 t, zero_div])
  -- Step C: `X.2.2 = 0`
  have hU_zero : X.2.2 = 0 := by
    let L1 : ℂ := Complex.exp u * ((1 / 2 : ℂ) * Complex.exp (-(1 : ℂ) * w₀) * 2 * 1)
    have hL1_ne : L1 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by simp [Complex.exp_ne_zero])
    have hU1 : Tendsto (fun t : ℝ ↦ X.2.2 * (Complex.exp u * Complex.exp (-(t : ℂ))) *
        Complex.besselKUniv 1 (w₀ - (t : ℂ))) atTop (𝓝 (X.2.2 * L1)) := by
      have h := (tendsto_exp_neg_mul_besselKUniv_sub 1 le_rfl w₀).const_mul (X.2.2 * Complex.exp u)
      simp only [Nat.cast_one, one_mul, pow_one, Nat.sub_self, Nat.factorial_zero] at h
      have h' : Tendsto (fun t : ℝ ↦ X.2.2 * Complex.exp u *
          (Complex.exp (-(t : ℂ)) * Complex.besselKUniv 1 (w₀ - (t : ℂ)))) atTop
          (𝓝 (X.2.2 * L1)) := by simpa [L1, mul_assoc] using h
      exact h'.congr fun t ↦ by ring
    have hzero : X.2.2 * L1 = 0 := tendsto_nhds_unique (by simpa using hS0.add hU1)
      (tendsto_const_nhds.congr fun t ↦ by
        have ht := hFt0 t; rw [hV_zero, zero_mul, add_zero] at ht; exact ht.symm)
    exact (mul_eq_zero.mp hzero).resolve_right hL1_ne
  -- Step D: Nonpositive Laurent coefficients vanish via `F (τ - 2π) - F τ = 0`
  have hX1_zero : X.1 = 0 := by
    by_contra hX1_ne
    have hsupp_ne : X.1.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hX1_ne (AddMonoidAlgebra.coeff_inj.mp (by rw [h0]; rfl))
    have hG : ∀ t : ℝ, ∑ m ∈ X.1.coeff.support, X.1.coeff m * (-1 : ℂ) ^ m *
        Complex.exp ((m : ℂ) * (t : ℂ)) *
          Complex.besselI (m : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ))) = 0 := fun t ↦ by
      have hdiff : F (-Complex.I * (t : ℂ) - 2 * (Real.pi : ℂ)) - F (-Complex.I * (t : ℂ)) = 0 := by
        rw [hF, hF, sub_self]
      have hI1 : (-Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
        rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      have hI2 : (-Complex.I * (t : ℂ) - 2 * (Real.pi : ℂ)) * Complex.I =
          (t : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by linear_combination hI1
      have hper_m : ∀ m : ℤ, Complex.exp ((m : ℂ) * ((t : ℂ) - 2 * (Real.pi : ℂ) * Complex.I)) =
          Complex.exp ((m : ℂ) * (t : ℂ)) := fun m ↦ by
        rw [mul_sub, sub_eq_add_neg, Complex.exp_add,
          show Complex.exp (-((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 by
            rw [show -((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
                ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
              Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow], mul_one]
      have hper2 : Complex.exp (-2 * (-Complex.I * (t : ℂ) - 2 * (Real.pi : ℂ)) * Complex.I) =
          Complex.exp (-((2 : ℂ) * (t : ℂ))) := by
        rw [show -2 * (-Complex.I * (t : ℂ) - 2 * (Real.pi : ℂ)) * Complex.I =
            -((2 : ℂ) * (t : ℂ)) + (2 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
              linear_combination -2 * hI2, Complex.exp_add,
          show Complex.exp ((2 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 by
            rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow], mul_one]
      have hw_sub : Complex.exp w₀ * Complex.exp (-(t : ℂ)) = Complex.exp (w₀ - (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
      have hfac : F (-Complex.I * (t : ℂ) - 2 * (Real.pi : ℂ)) - F (-Complex.I * (t : ℂ)) =
          (-2 * (Real.pi : ℂ) * Complex.I * Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
            ∑ m ∈ X.1.coeff.support, X.1.coeff m * (-1 : ℂ) ^ m *
              Complex.exp ((m : ℂ) * (t : ℂ)) *
                Complex.besselI (m : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ))) := by
        rw [hw_sub]
        simp only [F, hV_zero, hU_zero, zero_mul, add_zero, hI1, hI2, hper2,
          show -2 * (-Complex.I * (t : ℂ)) * Complex.I = -((2 : ℂ) * (t : ℂ)) by
            linear_combination -2 * hI1, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [ite_eq_right_iff.mpr (by have := hnonpos m hm; omega), hper_m m,
          show w₀ - ((t : ℂ) - 2 * (Real.pi : ℂ) * Complex.I) =
            (w₀ - (t : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I by ring]
        linear_combination (X.1.coeff m * (Complex.exp u * Complex.exp (-((2 : ℂ) * (t : ℂ)))) *
          Complex.exp ((m : ℂ) * (t : ℂ))) * besselKUniv_add_two_pi_I_sub m (w₀ - (t : ℂ))
      exact (mul_eq_zero.mp (hfac.symm.trans hdiff)).resolve_left <|
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    let m₀ : ℤ := X.1.coeff.support.max' hsupp_ne
    have hm₀_mem : m₀ ∈ X.1.coeff.support := Finset.max'_mem _ hsupp_ne
    have hm₀_le : m₀ ≤ 0 := hnonpos m₀ hm₀_mem
    let j₀ : ℕ := (-m₀).toNat
    have hm₀_eq : m₀ = -(j₀ : ℤ) := by omega
    let L₀ : ℂ := (-1 : ℂ) ^ m₀ * ((Complex.exp w₀ / 2) ^ j₀ / (j₀.factorial : ℂ))
    have hL₀_ne : L₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (div_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.exp_ne_zero _) two_ne_zero))
        (by exact_mod_cast Nat.factorial_ne_zero _))
    have hterm : ∀ m ∈ X.1.coeff.support, Tendsto (fun t : ℝ ↦
        Complex.exp ((2 * j₀ : ℝ) * (t : ℂ)) * (X.1.coeff m * (-1 : ℂ) ^ m *
          Complex.exp ((m : ℂ) * (t : ℂ)) *
          Complex.besselI (m : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ))))) atTop
        (𝓝 (if m = m₀ then X.1.coeff m₀ * L₀ else 0)) := fun m hm_mem ↦ by
      let j : ℕ := (-m).toNat
      have hm_eq : m = -(j : ℤ) := by have := hnonpos m hm_mem; omega
      have hBI : ∀ z : ℂ, Complex.besselI (m : ℂ) z = Complex.besselI (j : ℂ) z := fun z ↦ by
        rw [hm_eq, Int.cast_neg, Int.cast_natCast, show -((j : ℕ) : ℂ) = -((j : ℤ) : ℂ) by simp,
          Complex.besselI_neg_int]; simp
      by_cases hmeq : m = m₀
      · subst hmeq; simp only [↓reduceIte]
        have h := (tendsto_exp_mul_besselI_exp_neg j₀ (Complex.exp w₀)).const_mul
          (X.1.coeff m₀ * (-1 : ℂ) ^ m₀)
        have h' : Tendsto (fun t : ℝ ↦ X.1.coeff m₀ * (-1 : ℂ) ^ m₀ *
            (Complex.exp ((j₀ : ℂ) * (t : ℂ)) *
              Complex.besselI (j₀ : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ))))) atTop
            (𝓝 (X.1.coeff m₀ * L₀)) := by simpa [L₀, mul_assoc] using h
        refine h'.congr fun t ↦ ?_
        rw [hBI, show j = j₀ by omega, hm₀_eq]; push_cast; rw [neg_mul]
        have hexp : Complex.exp (2 * (j₀ : ℂ) * (t : ℂ)) * Complex.exp (-((j₀ : ℂ) * (t : ℂ))) =
            Complex.exp ((j₀ : ℂ) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
        linear_combination (X.1.coeff (-(j₀ : ℤ)) * (-1 : ℂ) ^ (-(j₀ : ℤ)) *
          Complex.besselI (j₀ : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ)))) * hexp.symm
      · simp only [hmeq, ↓reduceIte]
        have hlt : j₀ < j := by have := lt_of_le_of_ne (Finset.le_max' _ m hm_mem) hmeq; omega
        have hdiff : (0 : ℝ) < 2 * ((j : ℝ) - (j₀ : ℝ)) := by
          have : (j₀ : ℝ) < (j : ℝ) := by exact_mod_cast hlt
          linarith
        have h := ((tendsto_cexp_neg_mul_real (2 * ((j : ℝ) - (j₀ : ℝ))) hdiff).mul
          (tendsto_exp_mul_besselI_exp_neg j (Complex.exp w₀))).const_mul
            (X.1.coeff m * (-1 : ℂ) ^ m)
        simp only [zero_mul, mul_zero] at h
        refine h.congr fun t ↦ ?_
        rw [hBI, hm_eq]; push_cast; rw [neg_mul]
        have hexp : Complex.exp (2 * (j₀ : ℂ) * (t : ℂ)) * Complex.exp (-((j : ℂ) * (t : ℂ))) =
            Complex.exp (-(2 * ((j : ℂ) - (j₀ : ℂ)) * (t : ℂ))) *
              Complex.exp ((j : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        linear_combination (X.1.coeff (-(j : ℤ)) * (-1 : ℂ) ^ (-(j : ℤ)) *
          Complex.besselI (j : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ)))) * hexp.symm
    have hsum_eq : (∑ m ∈ X.1.coeff.support, if m = m₀ then X.1.coeff m₀ * L₀ else 0) =
        X.1.coeff m₀ * L₀ := by simp [Finset.sum_ite_eq', hm₀_mem]
    have hlim : Tendsto (fun t : ℝ ↦ Complex.exp ((2 * j₀ : ℝ) * (t : ℂ)) *
        ∑ m ∈ X.1.coeff.support, X.1.coeff m * (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (t : ℂ)) *
          Complex.besselI (m : ℂ) (Complex.exp w₀ * Complex.exp (-(t : ℂ)))) atTop
        (𝓝 (X.1.coeff m₀ * L₀)) := by
      simpa [hsum_eq, Finset.mul_sum] using tendsto_finset_sum_c X.1.coeff.support hterm
    have hzero : X.1.coeff m₀ * L₀ = 0 := tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun t ↦ by rw [hG t, mul_zero])
    exact (Finsupp.mem_support_iff.mp hm₀_mem) ((mul_eq_zero.mp hzero).resolve_right hL₀_ne)
  exact Prod.ext hX1_zero (Prod.ext hV_zero hU_zero)

end Papers.arxiv_2203_13142

end
