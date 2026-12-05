module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Special Functions, Negative-Binomial Weights, and Epoch Service Measure

This module provides the special-function and measure-theoretic building blocks for Section IV of
Banawan, Arafa, and Seddik, *"Timely Multi-Process Estimation with Erasures"*
(`arXiv:2209.11213v1`):

1. **Normalized Lower Incomplete Gamma Function** `normIncompleteGamma`:
   $\gamma(x, \rho) = \frac{1}{(\rho - 1)!} \int_0^x t^{\rho - 1} e^{-t}\,dt$, defined via
   `TauCeti.regularizedGamma`, together with its derivative, shape-parameter recurrence, and strict
   decrease in $\rho$.
2. **Shifted Negative-Binomial Trial Count Weights** `negBinomWeight` and `negBinomWeightRho`:
   $p_{K, \epsilon}(\rho) = \binom{\rho - 1}{K - 1} \epsilon^{\rho - K} (1 - \epsilon)^K$,
   bridged directly to `TauCeti.Probability.negativeBinomialWeightReal` and
   `TauCeti.Probability.negativeBinomialWeight`, with normalization and first moment
   $\frac{K}{1 - \epsilon}$.
3. **Per-Mode Erlang Terms** `erlangWaitTerm` and `erlangLaplaceTerm`:
   derivatives, integral representations against `ProbabilityTheory.gammaPDFReal`, bounds, and
   strict monotonicity in the Erlang stage count $\rho$.
4. **Canonical Epoch Service-Time Probability Measure** `epochServiceMeasure`:
   the negative-binomial-Erlang mixture law of $\tilde{Y} = \sum_{k=1}^K \sum_{m=1}^{M^{[k]}}
   Y^{[k]}(m)$ built directly on `Measure.sum`, `TauCeti.Probability.negativeBinomialWeight`, and
   `ProbabilityTheory.gammaMeasure`, with `IsProbabilityMeasure`, positivity a.e., integration as
   mixture series, and mean $\mathbb{E}[\tilde{Y}] = \frac{K}{\mu(1 - \epsilon)}$.

## Main declarations

* `Papers.arxiv_2209_11213.normIncompleteGamma`: normalized incomplete Gamma function
  $\gamma(x, \rho)$.
* `Papers.arxiv_2209_11213.negBinomWeight`, `Papers.arxiv_2209_11213.negBinomWeightRho`:
  negative-binomial trial count weights bridged to `TauCeti.Probability.negativeBinomialWeightReal`.
* `Papers.arxiv_2209_11213.erlangWaitTerm`, `Papers.arxiv_2209_11213.erlangLaplaceTerm`:
  per-mode Erlang expected threshold excess and truncated Laplace terms.
* `Papers.arxiv_2209_11213.epochServiceMeasure`: canonical negative-binomial-Erlang probability
  measure of total epoch service time $\tilde{Y}$.
* `Papers.arxiv_2209_11213.isProbabilityMeasure_epochServiceMeasure`: probability-measure proof.
* `Papers.arxiv_2209_11213.integral_id_epochServiceMeasure`: mean service time
  $\frac{K}{\mu(1 - \epsilon)}$.

## Source correspondence

* Section IV, line 201 & Eq. (30)–(31) (lines 234–239): `normIncompleteGamma`,
  `normIncompleteGamma_eq_integral`, `negBinomWeight`, `negBinomWeightRho`, `erlangWaitTerm`,
  `erlangLaplaceTerm`, `epochServiceMeasure`, `integral_id_epochServiceMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Normalized Incomplete Gamma Function $\gamma(x, \rho)$ -/

/-- The normalized lower incomplete Gamma function $\gamma(x, \rho) = P(\rho, x)$ for natural shape
parameter $\rho$, defined via `TauCeti.regularizedGamma`. -/
def normIncompleteGamma (x : ℝ) (ρ : ℕ) : ℝ :=
  TauCeti.regularizedGamma (ρ : ℝ) x

/-- Unfolding lemma for `normIncompleteGamma`. -/
theorem normIncompleteGamma_def (x : ℝ) (ρ : ℕ) :
    normIncompleteGamma x ρ = TauCeti.regularizedGamma (ρ : ℝ) x := by rfl

/-- Integral representation
$\gamma(x, \rho) = \frac{1}{(\rho - 1)!} \int_0^x t^{\rho - 1} e^{-t}\,dt$
for $1 \le \rho$ and $0 \le x$. -/
theorem normIncompleteGamma_eq_integral {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x) :
    normIncompleteGamma x ρ =
      (1 / ((ρ - 1).factorial : ℝ)) * ∫ t in (0 : ℝ)..x, t ^ (ρ - 1) * Real.exp (-t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  rw [normIncompleteGamma_def, TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral hx, Nat.cast_succ,
    Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel, div_eq_inv_mul, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- The normalized incomplete Gamma function vanishes at $x = 0$. -/
@[simp, grind =]
theorem normIncompleteGamma_zero_left (ρ : ℕ) : normIncompleteGamma 0 ρ = 0 :=
  TauCeti.regularizedGamma_eq_zero_of_nonpos_right (ρ : ℝ) le_rfl

/-- The normalized incomplete Gamma function vanishes for $x \le 0$. -/
theorem normIncompleteGamma_of_nonpos {x : ℝ} (hx : x ≤ 0) (ρ : ℕ) :
    normIncompleteGamma x ρ = 0 :=
  TauCeti.regularizedGamma_eq_zero_of_nonpos_right (ρ : ℝ) hx

/-- Nonnegativity of `normIncompleteGamma`. -/
theorem normIncompleteGamma_nonneg (x : ℝ) (ρ : ℕ) : 0 ≤ normIncompleteGamma x ρ :=
  TauCeti.regularizedGamma_nonneg (ρ : ℝ) x

/-- Upper bound `normIncompleteGamma x ρ ≤ 1`. -/
theorem normIncompleteGamma_le_one (x : ℝ) (ρ : ℕ) : normIncompleteGamma x ρ ≤ 1 :=
  TauCeti.regularizedGamma_le_one (ρ : ℝ) x

/-- Strict positivity of `normIncompleteGamma x ρ` for $1 \le \rho$ and $0 < x$. -/
theorem normIncompleteGamma_pos {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hx : 0 < x) :
    0 < normIncompleteGamma x ρ :=
  TauCeti.regularizedGamma_pos (Nat.cast_pos.mpr hρ) hx

/-- Strict upper bound `normIncompleteGamma x ρ < 1` for $1 \le \rho$. -/
theorem normIncompleteGamma_lt_one {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) :
    normIncompleteGamma x ρ < 1 := by
  have hρ' : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  calc normIncompleteGamma x ρ
      ≤ normIncompleteGamma (max x 0) ρ :=
        TauCeti.regularizedGamma_monotone (ρ : ℝ) (le_max_left x 0)
    _ < normIncompleteGamma (max x 0 + 1) ρ :=
        TauCeti.strictMonoOn_regularizedGamma hρ' (le_max_right x 0)
          ((le_max_right x 0).trans (le_add_of_nonneg_right zero_le_one)) (lt_add_one _)
    _ ≤ 1 := TauCeti.regularizedGamma_le_one (ρ : ℝ) _

/-- Global continuity of $x \mapsto \gamma(x, \rho)$ for $1 \le \rho$. -/
theorem continuous_normIncompleteGamma {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Continuous (fun x ↦ normIncompleteGamma x ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  exact TauCeti.continuous_regularizedGamma _

/-- Strict monotonicity of $x \mapsto \gamma(x, \rho)$ on $[0, \infty)$ for $1 \le \rho$. -/
theorem strictMonoOn_normIncompleteGamma {ρ : ℕ} (hρ : 1 ≤ ρ) :
    StrictMonoOn (fun x ↦ normIncompleteGamma x ρ) (Set.Ici 0) :=
  TauCeti.strictMonoOn_regularizedGamma (Nat.cast_pos.mpr hρ)

/-- As $x \to \infty$, $\gamma(x, \rho) \to 1$ for $1 \le \rho$. -/
theorem tendsto_normIncompleteGamma_atTop {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Filter.Tendsto (fun x ↦ normIncompleteGamma x ρ) Filter.atTop (nhds 1) :=
  TauCeti.tendsto_regularizedGamma_atTop (Nat.cast_pos.mpr hρ)

/-- Derivative of $u \mapsto \gamma(u, \rho)$ at $x > 0$ for $1 \le \rho$. -/
theorem hasDerivAt_normIncompleteGamma {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hx : 0 < x) :
    HasDerivAt (fun u ↦ normIncompleteGamma u ρ)
      (x ^ (ρ - 1) * Real.exp (-x) / ((ρ - 1).factorial : ℝ)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  have hd := TauCeti.hasDerivAt_regularizedGamma (s := ((m + 1 : ℕ) : ℝ))
    (Nat.cast_pos.mpr (Nat.succ_pos m)) hx
  have hpow : x ^ (((m + 1 : ℕ) : ℝ) - 1) = x ^ m := by
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
  have hGamma : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  rw [hpow, hGamma] at hd
  simpa only [normIncompleteGamma_def, Nat.add_sub_cancel] using hd

/-- Shape-parameter recurrence $\gamma(x, \rho + 1) = \gamma(x, \rho) - \frac{x^\rho e^{-x}}{\rho!}$
for $1 \le \rho$ and $0 \le x$. -/
theorem normIncompleteGamma_succ {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x) :
    normIncompleteGamma x (ρ + 1) =
      normIncompleteGamma x ρ - x ^ ρ * Real.exp (-x) / (ρ.factorial : ℝ) := by
  have h := TauCeti.regularizedGamma_add_one (Nat.cast_pos.mpr hρ) hx
  rw [normIncompleteGamma_def, normIncompleteGamma_def, Nat.cast_succ, h,
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

/-- Strict decrease of $\gamma(x, \rho)$ in the shape parameter $\rho$ for $1 \le \rho$ and
$0 < x$. -/
theorem normIncompleteGamma_succ_lt {x : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hx : 0 < x) :
    normIncompleteGamma x (ρ + 1) < normIncompleteGamma x ρ := by
  rw [normIncompleteGamma_succ hρ hx.le]
  have hpos : 0 < x ^ ρ * Real.exp (-x) / (ρ.factorial : ℝ) :=
    div_pos (mul_pos (pow_pos hx ρ) (Real.exp_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos ρ))
  linarith

/-! ### 2. Shifted Negative-Binomial Trial Count Weights -/

/-- The negative-binomial probability weight $\binom{n + K - 1}{K - 1} \epsilon^n (1 - \epsilon)^K$
for $n = \rho - K$ erasures before $K$ successful transmissions across an epoch. -/
def negBinomWeight (K : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  (Nat.choose (n + K - 1) (K - 1) : ℝ) * ε ^ n * (1 - ε) ^ K

/-- Unfolding lemma for `negBinomWeight`. -/
theorem negBinomWeight_def (K : ℕ) (ε : ℝ) (n : ℕ) :
    negBinomWeight K ε n = (Nat.choose (n + K - 1) (K - 1) : ℝ) * ε ^ n * (1 - ε) ^ K := by rfl

/-- The negative-binomial probability weight indexed by total trial count $\rho \ge K$. -/
def negBinomWeightRho (K : ℕ) (ε : ℝ) (ρ : ℕ) : ℝ :=
  if K ≤ ρ then (Nat.choose (ρ - 1) (K - 1) : ℝ) * ε ^ (ρ - K) * (1 - ε) ^ K else 0

/-- Unfolding lemma for `negBinomWeightRho`. -/
theorem negBinomWeightRho_def (K : ℕ) (ε : ℝ) (ρ : ℕ) :
    negBinomWeightRho K ε ρ =
      if K ≤ ρ then (Nat.choose (ρ - 1) (K - 1) : ℝ) * ε ^ (ρ - K) * (1 - ε) ^ K else 0 := by rfl

/-- Shifting $\rho = n + K$ matches `negBinomWeight K ε n`. -/
@[simp, grind =]
theorem negBinomWeightRho_add (K : ℕ) (ε : ℝ) (n : ℕ) :
    negBinomWeightRho K ε (n + K) = negBinomWeight K ε n := by
  rw [negBinomWeightRho_def, ite_eq_left (Nat.le_add_left K n), Nat.add_sub_cancel,
    negBinomWeight_def]

/-- Reindexing a series weighted by `negBinomWeightRho K ε ρ` to $n = \rho - K$. -/
theorem tsum_negBinomWeightRho_mul (K : ℕ) (ε : ℝ) (f : ℕ → ℝ) :
    (∑' ρ : ℕ, negBinomWeightRho K ε ρ * f ρ) =
      ∑' n : ℕ, negBinomWeight K ε n * f (n + K) := by
  have hinj : Function.Injective (fun n : ℕ ↦ n + K) := add_left_injective K
  rw [← hinj.tsum_eq]
  · simp only [negBinomWeightRho_add]
  · intro ρ hρ
    by_cases hle : K ≤ ρ
    · exact ⟨ρ - K, Nat.sub_add_cancel hle⟩
    · exfalso
      apply hρ
      dsimp only
      rw [negBinomWeightRho_def, ite_eq_right hle, zero_mul]

/-- Nonnegativity of `negBinomWeight K ε n` for $0 \le \epsilon < 1$. -/
theorem negBinomWeight_nonneg {K : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    0 ≤ negBinomWeight K ε n := by
  rw [negBinomWeight_def]
  have h1 : 0 ≤ 1 - ε := by linarith
  positivity

/-- At $n = 0$ erasures, `negBinomWeight K ε 0 > 0` for $1 \le K$ and $\epsilon < 1$. -/
theorem negBinomWeight_zero_pos {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₁ : ε < 1) :
    0 < negBinomWeight K ε 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [negBinomWeight_def]
  simp only [zero_add, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
    one_mul]
  exact pow_pos (sub_pos.mpr hε₁) (m + 1)

private theorem multichoose_natCast_eq_choose {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (Ring.multichoose (K : ℝ) n : ℝ) = (Nat.choose (n + K - 1) (K - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have h1 := TauCeti.Probability.negativeBinomialWeightReal_eq_gamma
    (p := (1 / 2 : ℝ)) hpos.ne' n
  have h2 := TauCeti.Probability.negativeBinomialWeightReal_eq_coeff
    (p := (1 / 2 : ℝ)) hpos.le n
  have hfac : Real.rpow (1 / 2 : ℝ) ((m + 1 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) ^ n ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (by positivity)
  have hratio :
      (Ring.multichoose ((m + 1 : ℕ) : ℝ) n : ℝ) =
        Real.Gamma ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) /
          ((n.factorial : ℝ) * Real.Gamma ((m + 1 : ℕ) : ℝ)) := by
    apply mul_right_cancel₀ hfac
    linarith [h1, h2]
  have hGn : Real.Gamma ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) = ((n + m).factorial : ℝ) := by
    have harg : (n : ℝ) + ((m + 1 : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_nat_eq_factorial]
  have hGm : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hsub : n + (m + 1) - 1 = n + m := by omega
  rw [hratio, hGn, hGm, hsub, Nat.add_sub_cancel]
  have hchoose : ((n + m).factorial : ℝ) =
      (Nat.choose (n + m) m : ℝ) * ((n.factorial : ℝ) * (m.factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m n)
    rw [Nat.add_sub_cancel] at hnat
    have hnatR : ((n + m).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) =
        ((n + m).factorial : ℝ) := by exact_mod_cast hnat
    linarith [hnatR]
  have hdenom : (n.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [hchoose, mul_div_cancel_right₀ _ hdenom]

/-- Exact bridge between `negBinomWeight K ε n` and the canonical TauCeti negative-binomial mass
`TauCeti.Probability.negativeBinomialWeightReal (K : ℝ) (1 - ε) n`. -/
theorem negBinomWeight_eq_negativeBinomialWeightReal {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) (n : ℕ) :
    negBinomWeight K ε n = TauCeti.Probability.negativeBinomialWeightReal (K : ℝ) (1 - ε) n := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg K) n,
    multichoose_natCast_eq_choose hK n, sub_sub_cancel, negBinomWeight_def]
  have hrpow : Real.rpow (1 - ε) (K : ℝ) = (1 - ε) ^ K := Real.rpow_natCast (1 - ε) K
  rw [hrpow]
  ring

/-- `ENNReal.toReal` of `TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n` equals
`negBinomWeight K ε n`. -/
theorem negativeBinomialWeight_toReal_eq {K : ℕ} {ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    (TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n).toReal =
      negBinomWeight K ε n := by
  rw [TauCeti.Probability.negativeBinomialWeight_toReal (Nat.cast_nonneg K)
    (sub_nonneg.mpr hε₁.le) (by linarith) n, ← negBinomWeight_eq_negativeBinomialWeightReal hK ε n]

/-- `TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n` equals
`ENNReal.ofReal (negBinomWeight K ε n)`. -/
theorem negativeBinomialWeight_eq_ofReal {K : ℕ} {ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n =
      ENNReal.ofReal (negBinomWeight K ε n) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (1 - ε)) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg K) (sub_pos.mpr hε₁) (by linarith)
  have hne : TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n ≠ ⊤ := by
    have hfin := measure_ne_top (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (1 - ε)) {n}
    rw [TauCeti.Probability.negativeBinomialMeasure_singleton (Nat.cast_nonneg K)
      (sub_pos.mpr hε₁) (by linarith) n] at hfin
    exact hfin
  rw [← negativeBinomialWeight_toReal_eq hK hε₀ hε₁ n, ENNReal.ofReal_toReal hne]

/-- The negative-binomial weights `negBinomWeight K ε` sum to $1$. -/
theorem hasSum_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    HasSum (negBinomWeight K ε) 1 := by
  have habs : |ε| < 1 := by rw [abs_of_nonneg hε₀]; exact hε₁
  have h1 : 0 < 1 - ε := sub_pos.mpr hε₁
  have hser := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := (K : ℝ)) habs).mul_right ((1 - ε) ^ K)
  rw [Real.rpow_natCast, one_div_mul_cancel (pow_ne_zero K h1.ne')] at hser
  refine hser.congr_fun fun n ↦ ?_
  rw [negBinomWeight_def, multichoose_natCast_eq_choose hK n]

/-- Summability of `negBinomWeight K ε`. -/
theorem summable_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Summable (negBinomWeight K ε) :=
  (hasSum_negBinomWeight hK hε₀ hε₁).summable

/-- Normalization $\sum_{n=0}^\infty p_{K, \epsilon}(n + K) = 1$. -/
theorem tsum_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (∑' n : ℕ, negBinomWeight K ε n) = 1 :=
  (hasSum_negBinomWeight hK hε₀ hε₁).tsum_eq

private theorem mul_negBinomWeight_eq {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₁ : ε < 1) (n : ℕ) :
    ((n + K : ℕ) : ℝ) * negBinomWeight K ε n =
      ((K : ℝ) / (1 - ε)) * negBinomWeight (K + 1) ε n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hcombR : ((n + (m + 1) : ℕ) : ℝ) * (Nat.choose (n + m) m : ℝ) =
      (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have hA : ((n + m).choose m : ℝ) * ((m.factorial : ℝ) * (n.factorial : ℝ)) =
        ((n + m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m n)
      rw [Nat.add_sub_cancel] at h
      have hR : ((n + m).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) =
          ((n + m).factorial : ℝ) := by exact_mod_cast h
      linarith [hR]
    have hB : ((n + (m + 1)).choose (m + 1) : ℝ) *
        (((m + 1).factorial : ℝ) * (n.factorial : ℝ)) = ((n + (m + 1)).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) n)
      rw [Nat.add_sub_cancel] at h
      have hR : ((n + (m + 1)).choose (m + 1) : ℝ) *
          ((m + 1).factorial : ℝ) * (n.factorial : ℝ) = ((n + (m + 1)).factorial : ℝ) := by
        exact_mod_cast h
      linarith [hR]
    have hfn : ((n + (m + 1)).factorial : ℝ) =
        ((n + (m + 1) : ℕ) : ℝ) * ((n + m).factorial : ℝ) := by
      have heq : n + (m + 1) = (n + m) + 1 := by omega
      rw [heq, Nat.factorial_succ]; push_cast; rfl
    have hfm : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hdenom : (m.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    apply mul_right_cancel₀ hdenom
    calc (((n + (m + 1) : ℕ) : ℝ) * ((n + m).choose m : ℝ)) *
          ((m.factorial : ℝ) * (n.factorial : ℝ))
        = ((n + (m + 1) : ℕ) : ℝ) * ((n + m).factorial : ℝ) := by rw [← hA]; ring
      _ = ((n + (m + 1)).choose (m + 1) : ℝ) *
            (((m + 1).factorial : ℝ) * (n.factorial : ℝ)) := by rw [← hfn, hB]
      _ = (((n + (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
            ((m.factorial : ℝ) * (n.factorial : ℝ)) := by rw [hfm]; ring
  have h1 : 1 - ε ≠ 0 := (sub_pos.mpr hε₁).ne'
  rw [negBinomWeight_def, negBinomWeight_def]
  simp only [Nat.add_sub_cancel]
  have h2 : n + (m + 1) - 1 = n + m := by omega
  have h3 : n + (m + 1 + 1) - 1 = n + (m + 1) := by omega
  rw [h2, h3]
  calc ((n + (m + 1) : ℕ) : ℝ) * ((Nat.choose (n + m) m : ℝ) * ε ^ n * (1 - ε) ^ (m + 1))
      = ((Nat.choose (n + (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
          ε ^ n * (1 - ε) ^ (m + 1) := by rw [← hcombR]; ring
    _ = (((m + 1 : ℕ) : ℝ) / (1 - ε)) *
          ((Nat.choose (n + (m + 1)) (m + 1) : ℝ) * ε ^ n * (1 - ε) ^ (m + 1 + 1)) := by
          rw [pow_succ (1 - ε) (m + 1)]; field_simp [h1]

/-- First moment `HasSum` for the shifted negative-binomial trial count $\rho = n + K$. -/
theorem hasSum_mul_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    HasSum (fun n : ℕ ↦ ((n + K : ℕ) : ℝ) * negBinomWeight K ε n) ((K : ℝ) / (1 - ε)) := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  have hser := (hasSum_negBinomWeight hK1 hε₀ hε₁).mul_left ((K : ℝ) / (1 - ε))
  rw [mul_one] at hser
  exact hser.congr_fun fun n ↦ mul_negBinomWeight_eq hK hε₁ n

/-- Summability of $(n + K)\, p_{K, \epsilon}(n + K)$. -/
theorem summable_mul_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Summable (fun n : ℕ ↦ ((n + K : ℕ) : ℝ) * negBinomWeight K ε n) :=
  (hasSum_mul_negBinomWeight hK hε₀ hε₁).summable

/-- Mean trial count
$\sum_{n=0}^\infty (n + K)\, p_{K, \epsilon}(n + K) = \frac{K}{1 - \epsilon}$. -/
theorem tsum_mul_negBinomWeight {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (∑' n : ℕ, ((n + K : ℕ) : ℝ) * negBinomWeight K ε n) = (K : ℝ) / (1 - ε) :=
  (hasSum_mul_negBinomWeight hK hε₀ hε₁).tsum_eq

/-! ### 3. Per-Mode Erlang Terms -/

/-- The $\rho$-stage Erlang expected threshold excess term
$\tau \gamma(\mu \tau, \rho) - \frac{\rho}{\mu} \gamma(\mu \tau, \rho + 1)$. -/
def erlangWaitTerm (μ τ : ℝ) (ρ : ℕ) : ℝ :=
  τ * normIncompleteGamma (μ * τ) ρ - (ρ : ℝ) / μ * normIncompleteGamma (μ * τ) (ρ + 1)

/-- Unfolding lemma for `erlangWaitTerm`. -/
theorem erlangWaitTerm_def (μ τ : ℝ) (ρ : ℕ) :
    erlangWaitTerm μ τ ρ =
      τ * normIncompleteGamma (μ * τ) ρ - (ρ : ℝ) / μ * normIncompleteGamma (μ * τ) (ρ + 1) := by
  rfl

/-- At threshold $\tau = 0$, the Erlang waiting term vanishes. -/
@[simp, grind =]
theorem erlangWaitTerm_zero (μ : ℝ) (ρ : ℕ) : erlangWaitTerm μ 0 ρ = 0 := by
  simp [erlangWaitTerm_def]

/-- Derivative of `u ↦ erlangWaitTerm μ u ρ` at $\tau > 0$: equals $\gamma(\mu \tau, \rho)$. -/
theorem hasDerivAt_erlangWaitTerm {μ τ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 < τ) :
    HasDerivAt (fun u ↦ erlangWaitTerm μ u ρ) (normIncompleteGamma (μ * τ) ρ) τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  have hμτ : 0 < μ * τ := mul_pos hμ hτ
  have hlin : HasDerivAt (fun u : ℝ ↦ μ * u) μ τ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul μ
  have hd1 : HasDerivAt (fun u ↦ normIncompleteGamma (μ * u) (m + 1))
      (((μ * τ) ^ m * Real.exp (-(μ * τ)) / (m.factorial : ℝ)) * μ) τ := by
    have h := (hasDerivAt_normIncompleteGamma (Nat.succ_pos m) hμτ).comp τ hlin
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_cancel] using h
  have hd2 : HasDerivAt (fun u ↦ normIncompleteGamma (μ * u) (m + 1 + 1))
      (((μ * τ) ^ (m + 1) * Real.exp (-(μ * τ)) / ((m + 1).factorial : ℝ)) * μ) τ := by
    have h := (hasDerivAt_normIncompleteGamma (Nat.succ_pos (m + 1)) hμτ).comp τ hlin
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_cancel] using h
  have hsub := ((hasDerivAt_id τ).mul hd1).sub (hd2.const_mul (((m + 1 : ℕ) : ℝ) / μ))
  refine hsub.congr_deriv ?_
  rw [id_eq, one_mul, Nat.factorial_succ, pow_succ (μ * τ) m]
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hμ0 : μ ≠ 0 := hμ.ne'
  push_cast
  field_simp [hfm, hm1, hμ0]
  ring

/-- Global continuity of `u ↦ erlangWaitTerm μ u ρ` for $1 \le \rho$. -/
theorem continuous_erlangWaitTerm {μ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Continuous (fun u ↦ erlangWaitTerm μ u ρ) :=
  (continuous_id.mul
    ((continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul
      ((continuous_normIncompleteGamma (Nat.le_add_right_of_le hρ)).comp
        (continuous_const.mul continuous_id)))

/-- Continuity of `u ↦ erlangWaitTerm μ u ρ` on $[0, \infty)$. -/
theorem continuousOn_erlangWaitTerm {μ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ContinuousOn (fun u ↦ erlangWaitTerm μ u ρ) (Set.Ici 0) :=
  (continuous_erlangWaitTerm hρ).continuousOn

/-- Integral representation $\mathrm{erlangWaitTerm}(\mu, \tau, \rho) =
\int_0^\tau \gamma(\mu u, \rho)\,du$. -/
theorem erlangWaitTerm_eq_integral_normIncompleteGamma {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangWaitTerm μ τ ρ = ∫ u in (0 : ℝ)..τ, normIncompleteGamma (μ * u) ρ := by
  have hcont : ContinuousOn (fun u ↦ erlangWaitTerm μ u ρ) (Set.Icc 0 τ) :=
    (continuous_erlangWaitTerm hρ).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivWithinAt (fun v ↦ erlangWaitTerm μ v ρ) (normIncompleteGamma (μ * u) ρ)
        (Set.Ioi u) u := fun u hu ↦ (hasDerivAt_erlangWaitTerm hρ hμ hu.1).hasDerivWithinAt
  have hint : IntervalIntegrable (fun u ↦ normIncompleteGamma (μ * u) ρ) volume 0 τ :=
    ((continuous_normIncompleteGamma hρ).comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv hint
  rw [hftc, erlangWaitTerm_zero, sub_zero]

private theorem hasDerivAt_normIncompleteGamma_mul {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 < τ) :
    HasDerivAt (fun u ↦ normIncompleteGamma (μ * u) ρ)
      (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ τ) τ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ μ * u) μ τ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul μ
  refine ((hasDerivAt_normIncompleteGamma hρ (mul_pos hμ hτ)).comp τ hlin).congr_deriv ?_
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hρ hτ.le]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  simp only [Nat.add_sub_cancel]; rw [mul_pow, pow_succ μ m]; ring

private theorem integral_gammaPDFReal_eq_normIncompleteGamma {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    (∫ z in (0 : ℝ)..τ, ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) =
      normIncompleteGamma (μ * τ) ρ := by
  have hcont : ContinuousOn (fun u ↦ normIncompleteGamma (μ * u) ρ) (Set.Icc 0 τ) :=
    ((continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ z ∈ Set.Ioo 0 τ,
      HasDerivWithinAt (fun u ↦ normIncompleteGamma (μ * u) ρ)
        (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) (Set.Ioi z) z :=
    fun z hz ↦ (hasDerivAt_normIncompleteGamma_mul hρ hμ hz.1).hasDerivWithinAt
  have hpdf_cont : ContinuousOn (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ) (Set.Icc 0 τ) :=
    ContinuousOn.congr
      (f := fun z ↦ μ ^ ρ / ((ρ - 1).factorial : ℝ) * z ^ (ρ - 1) * Real.exp (-(μ * z)))
      (by fun_prop) fun z hz ↦ TauCeti.Probability.gammaPDFReal_nat_eq hρ hz.1
  have hint : IntervalIntegrable (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr hpdf_cont.integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv hint
  rw [hftc, mul_zero, normIncompleteGamma_zero_left, sub_zero]

/-- Expectation representation of `erlangWaitTerm` against `gammaPDFReal`. -/
theorem erlangWaitTerm_eq_integral_gammaPDFReal {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangWaitTerm μ τ ρ =
      ∫ z in (0 : ℝ)..τ, (τ - z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z := by
  have hcongr : ∀ z ∈ Set.uIcc 0 τ,
      (τ - z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z =
        τ * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z -
          ((ρ : ℝ) / μ) * ProbabilityTheory.gammaPDFReal ((ρ + 1 : ℕ) : ℝ) μ z := by
    intro z hz
    have hz0 : 0 ≤ z := (Set.uIcc_of_le hτ ▸ hz).1
    rw [TauCeti.Probability.gammaPDFReal_nat_eq hρ hz0,
      TauCeti.Probability.gammaPDFReal_nat_eq (Nat.le_add_right_of_le hρ) hz0]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
    simp only [Nat.add_sub_cancel]; rw [Nat.factorial_succ, pow_succ μ (m + 1), pow_succ z m]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hμ0 : μ ≠ 0 := hμ.ne'
    push_cast; field_simp [hfm, hm1, hμ0]
  have hint1 : IntervalIntegrable (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
      (ContinuousOn.integrableOn_Icc (ContinuousOn.congr
        (f := fun z ↦ μ ^ ρ / ((ρ - 1).factorial : ℝ) * z ^ (ρ - 1) * Real.exp (-(μ * z)))
        (by fun_prop) fun z hz ↦ TauCeti.Probability.gammaPDFReal_nat_eq hρ hz.1))
  have hint2 :
      IntervalIntegrable (ProbabilityTheory.gammaPDFReal ((ρ + 1 : ℕ) : ℝ) μ) volume 0 τ := by
    have hρ1 : 1 ≤ ρ + 1 := Nat.le_add_right_of_le hρ
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
      (ContinuousOn.integrableOn_Icc (ContinuousOn.congr
        (f := fun z ↦ μ ^ (ρ + 1) / (ρ.factorial : ℝ) * z ^ ρ * Real.exp (-(μ * z)))
        (by fun_prop) fun z hz ↦ by
          simpa only [Nat.add_sub_cancel] using TauCeti.Probability.gammaPDFReal_nat_eq hρ1 hz.1))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hint1.const_mul τ) (hint2.const_mul ((ρ : ℝ) / μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_gammaPDFReal_eq_normIncompleteGamma hρ hμ hτ,
    integral_gammaPDFReal_eq_normIncompleteGamma (Nat.le_add_right_of_le hρ) hμ hτ,
    erlangWaitTerm_def]

/-- Nonnegativity of `erlangWaitTerm`. -/
theorem erlangWaitTerm_nonneg {μ τ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    0 ≤ erlangWaitTerm μ τ ρ := by
  rw [erlangWaitTerm_eq_integral_normIncompleteGamma hρ hμ hτ]
  exact intervalIntegral.integral_nonneg hτ fun u _ ↦ normIncompleteGamma_nonneg (μ * u) ρ

/-- Strict decrease of `erlangWaitTerm μ τ ρ` in the stage count $\rho$ when $\tau > 0$. -/
theorem erlangWaitTerm_succ_lt {μ τ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 < τ) :
    erlangWaitTerm μ τ (ρ + 1) < erlangWaitTerm μ τ ρ := by
  rw [erlangWaitTerm_eq_integral_normIncompleteGamma (Nat.le_add_right_of_le hρ) hμ hτ.le,
    erlangWaitTerm_eq_integral_normIncompleteGamma hρ hμ hτ.le]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτ
    ((continuous_normIncompleteGamma (Nat.le_add_right_of_le hρ)).comp
      (continuous_const.mul continuous_id)).continuousOn
    ((continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id)).continuousOn
    (fun u hu ↦ by
      rw [normIncompleteGamma_succ hρ (mul_nonneg hμ.le hu.1.le)]
      have hnn : 0 ≤ (μ * u) ^ ρ * Real.exp (-(μ * u)) / (ρ.factorial : ℝ) :=
        div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hμ.le hu.1.le) ρ) (Real.exp_pos _).le)
          (Nat.cast_nonneg _)
      linarith)
    ⟨τ / 2, ⟨by linarith, by linarith⟩,
      normIncompleteGamma_succ_lt hρ (mul_pos hμ (by linarith))⟩

/-- Strict monotonicity of `u ↦ erlangWaitTerm μ u ρ` on $[0, \infty)$. -/
theorem strictMonoOn_erlangWaitTerm {μ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) :
    StrictMonoOn (fun u ↦ erlangWaitTerm μ u ρ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_erlangWaitTerm hρ) fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_erlangWaitTerm hρ hμ hu).deriv]
  exact normIncompleteGamma_pos hρ (mul_pos hμ hu)

/-- Strict positivity of `erlangWaitTerm μ τ ρ` for $\tau > 0$. -/
theorem erlangWaitTerm_pos {μ τ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 < τ) :
    0 < erlangWaitTerm μ τ ρ := by
  have h := strictMonoOn_erlangWaitTerm hρ hμ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ.le) hτ
  simpa only [erlangWaitTerm_zero] using h

/-- Upper bound `erlangWaitTerm μ τ ρ ≤ τ`. -/
theorem erlangWaitTerm_le {μ τ : ℝ} {ρ : ℕ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangWaitTerm μ τ ρ ≤ τ := by
  rw [erlangWaitTerm_def]
  have h1 := mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * τ) ρ) hτ
  have h2 := mul_nonneg (div_nonneg (Nat.cast_nonneg ρ) hμ.le)
    (normIncompleteGamma_nonneg (μ * τ) (ρ + 1))
  linarith

/-- Lower bound $\tau - \frac{\rho}{\mu} \le \mathrm{erlangWaitTerm}(\mu, \tau, \rho)$. -/
theorem erlangWaitTerm_ge {μ τ : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    τ - (ρ : ℝ) / μ ≤ erlangWaitTerm μ τ ρ := by
  set x := μ * τ
  have hx : 0 ≤ x := mul_nonneg hμ.le hτ
  have hE1 := TauCeti.regularizedGamma_natCast (Nat.pos_iff_ne_zero.mp hρ) hx
  have hE2 := TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero ρ) hx
  change normIncompleteGamma x ρ = _ at hE1; change normIncompleteGamma x (ρ + 1) = _ at hE2
  have hsum_le :
      x * ∑ j ∈ Finset.range ρ, x ^ j / (j.factorial : ℝ) ≤
        (ρ : ℝ) * ∑ j ∈ Finset.range (ρ + 1), x ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hterm_le :
        ∑ j ∈ Finset.range ρ, x * (x ^ j / (j.factorial : ℝ)) ≤
          ∑ j ∈ Finset.range ρ, (ρ : ℝ) * (x ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjρ : ((j + 1 : ℕ) : ℝ) ≤ (ρ : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      have heq : x * (x ^ j / (j.factorial : ℝ)) =
          ((j + 1 : ℕ) : ℝ) * (x ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        rw [pow_succ', Nat.factorial_succ]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        push_cast; field_simp [hj1]
      rw [heq]; exact mul_le_mul_of_nonneg_right hjρ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) ρ]
  have hdiv_le :
      (Real.exp (-x) * (x * ∑ j ∈ Finset.range ρ, x ^ j / (j.factorial : ℝ))) / μ ≤
        (Real.exp (-x) *
          ((ρ : ℝ) * ∑ j ∈ Finset.range (ρ + 1), x ^ j / (j.factorial : ℝ))) / μ :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-x)).le) hμ.le
  rw [erlangWaitTerm_def]
  change τ - (ρ : ℝ) / μ ≤
    τ * normIncompleteGamma x ρ - (ρ : ℝ) / μ * normIncompleteGamma x (ρ + 1)
  rw [hE1, hE2]
  have hxτ : x / μ = τ := mul_div_cancel_left₀ τ hμ.ne'
  have hL : (Real.exp (-x) * (x * ∑ j ∈ Finset.range ρ, x ^ j / (j.factorial : ℝ))) / μ =
      τ * (Real.exp (-x) * ∑ j ∈ Finset.range ρ, x ^ j / (j.factorial : ℝ)) := by
    rw [← hxτ]; ring
  have hR : (Real.exp (-x) *
      ((ρ : ℝ) * ∑ j ∈ Finset.range (ρ + 1), x ^ j / (j.factorial : ℝ))) / μ =
      (ρ : ℝ) / μ * (Real.exp (-x) * ∑ j ∈ Finset.range (ρ + 1), x ^ j / (j.factorial : ℝ)) := by
    ring
  linarith [hdiv_le, hL, hR]

/-- The $\rho$-stage Erlang Laplace-weighted service term
$e^{-2\theta_k \tau} \gamma(\mu \tau, \rho) +
\left(\frac{\mu}{2\theta_k + \mu}\right)^\rho (1 - \gamma((2\theta_k + \mu)\tau, \rho))$. -/
def erlangLaplaceTerm (μ θ_k τ : ℝ) (ρ : ℕ) : ℝ :=
  Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) ρ +
    (μ / (2 * θ_k + μ)) ^ ρ * (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ)

/-- Unfolding lemma for `erlangLaplaceTerm`. -/
theorem erlangLaplaceTerm_def (μ θ_k τ : ℝ) (ρ : ℕ) :
    erlangLaplaceTerm μ θ_k τ ρ =
      Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) ρ +
        (μ / (2 * θ_k + μ)) ^ ρ * (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ) := by rfl

/-- At threshold $\tau = 0$, `erlangLaplaceTerm` equals $(\mu / (2\theta_k + \mu))^\rho$. -/
@[simp, grind =]
theorem erlangLaplaceTerm_zero (μ θ_k : ℝ) (ρ : ℕ) :
    erlangLaplaceTerm μ θ_k 0 ρ = (μ / (2 * θ_k + μ)) ^ ρ := by simp [erlangLaplaceTerm_def]

/-- Derivative of `u ↦ erlangLaplaceTerm μ θ_k u ρ` at $\tau > 0$. -/
theorem hasDerivAt_erlangLaplaceTerm {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 < τ) :
    HasDerivAt (fun u ↦ erlangLaplaceTerm μ θ_k u ρ)
      (-2 * θ_k * Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) ρ) τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  have h2θμ : 0 < 2 * θ_k + μ := by linarith
  have hlin1 : HasDerivAt (fun u : ℝ ↦ μ * u) μ τ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul μ
  have hlin2 : HasDerivAt (fun u : ℝ ↦ (2 * θ_k + μ) * u) (2 * θ_k + μ) τ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul (2 * θ_k + μ)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * θ_k * u))
      (-2 * θ_k * Real.exp (-2 * θ_k * τ)) τ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -2 * θ_k * u) (-2 * θ_k) τ := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul (-2 * θ_k)
    simpa only [mul_comm (Real.exp _)] using hlin.exp
  have hd1 : HasDerivAt (fun u ↦ normIncompleteGamma (μ * u) (m + 1))
      (((μ * τ) ^ m * Real.exp (-(μ * τ)) / (m.factorial : ℝ)) * μ) τ := by
    have h := (hasDerivAt_normIncompleteGamma (Nat.succ_pos m) (mul_pos hμ hτ)).comp τ hlin1
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_cancel] using h
  have hd2 : HasDerivAt (fun u ↦ normIncompleteGamma ((2 * θ_k + μ) * u) (m + 1))
      ((((2 * θ_k + μ) * τ) ^ m * Real.exp (-((2 * θ_k + μ) * τ)) / (m.factorial : ℝ)) *
        (2 * θ_k + μ)) τ := by
    have h := (hasDerivAt_normIncompleteGamma (Nat.succ_pos m) (mul_pos h2θμ hτ)).comp τ hlin2
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_cancel] using h
  refine ((hexp.mul hd1).add (((hasDerivAt_const τ (1 : ℝ)).sub hd2).const_mul
    ((μ / (2 * θ_k + μ)) ^ (m + 1)))).congr_deriv ?_
  have hexp_split : Real.exp (-((2 * θ_k + μ) * τ)) =
      Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, div_pow, mul_pow μ τ m, mul_pow (2 * θ_k + μ) τ m,
    pow_succ μ m, pow_succ (2 * θ_k + μ) m]
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2θμ_pow : (2 * θ_k + μ) ^ m * (2 * θ_k + μ) ≠ 0 := by positivity
  field_simp [hfm, h2θμ_pow]; ring

/-- Global continuity of `u ↦ erlangLaplaceTerm μ θ_k u ρ` for $1 \le \rho$. -/
theorem continuous_erlangLaplaceTerm {μ θ_k : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Continuous (fun u ↦ erlangLaplaceTerm μ θ_k u ρ) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (continuous_const.sub
      ((continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id))))

/-- Continuity of `u ↦ erlangLaplaceTerm μ θ_k u ρ` on $[0, \infty)$. -/
theorem continuousOn_erlangLaplaceTerm {μ θ_k : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ContinuousOn (fun u ↦ erlangLaplaceTerm μ θ_k u ρ) (Set.Ici 0) :=
  (continuous_erlangLaplaceTerm hρ).continuousOn

/-- Integral representation of `erlangLaplaceTerm`. -/
theorem erlangLaplaceTerm_eq_integral_normIncompleteGamma {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    erlangLaplaceTerm μ θ_k τ ρ =
      (μ / (2 * θ_k + μ)) ^ ρ -
        2 * θ_k * ∫ u in (0 : ℝ)..τ, Real.exp (-2 * θ_k * u) * normIncompleteGamma (μ * u) ρ := by
  have hcont : ContinuousOn (fun u ↦ erlangLaplaceTerm μ θ_k u ρ) (Set.Icc 0 τ) :=
    (continuous_erlangLaplaceTerm hρ).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivWithinAt (fun v ↦ erlangLaplaceTerm μ θ_k v ρ)
        ((-2 * θ_k) * (Real.exp (-2 * θ_k * u) * normIncompleteGamma (μ * u) ρ))
        (Set.Ioi u) u := fun u hu ↦ by
    simpa only [mul_assoc] using (hasDerivAt_erlangLaplaceTerm hρ hμ hθ hu.1).hasDerivWithinAt
  have hint_inner :
      IntervalIntegrable (fun u ↦ Real.exp (-2 * θ_k * u) * normIncompleteGamma (μ * u) ρ)
        volume 0 τ :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_normIncompleteGamma hρ).comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv
    (hint_inner.const_mul (-2 * θ_k))
  rw [intervalIntegral.integral_const_mul, erlangLaplaceTerm_zero] at hftc; linarith

/-- Strict positivity of `erlangLaplaceTerm`. -/
theorem erlangLaplaceTerm_pos {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) :
    0 < erlangLaplaceTerm μ θ_k τ ρ := by
  rw [erlangLaplaceTerm_def]
  have h1 : 0 ≤ Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) ρ :=
    mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _)
  have h2 : 0 < (μ / (2 * θ_k + μ)) ^ ρ * (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ) :=
    mul_pos (pow_pos (div_pos hμ (by linarith)) ρ) (sub_pos.mpr (normIncompleteGamma_lt_one hρ))
  linarith

/-- Upper bound `erlangLaplaceTerm μ θ_k τ ρ ≤ 1`. -/
theorem erlangLaplaceTerm_le_one {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    erlangLaplaceTerm μ θ_k τ ρ ≤ 1 := by
  rw [erlangLaplaceTerm_eq_integral_normIncompleteGamma hρ hμ hθ hτ]
  have hint_nonneg :
      0 ≤ 2 * θ_k * ∫ u in (0 : ℝ)..τ, Real.exp (-2 * θ_k * u) * normIncompleteGamma (μ * u) ρ :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hτ fun u _ ↦
      mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _))
  have hpow_le : (μ / (2 * θ_k + μ)) ^ ρ ≤ 1 :=
    pow_le_one₀ (div_nonneg hμ.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
  linarith

/-! ### 4. Canonical Epoch Service-Time Probability Measure -/

/-- Canonical negative-binomial-Erlang mixture distribution of the total epoch service time
$\tilde{Y} \sim \sum_{k=1}^K \sum_{m=1}^{M^{[k]}} Y^{[k]}(m)$ on $\mathbb{R}$, built from
`TauCeti.Probability.negativeBinomialWeight` and `ProbabilityTheory.gammaMeasure`. -/
def epochServiceMeasure (K : ℕ) (μ ε : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
      ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ

/-- Unfolding lemma for `epochServiceMeasure`. -/
theorem epochServiceMeasure_def (K : ℕ) (μ ε : ℝ) :
    epochServiceMeasure K μ ε =
      Measure.sum fun n : ℕ ↦
        TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
          ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ := by rfl

/-- `epochServiceMeasure K μ ε` is a probability measure for $1 \le K$, $\mu > 0$, and
$0 \le \epsilon < 1$. -/
theorem isProbabilityMeasure_epochServiceMeasure {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsProbabilityMeasure (epochServiceMeasure K μ ε) := by
  refine ⟨?_⟩
  rw [epochServiceMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ,
      (TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
        ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) Set.univ =
      ENNReal.ofReal (negBinomWeight K ε n) := fun n ↦ by
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)) hμ
    rw [smul_apply, smul_eq_mul, negativeBinomialWeight_eq_ofReal hK hε₀ hε₁ n,
      measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (negBinomWeight_nonneg hε₀ hε₁)
    (summable_negBinomWeight hK hε₀ hε₁), tsum_negBinomWeight hK hε₀ hε₁, ENNReal.ofReal_one]

/-- Almost every realization of the total epoch service time $\tilde{Y}$ is strictly positive. -/
theorem ae_pos_epochServiceMeasure (K : ℕ) (μ ε : ℝ) :
    ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 < z := by
  rw [epochServiceMeasure_def, Measure.ae_sum_iff]
  intro n
  exact Measure.smul_absolutelyContinuous.ae_le
    (TauCeti.Probability.ae_pos_gammaMeasure ((n + K : ℕ) : ℝ) μ)

/-- Characterization of Bochner integrability with respect to `epochServiceMeasure K μ ε`. -/
theorem integrable_epochServiceMeasure_iff {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (f : ℝ → ℝ) :
    Integrable f (epochServiceMeasure K μ ε) ↔
      (∀ n : ℕ, Integrable f
        (TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
          ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ)) ∧
      Summable (fun n : ℕ ↦ negBinomWeight K ε n *
        ∫ z, ‖f z‖ ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ)) := by
  rw [epochServiceMeasure_def, integrable_sum_measure_iff]
  refine and_congr Iff.rfl ?_
  have hcongr :
      (fun n : ℕ ↦ ∫ z, ‖f z‖ ∂(TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
          ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ)) =
      fun n : ℕ ↦ negBinomWeight K ε n *
        ∫ z, ‖f z‖ ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) := by
    ext n
    rw [integral_smul_measure, smul_eq_mul, negativeBinomialWeight_toReal_eq hK hε₀ hε₁ n]
  rw [hcongr]

/-- Sufficient condition for integrability w.r.t. `epochServiceMeasure K μ ε` from per-mode
`gammaMeasure` integrability and summability of weighted $L^1$ norms. -/
theorem integrable_epochServiceMeasure_of_gammaMeasure {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {f : ℝ → ℝ}
    (hmode : ∀ n : ℕ, Integrable f (ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ))
    (hsum : Summable (fun n : ℕ ↦ negBinomWeight K ε n *
      ∫ z, ‖f z‖ ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ))) :
    Integrable f (epochServiceMeasure K μ ε) := by
  rw [integrable_epochServiceMeasure_iff hK hε₀ hε₁ f]
  refine ⟨fun n ↦ ?_, hsum⟩
  have hne : TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n ≠ ⊤ := by
    rw [negativeBinomialWeight_eq_ofReal hK hε₀ hε₁ n]
    exact ENNReal.ofReal_ne_top
  exact (hmode n).smul_measure hne

/-- Evaluation of a Bochner integral against `epochServiceMeasure K μ ε` as a mixture series over
`gammaMeasure ((n + K : ℕ) : ℝ) μ`. -/
theorem integral_epochServiceMeasure_eq_tsum {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {f : ℝ → ℝ}
    (hf : Integrable f (epochServiceMeasure K μ ε)) :
    ∫ z, f z ∂(epochServiceMeasure K μ ε) =
      ∑' n : ℕ, negBinomWeight K ε n *
        ∫ z, f z ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) := by
  rw [epochServiceMeasure_def, integral_sum_measure hf]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, negativeBinomialWeight_toReal_eq hK hε₀ hε₁ n]

/-- The identity function $z \mapsto z$ is integrable under `epochServiceMeasure K μ ε`. -/
theorem integrable_id_epochServiceMeasure {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Integrable (fun z : ℝ ↦ z) (epochServiceMeasure K μ ε) := by
  refine integrable_epochServiceMeasure_of_gammaMeasure hK hε₀ hε₁ (fun n ↦ ?_) ?_
  · have hρ' : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hρ' hμ 1
  · refine ((summable_mul_negBinomWeight hK hε₀ hε₁).mul_left (1 / μ)).congr fun n ↦ ?_
    have hρ' : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)
    have hnorm : ∫ z, ‖z‖ ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) =
        ((n + K : ℕ) : ℝ) / μ := by
      have hae : (fun z : ℝ ↦ ‖z‖) =ᵐ[ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ]
          fun z : ℝ ↦ z := by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((n + K : ℕ) : ℝ) μ] with z hz
        exact Real.norm_of_nonneg hz.le
      rw [integral_congr_ae hae, TauCeti.Probability.integral_id_gammaMeasure hρ' hμ]
    rw [hnorm]
    ring

/-- Expected total epoch service time $\mathbb{E}[\tilde{Y}] = \frac{K}{\mu(1 - \epsilon)}$. -/
theorem integral_id_epochServiceMeasure {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∫ z, z ∂(epochServiceMeasure K μ ε) = (K : ℝ) / (μ * (1 - ε)) := by
  rw [integral_epochServiceMeasure_eq_tsum hK hε₀ hε₁
    (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁)]
  have hrew : (fun n : ℕ ↦ negBinomWeight K ε n *
      ∫ z, z ∂(ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ)) =
      fun n : ℕ ↦ (1 / μ) * (((n + K : ℕ) : ℝ) * negBinomWeight K ε n) := by
    ext n
    have hρ' : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)
    rw [TauCeti.Probability.integral_id_gammaMeasure hρ' hμ]
    ring
  rw [hrew, tsum_mul_left, tsum_mul_negBinomWeight hK hε₀ hε₁, div_mul_div_comm, one_mul]

end Papers.arxiv_2209_11213

end
